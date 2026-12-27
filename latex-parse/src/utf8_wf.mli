(** The one UTF-8 well-formedness decoder of the compile belt.

    Every byte of the input lies in exactly one unit: an ASCII byte, a
    well-formed multi-byte sequence (not reported), or one {!finding}. A lead
    byte consumes the continuation bytes (80-BF) that follow it, up to its shape
    length (C0-DF: 2, E0-EF: 3, F0-F7: 4). Units never contain an ASCII byte.

    [decode s = []] iff [s] is well-formed UTF-8 per Unicode Table 3-7, which is
    the same as [String.is_valid_utf_8 s]. *)

type cls =
  | Stray_continuation  (** a byte 80-BF where a lead byte is expected *)
  | Bad_lead
      (** F8-FF (length 1), or C0/C1/F5-F7 with an incomplete shape: bytes that
          never occur in UTF-8 *)
  | Truncated
      (** a lead C2-F4 whose shape is cut short by a non-continuation byte *)
  | Truncated_eof  (** a lead C2-F4 whose shape is cut short by end of input *)
  | Overlong  (** a complete shape whose value has a shorter encoding *)
  | Surrogate  (** a complete shape whose value is in D800-DFFF *)
  | Above_max  (** a complete shape whose value is above 10FFFF *)

type finding = { off : int; len : int; cls : cls }

val decode : string -> finding list
(** Every ill-formed unit, in increasing offset order. The findings are disjoint
    and in bounds, and the bytes between them are well-formed. *)

val value : string -> finding -> int
(** The decoded bits of a complete shape ([Overlong], [Surrogate], [Above_max]).
    Raises [Invalid_argument] for the other classes. *)

val utf16_bom : string -> bool
(** The string has at least 2 bytes and starts FF FE or FE FF. *)

val rule_id : cls -> string
(** The partition of the findings over the belt rules: ENC-001 gets [Bad_lead]
    and [Above_max]; ENC-005 gets [Stray_continuation], [Truncated] and
    [Truncated_eof]; ENC-006 gets [Overlong]; ENC-009 gets [Surrogate]. *)

val cls_to_string : cls -> string

val has_hathat : string -> bool
(** The string contains the two bytes "^^". *)

val hathat_decode_at : string -> int -> (char * int) option
(** The first-level decode of a "^^" sequence at the offset: the byte it gives
    and the number of input bytes it takes (3 or 4), or [None] when there is no
    ^^ sequence there. *)

val hathat_harmless_byte : char -> bool
(** TAB, LF, SPACE, or 0x80 and above: a decoded byte that changes no comment,
    escape, group, control-word name or line structure. *)

val harmful_hathat_at : string -> int -> bool
(** A ^^ sequence at the offset whose decoded byte is not harmless. *)

val harmful_hathat : string -> skip:(int * int) list -> bool
(** Some ^^ sequence starting outside the [skip] ranges is harmful. *)

val hathat_view : string -> skip:(int * int) list -> string
(** TeX's [^^] notation applied to a fixpoint: "^^" followed by two lowercase
    hex digits becomes that byte; otherwise "^^" followed by a byte c below 0x80
    becomes c+0x40 (c < 0x40) or c-0x40. The produced byte is re-examined, so
    "^^5e^ff" yields FF. A sequence starting inside a [skip] range (half-open
    byte ranges of [s]: verbatim, \verb, url) is left unchanged. Returns [s]
    itself when it holds no "^^". Terminates: each step shortens the stream. *)
