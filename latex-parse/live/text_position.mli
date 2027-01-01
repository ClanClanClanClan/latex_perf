(** Where a byte offset falls in a text, in the units different readers count.

    The rules, their corrections and the checker's reader all give a place as a
    byte offset. An editor wants a line and a column, and editors do not all
    count the same way. This module converts, and changes nothing in the text.
    It uses the standard library only and does not use the checker. *)

type t
(** A text prepared for look-ups. *)

val of_string : string -> t
(** One pass over the text. *)

val length : t -> int
(** The number of bytes in the text. *)

type line_end =
  | Newline_only
      (** a line ends at "\n": what the checker's reader and [--places] count *)
  | Editor
      (** a line ends at "\n", at "\r\n", or at a "\r" that no "\n" follows:
          what the Language Server Protocol counts *)

type column_unit = Bytes | Code_points | Utf16_units

type position = { line : int; column : int }
(** Both counted from 0. *)

val position : t -> line_end -> column_unit -> int -> position option
(** The position of a byte offset. [None] if the offset is below 0 or above the
    length; the length itself is allowed (the end of the text). An offset inside
    a character of several bytes gets the column of that character's first byte,
    in every unit. Bytes that are not valid UTF-8 count as the standard library
    decodes them: each failed step is one code point and one UTF-16 unit. Under
    [Editor], an offset between the two bytes of "\r\n" is on the line that the
    pair ends, one column after the "\r".

    The cost of one call grows with the length of the line the offset is on. *)

val range :
  t -> line_end -> column_unit -> int * int -> (position * position) option
(** The two ends of a place [(start, stop)]. [None] if either end has no
    position, or if [stop] is before [start]. *)

val on_char_boundary : t -> int -> bool
(** False when the offset is inside a character of several bytes. Also false
    when the offset is below 0 or above the length. *)

val is_valid_utf8 : t -> bool
(** False when the text is not valid UTF-8. A caller that must never show a
    guessed column shows none in such a text. *)

val line_column_from_1 : t -> int -> (int * int) option
(** Line and byte column, both from 1, lines by "\n" only: exactly what
    [validators_cli --places] prints for the start of a place. The column is the
    plain count of bytes from the start of the line. It is not moved back to the
    first byte of a character, so on an offset inside a character it is larger
    than what [position] gives. [None] if the offset is below 0 or above the
    length. *)
