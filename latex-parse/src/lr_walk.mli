(** Exact walker for TeX's [\left] / [\right] / [\middle] conditions, the
    predicate of DELIM-003, DELIM-004 and DELIM-011 (2026-11-27 belt work;
    design ~/.cache/lp-belt-2026-11-27/design/math/design.txt as amended by
    check/math/design_revised.txt, REV 0-17 and REV 19; REV 18 is owner-gated
    and not implemented).

    The walker follows the groups, math shifts, environments, alignment cells,
    definitions and conditionals TeX sees, and reports the events TeX itself
    raises as errors: a [\left] still open when an enclosing boundary closes
    ("Extra \}, or forgotten \right.", "Missing \right. inserted."), a [\right]
    with no [\left] ("Extra \right."), a [\middle] outside a [\left] group
    ("Extra \middle."). Outside its exact domain (a guard of the design, or a
    segment it cannot decide) it reports no event from that point on, and
    [result] returns that region as data: an abstention is "undecided", never
    "no error", and the rules fall back to the pre-change per-segment count
    inside it (2026-11-28 final fix round). It never invents an event. *)

type counts = {
  unclosed_left : int;  (** DELIM-003 events *)
  extra_right : int;  (** DELIM-004 events *)
  extra_middle : int;  (** DELIM-011 events *)
}
(** Event counts. An abstaining walk gives zeros from the trigger on. *)

val zero : counts
(** All counts zero. *)

type result = {
  counts : counts;  (** the decided events *)
  abst : (int * int) list;
      (** the half-open source spans (a, e) where the walk abstained: the whole
          document (a guard of the prepass, a comment-blanking breaker, the size
          or step cap, any internal failure), the suffix from a positional
          trigger on (a tainted or delimited macro, an unproved [\end{document}]
          or an [\endinput]), or one abstaining math segment. Empty iff the walk
          decided the whole document. *)
}

val result : string -> result
(** [result s] walks the root source [s]: definitions and guards come from [s]
    itself. Memoised on the physical identity of [s] (1 entry), so the three
    rules share one walk per document. *)

val counts : string -> counts
(** [(result s).counts]. *)

val result_in_ranges :
  ranges:(int * int) list -> ?atletter:(int * int) list -> string -> result
(** As [counts_in_ranges], with the abstained spans (offsets in the walked
    string). *)

val counts_in_ranges :
  ranges:(int * int) list -> ?atletter:(int * int) list -> string -> counts
(** [counts_in_ranges ~ranges p] walks [p] (the spliced closure: the root with
    every resolvable child inlined at its directive) and counts only the events
    whose source offset lies in one of [ranges] (the root's segments of [p]).
    [atletter] lists the offset ranges where '@' is a letter (spliced .sty and
    .cls files). Used by the T5 closure filter (design REV 6). Not memoised. *)
