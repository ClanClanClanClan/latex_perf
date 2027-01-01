(** The first error of the checker's reader, as data.

    The compile check keeps one reader error only, and only inside a sentence.
    This function gives the first one with its position, so that a caller can
    show where it is. It reads; it changes nothing in the checker. *)

val first : string -> (string * Latex_parse_lib.Parser_l2.loc) option
(** The first error the reader records in the text, after the removal the
    whole-document check and the compile check both apply. [None] if there is
    none. Use [loc.offset] for the place: [loc.line] and [loc.col] can be stale
    for an error recorded after the top-level end of the document. Today the
    reader stops at that end and records nothing after it; the module's test
    holds that fact, so a change of the reader shows there.

    "First" is the order in which the reader records its errors. The reader
    records an error where it notices it. For something left open (a formula, an
    environment) that is where the reader stopped looking for the end, which can
    be the end of the text, and not where the open part starts. *)
