(** Source scans behind the readiness parse (2026-11-27 belt work, design prt
    REVISED, section 2). Both functions read the comment-blanked view of each
    probed source (root and closure). *)

val readiness_breakers : string list -> bool
(** A2: true when any source, outside its line comments, holds '^^'; the control
    words \catcode, \dospecials or \@makeother; a verbatim-capable command the
    vcu walker does not model (\mintinline, \newmintinline, \newmint, \spverb,
    \BVerb, \UseVerb, \DeclareUrlCommand, \urldef, \cprotect, \Cprotect); or
    \url, \path, \nolinkurl or \href not immediately followed by an open brace.
    When it holds, the readiness parse is the historical parse. *)

val dead_cfg_of_sources : string list -> Parser_l2.dead_cfg option
(** The configuration of the \iffalse skip (part B), or [None] when B must be
    off: \outer; \ExplSyntaxOn with '_eq:'; \csletcs or \letcs; a \let-like line
    with a computed operand that names a \fi-like or \if-like word; a \def-form
    whose parameter text is not exactly #1..#k; an xparse spec with u r R d D e
    E b l or v; a redefinition of a primitive conditional, \fi, \else, \or,
    \repeat, \begin or \end. *)
