(** Pre-compile readiness contract (memo §5.5; T0/T5 de-stubbed v27.1.52).

    Evaluates T0–T5 at runtime. Given a [Project_model.t] and a
    [Build_profile.t], returns [Ready] iff every checked precondition holds, or
    [NotReady reasons] listing which preconditions fail.

    What each check actually runs at runtime:
    - T0: real parser acceptance — [Language_profile.classify_source] (NOT-READY
      on LP-Foreign) followed by [Validators.readiness_parse_errors], the
      readiness parse of [Parser_l2] (NOT-READY with the last structural parse
      error's message + location).
    - T1: not runtime-checked at this layer (no-op; never claims a T1 property).
    - T2: include-graph closure — every [\input]/[\include] resolves, no cycle.
    - T3: engine/feature compatibility from the declared features + engine.
    - T4: REMOVED from the verdict (OPEN-008). A duplicate [\label] is a
      pdflatex WARNING, not a failure; it is reported as an advisory only.
    - T5: real validator run — flags COMPILE-BLOCKING [Error] diagnostics only
      (rule families DELIM-/ENC-/PRT-), not every Error-severity style rule.

    T0 and T5 are complementary: the L2 parser is error-recovering, so a fault
    it does not itself flag (e.g. an unbalanced brace group, silently closed at
    EOF) is caught by T5's DELIM-001 rather than by T0.

    T6 (compilation progress) and T7 (output well-formedness) are NOT checked
    here — they are proof-level theorems over an ABSTRACT operational pdflatex
    model, not runtime checks, and are not yet connected byte-for-byte to this
    runtime parser (see specs/v26/compilation_guarantee_stack.md and
    docs/COMPILATION_GUARANTEE.md). A [Ready] result is therefore a sound
    readiness PRE-CHECK, not a total "it will compile" certificate. *)

type reason =
  | T0_parse_fails of { file : string; message : string }
  | T0_lp_foreign of { file : string; constructs : string }
      (** The document uses an LP-Foreign construct (shell escape, catcode
          mutation, Lua scripting, and the rest of
          [Unsupported_feature.foreign_triggers]). It is not a parse failure,
          and it renders as the FOREIGN verdict ([Verdict.Foreign]). The reason
          line keeps its leading T0 token for the scripts that read it. *)
  | T1_expansion_fails of string
  | T2_project_not_closed of [ `Cycle_in_build_graph | `Missing_file of string ]
  | T3_profile_incompatible of { feature : string; profile : string }
  | T4_semantic_incoherent of
      [ `Duplicate_labels of string list | `Missing_bib_entries of string list ]
  | T5_rule_violations of string list
      (** Rule-IDs that fired at Error severity. *)
  | T_structural_fatal of string list
      (** Precise structural-fatal compile-gate reasons (double super/subscript
          in math, misplaced alignment tab &, no \documentclass, \usepackage
          after \begin{document}). Each fires IFF pdflatex genuinely fails with
          no output PDF; pure function of the source, identical fast/full. *)
  | T_input_too_large of int
      (** Source exceeds [Validators.max_input_bytes], so the compile-blocking
          validators and structural-fatal gate cannot run (they return empty
          above the cap). Conservative NOT-READY — never a false-READY. Carries
          the observed byte length. *)
  | T_artefact_fatal of { file : string; message : string }
      (** A sibling artefact pdflatex reads as LaTeX (the [.aux] at
          \begin{document}, or [<jobname>.bbl] at \bibliography{..}) has an
          unclosed brace group — the deterministic "! File ended while scanning"
          fatal, invisible to a root-only check. A valid tool-generated artefact
          is always balanced, so this is conservative — never a false-READY. *)

type ready_check_result = Ready | NotReady of reason list

val classification_view : ?probe:string -> source:string -> unit -> string
(** The exact source view the readiness contract classifies into an LP tier: the
    comment-BLANKED view, or the raw source when the multi-source breaker gate
    fires. Every consumer of the tier must use this — C-41 was two callers
    disagreeing about which view the tier came from. *)

val read_closure_source : Project_model.t -> root_src:string -> string
(** [read_closure_source proj ~root_src] — the closure-resolved source: the root
    with live [\input]/[\include] children and local [.sty]/[.cls] files spliced
    in reading order (comment-blanked directive scan, visited set, fuel-bounded,
    zero IO on single-file projects). Callers: the structural-fatal detectors,
    and [Compile_evidence.extract_of_project]'s [?breaker_probe] (OPEN-007: the
    comment-blanking guard must see breakers defined in children). *)

val closure_files : Project_model.t -> root_src:string -> (string * string) list
(** [closure_files proj ~root_src] — the same closure as [read_closure_source],
    returned as whole files: [(path, contents)] for each distinct file, in
    first-visit order, root first (carrying [root_src]). Local [.sty]/[.cls]
    files appear under their own paths. Used by [Strict_boundary], which must
    report a file and line for every construct it finds. *)

val check_ready_to_compile :
  ?fast:bool ->
  ?aux_path:string ->
  ?source:string ->
  Project_model.t ->
  Build_profile.t ->
  ready_check_result
(** Evaluate T0–T5 against the project + profile. [aux_path] is retained for the
    T-artefact check; T4 no longer contributes a blocking reason (OPEN-008).

    NB the sentence removed here claimed T4 "falls back to source-only analysis"
    without an .aux. That was never true — [t4_check] returned [[]] on
    [aux_path = None]. The doc described an intention, not the code.

    [source] is the root document's bytes, used by the T0 (parser + language
    profile) and T5 (validator) checks. When omitted, the root [.tex] is read
    from disk; a read failure is reported as a T0 reason (never a silent
    [Ready]). Callers that already hold the source (e.g. the CLI lint path)
    should pass it to avoid a re-read.

    [fast] (default [true]) selects the fast readiness kernel: parse the source
    ONCE (shared between T0's structural-error check and T5's PRT context) and
    run ONLY the 35 compile-blocking rules (DELIM-/ENC-/PRT-) instead of all
    ~641. The verdict — [Ready] / [NotReady reasons] with the same reason
    constructors and messages — is identical to [~fast:false], which runs the
    original full path (every rule, then filter) and is retained as the safety
    fallback and the differential-harness reference. *)

val feff_note : string -> (int * int) option
(** [feff_note source] — [Some (count, first_line)] for the U+FEFF characters
    (EF BB BF) at offsets above 0 of the root source, ignoring those inside
    %-comments (unless the comment breakers fire); [None] when there are none.
    Diagnostic only: ENC-002 is not compile-blocking (2026-11-27). *)

val feff_advisory : string -> string option
(** The non-blocking advisory line --compile-check prints for {!feff_note}. It
    contains no rule id and no T-plus-digit token, so the scripts that scrape
    blocking reasons never read it as one. *)

val reason_to_string : reason -> string
