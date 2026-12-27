(** LaTeX validation rules for typography, style, and modernisation.

    {b Thread safety:} Regex operations use [Re_compat] (backed by the [Re]
    library), which is thread-safe — no global mutable state. Concurrent calls
    to {!run_all} from multiple threads are safe. For OCaml 5 domains, the
    [semantic_state] and [File_context] modules use per-thread [Hashtbl] keyed
    by [Thread.id], which is safe for threads but not for domains (domains share
    [Thread.id = 0]). *)

type severity = Error | Warning | Info

type candidate_fix = { c_edits : Cst_edit.t list; c_label : string }
(** A Bucket-C CANDIDATE fix: an intent-dependent suggestion surfaced for author
    review (via [--list-candidate-fixes]) and NEVER auto-applied. *)

type result = {
  id : string;
  severity : severity;
  message : string;
  count : int;
  fix : Cst_edit.t list option;
      (** Optional fix suggestions. Introduced in v26.2.1. See
          [Validators_common.mk_result] / [mk_result_with_fix] helpers. *)
  candidate_fixes : candidate_fix list;
      (** Bucket-C CANDIDATE fixes. Defaults to [[]] for every rule; opt in with
          [mk_result_with_candidates]. Ignored by [--apply-fixes]. *)
}

val mk_result :
  id:string -> severity:severity -> message:string -> count:int -> result
(** Construct a [result] with [fix = None]. Prefer this over raw record literals
    so that future fields default correctly. *)

val mk_result_with_fix :
  id:string ->
  severity:severity ->
  message:string ->
  count:int ->
  fix:Cst_edit.t list ->
  result
(** Construct a [result] carrying a non-empty edit list. Raises
    [Invalid_argument] on an empty [fix] list (use {!mk_result}). *)

val mk_result_with_candidates :
  id:string ->
  severity:severity ->
  message:string ->
  count:int ->
  candidates:candidate_fix list ->
  result
(** Construct a [result] carrying Bucket-C candidate fixes ([fix = None]).
    Raises [Invalid_argument] on an empty [candidates] list (use {!mk_result}). *)

type rule = {
  id : string;
  run : string -> result option;
  languages : string list;
}

type layer = L0 | L1 | L2 | L3 | L4

val severity_to_string : severity -> string

val strip_math_segments : string -> string
(** Remove math-mode content (inline and display) from a LaTeX source string. *)

val max_input_bytes : int
(** Input-size safety cap. Above this, [run_all] returns only a truncation
    warning and [run_subset]/[run_compile_blocking] return []. The compile
    contract reads this so it can emit a conservative NOT-READY above the cap
    rather than silently dropping the (now-empty) compile-blocking checks. *)

val run_all : string -> result list
(** Run all active rules against the source and return triggered results. *)

val exonerate_benign_end_in_group :
  source:string ->
  (string * Parser_l2.loc) list ->
  (string * Parser_l2.loc) list
(** [exonerate_benign_end_in_group ~source errs] — OPEN-010: returns [errs]
    with the benign end-in-group class removed, or [errs] unchanged. Empties
    the list ONLY when every error is the parser's distinct
    "\end{document} inside an open group" message AND
    [Validators_common.benign_surplus_open_braces] holds AND a live
    [\begin{document}] precedes the first error offset — the measured
    compile-safe class (TeX's silently closed end-group). Any other error,
    any fatal-position surplus brace (runaway argument, unclosed math), or a
    missing/late [\begin{document}] keeps the list intact. Applied on BOTH
    readiness paths (the fast shared-parse in [Compile_contract] and the
    internal parses of [run_all]/[run_subset]) — fast==full parity depends
    on it. Idempotent. *)

val readiness_config :
  ?probe:string -> source:string -> unit -> Parser_l2.readiness option
(** The readiness configuration [readiness_parse_errors] parses with: [None]
    when the comment breakers or the A2 breakers fire on [source] or [probe]
    (the historical parse); [dead = None] when the root holds no "\iffalse" or
    [Readiness_cfg.dead_cfg_of_sources] rejects the sources. *)

val readiness_parse_errors :
  ?probe:string -> source:string -> unit -> (string * Parser_l2.loc) list
(** 2026-11-27 (belt work, design prt REVISED): the ONE parse error list that T0
    and PRT-001 read on every readiness path. [Parser_l2.parse_located] in
    readiness mode (comments inside math scans and executed \iffalse..\fi spans
    skipped; see parser_l2.mli), unless the comment breakers or the A2 breakers
    ([Readiness_cfg.readiness_breakers]) fire on [source] or on the closure
    [probe], in which case it is the historical parse; then
    [exonerate_benign_end_in_group]. *)

val run_all_with_parse_errors :
  parse_errors:(string * Parser_l2.loc) list -> string -> result list
(** [run_all] with the PRT context built from [parse_errors] (normally
    [readiness_parse_errors ?probe]), bypassing the result cache (lookup and
    store). Used by the full T5 path. *)

val run_subset :
  ?parse_errors:(string * Parser_l2.loc) list ->
  keep:(string -> bool) ->
  string ->
  result list
(** Run ONLY the rules whose [id] satisfies [keep], returning their fired
    results. Sets up just the shared context that the subset actually reads (for
    the compile-blocking prefix set that is {!Partial_context}, built from a
    single [Parser_l2.parse_located]); it does NOT build {!Semantic_state} or
    scan the {!Event_bus}. Pass [?parse_errors] to reuse a parse the caller has
    already performed. For the compile-blocking subset the returned results are
    identical to filtering {!run_all}'s output — see the .ml doc for the
    equivalence argument. *)

val is_compile_blocking : string -> bool
(** [true] iff [id] is in {!compile_blocking_ids}.

    This was a PREFIX test over DELIM-/ENC-/PRT-, which made the compile verdict
    reachable by naming convention: any rule, including one registered by a
    third-party extension, could name itself into the set by choosing its id.
    Membership is now an explicit, reviewed act. See the .ml for the evidence
    behind the ids that were dropped. *)

val compile_blocking_ids : string list
(** The rule ids whose Error-severity firing blocks compilation.

    Exactly the set the old prefix test matched, minus DELIM-007 — an unmatched
    [\langle] is not a TeX error (it is an ordinary math delimiter), and it was
    measured firing on 11 real papers that all compile — and minus ENC-002
    (U+FEFF is not a TeX error; see design/feff of the 2026-11-27 belt work).
    Adding an id here should cite its evidence. *)

val run_compile_blocking :
  ?parse_errors:(string * Parser_l2.loc) list -> string -> result list
(** Run only the compile-blocking rules (see {!is_compile_blocking}). Fast path
    for [Compile_contract.check_ready_to_compile ~fast:true]; produces the same
    results as filtering {!run_all} by {!is_compile_blocking}. *)

val run_all_scored :
  ?config:Evidence_scoring.scoring_config ->
  string ->
  Evidence_scoring.scored_result list
(** Like {!run_all} but returns confidence-scored results (spec W75). *)

val run_with_build_scored :
  ?config:Evidence_scoring.scoring_config ->
  string ->
  Evidence_scoring.scored_result list
(** PR #241 (p1.8): scored variant of {!run_with_build}. Includes Class C
    results so the per-class confidence caps in {!Evidence_scoring} apply
    end-to-end (memo §11.2). *)

val get_rules : unit -> rule list
(** The ACTIVE default rule set, exactly as {!run_all} runs it (so it honours
    the [L0_VALIDATORS] pilot switch).

    Exported so the rule-id uniqueness invariant can be asserted against what is
    REGISTERED rather than against the source. That distinction is load-bearing:
    [L3-006] shipped registered twice — an L1 copy keyed on [\usepackage] and an
    L2 copy keyed on [\newcommand], same id, same severity, same message — and a
    source scan for rule records missed it twice (an id regex of
    [[A-Z]{2,8}-\d{3}] does not match [L3-006], whose prefix is letter+digit).
    Only the registered list tells the truth. *)

val rules_class_c : rule list
(** Log-dependent rules (Class C). Only produce results when
    {!Log_parser.set_log_context} has been called. *)

val run_class_c : string -> result list
(** Run only Class C (log-dependent) rules. Requires log context to be set via
    {!Log_parser.set_log_context}; returns [[]] otherwise. *)

val rules_class_d : rule list
(** Advisory rules (Class D) — STYLE family heuristics. PR #241 (memo §11): NOT
    included in {!run_all}; reachable only through {!run_with_policy} with
    {!Execution_policy.with_advisory} / {!Execution_policy.full}. *)

val run_class_d : string -> result list
(** Run only Class D (advisory / STYLE family) rules. Separate from [run_all] so
    the keystroke-critical hot path never executes them. *)

val run_with_build : string -> result list
(** Run all A/B rules via {!run_all} plus Class C rules. Use when a compile log
    is available (save/build trigger). *)

val run_with_policy : Execution_policy.t -> string -> result list
(** Run rules according to the given execution policy. *)

val run_all_with_class_d : string -> result list
(** [run_all] (A/B) plus Class-D advisory rules. Used by the batch
    [--apply-fixes] path so Class-D fix producers (L4 STYLE family) can apply
    their edits; diagnostic output via {!run_all} is unchanged. *)

val rules_user_macro : rule list
(** WS2 user macro registry validators (CMD-015/016/017). *)

val rules_project : rule list
(** WS3 project-level validators (PRJ-001/002/003/004). *)

val run_all_for_language : string -> string option -> result list
(** Like {!run_all} but with language gating. If [Some lang], only rules
    matching that language (or universal rules) are run. If [None], auto-detects
    language from the document preamble. *)

val run_all_with_timings : string -> result list * float * (string * float) list
(** Like {!run_all} but returns [(results, total_ms, per_rule_timings)]. *)

val run_all_with_timings_for_layer :
  string -> layer -> result list * float * (string * float) list
(** Like {!run_all_with_timings} but restricted to rules for the given layer. *)

val precondition_of_rule_id : string -> layer
(** Map a rule ID to the layer it belongs to based on its prefix. *)

val rules_vpd_catalogue : rule list
(** Rules with VPD pattern annotations and formal soundness proofs. *)

val vpd_catalogue_count : int
(** Number of rules in the VPD catalogue. *)

val run_all_incremental : ?prev_src:string -> string -> result list
(** Incremental validation: only re-runs validators on chunks that changed since
    [prev_src]. Uses chunk_store for hash-based change detection. Cross-chunk
    rules (L3+) run on full source regardless. *)

val run_all_scheduled :
  ?edit_pos:int -> ?prev_src:string -> string -> result list
(** EDF-scheduled incremental validation. Chunks closer to [edit_pos] and lower
    layers execute first. Sequential execution in current version. *)
