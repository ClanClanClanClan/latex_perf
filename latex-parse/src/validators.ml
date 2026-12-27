(* ══════════════════════════════════════════════════════════════════════
   Validators — LaTeX Perfectionist v25 rule engine
   ══════════════════════════════════════════════════════════════════════

   Naming convention for rule bindings:

   L0 rules : r_<family>_<NNN> e.g. r_typo_001, r_enc_003, r_spc_010 L1+ rules :
   l1_<family>_<NNN>_rule e.g. l1_delim_001_rule, l1_math_055_rule

   The L0 prefix was established in the initial rule batch (W01–W24); the L1
   prefix was added when the L1 layer shipped (W25–W36) to distinguish
   higher-layer rules that depend on macro expansion. Both conventions are
   intentional — a mechanical rename would risk breaking cross-references in Coq
   proofs, golden files, and specs.

   PERF NOTE (W102 audit): ~219 Re_compat.regexp calls are inside `let run`
   closures and recompile on every invocation. Hoisting them before the closure
   would avoid recompilation. Current p95=2.8ms vs 20ms gate (86% headroom), so
   this is not urgent. A future refactor should move `let re = Re_compat.regexp
   ... in` bindings before the `let run s =` line in each rule where possible.
   ══════════════════════════════════════════════════════════════════════ *)

include Validators_common
include Validators_l0
include Validators_l2
include Validators_l4_style
include Validators_l3_file
include Validators_l1
include Validators_l1_expl3
include Validators_project
include Validators_partial

(* Extend rules_class_c with TIKZ-002 from validators_l3_file (log-dependent) *)
let rules_class_c = rules_class_c @ [ r_tikz_002 ]

(* PR #241 (memo §11): split rules_style by execution_class from
   rule_contracts.yaml. STYLE-* rules are Class D (advisory) and must not appear
   on the keystroke-critical hot path. The rules_style list from
   validators_l4_style.ml also contains Class B locale rules (CE, TH, IB, LANG
   families) which MUST stay on the hot path. *)
let rules_class_d : rule list =
  List.filter
    (fun (r : rule) ->
      match Rule_contract_loader.find_opt r.id with
      | Some c -> c.execution_class = Rule_contract_loader.D
      | None -> false)
    rules_style

let rules_style_hot_path : rule list =
  List.filter
    (fun (r : rule) ->
      match Rule_contract_loader.find_opt r.id with
      | Some c -> c.execution_class <> Rule_contract_loader.D
      | None -> true (* unclassified rules default to hot-path, safer *))
    rules_style

(* Combined ENC + CHAR + SPC + VERB + CJK + CMD + MATH + LOCALE + new TYPO
   rules.

   PR #241 (memo §11): uses rules_style_hot_path (the B locale subset of
   rules_style) rather than rules_style directly. Class D rules are in
   rules_class_d and reachable only via [run_with_policy] with a policy that
   enables Class D. `proofs/ExecutionClasses.v::hot_path_excludes_cd` is now
   honoured by the runtime. *)
let rules_enc_char_spc : rule list =
  rules_enc
  @ rules_char
  @ rules_spc
  @ rules_verb
  @ rules_cjk
  @ rules_cmd
  @ [ r_typo_062; r_math_083 ]
  @ rules_locale
  @ rules_stragglers
  @ rules_l2_approx
  @ rules_l2_parser_actual
  @ rules_style_hot_path
  @ rules_l3_file
  @ rules_l1_expl3
  @ rules_user_macro
  @ rules_project
  @ rules_partial

(* ── VPD-catalogue: all 80 rules with VPD pattern annotations ──────── *)
(* This list enumerates every rule that has a corresponding entry in
   vpd_patterns.json and a soundness theorem in RegexFamily.v. Implementations
   may be hand-written or VPD-generated; the catalogue certifies that each
   rule's check function belongs to a VPD pattern family. *)
let rules_vpd_catalogue : rule list =
  (* This list is referenced by vpd_catalogue_count below and by the conflict
     test suite. It certifies that 80 rules have VPD pattern annotations and
     formal soundness proofs. *)
  [
    (* TYPO family — 56 rules *)
    r_typo_001;
    r_typo_002;
    r_typo_003;
    r_typo_004;
    r_typo_005;
    r_typo_006;
    r_typo_007;
    r_typo_008;
    r_typo_009;
    r_typo_010;
    r_typo_011;
    r_typo_012;
    r_typo_013;
    r_typo_014;
    r_typo_015;
    r_typo_016;
    r_typo_017;
    r_typo_018;
    r_typo_021;
    r_typo_022;
    r_typo_023;
    r_typo_024;
    r_typo_025;
    r_typo_026;
    r_typo_027;
    r_typo_028;
    r_typo_029;
    r_typo_030;
    r_typo_032;
    r_typo_033;
    r_typo_034;
    r_typo_035;
    r_typo_036;
    r_typo_037;
    r_typo_038;
    r_typo_039;
    r_typo_040;
    r_typo_041;
    r_typo_042;
    r_typo_043;
    r_typo_045;
    r_typo_046;
    r_typo_047;
    r_typo_048;
    r_typo_049;
    r_typo_051;
    r_typo_052;
    r_typo_053;
    r_typo_054;
    r_typo_055;
    r_typo_056;
    r_typo_057;
    r_typo_058;
    r_typo_061;
    r_typo_062;
    r_typo_063;
    (* ENC family — 24 rules *)
    r_enc_001;
    r_enc_002;
    r_enc_003;
    r_enc_004;
    r_enc_005;
    r_enc_006;
    r_enc_007;
    r_enc_008;
    r_enc_009;
    r_enc_010;
    r_enc_011;
    r_enc_012;
    r_enc_013;
    r_enc_014;
    r_enc_015;
    r_enc_016;
    r_enc_017;
    r_enc_018;
    r_enc_019;
    r_enc_020;
    r_enc_021;
    r_enc_022;
    r_enc_023;
    r_enc_024;
  ]

let vpd_catalogue_count = List.length rules_vpd_catalogue

(* ── Generation tracking (spec §5) ───────────────────────────────── *)

let _run_generation = Atomic.make 0

(* DAG validation deferred until precondition_of_rule_id is defined. PR #241
   (p1.1-#6): _dag_topo_order global ref removed. The build_dag result's
   topo_order is currently unused on the hot path; v26.2
   incremental-invalidation work (memo §9 three-plane planes) will consume it at
   that point, computing it locally from [Validator_dag.build_dag]. *)
let _dag_validated = ref false
let _dag_validate_fn : (rule list -> unit) ref = ref (fun _ -> ())

(* The compile-blocking rule set, BY ID.

   This was a prefix test over [ "DELIM-"; "ENC-"; "PRT-" ]. Two things were
   wrong with that, and they are the same line of code.

   1. IT IS A NAMING CHANNEL, not a decision. Any rule — including one supplied
   by a third-party extension through the registry — could name ITSELF into the
   compile-blocking set simply by choosing an id beginning "DELIM-". That is the
   false-READY hole Track R's R-CHANNEL item names: the compile verdict must not
   be reachable by string convention. An explicit list makes membership a
   reviewed act.

   2. IT ADMITTED A RULE THAT IS NOT ABOUT COMPILATION. DELIM-007 ("Angle
   bracket \langle without matching \rangle") is compile-blocking here only
   because its id starts "DELIM-". Unlike \left/\right, an unmatched \langle is
   not a TeX error at all: \langle is an ordinary math delimiter, so [$\langle
   x$] typesets. The rule is a fine STYLE check and it stays in the catalogue;
   it simply has no business in the verdict.

   Measured on 200 real arXiv papers (corpora/real_roots): DELIM-007 fires on
   ELEVEN documents, and pdflatex compiles ALL ELEVEN. It has never once
   co-occurred with a real failure. Nine of those eleven carry it as their ONLY
   blocking reason, so removing it converts nine false-NOT-READY verdicts into
   correct ones and cannot, on that evidence, create a false-READY.

   The list below is exactly the set the prefix test matched, MINUS DELIM-007,
   so this change is behaviour-identical for every other rule. Adding an id here
   is a deliberate act and should cite its evidence.

   ⚠ Wider finding, recorded rather than acted on: across those 200 papers the
   whole compile-blocking set fires on 25 documents and pdflatex compiles all 25
   — it caught none of the 6 genuine failures (T2 caught 5, T0 caught 1). But
   that corpus is papers arXiv BUILT successfully, so it is biased toward valid
   documents and cannot show what these rules catch on broken input. It shows
   miscalibration for the population the tool actually sees, not vacuity. Do not
   demote the rest of the set on this evidence alone. *)

(* ⚠ THIS LIST HAS TWO ROLES. Do not "clean it up" to the ids that can actually
   block — that would re-open C-41.

   Role 1, the T5 gate: [Compile_contract] keeps a result only when [severity =
   Error && is_compile_blocking id] ([Compile_contract.t5_check] and
   [t5_check_fast]). Of the 35 ids below only TWELVE can ever emit [Error] —
   DELIM-001/002/003/004/011, ENC-001/005/006/009/012/014, and PRT-001 (which
   has an Error branch and a Warning branch). The other TWENTY-THREE emit only
   Warning or Info, so their membership can never change a readiness verdict.
   That is why "35 compile-blocking rules" overstates the belt ~3x; the
   effective belt is 12. (Measured 2026-09-05 over the then 36 ids; recounted
   2026-11-27 after ENC-002 left and DELIM-011 became an Error, belt work design
   math D1.)

   ENC-002 left the list on 2026-11-27 (belt work, design feff; owner decisions
   1 and 5 of that design): U+FEFF is not a compile predicate. It compiles in
   text, math, the preamble, keys, comments and verbatim, and its failures are
   failures of the construct it sits in (a name, a macro argument, an alignment
   row, ...), which the belt does not model for any other token either (probes:
   ~/.cache/lp-belt-2026-11-27/design/feff/probes.tsv). ENC-002 is now a
   Warning.

   Role 2, tier-filter protection (C-41): [_filter_by_tier] keeps a rule
   unconditionally when [is_compile_blocking r.id] holds. Only 29 of the 660
   contracts carry [Any_tier] (project_scope "any": FIG-020, 13 LAY,
   MATH-026/027, REF-001..012, TIKZ-002), so under an LP-Foreign context every
   other rule NOT in this list is dropped. (This comment said ZERO until
   2026-09-30; it was false when written.) Pruning the 24 would therefore
   silence them on any document the raw-view classifier calls foreign — which is
   exactly the false-READY channel C-41 fixed, in a smaller blast radius.

   So the Warning-only ids stay and the CLAIM is what gets corrected; the one
   exception is ENC-002, which left under the feff design (above), so the list
   is now 35. ENC-002 keeps Role 2 through [tier_protected_ids] below. If you
   want the fast path to stop running rules that cannot affect the verdict, that
   is a separate change in [run_compile_blocking] (see OPEN-058), not here. *)

(** PR #241 (p1.2): tier gating per memo §4. When the active [Language_profile]
    tier is LP_Foreign, skip every rule whose contract declares
    [project_scope = Lp_core_or_extended]. Rules marked [Any_tier] (e.g. the
    build-coupled log rules) still fire across all tiers. LP_Core and
    LP_Extended documents get the full rule set. *)
let compile_blocking_ids =
  [
    "DELIM-001";
    "DELIM-002";
    "DELIM-003";
    "DELIM-004";
    "DELIM-005";
    "DELIM-006";
    "DELIM-008";
    "DELIM-009";
    "DELIM-010";
    "DELIM-011";
    "ENC-001";
    "ENC-003";
    "ENC-004";
    "ENC-005";
    "ENC-006";
    "ENC-007";
    "ENC-008";
    "ENC-009";
    "ENC-010";
    "ENC-011";
    "ENC-012";
    "ENC-013";
    "ENC-014";
    "ENC-015";
    "ENC-016";
    "ENC-017";
    "ENC-018";
    "ENC-019";
    "ENC-020";
    "ENC-021";
    "ENC-022";
    "ENC-023";
    "ENC-024";
    "PRT-001";
    "PRT-002";
  ]

let is_compile_blocking (id : string) : bool = List.mem id compile_blocking_ids

(* Role 2 apart from Role 1 (2026-11-28 final fix round, review regression F5):
   ENC-002 left the verdict list but keeps its C-41 tier protection. Its
   contract is lp_core_or_extended, so without this it vanished from lint on
   every document the raw-view classifier calls LP-Foreign, and with it the one
   fix that deletes an interior U+FEFF. *)
let tier_protected_ids = "ENC-002" :: compile_blocking_ids
let is_tier_protected (id : string) : bool = List.mem id tier_protected_ids

let _filter_by_tier (rules : rule list) : rule list =
  match Language_profile.Context.get () with
  | Some Language_profile.LP_Foreign ->
      List.filter
        (fun (r : rule) ->
          (* A COMPILE-BLOCKING rule asks "will pdflatex fail?", which does not
             depend on whether the document lies inside our certified SUBSET.
             The LP-Foreign filter exists to stop emitting STYLE findings on
             documents we cannot model; silencing the FATAL belt as well was a
             measured false-READY channel (C-41). Only 29 of the 660 contracts
             carry [Any_tier], so under an LP-Foreign context every other
             contracted rule was dropped — and a document with a genuine
             unclosed [\\textbf{] argument (pdflatex rc 1,1) returned READY as
             soon as ONE COMMENTED-OUT foreign construct made the raw-view
             classifier say foreign. Keep the compile-blocking belt
             unconditionally. *)
          is_tier_protected r.id
          ||
          match Rule_contract_loader.find_opt r.id with
          | Some c -> c.project_scope = Rule_contract_loader.Any_tier
          | None -> true)
        rules
  | _ -> rules

let get_rules () : rule list =
  let base =
    match Sys.getenv_opt "L0_VALIDATORS" with
    | Some ("1" | "true" | "pilot" | "PILOT") ->
        rules_pilot @ rules_vpd_gen @ rules_enc_char_spc @ rules_l1
    | _ ->
        (* P3 Phase 3: the 30 context-aware TYPO rules graduated from pilot to
           the DEFAULT set ([rules_typo_promoted]). Appended to the default
           branch only — the pilot branch already includes them via
           [rules_pilot] / [rules_vpd_gen]. *)
        rules_basic @ rules_enc_char_spc @ rules_l1 @ rules_typo_promoted
  in
  if not !_dag_validated then (
    _dag_validated := true;
    !_dag_validate_fn base);
  (* PR #241 (p1.1-#6): preserve original list order for deterministic severity
     ordering within families. Incremental / scheduled callers that want
     edge-driven ordering compute the topo order locally via
     [Validator_dag.build_dag].

     PR #241 (p1.2): after DAG validation, apply tier gating (memo §4). DAG
     validation runs against the unfiltered list so metadata consistency is
     enforced even for rules that won't fire in the current tier. *)
  _filter_by_tier base

(** PR #241 (p1.3): severity-to-int mapping for conflict resolution. Error
    outranks Warning outranks Info. *)
let _severity_rank : severity -> int = function
  | Error -> 2
  | Warning -> 1
  | Info -> 0

(** PR #241 (p1.3): honour [conflicts_with] in rule contracts. When two rules
    declare each other as conflicts and both fire, keep the winner and drop the
    loser. Priority tuple (winner minimises):
    - severity DESC (Error > Warning > Info)
    - count ASC (fewer matches = more specific pattern; on overlapping patterns
      such as `--` vs `---` the longer-pattern rule fires less often and is thus
      more specific)
    - id_lex ASC (deterministic tie-break)

    Purely post-processing; zero overhead when no conflict pair both fire.

    2026-11-27 (belt work, design feff A6): a pair in which either id is
    compile-blocking is never resolved, so the T5 verdict cannot depend on
    conflict edges (the fast path never resolves conflicts, and
    rule_contracts.json is found at run time: a stray contract file with such an
    edge broke fast==full parity in a measured probe). *)
let _resolve_conflicts (results : result list) : result list =
  if List.compare_length_with results 1 <= 0 then results
  else
    let res_by_id = Hashtbl.create (List.length results) in
    List.iter (fun (r : result) -> Hashtbl.replace res_by_id r.id r) results;
    let pick_winner (ra : result) (rb : result) : string =
      let sev_a = _severity_rank ra.severity in
      let sev_b = _severity_rank rb.severity in
      if sev_a <> sev_b then if sev_a > sev_b then ra.id else rb.id
      else if ra.count <> rb.count then
        if ra.count < rb.count then ra.id else rb.id
      else if ra.id <= rb.id then ra.id
      else rb.id
    in
    let suppressed = Hashtbl.create 4 in
    Hashtbl.iter
      (fun rid_a (ra : result) ->
        match Rule_contract_loader.find_opt rid_a with
        | None -> ()
        | Some ca ->
            List.iter
              (fun rid_b ->
                if
                  rid_a < rid_b (* process each pair once *)
                  && (not (is_tier_protected rid_a))
                  && not (is_tier_protected rid_b)
                then
                  match Hashtbl.find_opt res_by_id rid_b with
                  | None -> ()
                  | Some rb ->
                      let winner = pick_winner ra rb in
                      let loser = if winner = rid_a then rid_b else rid_a in
                      Hashtbl.replace suppressed loser ())
              ca.conflicts_with)
      res_by_id;
    if Hashtbl.length suppressed = 0 then results
    else
      List.filter
        (fun (r : result) -> not (Hashtbl.mem suppressed r.id))
        results

(** Run all enabled validators on [src] and return fired results.

    Precondition: for L1 rules that inspect post-expansion commands,
    [Validators_context.set_post_commands] must have been called for the current
    thread beforehand. If it has not been set, those rules silently return
    [None] (safe but incomplete). *)
let max_input_bytes = 10 * 1024 * 1024
(* 10 MiB — safety guard *)

(* ── OPEN-010: benign end-in-group exoneration ────────────────────────── The
   L2 parser reports [\end{document}] reached inside an open brace group with a
   DISTINCT message (depth>0 evidence, parser_l2.ml). That state is TeX's
   silently-closed end-group — "(\end occurred inside a group)", exit 0 —
   measured compile-safe on 38/40 real papers with zero brace-caused failures in
   the class. Exonerate the parse-error list ONLY when ALL of: - every recorded
   error is exactly that class (any other error — the fr_cmt_m2 space-form
   fixture's earlier "Expected…got…" entry, an unclosed-env error, an
   unclosed-math error — blocks as before); - the benign-surplus brace verdict
   holds ([Validators_common.benign_surplus_open_braces]: net-positive,
   never-negative, every unmatched open in bare-group position — so
   runaway-argument and unclosed-math shapes, which can emit the same parser
   class, stay fatal); - a LIVE [\begin{document}] exists BEFORE the first error
   offset (a stray [\end{document}] inside a top-level group with no preceding
   begin — "Missing \begin{document}", strong-fatal — must not slip through;
   fr_delim_stray_end_nobegin pins it). Callers on BOTH readiness paths (fast:
   the shared parse in compile_contract; full: [run_all]/[run_subset]'s own
   parse) apply this SAME function, keeping fast==full parity. Idempotent. *)

(** Run ONLY the rules whose [id] satisfies [keep], returning their fired
    results. This is the fast readiness-kernel path used by
    [Compile_contract.check_ready_to_compile ~fast:true]: for the fixed
    compile-blocking prefix set (DELIM-/ENC-/PRT-) it produces the SAME results
    that {!run_all} would produce and then filter, at a fraction of the cost.

    Soundness of the equivalence for the compile-blocking subset:
    - Every rule instance is taken from [get_rules ()], so L0_VALIDATORS gating
      and the LP-tier filter apply exactly as in {!run_all}.
    - The 35 compile-blocking rules are pure functions of the source EXCEPT the
      two PRT-* rules, which read {!Partial_context}. We therefore reproduce
      that one piece of shared context from a SINGLE parse
      ([readiness_parse_errors] since 2026-11-27) + [Partial_cst.classify] — the
      same construction {!run_all} performs. None of the 35 read
      {!Semantic_state} (only REF-*/some MATH-* do) or the {!Event_bus} deltas,
      so those are intentionally not built here.
    - {!run_all}'s post-processing [_resolve_conflicts] never touches this
      subset: it skips every pair that involves a compile-blocking id (by code
      since 2026-11-27, so the equivalence no longer depends on which
      rule_contracts.json the loader finds; no contract has such an edge today,
      pinned in test_compile_contract). Running the subset alone thus cannot
      gain or lose a result versus the full run.

    Callers that need the shared parse (e.g. for a T0 structural-error check)
    may pass [?parse_errors] to avoid a second parse; when omitted this function
    runs [readiness_parse_errors] once internally. *)
let end_in_group_msg = "Unexpected \\end{document} inside an open group"

let exonerate_benign_end_in_group ~(source : string)
    (errs : (string * Parser_l2.loc) list) : (string * Parser_l2.loc) list =
  let exonerable (m, _) = m = end_in_group_msg in
  if errs = [] || not (List.for_all exonerable errs) then errs
  else if not (Validators_common.benign_surplus_open_braces source) then errs
  else
    let blanked =
      let b = Bytes.of_string source in
      List.iter
        (fun (a, e) ->
          for k = a to e - 1 do
            Bytes.set b k ' '
          done)
        (Validators_common.find_verbatim_comment_url_ranges source);
      Bytes.unsafe_to_string b
    in
    let live_begin =
      let needle = "\\begin{document}" in
      let m = String.length needle in
      let n = String.length blanked in
      let rec go i =
        if i + m > n then None
        else if String.sub blanked i m = needle then Some i
        else go (i + 1)
      in
      go 0
    in
    let first_err_off =
      List.fold_left
        (fun acc (_, (l : Parser_l2.loc)) -> min acc l.offset)
        max_int errs
    in
    match live_begin with Some b when b < first_err_off -> [] | _ -> errs

(* ── The readiness parse (2026-11-27 belt work, design prt REVISED) ──

   T0 and PRT-001 read ONE error list: this one. It is [Parser_l2.parse_located]
   in readiness mode (comments inside math scans skipped, executed \iffalse..\fi
   spans skipped; see parser_l2.mli), gated fail-closed: when the comment
   breakers ([Validators_common.comment_blanking_breakers]) or the A2 breakers
   ([Readiness_cfg.readiness_breakers]) fire on the root or on the closure
   [probe], the parse is the historical one. Part (B) also needs
   [Readiness_cfg.dead_cfg_of_sources] to accept the sources, and is not
   configured when the root holds no "\iffalse" (it could certify nothing
   there). The OPEN-010 exoneration applies as before. Every readiness path (T0
   fast and full, T5's PRT context through [run_all_with_parse_errors] or
   [run_subset]) uses this function, so fast==full parity holds by
   construction. *)
let readiness_config ?probe ~(source : string) () : Parser_l2.readiness option =
  let sources =
    match probe with
    | Some p when p != source -> [ source; p ]
    | _ -> [ source ]
  in
  if
    Validators_common.comment_blanking_breakers sources
    || Readiness_cfg.readiness_breakers sources
  then None
  else
    let contains_iffalse =
      let n = String.length source in
      let rec go i =
        match String.index_from_opt source i '\\' with
        | None -> false
        | Some b ->
            (b + 8 <= n && String.sub source (b + 1) 7 = "iffalse") || go (b + 1)
      in
      n > 0 && go 0
    in
    Some
      {
        Parser_l2.comments =
          Array.of_list (Validators_common.find_comment_ranges source);
        vcu =
          Array.of_list
            (Validators_common.find_verbatim_comment_url_ranges source);
        dead =
          (if contains_iffalse then Readiness_cfg.dead_cfg_of_sources sources
           else None);
      }

let readiness_parse_errors ?probe ~(source : string) () :
    (string * Parser_l2.loc) list =
  let rd = readiness_config ?probe ~source () in
  let _nodes, errs = Parser_l2.parse_located ?readiness:rd source in
  exonerate_benign_end_in_group ~source errs

let size_guard_result (src : string) : result list =
  Printf.eprintf
    "[validators] WARNING: input size %d bytes exceeds %d byte limit; truncating\n\
     %!"
    (String.length src) max_input_bytes;
  [
    mk_result ~id:"SYS-001" ~severity:Warning
      ~message:
        (Printf.sprintf "Input truncated: %d bytes exceeds %d byte safety limit"
           (String.length src) max_input_bytes)
      ~count:1;
  ]

(* The body of [run_all] below the size guard and the cache, with the PRT
   context built from [parse_errors]. *)
let run_all_uncached ~(rules : rule list)
    ~(parse_errors : (string * Parser_l2.loc) list) (src : string) : result list
    =
  (* Increment generation counter + build snapshot per spec §5 *)
  let gen = Atomic.fetch_and_add _run_generation 1 in
  let parent_ver = Layer_sync.mk_version ~gen ~parent_gen:(max 0 (gen - 1)) in
  let child_ver = Layer_sync.advance parent_ver in
  let snap =
    Layer_sync.create_snapshot
      [
        { Layer_sync.layer = L0; version = parent_ver; data = "lexer" };
        { Layer_sync.layer = L1; version = child_ver; data = "expander" };
      ]
  in
  if not (Layer_sync.is_consistent snap) then
    Printf.eprintf "[validators] WARNING: snapshot inconsistency at gen %d\n%!"
      gen;
  (* Build semantic state for L3 validators (spec W53-57) *)
  let sem = Semantic_state.analyze src in
  Semantic_state.set_state sem;
  (* Build partial document state for PRT validators (WS5) *)
  let pdoc = Partial_cst.classify src parse_errors in
  Partial_context.set pdoc;
  (* Publish events to bus (spec W62) — subscribers consume deltas *)
  let bus = Event_bus.global () in
  (* Register one-shot subscribers for this run *)
  let label_count = ref 0 in
  let ref_count = ref 0 in
  let env_count = ref 0 in
  Event_bus.subscribe bus "_run_label_counter" (function
    | Event_bus.LabelDefined _ -> incr label_count
    | _ -> ());
  Event_bus.subscribe bus "_run_ref_counter" (function
    | Event_bus.RefUsed _ -> incr ref_count
    | _ -> ());
  Event_bus.subscribe bus "_run_env_counter" (function
    | Event_bus.EnvironmentOpened _ -> incr env_count
    | _ -> ());
  Event_bus.scan_and_publish bus src;
  (* Unsubscribe after scan *)
  Event_bus.unsubscribe bus "_run_label_counter";
  Event_bus.unsubscribe bus "_run_ref_counter";
  Event_bus.unsubscribe bus "_run_env_counter";
  (* Record event counts in metrics *)
  Validators_metrics.record ~id:"_bus_labels" ~count:!label_count ~dur_ms:0.0;
  Validators_metrics.record ~id:"_bus_refs" ~count:!ref_count ~dur_ms:0.0;
  Validators_metrics.record ~id:"_bus_envs" ~count:!env_count ~dur_ms:0.0;
  let rec go acc = function
    | [] -> List.rev acc
    | r :: rs ->
        let t0 = Unix.gettimeofday () in
        let acc =
          match r.run src with
          | Some res ->
              let t1 = Unix.gettimeofday () in
              let dur_ms = (t1 -. t0) *. 1000.0 in
              Validators_metrics.record ~id:res.id ~count:res.count ~dur_ms;
              res :: acc
          | None -> acc
        in
        go acc rs
  in
  let results = go [] rules in
  let results = _resolve_conflicts results in
  Partial_context.clear ();
  results

let run_all (src : string) : result list =
  (* Input size guard — prevent OOM/slowdown on huge files *)
  if String.length src > max_input_bytes then size_guard_result src
  else
    (* Check cache first (spec W19) *)
    let rules = get_rules () in
    let cache = Cache_key.global () in
    let cache_key =
      Cache_key.compute_key ~source:src ~validator_count:(List.length rules)
        ~language:"auto"
    in
    match Cache_key.lookup cache cache_key with
    | Some cached_results -> cached_results
    | None ->
        (* 2026-11-27 (design prt): the PRT context reads the readiness parse of
           the source alone (no closure probe: this cached entry point sees only
           [src]) *)
        let parse_errors = readiness_parse_errors ~source:src () in
        let results = run_all_uncached ~rules ~parse_errors src in
        Cache_key.store cache cache_key results;
        results

(** [run_all] on a given PRT parse error list, bypassing the cache (lookup and
    store): the full readiness path ([Compile_contract.t5_check]) passes the
    closure-probed [readiness_parse_errors], which the source-keyed cache cannot
    represent. *)
let run_all_with_parse_errors ~(parse_errors : (string * Parser_l2.loc) list)
    (src : string) : result list =
  if String.length src > max_input_bytes then size_guard_result src
  else run_all_uncached ~rules:(get_rules ()) ~parse_errors src

let run_subset ?parse_errors ~(keep : string -> bool) (src : string) :
    result list =
  if String.length src > max_input_bytes then []
  else
    let rules = List.filter (fun (r : rule) -> keep r.id) (get_rules ()) in
    (* Reproduce ONLY the shared context the subset reads: Partial_context, from
       a single parse (reused from the caller when provided). *)
    let parse_errors =
      (* filter BOTH branches — a caller-supplied list may already be filtered
         (idempotent), but the own-parse branch must not escape. 2026-11-27
         (design prt): the own parse is the readiness parse. *)
      exonerate_benign_end_in_group ~source:src
        (match parse_errors with
        | Some errs -> errs
        | None -> readiness_parse_errors ~source:src ())
    in
    let pdoc = Partial_cst.classify src parse_errors in
    Partial_context.set pdoc;
    let results = List.filter_map (fun (r : rule) -> r.run src) rules in
    Partial_context.clear ();
    results

(** Run only the compile-blocking rules (id prefix DELIM-/ENC-/PRT-). See
    {!run_subset} for the equivalence argument. [?parse_errors] lets the caller
    share a single [readiness_parse_errors] with its own T0 check. *)
let run_compile_blocking ?parse_errors (src : string) : result list =
  run_subset ?parse_errors ~keep:is_compile_blocking src

(** Like {!run_all} but returns scored results with confidence levels. Uses VPD
    catalogue for confidence assignment (spec W75). *)
let _ml_confidence_map :
    (string, Evidence_scoring.ml_rule_confidence) Hashtbl.t lazy_t =
  lazy
    (match Sys.getenv_opt "LP_ML_CONFIDENCE_MAP" with
    | Some p when Sys.file_exists p -> Evidence_scoring.load_ml_confidence_map p
    | _ -> Hashtbl.create 0)

let run_all_scored ?(config = Evidence_scoring.default_config) (src : string) :
    Evidence_scoring.scored_result list =
  let results = run_all src in
  let vpd_ids = List.map (fun r -> r.id) rules_vpd_catalogue in
  (* PR #241 (p1.7, memo §11.2): when a compile-log context is active, Class C
     rules get a Medium-or-better cap lifted. Without a live log, Class C firing
     is unjustified and stays at Medium. *)
  let build_profile_active = Log_context.is_active () in
  let scored =
    List.map
      (fun r -> Evidence_scoring.score_result ~build_profile_active r vpd_ids)
      results
  in
  let ml_map = Lazy.force _ml_confidence_map in
  let scored = Evidence_scoring.apply_ml_boost ml_map scored in
  Evidence_scoring.filter_by_config config scored

(* ── Class C (build-coupled) execution path ──────────────────────── *)

let run_class_c (src : string) : result list =
  let rec go acc = function
    | [] -> List.rev acc
    | r :: rs ->
        let acc = match r.run src with Some res -> res :: acc | None -> acc in
        go acc rs
  in
  go [] rules_class_c

let run_with_build (src : string) : result list =
  let ab = run_all src in
  let c = run_class_c src in
  ab @ c

(** PR #241 (p1.8): scored Class C path. Without this, the per-class confidence
    caps in [Evidence_scoring] never trigger — run_all_scored only sees A/B
    results, so Class C caps are dead code. This helper exposes Class C results
    through the same scoring pipeline so the memo §11.2 caps apply end-to-end. *)
let run_with_build_scored ?(config = Evidence_scoring.default_config)
    (src : string) : Evidence_scoring.scored_result list =
  let results = run_with_build src in
  let vpd_ids = List.map (fun r -> r.id) rules_vpd_catalogue in
  let build_profile_active = Log_context.is_active () in
  let scored =
    List.map
      (fun r -> Evidence_scoring.score_result ~build_profile_active r vpd_ids)
      results
  in
  let ml_map = Lazy.force _ml_confidence_map in
  let scored = Evidence_scoring.apply_ml_boost ml_map scored in
  Evidence_scoring.filter_by_config config scored

(* PR #241 (memo §11): execute Class D rules explicitly. Not in run_all. *)
let run_class_d (src : string) : result list =
  let rec go acc = function
    | [] -> List.rev acc
    | (r : rule) :: rs ->
        let acc' =
          match r.run src with Some res -> res :: acc | None -> acc
        in
        go acc' rs
  in
  go [] rules_class_d

let run_with_policy (policy : Execution_policy.t) (src : string) : result list =
  let ab = if policy.enable_a || policy.enable_b then run_all src else [] in
  let c = if policy.enable_c then run_class_c src else [] in
  let d = if policy.enable_d then run_class_d src else [] in
  ab @ c @ d

(* [run_all] (A/B) plus the Class-D advisory rules. Used by the batch
   [--apply-fixes] path so that Class-D fix producers (the L4 STYLE family, e.g.
   STYLE-015 / STYLE-023) can apply their edits. Class-D is intentionally absent
   from [run_all] (the keystroke-critical hot path; see
   `proofs/ExecutionClasses.v::hot_path_excludes_cd`), but [--apply-fixes] is a
   batch operation, not the latency-critical path, so including Class-D here is
   sound and does not touch the proof's hot-path guarantee. Lint/diagnostic
   output ([run_all]) is unchanged, so the differential is unaffected. *)
let run_all_with_class_d (src : string) : result list =
  run_all src @ run_class_d src

(** Filter rules by detected or explicit language. Universal rules (languages =
    []) always run. Locale rules run only if their language list includes the
    detected lang. *)
let filter_by_language (rules : rule list) (lang : string) : rule list =
  List.filter (fun r -> r.languages = [] || List.mem lang r.languages) rules

(** Run all rules with language gating. If [lang] is [Some "fr"], only universal
    \+ French rules run. If [lang] is [None], auto-detect from document content. *)
let run_all_for_language (src : string) (lang : string option) : result list =
  let detected =
    match lang with Some l -> l | None -> Language_detect.detect_language src
  in
  let rules = filter_by_language (get_rules ()) detected in
  let rec go acc = function
    | [] -> List.rev acc
    | r :: rs ->
        let t0 = Unix.gettimeofday () in
        let acc =
          match r.run src with
          | Some res ->
              let t1 = Unix.gettimeofday () in
              let dur_ms = (t1 -. t0) *. 1000.0 in
              Validators_metrics.record ~id:res.id ~count:res.count ~dur_ms;
              res :: acc
          | None -> acc
        in
        go acc rs
  in
  go [] rules

(* NOTE: run_all_parallel was removed in W102 audit (PR #180). The OCaml Str
   module uses global C-level mutable state for match results, making it unsafe
   for concurrent Domain execution. A mutex would serialize all regex work,
   defeating parallelism. Sequential run_all achieves p95=2.8ms vs 20ms gate
   (86% headroom), so parallelism is unnecessary. Re-add when project migrates
   from Str to thread-safe Re library. *)

let run_all_with_timings (src : string) :
    result list * float * (string * float) list =
  let rules = get_rules () in
  let timings = ref [] in
  let t0 = Unix.gettimeofday () in
  let rec exec acc = function
    | [] -> List.rev acc
    | r :: rs ->
        let t_rule0 = Unix.gettimeofday () in
        let acc' =
          match r.run src with
          | Some res ->
              let t_rule1 = Unix.gettimeofday () in
              let dur_ms = (t_rule1 -. t_rule0) *. 1000.0 in
              timings := (r.id, dur_ms) :: !timings;
              Validators_metrics.record ~id:res.id ~count:res.count ~dur_ms;
              res :: acc
          | None ->
              let t_rule1 = Unix.gettimeofday () in
              let dur_ms = (t_rule1 -. t_rule0) *. 1000.0 in
              timings := (r.id, dur_ms) :: !timings;
              acc
        in
        exec acc' rs
  in
  let results = exec [] rules in
  let t1 = Unix.gettimeofday () in
  (results, (t1 -. t0) *. 1000.0, List.rev !timings)

(* ── Layer lookup: table-driven precondition mapping ──────────────── *)

let _layer_tbl : (string, layer) Hashtbl.t =
  let tbl = Hashtbl.create 128 in
  let add ly ids = List.iter (fun id -> Hashtbl.replace tbl id ly) ids in
  (* L0 overrides (rules whose prefix would default to L1) *)
  add L0 [ "MATH-083" ];
  (* L1 overrides (rules whose prefix would default to L0) *)
  add L1
    [
      "TYPO-059";
      "CMD-001";
      "CMD-003";
      "CMD-007";
      "CMD-010";
      "CJK-008";
      "CJK-015";
    ];
  (* L2 overrides *)
  add L2
    [
      "MATH-023";
      "MATH-024";
      "MATH-032";
      "MATH-054";
      "MATH-062";
      "MATH-063";
      "MATH-075";
      "MATH-080";
      "MATH-100";
      "FONT-005";
      "FONT-006";
      "FONT-007";
      "FONT-008";
      "REF-008";
      "REF-010";
      "CMD-012";
      "CMD-014";
      "DOC-001";
      "DOC-002";
      "DOC-003";
      "DOC-004";
      "TAB-003";
      "TAB-006";
      "TAB-007";
      "TAB-008";
      "TAB-009";
      "TAB-010";
      "TAB-011";
      "TAB-012";
      "TAB-013";
      "TAB-014";
      "TAB-015";
      "TAB-016";
      "PKG-007";
      "PKG-008";
      "PKG-009";
      "PKG-010";
      "PKG-011";
      "PKG-012";
      "PKG-013";
      "PKG-014";
      "PKG-015";
      "PKG-016";
      "PKG-017";
      "PKG-018";
      "PKG-019";
      "PKG-020";
      "PKG-021";
      "PKG-022";
      "PKG-023";
      "PKG-024";
      "PKG-025";
      "LANG-001";
      "LANG-002";
      "LANG-004";
      "LANG-006";
      "LANG-007";
      "LANG-013";
      "TIKZ-001";
      "TIKZ-003";
      "TIKZ-004";
      "TIKZ-005";
      "TIKZ-006";
      "TIKZ-007";
      "TIKZ-009";
      "TIKZ-010";
      "FIG-010";
      "FIG-012";
      "FIG-013";
      "FIG-014";
      "FIG-017";
      "FIG-019";
      "FIG-022";
      "FIG-024";
      "FIG-025";
      "COL-006";
      "LAY-015";
      "LAY-020";
      "LAY-022";
      "LAY-024";
      "META-001";
      "META-002";
      "RTL-005";
      "PDF-010";
      "BIB-002";
      "BIB-003";
      "BIB-004";
      "BIB-005";
      "BIB-006";
      "BIB-008";
      "BIB-009";
      "BIB-010";
      "BIB-011";
      "BIB-012";
      "BIB-015";
      "BIB-016";
      "L3-008";
      "L3-010";
    ];
  add L2
    [
      "BIB-001";
      "BIB-007";
      "BIB-013";
      "BIB-014";
      "BIB-017";
      "FONT-002";
      "FONT-003";
      "FONT-010";
      "FONT-013";
      "RTL-001";
      "RTL-002";
      "META-003";
      "META-004";
      "DOC-005";
      "REF-012";
      "PDF-005";
      "FONT-009";
      "FONT-011";
      "FONT-012";
      "CHEM-010";
      "LANG-009";
      "LANG-010";
      "CJK-009";
      "CJK-011";
      "CJK-013";
      "LANG-005";
      "LANG-008";
      (* Phase 6: L3-approx batch 2 *)
      "PKG-003";
      "PKG-006";
      "CJK-003";
      "CJK-005";
      "CJK-012";
      "CJK-016";
      "MATH-076";
      "MATH-103";
      "TAB-004";
      "FIG-008";
      "FIG-011";
      "LAY-005";
      "LAY-013";
      (* Phase 7: LAY text-analysis only; log-dependent rules in
         rules_class_c *)
      "LAY-001";
      "LAY-002";
      "LAY-003";
      "LAY-004";
      "LAY-006";
      "LAY-007";
      "LAY-009";
      "LAY-011";
      "LAY-014";
      "LAY-016";
      "LAY-017";
      "LAY-018";
      "LAY-021";
      "MATH-026";
      "MATH-027";
      (* Phase 8: more approximable *)
      "MATH-089";
      "FIG-005";
      "FIG-015";
      "FIG-018";
      "FIG-020";
      "LAY-008";
      "LAY-010";
      "LAY-012";
      "LAY-019";
      "LAY-023";
    ];
  (* L3 overrides: external file analysis rules *)
  add L3
    [
      "FIG-004";
      "FIG-006";
      "FIG-016";
      "FIG-021";
      "COL-001";
      "COL-002";
      "COL-003";
      "COL-005";
      "PDF-006";
      "PDF-007";
      "PDF-008";
      "PDF-009";
      "PDF-011";
      "PDF-012";
      "COL-004";
      "COL-007";
      "TIKZ-002";
      "TIKZ-008";
      "CJK-007";
    ];
  tbl

let _prefix_layers : (string * layer) list =
  [
    ("TYPO-", L0);
    ("ENC-", L0);
    ("CHAR-", L0);
    ("SPC-", L0);
    ("CMD-", L0);
    ("CJK-", L0);
    ("VERB-", L0);
    ("MOD-", L1);
    ("EXP-", L1);
    ("DELIM-", L1);
    ("SCRIPT-", L1);
    ("MATH-", L1);
    ("REF-", L1);
    ("CHEM-", L1);
    ("FONT-", L1);
    ("RTL-", L1);
    ("PT-", L1);
    ("L3-", L1);
    ("STYLE-", L4);
    ("CE-", L4);
    ("IB-", L4);
    ("LANG-", L4);
    ("TH-", L0);
  ]

let precondition_of_rule_id (id : string) : layer =
  match Hashtbl.find_opt _layer_tbl id with
  | Some ly -> ly
  | None ->
      let rec find = function
        | [] -> L0
        | (pfx, ly) :: rest ->
            if
              String.length id >= String.length pfx
              && String.sub id 0 (String.length pfx) = pfx
            then ly
            else find rest
      in
      find _prefix_layers

let allow_for_layer (id : string) (ly : layer) : bool =
  match (precondition_of_rule_id id, ly) with
  | L0, L0 -> true
  | L1, L1 -> true
  | L2, L2 -> true
  | L3, L3 -> true
  | L4, L4 -> true
  | _ -> false

let run_all_with_timings_for_layer (src : string) (ly : layer) :
    result list * float * (string * float) list =
  let rules = get_rules () in
  let timings = ref [] in
  let t0 = Unix.gettimeofday () in
  let rec exec acc = function
    | [] -> List.rev acc
    | r :: rs ->
        let t_rule0 = Unix.gettimeofday () in
        let acc' =
          if allow_for_layer r.id ly then (
            match r.run src with
            | Some res ->
                let t_rule1 = Unix.gettimeofday () in
                let dur_ms = (t_rule1 -. t_rule0) *. 1000.0 in
                timings := (r.id, dur_ms) :: !timings;
                Validators_metrics.record ~id:res.id ~count:res.count ~dur_ms;
                res :: acc
            | None ->
                let t_rule1 = Unix.gettimeofday () in
                let dur_ms = (t_rule1 -. t_rule0) *. 1000.0 in
                timings := (r.id, dur_ms) :: !timings;
                acc)
          else
            let t_rule1 = Unix.gettimeofday () in
            let dur_ms = (t_rule1 -. t_rule0) *. 1000.0 in
            timings := (r.id, dur_ms) :: !timings;
            acc
        in
        exec acc' rs
  in
  let results = exec [] rules in
  let t1 = Unix.gettimeofday () in
  (results, (t1 -. t0) *. 1000.0, List.rev !timings)

(* ── Wire DAG validation (spec §6.1) ─────────────────────────────── *)
(* Deferred initialization: precondition_of_rule_id is now defined *)
let () =
  _dag_validate_fn :=
    fun rules ->
      (* Deduplicate rules by ID before DAG construction *)
      let seen = Hashtbl.create 256 in
      let unique_rules =
        List.filter
          (fun r ->
            if Hashtbl.mem seen r.id then false
            else (
              Hashtbl.replace seen r.id ();
              true))
          rules
      in
      (* PR #241 (p1.3): every runtime rule must have a contract. The old
         is_catalogue_id filter (exempting lowercase/DOC-STRUCT internal rules)
         was deleted along with the STRUCT-00N rename (see validators_l0.ml +
         validators_l2.ml). A missing contract is now a hard startup failure —
         no more silent default_meta fallback. *)
      let missing = ref [] in
      let metas =
        List.filter_map
          (fun r ->
            match Rule_contract_loader.find_opt r.id with
            | Some c -> Some (Rule_contract_loader.to_validator_meta c)
            | None ->
                missing := r.id :: !missing;
                None)
          unique_rules
      in
      if !missing <> [] then
        failwith
          (Printf.sprintf
             "[validators] %d rule(s) registered at runtime but missing from \
              specs/rules/rule_contracts.yaml; first few: %s. Regenerate with \
              scripts/tools/generate_rule_contracts.py."
             (List.length !missing)
             (String.concat ","
                (List.filteri (fun i _ -> i < 5) (List.rev !missing))));
      match Validator_dag.build_dag metas with
      | Ok _dag -> (
          (* PR #241 (p1.1-#6): topo_order no longer stored globally. Callers
             that need an edge-driven invalidation order compute it at the use
             site via [Validator_dag.build_dag]. *)
          (* [detect_conflicts] only ever returns the intentional
             [conflicts_with] declarations from rule_contracts.yaml — the
             mutually-exclusive style families (straight/curly quotes and
             dashes: TYPO-001/004, TYPO-002/003/030, TYPO-004/013). These are
             expected configuration, resolved deterministically at runtime by
             [Validator_dag.resolve_conflict] and the cst_edit
             conflict-suppression edges, so they are not a fault. Emitting a
             "WARNING" for them on every load was pure noise (5 lines on each
             CLI/test run); surface the diagnostic only when explicitly
             debugging the DAG, following the L0_DEBUG_* convention. *)
          let conflicts = Validator_dag.detect_conflicts metas in
          match Sys.getenv_opt "L0_DEBUG_DAG" with
          | Some ("1" | "true" | "TRUE" | "on" | "ON") when conflicts <> [] ->
              Printf.eprintf
                "[validators] note: %d declared validator-DAG conflict(s) \
                 (resolved deterministically)\n\
                 %!"
                (List.length conflicts)
          | _ -> ())
      | Error msg ->
          Printf.eprintf "[validators] WARNING: DAG cycle: %s\n%!" msg

(* ── Incremental validation (spec W111-120) ────────────────────── *)

let _prev_snapshot : Chunk_store.snapshot option ref = ref None
let _chunk_cache : Chunk_store.chunk_cache = Chunk_store.create_cache ()

let _is_cross_chunk_rule (r : rule) : bool =
  match precondition_of_rule_id r.id with L3 | L4 -> true | _ -> false

let _resolve_old_snap prev_src =
  match (!_prev_snapshot, prev_src) with
  | Some cached, _ -> Some cached
  | None, Some ps -> Some (Chunk_store.create_snapshot ps)
  | None, None -> None

let run_all_incremental ?(prev_src : string option) (src : string) : result list
    =
  let new_snap = Chunk_store.create_snapshot src in
  let dirty_indices =
    match _resolve_old_snap prev_src with
    | None -> List.init (Array.length new_snap.chunks) Fun.id
    | Some os -> Invalidation.compute ~old_snap:os ~new_snap
  in
  _prev_snapshot := Some new_snap;
  (* Per-chunk rules: only re-run dirty chunks *)
  let chunk_results =
    Array.to_list
      (Array.mapi
         (fun i (chunk : Chunk_store.chunk) ->
           if List.mem i dirty_indices then (
             let rules = get_rules () in
             let chunk_rules =
               List.filter (fun r -> not (_is_cross_chunk_rule r)) rules
             in
             let res =
               List.filter_map (fun r -> r.run chunk.content) chunk_rules
             in
             Chunk_store.store_chunk _chunk_cache chunk.Chunk_store.id res;
             res)
           else
             match
               Chunk_store.lookup_chunk _chunk_cache chunk.Chunk_store.id
             with
             | Some cached -> cached
             | None ->
                 let rules = get_rules () in
                 let chunk_rules =
                   List.filter (fun r -> not (_is_cross_chunk_rule r)) rules
                 in
                 let res =
                   List.filter_map (fun r -> r.run chunk.content) chunk_rules
                 in
                 Chunk_store.store_chunk _chunk_cache chunk.Chunk_store.id res;
                 res)
         new_snap.chunks)
  in
  (* Cross-chunk rules: always run on full source *)
  let rules = get_rules () in
  let cross_rules = List.filter _is_cross_chunk_rule rules in
  let cross_results = List.filter_map (fun r -> r.run src) cross_rules in
  List.concat chunk_results @ cross_results

(* ── EDF-scheduled incremental validation ──────────────────────── *)

let _scheduler = Edf_scheduler.create ~capacity:4096 ()

let run_all_scheduled ?(edit_pos = 0) ?(prev_src : string option) (src : string)
    : result list =
  let new_snap = Chunk_store.create_snapshot src in
  let dirty_indices =
    match _resolve_old_snap prev_src with
    | None -> List.init (Array.length new_snap.chunks) Fun.id
    | Some os -> Invalidation.compute ~old_snap:os ~new_snap
  in
  _prev_snapshot := Some new_snap;
  let rules = get_rules () in
  let chunk_rules = List.filter (fun r -> not (_is_cross_chunk_rule r)) rules in
  (* Submit tasks for dirty chunks *)
  let tasks =
    List.concat_map
      (fun i ->
        let chunk = new_snap.chunks.(i) in
        let layers = [ 0; 1; 2 ] in
        List.map
          (fun layer_id ->
            let priority =
              Edf_scheduler.compute_priority ~edit_pos ~chunk_start:chunk.start
                ~layer_id
            in
            let layer_rules =
              List.filter
                (fun r ->
                  let rl =
                    match precondition_of_rule_id r.id with
                    | L0 -> 0
                    | L1 -> 1
                    | L2 -> 2
                    | L3 -> 3
                    | L4 -> 4
                  in
                  rl = layer_id)
                chunk_rules
            in
            (* PR #241 (p1.6): pick the task's execution_class from the
               most-"hot" class represented in this layer's rules, so a layer
               that contains any Class A rule schedules as A (dominates).
               Default to B for mixed / unclassified layers. *)
            let execution_class =
              let has_class c =
                List.exists
                  (fun (r : rule) ->
                    match Rule_contract_loader.find_opt r.id with
                    | Some ct -> ct.execution_class = c
                    | None -> false)
                  layer_rules
              in
              if has_class Rule_contract_loader.A then Rule_contract_loader.A
              else if has_class Rule_contract_loader.B then
                Rule_contract_loader.B
              else if has_class Rule_contract_loader.C then
                Rule_contract_loader.C
              else if has_class Rule_contract_loader.D then
                Rule_contract_loader.D
              else Rule_contract_loader.B
            in
            {
              Edf_scheduler.task_id = Printf.sprintf "chunk%d-L%d" i layer_id;
              layer_id;
              chunk_id = chunk.Chunk_store.id;
              priority;
              execution_class;
              work =
                (fun () ->
                  let res =
                    List.filter_map (fun r -> r.run chunk.content) layer_rules
                  in
                  Chunk_store.store_chunk _chunk_cache chunk.Chunk_store.id res;
                  res);
            })
          layers)
      dirty_indices
  in
  Edf_scheduler.submit_batch _scheduler tasks;
  let scheduled_results = Edf_scheduler.drain _scheduler in
  (* Cached results for clean chunks *)
  let cached_results =
    Array.to_list new_snap.chunks
    |> List.mapi (fun i chunk ->
           if List.mem i dirty_indices then []
           else
             match
               Chunk_store.lookup_chunk _chunk_cache chunk.Chunk_store.id
             with
             | Some r -> r
             | None -> [])
    |> List.concat
  in
  (* Cross-chunk rules on full source *)
  let cross_rules = List.filter _is_cross_chunk_rule rules in
  let cross_results = List.filter_map (fun r -> r.run src) cross_rules in
  scheduled_results @ cached_results @ cross_results
