open Printf

let read_all path =
  try
    let ic = open_in_bin path in
    let buf = really_input_string ic (in_channel_length ic) in
    close_in ic;
    buf
  with Sys_error msg ->
    eprintf "Error: %s\n" msg;
    exit 1

let parse_layer = function
  | "l0" -> Latex_parse_lib.Validators.L0
  | "l1" -> Latex_parse_lib.Validators.L1
  | "l2" -> Latex_parse_lib.Validators.L2
  | "l3" -> Latex_parse_lib.Validators.L3
  | "l4" -> Latex_parse_lib.Validators.L4
  | _ -> Latex_parse_lib.Validators.L0

(* ── Shared setup helpers ────────────────────────────────────────── *)

let setup_file_context ~base_dir ~tex_path ~src =
  let file_ctx =
    Latex_parse_lib.File_analyzer.analyze_files ~base_dir ~tex_path ~source:src
      ()
  in
  Latex_parse_lib.File_context.set_file_context file_ctx

let setup_command_spans src =
  let module T = Latex_parse_lib.Tokenizer_lite in
  let toks = T.tokenize src in
  let n = String.length src in
  let cmd_spans =
    List.fold_left
      (fun acc (t : T.tok) ->
        match t.kind with
        | T.Command ->
            let i' = t.s + 1 in
            let k = ref i' in
            while
              !k < n
              &&
              let ch = String.unsafe_get src !k in
              (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z')
            do
              incr k
            done;
            if !k > i' then
              ({
                 Latex_parse_lib.Validators_context.name =
                   String.sub src i' (!k - i');
                 s = t.s;
                 e = t.e;
               }
                : Latex_parse_lib.Validators_context.post_command)
              :: acc
            else acc
        | _ -> acc)
      [] toks
    |> List.rev
  in
  Latex_parse_lib.Validators_context.set_post_commands cmd_spans

let cleanup () =
  Latex_parse_lib.Validators_context.clear ();
  Latex_parse_lib.File_context.clear_file_context ();
  Latex_parse_lib.Build_artifact_state.clear ();
  Latex_parse_lib.User_macro_context.clear ();
  Latex_parse_lib.Language_profile.Context.clear ()

(* ── Profile handling (PR #236, memo §4) ─────────────────────────── *)

let parse_profile_flag = function
  | "auto" -> `Auto
  | s -> (
      match Latex_parse_lib.Language_profile.tier_of_string s with
      | Some t -> `Forced t
      | None ->
          eprintf
            "Error: unknown profile %S (expected one of: auto, lp-core, \
             lp-extended, lp-foreign)\n"
            s;
          exit 2)

let resolve_profile ~requested ~src =
  let tier, features =
    match requested with
    | `Auto -> Latex_parse_lib.Language_profile.classify_source src
    | `Forced t -> (t, [])
  in
  Latex_parse_lib.Language_profile.Context.set tier;
  (tier, features)

let print_profile_banner tier features =
  eprintf "# profile=%s\n"
    (Latex_parse_lib.Language_profile.tier_to_string tier);
  List.iter
    (fun (f : Latex_parse_lib.Unsupported_feature.t) ->
      eprintf "# [%s] line %d offset %d: %s\n"
        (Latex_parse_lib.Unsupported_feature.severity_to_string f.severity)
        f.line f.offset f.message)
    features

let setup_all ~path ~src ~log_path =
  let base_dir = Filename.dirname path in
  setup_file_context ~base_dir ~tex_path:path ~src;
  setup_command_spans src;
  let bp = Latex_parse_lib.Build_profile.create ~tex_path:path ~base_dir in
  let bp =
    match log_path with
    | Some lp -> Latex_parse_lib.Build_profile.load_log_from ~log_path:lp bp
    | None -> Latex_parse_lib.Build_profile.load_log bp
  in
  (match Latex_parse_lib.Build_artifact_state.from_profile bp with
  | Some state -> Latex_parse_lib.Build_artifact_state.set state
  | None -> ());
  let reg = Latex_parse_lib.User_macro_registry.create src in
  Latex_parse_lib.User_macro_context.set reg;
  bp

(* ── Class C result detection ────────────────────────────────────── *)

let is_class_c id =
  Latex_parse_lib.Execution_class.classify id
  = Latex_parse_lib.Execution_class.C

let print_result (r : Latex_parse_lib.Validators.result) =
  let tag = if is_class_c r.id then "[build] " else "" in
  printf "%s\t%s\t%d\t%s%s\n" r.id
    (Latex_parse_lib.Validators.severity_to_string r.severity)
    r.count tag r.message

(* ── Places (--places) ────────────────────────────────────────────── *)

(* Byte offset of the first byte of each line. A line ends at '\n'. *)
let line_starts (src : string) : int array =
  let acc = ref [ 0 ] in
  String.iteri (fun i c -> if c = '\n' then acc := (i + 1) :: !acc) src;
  Array.of_list (List.rev !acc)

(* Line and column of a byte offset, both from 1; the column counts bytes. *)
let line_col (starts : int array) (off : int) : int * int =
  let lo = ref 0 and hi = ref (Array.length starts) in
  while !hi - !lo > 1 do
    let mid = (!lo + !hi) / 2 in
    if starts.(mid) <= off then lo := mid else hi := mid
  done;
  (!lo + 1, off - starts.(!lo) + 1)

(* One line per place, after the line of its finding: the byte range, start
   included and stop excluded, then file, line and column of the start. Places
   are printed in rising order, equal ones once. A place that does not lie
   inside the text is printed with line 0 and column 0, never hidden. *)
let print_places ~path ~src ~starts (places : (int * int) list) =
  let n = String.length src in
  List.iter
    (fun (a, b) ->
      let line, col =
        if 0 <= a && a <= b && b <= n then line_col starts a else (0, 0)
      in
      printf "  AT\t%d\t%d\t%s:%d:%d\n" a b path line col)
    (List.sort_uniq compare places)

(* ── Apply-fixes flow (v26.2.1 PR #4) ─────────────────────────────── *)

(** Collect every fix edit from [results] into a single list. Rules that emit
    [fix = None] contribute nothing. If [filter_id] is [Some id], only results
    whose [r.id = id] contribute (v26.3 [--apply-fixes-for]).

    R7-3: every fix in the tool funnels through here — one construction site
    ([Validators_common.mk_result_with_fix]) and this one consumption site — so
    this is where the load-bearing-region guard belongs. [~src] must be the
    CURRENT buffer, not the original: producers cascade, and SCRIPT-007 was
    measured firing on pass 2 against a subscript SCRIPT-001 had just
    synthesised inside a [\label] key. See fix_guard.mli. *)
let collect_fix_edits ?filter_id ~(src : string)
    (results : Latex_parse_lib.Validators.result list) :
    Latex_parse_lib.Cst_edit.t list =
  List.concat_map
    (fun (r : Latex_parse_lib.Validators.result) ->
      let included =
        match filter_id with None -> true | Some id -> r.id = id
      in
      match r.fix with
      | Some edits when included ->
          Latex_parse_lib.Fix_guard.filter ~src ~rule_id:r.id edits
      | _ -> [])
    results

(* ── Measurement hooks for the fix channel (OPEN-109) ─────────────────

   OPEN-109 measured that the fixer's real-paper breaks are a long tail of
   PER-RULE defects, so the next decision needs a per-rule table: which rules
   the converged fixer actually applied (reach), and what happens when a rule
   set is withheld. Both used to cost one CLI call per rule per file per round —
   ~4,000 calls for one six-file paper — which made a sweep infeasible.

   These hooks are ENV-GATED and change nothing when unset.

   [LP_FIX_ONLY=A,B] and [LP_FIX_EXCLUDE=A,B] restrict a SCOPED fixer run to a
   rule set, so a withdrawal or an allow-list is measured with the engine's own
   fixpoint loop instead of a Python approximation. How they combine with the
   fix scope is stated at [rule_admitted] below.

   [LP_FIX_TRACE=<file>] appends one line per APPLIED edit on every pass, with
   five tab-separated fields: the pass number, the rule id, the start offset,
   the end offset, and the replacement as an OCaml string literal. Attribution
   is by physical identity of the edit value, which [apply_best_effort] returns
   unchanged from its input. *)
let env_rule_set name =
  match Sys.getenv_opt name with
  | None | Some "" -> None
  | Some v ->
      Some
        (List.filter
           (fun x -> x <> "")
           (List.map String.trim (String.split_on_char ',' v)))

(* The fix SCOPE of a run that is not a single-rule opt-in (OPEN-105, OPEN-110).
   [Scope_default] applies only the meaning-reviewed allow-list in [Fix_policy].
   [Scope_all] applies every rule's fix, which is what [--apply-fixes] did
   before the allow-list existed. *)
type fix_scope = Scope_default | Scope_all

(* Which rules a scoped run may apply. The BASE set is the allow-list under
   [Scope_default] and every rule under [Scope_all]. When [LP_FIX_ONLY] is set,
   its list REPLACES the base, because an explicit set is an explicit opt-in.
   [LP_FIX_EXCLUDE] is then subtracted from whatever the base is. The
   single-rule opt-ins [--apply-fixes-for] and [--apply-fixes-best-effort-for]
   do not consult this predicate at all. *)
let rule_admitted =
  let only = env_rule_set "LP_FIX_ONLY"
  and exclude = env_rule_set "LP_FIX_EXCLUDE" in
  fun scope id ->
    (match only with
    | Some l -> List.mem id l
    | None -> (
        match scope with
        | Scope_default -> Latex_parse_lib.Fix_policy.in_default_set id
        | Scope_all -> true))
    && match exclude with None -> true | Some l -> not (List.mem id l)

(* The rule selection of one fixer run: either a SCOPE, filtered by
   [rule_admitted], or a single rule named on the command line, which is an
   explicit opt-in and bypasses the policy entirely. *)
type fix_target = Scoped of fix_scope | Single_rule of string

let admits target (r : Latex_parse_lib.Validators.result) =
  match target with
  | Scoped scope -> rule_admitted scope r.id
  | Single_rule id -> r.id = id

(* Every fix edit the target admits from [results], each tagged with its rule,
   in the rule order [collect_fix_edits] uses so best-effort conflict priority
   is unchanged. This is the ONE place a fixer run selects edits, so no path can
   apply an edit the policy did not admit. *)
let tagged_fix_edits target ~src results =
  List.concat_map
    (fun (r : Latex_parse_lib.Validators.result) ->
      if admits target r then
        List.map (fun e -> (r.id, e)) (collect_fix_edits ~src [ r ])
      else [])
    results

let trace_applied ~pass (tagged : (string * Latex_parse_lib.Cst_edit.t) list)
    (applied : Latex_parse_lib.Cst_edit.t list) =
  match Sys.getenv_opt "LP_FIX_TRACE" with
  | None | Some "" -> ()
  | Some file ->
      let oc =
        open_out_gen [ Open_wronly; Open_append; Open_creat ] 0o644 file
      in
      List.iter
        (fun (e : Latex_parse_lib.Cst_edit.t) ->
          let rule =
            match List.find_opt (fun (_, t) -> t == e) tagged with
            | Some (id, _) -> id
            | None -> "?"
          in
          Printf.fprintf oc "%d\t%s\t%d\t%d\t%S\n" pass rule e.start_offset
            e.end_offset e.replacement)
        applied;
      close_out oc

let env_flag_on name =
  match Sys.getenv_opt name with
  | Some ("1" | "true" | "TRUE" | "on" | "ON") -> true
  | _ -> false

(** v26.2.1 PR #4 + v26.3 item B: run validators, collect fix edits (optionally
    filtered to a single rule via [filter_id]), apply them via
    [Rewrite_engine.apply], emit modified source.

    v26.4 §1.1 [best_effort]: when [true], conflicting fixes are NOT a hard
    error — the caller gets the maximal non-conflicting subset applied to
    stdout, with the skipped subset reported on stderr. Exit code 0 in that case
    (the partial-fix output is the contract). When [false] (default), behaviour
    is unchanged: any overlap returns exit 2 with no stdout. *)
let overlap_error a b =
  eprintf
    "E.apply-fixes.overlap: two rule fixes affect overlapping source ranges; \
     refusing to apply.\n\
     # first edit:  %s\n\
     # second edit: %s\n\
     # hint: re-run with --apply-fixes-best-effort to apply the maximal \
     non-conflicting subset.\n"
    (Latex_parse_lib.Cst_edit.to_string a)
    (Latex_parse_lib.Cst_edit.to_string b);
  2

(* P1a: maximum passes for the converging [--apply-fixes] loop. The corpus
   safety gate proves every file reaches a fixpoint in ≤8 passes; this cap is a
   generous backstop for arbitrary user documents and a hard stop should a
   future producer regress into a non-terminating cascade. *)
let apply_fixes_cap = 64

(* P1a: iterate [--apply-fixes] to a fixpoint. Each pass refreshes the
   src-dependent contexts (language profile, command spans, user macros, file
   context) for the evolving text, exactly as a fresh [--apply-fixes] subprocess
   would — so the in-process fixpoint is byte-identical to iterating the CLI
   externally, which is the behaviour [check_apply_fixes_safety.py] validates
   across the whole corpus. Benign cross-rule cascades (e.g. ENC-004 producing
   U+2026, then SPC-025 deleting the space before it) now resolve in a single
   invocation instead of needing repeated runs.

   Cycle-safe: a seen-set of per-pass digests detects oscillation and the cap
   bounds runaway cascades. Both known oscillating producer pairs were
   reconciled at source (no file oscillates today), but if a future pair
   regresses the loop emits the last stable state ([cur], the text whose
   application re-enters the cycle) and warns rather than hanging. Emitting
   [cur] — not the repeated state — keeps the safety gate able to flag the
   regression: [--apply-fixes] of the two cycle states still map to each other,
   so the gate's external loop sees the cycle. *)
let run_apply_fixes_converge ~target ~path ~src () =
  let seen = Hashtbl.create 16 in
  Hashtbl.replace seen (Digest.string src) ();
  (* v27.1.2: each pass applies the maximal NON-CONFLICTING subset of edits
     (deterministic best-effort, [Cst_edit.apply_best_effort] — first-by-rule-
     order wins a conflict) instead of the former strict [Rewrite_engine.apply],
     which ABORTED the whole document if ANY two promoted rules emitted
     overlapping edits (e.g. TYPO-005 `...`→`\dots` vs TYPO-010 space-before-the
     ellipsis dot). Promoting many fix-producers into the default set made such
     overlaps common, so all-or-nothing left `--apply-fixes` unusable on real
     documents. Best-effort never corrupts (the applied subset is pairwise
     non-conflicting); an edit that loses a conflict on one pass is re-attempted
     on the next once the winning edit has changed the text, so the converge
     loop still drives every compatible fix to a fixpoint. Cycle-detection + the
     cap keep it terminating exactly as before. *)
  let rec loop cur passes =
    ignore (resolve_profile ~requested:`Auto ~src:cur);
    ignore (setup_all ~path ~src:cur ~log_path:None);
    (* Class-D-inclusive so L4 STYLE fix producers (STYLE-015/023) apply; batch
       path, not the keystroke hot path (v27.1.6). *)
    let results = Latex_parse_lib.Validators.run_all_with_class_d cur in
    let tagged = tagged_fix_edits target ~src:cur results in
    let edits = List.map snd tagged in
    if edits = [] then cur
    else
      let nxt, applied, _skipped =
        Latex_parse_lib.Cst_edit.apply_best_effort cur edits
      in
      trace_applied ~pass:(passes + 1) tagged applied;
      if String.equal nxt cur then cur
      else
        let dn = Digest.string nxt in
        if Hashtbl.mem seen dn then (
          eprintf
            "# apply-fixes: fix cycle detected after %d pass(es); emitting \
             last stable state (contradictory producers)\n"
            (passes + 1);
          cur)
        else if passes + 1 >= apply_fixes_cap then (
          eprintf
            "# apply-fixes: reached the %d-pass cap without a fixpoint; \
             emitting latest state\n"
            apply_fixes_cap;
          nxt)
        else (
          Hashtbl.replace seen dn ();
          loop nxt (passes + 1))
  in
  print_string (loop src 0);
  0

let run_apply_fixes ~target ?(best_effort = false) ?(converge = false) ~path
    ~src () =
  let _tier, features = resolve_profile ~requested:`Auto ~src in
  print_profile_banner _tier features;
  Fun.protect ~finally:cleanup (fun () ->
      if converge && not best_effort then
        run_apply_fixes_converge ~target ~path ~src ()
      else
        let _bp = setup_all ~path ~src ~log_path:None in
        (* Class-D-inclusive (see converge path) so STYLE-* fixes apply. *)
        let results = Latex_parse_lib.Validators.run_all_with_class_d src in
        let tagged = tagged_fix_edits target ~src results in
        let edits = List.map snd tagged in
        if best_effort then (
          let out, applied, skipped =
            Latex_parse_lib.Cst_edit.apply_best_effort src edits
          in
          trace_applied ~pass:1 tagged applied;
          print_string out;
          if skipped <> [] then (
            eprintf
              "# apply-fixes-best-effort: %d edit(s) applied, %d skipped\n"
              (List.length applied) (List.length skipped);
            List.iter
              (fun e ->
                eprintf "# skipped: %s\n" (Latex_parse_lib.Cst_edit.to_string e))
              skipped);
          0)
        else
          match Latex_parse_lib.Rewrite_engine.apply ~source:src ~edits with
          | Ok out ->
              trace_applied ~pass:1 tagged edits;
              print_string out;
              0
          | Error (`Overlap (a, b)) -> overlap_error a b)

(* ── Editorial policy flow (WS9 Stage 1) ─────────────────────────── *)

(** Run the plain validator set, apply an editorial policy (profile + waivers),
    print the surviving results, and emit the waiver audit trail to [audit_out]
    (a file path, or [None] for a stdout section). Policy-load errors are
    reported to stderr and never abort the run. *)
let run_with_policy_file ~policy_path ~audit_out ~path ~src =
  let { Latex_parse_lib.Editorial_policy.policy; errors } =
    Latex_parse_lib.Editorial_policy.load policy_path
  in
  List.iter
    (fun (lineno, msg) ->
      eprintf "# policy: %s:%d: %s\n" policy_path lineno msg)
    errors;
  eprintf "# policy=%s (%d disabled, %d severity-override(s), %d waiver(s))\n"
    policy.Latex_parse_lib.Editorial_policy.name
    (List.length policy.Latex_parse_lib.Editorial_policy.disabled)
    (List.length policy.Latex_parse_lib.Editorial_policy.severity_overrides)
    (List.length policy.Latex_parse_lib.Editorial_policy.waivers);
  let tier, features = resolve_profile ~requested:`Auto ~src in
  print_profile_banner tier features;
  ignore (setup_all ~path ~src ~log_path:None);
  Fun.protect ~finally:cleanup (fun () ->
      let results = Latex_parse_lib.Validators.run_all src in
      let kept, audit =
        Latex_parse_lib.Editorial_policy.apply policy ~file:path results
      in
      (* WS9: a flagged rule shows WHY it matters and how to remediate it — a
         one-line rationale/remediation + doc link follows each finding. *)
      List.iter
        (fun (r : Latex_parse_lib.Validators.result) ->
          print_result r;
          printf "# why %s\n" (Latex_parse_lib.Rule_rationale.one_line r.id))
        kept;
      let audit_lines =
        List.map
          (fun a ->
            (* A waived finding is also explained so the audit trail records WHY
               the rule fired, not just that it was suppressed. *)
            Latex_parse_lib.Editorial_policy.audit_record_to_string a
            ^ "\n# why "
            ^ Latex_parse_lib.Rule_rationale.one_line
                a.Latex_parse_lib.Editorial_policy.a_rule)
          audit
      in
      (match audit_out with
      | Some out ->
          let oc = open_out out in
          List.iter (fun l -> output_string oc (l ^ "\n")) audit_lines;
          close_out oc;
          eprintf "# policy: %d waiver audit record(s) written to %s\n"
            (List.length audit) out
      | None ->
          if audit <> [] then (
            printf "# --- waiver audit (%d record(s)) ---\n" (List.length audit);
            List.iter (fun l -> printf "%s\n" l) audit_lines));
      0)
(* ── Editorial review-states flow (WS9 Stage 2) ──────────────────── *)

(* Run the plain validator set on one file and return its results, with the
   per-file context set up and torn down. *)
let results_of_file path =
  let src = read_all path in
  ignore (setup_all ~path ~src ~log_path:None);
  Fun.protect ~finally:cleanup (fun () ->
      Latex_parse_lib.Validators.run_all src)

(** Run the validators, annotate each finding with its review state (owner +
    state), hide [resolved] findings, print the annotated findings, and emit the
    review audit trail. Review-file load errors are reported to stderr and never
    abort. Returns the process exit code. *)
let run_review_file ~state_path ~path : int =
  let { Latex_parse_lib.Editorial_review.states; errors } =
    Latex_parse_lib.Editorial_review.load state_path
  in
  List.iter
    (fun (lineno, msg) -> eprintf "# review: %s:%d: %s\n" state_path lineno msg)
    errors;
  eprintf "# review-states=%d assignment(s)\n"
    (List.length states.Latex_parse_lib.Editorial_review.assignments);
  let results = results_of_file path in
  let kept, audit =
    Latex_parse_lib.Editorial_review.apply states ~file:path results
  in
  List.iter
    (fun an ->
      printf "%s\n" (Latex_parse_lib.Editorial_review.annotated_to_string an))
    kept;
  if audit <> [] then (
    printf "# --- review audit (%d record(s)) ---\n" (List.length audit);
    List.iter
      (fun a ->
        printf "%s\n"
          (Latex_parse_lib.Editorial_review.review_audit_to_string a))
      audit);
  0

(* Read a manifest file: one path per line, blank lines and #-comments
   ignored. *)
let read_manifest path =
  let content = read_all path in
  String.split_on_char '\n' content
  |> List.filter_map (fun l ->
         let t = String.trim l in
         if t = "" || (String.length t > 0 && t.[0] = '#') then None else Some t)

(** Aggregate findings across one or more files into a batch editorial report
    and print it (TSV by default, JSON with [--json]). [rest] is the flag/file
    tail after [--report]: an optional leading [--json] and either a list of
    file paths or [--manifest <file>]. Returns the process exit code. *)
let run_report ~rest : int =
  let json = List.mem "--json" rest in
  let rest = List.filter (fun x -> x <> "--json") rest in
  let files =
    match rest with [ "--manifest"; mpath ] -> read_manifest mpath | fs -> fs
  in
  match files with
  | [] ->
      eprintf "Error: --report expects at least one file (or --manifest)\n";
      2
  | _ ->
      let per_file = List.map (fun f -> (f, results_of_file f)) files in
      let rep = Latex_parse_lib.Editorial_review.report per_file in
      let out =
        if json then Latex_parse_lib.Editorial_review.render_report_json rep
        else Latex_parse_lib.Editorial_review.render_report_tsv rep
      in
      print_string out;
      if json then print_newline ();
      0

(* ── WS12: extension plane / foreign contracts ───────────────────── *)

(* Load an extension contract manifest and print the effective support level
   plus per-extension risk and downgrade. The base support level is the
   strongest promise ([Supported]); extensions can only downgrade it. With
   [strict], exit nonzero if the effective support is dragged below [base] (i.e.
   any extension downgrades the guarantee). Returns the process exit code.
   Loading is total: a malformed manifest is reported, never crashes. *)
let run_extensions ~strict ~path () : int =
  let module E = Latex_parse_lib.Extension_contract in
  match E.load_file path with
  | Error msg ->
      eprintf "Error: malformed extension manifest %S: %s\n" path msg;
      2
  | Ok contracts -> (
      let base = E.Supported in
      match E.evaluate ~base contracts with
      | Error rejections ->
          List.iter
            (fun (r : E.rejection) ->
              printf "REJECTED\t%s\t%s\t%s\t%s\n" r.r_name
                (E.risk_to_string r.r_risk)
                (E.support_to_string r.r_declared)
                r.r_reason)
            rejections;
          eprintf
            "Error: %d extension(s) claim a stronger guarantee than their risk \
             allows\n"
            (List.length rejections);
          3
      | Ok eff ->
          printf "# base-support\t%s\n" (E.support_to_string eff.base);
          printf "# effective-support\t%s\n" (E.support_to_string eff.effective);
          List.iter
            (fun (e : E.entry) ->
              printf "EXT\t%s\t%s\t%s\t%s\t%s\n" e.e_name
                (E.risk_to_string e.e_risk)
                (E.support_to_string e.e_declared)
                (if e.e_downgrade then "downgrade" else "ok")
                e.e_reason)
            eff.entries;
          if strict && E.downgrades_below eff base then (
            eprintf
              "Error: --strict: effective support %s is below threshold %s\n"
              (E.support_to_string eff.effective)
              (E.support_to_string base);
            4)
          else 0)

(* WS12 Stage 2: list the BUILT-IN extension contract registry — the project's
   support policy for well-known LP-Extended packages. For each built-in
   contract print its name, risk, (over-claim-clamped) support level, and the
   rule-ids / feature tags it provides. The effective support of the whole
   registry is computed via the Stage-1 [evaluate] boundary from the strongest
   base ([Supported]); because every built-in is over-claim-free by
   construction, the evaluation never rejects. Returns the process exit code. *)
let run_extensions_registry () : int =
  let module E = Latex_parse_lib.Extension_contract in
  let module R = Latex_parse_lib.Extension_registry in
  List.iter
    (fun (c : E.contract) ->
      printf "REGISTRY\t%s\t%s\t%s\t%s\n" c.E.ext_name
        (E.risk_to_string c.E.risk)
        (E.support_to_string c.E.support)
        (String.concat "," c.E.provides))
    R.builtin;
  (match E.evaluate ~base:E.Supported R.builtin with
  | Ok eff ->
      printf "# registry-effective-support\t%s\n"
        (E.support_to_string eff.effective)
  | Error _ ->
      (* Unreachable: built-ins are over-claim-free by construction. *)
      eprintf "Error: built-in registry contains an over-claiming contract\n");
  0

(* ── WS9: policy explanation and rationale links ─────────────────── *)

(** [--explain <RULE-ID>]: print the rule's message + rationale + manual
    remediation + doc link. For a rule we cannot auto-fix (the ~211
    diagnose-only rules) this is the actionable guidance the author gets. An
    unknown id exits nonzero with a message. Returns the process exit code. *)
let run_explain (rule_id : string) : int =
  match Latex_parse_lib.Rule_rationale.explain rule_id with
  | Some e ->
      print_string (Latex_parse_lib.Rule_rationale.to_human_string e);
      print_newline ();
      0
  | None ->
      eprintf "Error: unknown rule id %S (not in the rule catalogue)\n" rule_id;
      2
(* ── Compile-readiness pre-check (--compile-check) ────────────────── *)

(* Print the MODEL-CONNECTED verdict: extract the real document to the abstract
   [PdflatexModel.pdflatex_project] the Coq capstone governs, run the OCaml
   mirror of [CompileGuaranteeBridge.project_wf_dec], and report whether the
   extracted project passes the premise-check that the Coq lemma
   [project_wf_dec_sound] PROVES sufficient for [pdflatex_compile_safe]. A
   [MODEL-READY] line means: the runtime found a project + witness order for
   which the PROVEN checker returns [true], so the capstone's conclusion
   (compiles, <=2-pass convergence, fatal-free) holds by [project_wf_dec_sound].
   Only emitted under --compile-check, so default output is unaffected. *)

(* Prints the Coq-proven, model-connected verdict AND returns whether it holds.
   v27.1.62 (Bug 1): the return value is now a HARD CONJUNCT of the final READY
   decision in [run_compile_check] — previously this verdict was print-only and
   the exit code came solely from the (vacuous-T3) [check_ready_to_compile], so
   a fontspec document printed MODEL-NOT-READY yet exited 0 READY while pdflatex
   failed.

   ⚠ The gate is [compile_premises_hold], NOT [all_hold] — and always was, in
   behaviour: before C1 the duplicate-label branch printed a different token but
   ALSO returned [true], so the boolean this function contributes is unchanged
   by C1, bit for bit. What C1 changed is the token, which stopped claiming we
   could not certify documents the capstone certifies fine. Gating on premises
   the theorem consumes can only remove false-READYs, never add one. *)

(** Run the T0–T5 pre-compile readiness contract on one file and print a clear
    verdict. Sets up the same per-file context the lint path uses (file context,
    command spans, build profile, user macros, language profile) so the T5
    validator run sees exactly what a normal lint sees, then invokes
    [Compile_contract.check_ready_to_compile] with the in-memory source.

    Prints [READY] (exit 0) when every runtime precondition holds, or
    [NOT-READY] followed by one line per failing T0..T5 reason (exit 1). A .aux
    sibling, if present, informs the artefact check. A duplicate \\label is
    reported as a NON-BLOCKING advisory (OPEN-008). Returns the exit code. *)
let print_model_connected_verdict ~src ~tier
    (proj : Latex_parse_lib.Project_model.t) : bool =
  let module CE = Latex_parse_lib.Compile_evidence in
  (* OPEN-007: the breaker GUARD must see the whole closure (a breaker in an
     \input child suppresses blanking of the root) while blanking itself stays
     root-scoped — see [Compile_evidence.extract_of_project]. *)
  let closure =
    Latex_parse_lib.Compile_contract.read_closure_source proj ~root_src:src
  in
  let p, pf, order =
    CE.extract_of_project ~breaker_probe:closure ~source:src proj
  in
  let r = CE.report p pf order in
  (* OPEN-008. [all_hold] mirrors [project_wf_dec] and MUST keep doing so — the
     Coq correspondence depends on it. C1 did NOT weaken it; it added a second
     mirror, [compile_premises_hold] = Coq [project_wf_dec_compile], and keyed
     the verdict on that one. [project_wf_dec_factors] proves the two agree by
     [reflexivity]: the old decider IS the new one conjoined with nodup.

     [project_wf_dec_sound] is ONE-DIRECTIONAL: dec = true IMPLIES
     pdflatex_compile_safe; dec = false implies NOTHING. So an unmet premise
     never licensed a REJECTION — it only withheld a certification. Treating
     "the model cannot certify this" as "this will not compile" is an inversion
     of the theorem.

     It matters most for the nodup premise, because a duplicate \label is almost
     always benign. Measured against the pinned oracle under BOTH protocols: two
     \label{same} give rc 0 and a PDF, with "LaTeX Warning: Label `same'
     multiply defined." in the log. On the 200-paper real corpus the
     duplicate-label premise was the ONLY unmet one for NINE documents and all
     nine compile.

     C-43. The stronger claim this comment used to make — "a duplicate \label is
     not a compile error at all", "pdflatex rejects ZERO" — is REFUTED. When the
     duplicated key is consumed in a NUMBER-forcing context the LAST \newlabel
     written wins, so the duplicate changes which value is read:
     \getrefnumber{k} inside \setcounter, with the second definition under
     \renewcommand{\theenumi}{\alph{enumi}}, reads "a" and dies "! Missing
     number, treated as zero". It never converges — the dying pass truncates the
     .aux, so rc oscillates 0,1,0,1 forever, and the unique-key controls compile
     cleanly. Pinned by fixtures fr_dup_numeric_kill/fr_dup_length_kill.

     This does NOT restore the rejection, for two reasons. dec = false still
     implies nothing (above), and the mechanism has natural incidence ZERO: over
     2,961 corpus papers 31% carry a duplicate label, only 3 use a
     number-forcing reference context at all, and the conjunction never occurs.
     So it is recorded as a fixture and left undetected, per the precedent that
     a zero-incidence class does not earn a detector.

     C1 (2026-09-04) made the verdict TWO-way: certified / rejected. The middle
     state existed only to say "the compile premises hold but a label is
     duplicated" — a distinction the capstone does not make, since it never
     takes the nodup conjunct. Both of the old non-rejecting branches already
     returned READY, so retiring it moved no verdict. Only rejection exits
     non-zero, as before. *)
  (* Phase A (2026-09-04). The old line read "MODEL-READY (Coq
     project_wf_dec_sound => pdflatex_compile_safe)" — it named a theorem whose
     conclusion is about the ABSTRACT model and let the reader hear "your
     document compiles". Measured, that reading is wrong on a few percent of
     certified papers in both samples.

     C-43. The figures here used to read 5.0%/5.7% and argued that scoping the
     citation to LP-Core would make it MORE wrong. Both are withdrawn: the rates
     were stale (a re-grade moved them and this prose did not follow) and the
     direction is not stable across samples. The tier below is INFORMATION
     rather than a gate because the rate is nowhere near zero on either sample,
     not because restricting to LP-Core concentrates the error.

     ⚠ No rate is restated here. C-43 found this figure hardcoded in SIX files
     and stale in all of them; it is now generated into the "How often the
     certificate is wrong" table of docs/v27/PROJECT_STATE.md.

     ⚠ The prose must contain no bare `T<digit>` and no `XXX-999` token:
     diff_real_roots.py scrapes reasons with \b(T\d|[A-Z]{2,8}-\d{3})\b over the
     whole buffer, so such a token would be recorded as a BLOCKING reason for a
     READY document. The obligations are therefore named in prose, never by
     their T-numbers. *)
  let state_field s = CE.verdict_state_to_string s in
  (* C-43. The advisory used to end "pdflatex warns and exits 0". That is the
     usual case, not the rule: the LAST \newlabel written wins, so a duplicate
     changes WHICH value a reference resolves to, and if that value is read as a
     number the run dies (fr_dup_numeric_kill). Natural incidence is zero, so
     this stays an advisory rather than a detector — but it must not promise
     exit 0.

     ⚠ It deliberately contains no bare "T4" token: diff_real_roots.py scrapes
     reasons with \b(T\d|[A-Z]{2,8}-\d{3})\b over the whole buffer, so printing
     one would record a BLOCKING reason for a document that is READY. *)
  let duplicate_label_advisory () =
    if not r.CE.t4_unique_labels then
      printf
        "  advisory (non-blocking): duplicate \\label(s) [%s] — the last \
         definition wins, so a reference resolves to that one; usually just a \
         \"Label multiply defined\" warning, but fatal where the value is read \
         as a number\n"
        (String.concat "; " (CE.duplicate_label_keys src))
  in
  (* C1. Certification is keyed on the premises the capstone actually consumes
     (closure + engine admissibility), NOT on [all_hold]. Label uniqueness is
     not a hypothesis of [pdflatex_compile_safe]; it licenses the separate
     reference-resolution corollary. *)
  if CE.compile_premises_hold r then (
    printf
      "MODEL-CONNECTED\t%s\ttier=%s\tbuild-graph closure and engine-feature \
       admissibility verified over the abstract model; NOT a compilation \
       guarantee (docs/COMPILATION_GUARANTEE.md)\n"
      (state_field CE.Premise_certified)
      (Latex_parse_lib.Language_profile.tier_to_string tier);
    duplicate_label_advisory ();
    true)
  else (
    printf
      "MODEL-CONNECTED\t%s\ttier=%s\ta compilability-bearing obligation failed\n"
      (state_field CE.Premise_rejected)
      (Latex_parse_lib.Language_profile.tier_to_string tier);
    if not r.t2_closed then
      printf "  T2 project_closed_b failed (build graph not closed/acyclic)\n";
    if not r.t3_declared then
      printf "  T3 declared features not admitted by engine %s\n"
        (CE.engine_to_string pf.CE.prof_engine);
    if not r.t3_body then
      printf "  T3 body-required feature(s) [%s] not admitted by engine %s\n"
        (String.concat "; "
           (List.map CE.feature_to_string r.CE.unsupported_features))
        (CE.engine_to_string pf.CE.prof_engine);
    duplicate_label_advisory ();
    false)

(* ADR-012 (M0). Build the tier verdict for a compile check whose heuristic
   answer is already decided. The boundary scan is DIAGNOSTIC: it only feeds the
   why-not-strict lines, and any exception inside it degrades to the M0 reason
   alone, so it can never change the exit code. The strict-tier membership
   predicate is a stub that returns false in M0, so this function never builds a
   proven verdict. *)
let in_strict_m0 (_proj : Latex_parse_lib.Project_model.t) = false

let strict_findings proj ~src =
  (* EXN-OK: the scan is diagnostic, so any failure degrades to the M0 reason
     alone and can never change the verdict or the exit code. *)
  try Latex_parse_lib.Strict_boundary.scan proj ~root_src:src with _ -> []

let tier_verdict ~proj ~src
    ~(result : Latex_parse_lib.Compile_contract.ready_check_result) ~model_ok :
    Latex_parse_lib.Verdict.t =
  let module V = Latex_parse_lib.Verdict in
  let module SB = Latex_parse_lib.Strict_boundary in
  let module CC = Latex_parse_lib.Compile_contract in
  assert (not (in_strict_m0 proj));
  let findings = strict_findings proj ~src in
  let why_not_strict = SB.why_not_strict findings in
  (* FOREIGN renders whenever an LP-Foreign construct occurs ANYWHERE in the
     closure (an \input child included), not only when the root-level T0
     classifier fires. A finding in the generated .bbl is never foreign (it is
     reported as bbl_dialect). Only the TIER line changes: the exit code stays
     the legacy heuristic one in M0, and the FOREIGN headline says so when that
     code is 0. *)
  let root_foreign =
    match result with
    | CC.NotReady reasons ->
        List.exists (function CC.T0_lp_foreign _ -> true | _ -> false) reasons
    | CC.Ready -> false
  in
  let legacy_ready = result = CC.Ready && model_ok in
  match (SB.first_foreign findings, root_foreign) with
  | Some f, _ ->
      V.Foreign
        {
          construct = f.construct;
          where = Some (Printf.sprintf "%s:%d" f.file f.line);
          legacy_ready;
          why_not_strict;
        }
  | None, true ->
      V.Foreign
        {
          construct = "an LP-Foreign construct";
          where = None;
          legacy_ready;
          why_not_strict;
        }
  | None, false -> (
      match (result, model_ok) with
      | CC.Ready, true ->
          V.Likely_ok { basis = "premise-certified"; why_not_strict }
      | Ready, false -> V.Likely_fail { reasons = []; why_not_strict }
      | NotReady reasons, _ -> V.Likely_fail { reasons; why_not_strict })

let print_tier_verdict (v : Latex_parse_lib.Verdict.t) =
  List.iter (fun l -> printf "%s\n" l) (Latex_parse_lib.Verdict.render v)

(* [--require-proof] exits 4 unless the verdict is proven; otherwise the exit
   code is the unchanged 0/1 of the heuristic answer. *)
let with_require_proof ~require_proof (v : Latex_parse_lib.Verdict.t) rc =
  if require_proof && not (Latex_parse_lib.Verdict.is_proven v) then
    Latex_parse_lib.Verdict.require_proof_exit
  else rc

let run_compile_check ?(require_proof = false) ~fast ~path ~src () : int =
  (* v27.1.59: the FAST readiness kernel is the default (parse once, run only
     the 36 compile-blocking rules — of which only 12 can emit the [Error]
     severity T5 requires; see [Validators.compile_blocking_ids]).
     [LP_COMPILE_CHECK_FULL=1] or the [--compile-check-full] flag forces the
     original full path for the differential/correctness gate. Both produce the
     identical verdict. *)
  let fast = fast && not (env_flag_on "LP_COMPILE_CHECK_FULL") in
  let tier, features = resolve_profile ~requested:`Auto ~src in
  print_profile_banner tier features;
  Fun.protect ~finally:cleanup (fun () ->
      let _bp = setup_all ~path ~src ~log_path:None in
      let profile =
        Latex_parse_lib.Build_profile.create ~tex_path:path
          ~base_dir:(Filename.dirname path)
      in
      let no_project_verdict =
        Latex_parse_lib.Verdict.Likely_fail
          {
            reasons = [];
            why_not_strict = [ Latex_parse_lib.Verdict.m0_boundary ];
          }
      in
      match Latex_parse_lib.Project_model.of_root path with
      | Error (`File_not_found p) ->
          eprintf "NOT-READY\n";
          eprintf "  T0 parse fails in %s: file not found\n" p;
          List.iter (eprintf "%s\n")
            (Latex_parse_lib.Verdict.render no_project_verdict);
          with_require_proof ~require_proof no_project_verdict 1
      | Error (`Not_latex p) ->
          eprintf "NOT-READY\n";
          eprintf "  T0 parse fails in %s: not a LaTeX document\n" p;
          List.iter (eprintf "%s\n")
            (Latex_parse_lib.Verdict.render no_project_verdict);
          with_require_proof ~require_proof no_project_verdict 1
      | Ok proj ->
          let aux_path =
            let cand = Filename.remove_extension path ^ ".aux" in
            if Sys.file_exists cand then Some cand else None
          in
          let result =
            Latex_parse_lib.Compile_contract.check_ready_to_compile ~fast
              ?aux_path ~source:src proj profile
          in
          (* v27.1.62 (Bug 1): the model-connected verdict is now a HARD
             CONJUNCT. READY requires BOTH the runtime T0–T5 contract AND the
             Coq-proven model to hold; if either fails the process exits 1. This
             closes the shipped false-READY where a fontspec document exited 0
             READY (model NOT-READY was print-only) while pdflatex failed. *)
          (* C-41 discipline: the tier shown here must come from the SAME view
             the readiness contract classifies (the gated comment-BLANKED view),
             not the raw-view banner. Using the raw tier is exactly the mismatch
             that let a commented-out foreign construct silence the
             compile-blocking belt. *)
          let verdict_tier, _ =
            Latex_parse_lib.Language_profile.classify_source
              (Latex_parse_lib.Compile_contract.classification_view ~source:src
                 ())
          in
          let model_ok =
            print_model_connected_verdict ~src ~tier:verdict_tier proj
          in
          (* ADR-012 (M0). The token lines below (READY or NOT-READY, a tab, the
             path, then the indented reasons) are FROZEN: scripts and gates read
             them. The honest tier line and the why-not-strict lines are printed
             AFTER them by [print_tier_verdict]. *)
          let verdict = tier_verdict ~proj ~src ~result ~model_ok in
          let rc =
            match (result, model_ok) with
            | Latex_parse_lib.Compile_contract.Ready, true ->
                printf "READY\t%s\n" path;
                0
            | Ready, false ->
                (* Runtime contract passed but the model-connected premise check
                   rejects: the answer is NOT-READY (heuristic, like every
                   verdict in M0). Reasons were printed above under
                   MODEL-NOT-READY. *)
                printf "NOT-READY\t%s\n" path;
                printf
                  "  (model-connected checks reject; see MODEL-NOT-READY above)\n";
                1
            | NotReady reasons, _ ->
                printf "NOT-READY\t%s\n" path;
                List.iter
                  (fun r ->
                    printf "  %s\n"
                      (Latex_parse_lib.Compile_contract.reason_to_string r))
                  reasons;
                if not model_ok then
                  printf "  (model-connected checks also reject; see above)\n";
                1
          in
          print_tier_verdict verdict;
          with_require_proof ~require_proof verdict rc)

(* [--strict-boundary FILE]: print every finding of the closure-scoped
   strict-tier boundary scan, one tab-separated BOUNDARY line each. It is the
   measurement surface behind scripts/tools/measure_strict_boundary.py. Exit 0,
   or 2 when the project cannot be opened. *)
let run_strict_boundary ~path ~src : int =
  match Latex_parse_lib.Project_model.of_root path with
  | Error _ ->
      eprintf "strict-boundary: cannot open %s\n" path;
      2
  | Ok proj ->
      let fs = Latex_parse_lib.Strict_boundary.scan proj ~root_src:src in
      List.iter
        (fun (f : Latex_parse_lib.Strict_boundary.finding) ->
          printf "BOUNDARY\t%s\t%s\t%s:%d\t%d\t%s\n" f.category f.id f.file
            f.line f.count f.construct)
        fs;
      printf "BOUNDARY-SUMMARY\t%d\n" (List.length fs);
      0

(* ── Entry point ─────────────────────────────────────────────────── *)

let () =
  let args = Array.to_list Sys.argv in
  (* v26.2.1 PR #4: `L0_APPLY_FIXES=1` env gate is equivalent to prefixing a
     single-path invocation with [--apply-fixes]. *)
  let apply_env_on = env_flag_on "L0_APPLY_FIXES" in
  match args with
  (* OPEN-105 / OPEN-110: the unqualified fixer modes apply only the
     meaning-reviewed allow-list in [Fix_policy]; the [-all] modes apply every
     rule's fix, exactly as the unqualified modes did before; the [-for] modes
     are single-rule opt-ins that bypass the policy. *)
  | [ _; "--apply-fixes"; path ] ->
      let src = read_all path in
      exit
        (run_apply_fixes ~target:(Scoped Scope_default) ~converge:true ~path
           ~src ())
  | [ _; "--apply-fixes-all"; path ] ->
      let src = read_all path in
      exit
        (run_apply_fixes ~target:(Scoped Scope_all) ~converge:true ~path ~src ())
  | [ _; "--apply-fixes-for"; rule_id; path ] ->
      let src = read_all path in
      exit (run_apply_fixes ~target:(Single_rule rule_id) ~path ~src ())
  | [ _; "--apply-fixes-best-effort"; path ] ->
      let src = read_all path in
      exit
        (run_apply_fixes ~target:(Scoped Scope_default) ~best_effort:true ~path
           ~src ())
  | [ _; "--apply-fixes-best-effort-all"; path ] ->
      let src = read_all path in
      exit
        (run_apply_fixes ~target:(Scoped Scope_all) ~best_effort:true ~path ~src
           ())
  | [ _; "--apply-fixes-best-effort-for"; rule_id; path ] ->
      let src = read_all path in
      exit
        (run_apply_fixes ~target:(Single_rule rule_id) ~best_effort:true ~path
           ~src ())
  | [ _; "--list-candidate-fixes"; path ] ->
      (* Bucket-C: list intent-dependent CANDIDATE fixes for an editor frontend.
         These are surfaced for author review and are NEVER auto-applied by
         --apply-fixes (which only applies the [fix] field). Machine-readable:
         one `CANDIDATE\t<id>\t<label>` line per candidate, followed by one `
         EDIT\t<start>\t<end>\t<replacement>` line per edit. *)
      let src = read_all path in
      (* Escape control chars in a replacement so a newline/tab in the edit text
         (e.g. an inserted `\n\maketitle`) cannot split the one-line EDIT
         record; a frontend un-escapes \n/\t/\r. Backslashes are left literal
         (LaTeX content), so ordinary candidate output is unchanged. *)
      let esc_repl str =
        let b = Buffer.create (String.length str) in
        String.iter
          (fun c ->
            match c with
            | '\n' -> Buffer.add_string b "\\n"
            | '\t' -> Buffer.add_string b "\\t"
            | '\r' -> Buffer.add_string b "\\r"
            | c -> Buffer.add_char b c)
          str;
        Buffer.contents b
      in
      let results = Latex_parse_lib.Validators.run_all_with_class_d src in
      List.iter
        (fun (r : Latex_parse_lib.Validators.result) ->
          match r.candidate_fixes with
          | [] -> ()
          | cands ->
              List.iter
                (fun (c : Latex_parse_lib.Validators.candidate_fix) ->
                  (* R7-3: the CANDIDATE line ALWAYS prints; only the byte
                     offers are screened. docs/CANDIDATE_FIXES.md tells a reader
                     how to apply these offsets, so an offer landing in a
                     protected region corrupts the document exactly as an
                     auto-fix would — only who presses the button differs. A
                     fully-screened candidate degrades to label-only, which that
                     document already defines as a legal output shape: the
                     reviewer still learns the rule fired and where.

                     [src] is the same buffer passed to run_all_with_class_d
                     above, and this arm has no converge loop, so
                     fix_guard.mli's current-buffer requirement holds
                     trivially. *)
                  printf "CANDIDATE\t%s\t%s\n" r.id c.c_label;
                  List.iter
                    (fun (e : Latex_parse_lib.Cst_edit.t) ->
                      printf "  EDIT\t%d\t%d\t%s\n" e.start_offset e.end_offset
                        (esc_repl e.replacement))
                    (Latex_parse_lib.Fix_guard.filter_candidate ~src
                       ~rule_id:r.id c.c_edits))
                cands)
        results;
      exit 0
  | [ _; "--explain"; rule_id ] ->
      (* WS9: policy explanation and rationale links. Print why the rule matters
         and how to remediate it by hand (the ~211 diagnose-only rules cannot be
         auto-fixed). Matched before the two-element file catch-all so the id is
         not read as a file path. *)
      exit (run_explain rule_id)
  | [ _; "--compile-check"; path ] ->
      (* Flagship pre-compile readiness check: run T0–T5 against the real parser
         + validators and print READY / NOT-READY with the failing reasons. Exit
         0 = ready, 1 = not-ready. Matched before the two-element catch-all so
         "--compile-check" is not read as a file path. *)
      let src = read_all path in
      exit (run_compile_check ~fast:true ~path ~src ())
  | [ _; "--compile-check"; "--require-proof"; path ]
  | [ _; "--require-proof"; "--compile-check"; path ]
  | [ _; "--compile-check"; path; "--require-proof" ] ->
      (* ADR-012: the same check, but exit 4 unless the verdict is PROVEN. In
         milestone M0 no verdict is proven, so this always exits 4. *)
      let src = read_all path in
      exit (run_compile_check ~require_proof:true ~fast:true ~path ~src ())
  | [ _; "--strict-boundary"; path ] ->
      let src = read_all path in
      exit (run_strict_boundary ~path ~src)
  | [ _; "--compile-check-full"; path ] ->
      (* Escape hatch (v27.1.59): force the FULL readiness path (every rule,
         then filter) rather than the fast compile-blocking kernel. Used by the
         differential harness to confirm the fast kernel's verdict matches.
         Matched before the two-element catch-all so the flag is not read as a
         file path. *)
      let src = read_all path in
      exit (run_compile_check ~fast:false ~path ~src ())
  | _ :: "--review" :: state_path :: rest -> (
      (* WS9 Stage 2: annotate/filter findings by review state. *)
      match rest with
      | [ path ] -> exit (run_review_file ~state_path ~path)
      | _ ->
          eprintf "Usage: %s --review <statefile.lpreview> <file.tex>\n"
            Sys.argv.(0);
          exit 2)
  | _ :: "--report" :: rest ->
      (* WS9 Stage 2: batch editorial report across one or more files. *)
      exit (run_report ~rest)
  | [ _; "--extensions-registry" ] ->
      (* WS12 Stage 2: list the built-in extension contract registry (the
         project's support policy for well-known LP-Extended packages) with each
         contract's risk, support level, and provided rule-ids / feature tags.
         Matched before the two-element catch-all so the flag is not read as a
         file path. *)
      exit (run_extensions_registry ())
  | [ _; path ] when apply_env_on ->
      let src = read_all path in
      exit
        (run_apply_fixes ~target:(Scoped Scope_default) ~converge:true ~path
           ~src ())
  | [ _; path ] ->
      let src = read_all path in
      let tier, features = resolve_profile ~requested:`Auto ~src in
      print_profile_banner tier features;
      let bp = setup_all ~path ~src ~log_path:None in
      Fun.protect ~finally:cleanup (fun () ->
          if Latex_parse_lib.Build_profile.has_log bp then
            let policy = Latex_parse_lib.Execution_policy.with_build in
            let results =
              Latex_parse_lib.Validators.run_with_policy policy src
            in
            List.iter print_result results
          else
            let scored = Latex_parse_lib.Validators.run_all_scored src in
            List.iter
              (fun (r : Latex_parse_lib.Evidence_scoring.scored_result) ->
                printf "%s\t%s\t%d\t%s\n" r.id
                  (Latex_parse_lib.Validators_common.severity_to_string
                     r.severity)
                  r.count r.message)
              scored)
  | [ _; "--profile"; profile_arg; path ] ->
      let src = read_all path in
      let requested = parse_profile_flag profile_arg in
      let tier, features = resolve_profile ~requested ~src in
      print_profile_banner tier features;
      let bp = setup_all ~path ~src ~log_path:None in
      Fun.protect ~finally:cleanup (fun () ->
          if Latex_parse_lib.Build_profile.has_log bp then
            let policy = Latex_parse_lib.Execution_policy.with_build in
            let results =
              Latex_parse_lib.Validators.run_with_policy policy src
            in
            List.iter print_result results
          else
            let scored = Latex_parse_lib.Validators.run_all_scored src in
            List.iter
              (fun (r : Latex_parse_lib.Evidence_scoring.scored_result) ->
                printf "%s\t%s\t%d\t%s\n" r.id
                  (Latex_parse_lib.Validators_common.severity_to_string
                     r.severity)
                  r.count r.message)
              scored)
  | [ _; "--policy"; policy_path; path ] ->
      let src = read_all path in
      exit (run_with_policy_file ~policy_path ~audit_out:None ~path ~src)
  | [ _; "--policy"; policy_path; "--audit"; audit_path; path ] ->
      let src = read_all path in
      exit
        (run_with_policy_file ~policy_path ~audit_out:(Some audit_path) ~path
           ~src)
  | [ _; "--advisory"; path ] ->
      (* PR #241 (memo §11): hot-path + Class D advisory rules. *)
      let src = read_all path in
      let tier, features = resolve_profile ~requested:`Auto ~src in
      print_profile_banner tier features;
      ignore (setup_all ~path ~src ~log_path:None);
      let policy = Latex_parse_lib.Execution_policy.with_advisory in
      Fun.protect ~finally:cleanup (fun () ->
          let results = Latex_parse_lib.Validators.run_with_policy policy src in
          List.iter print_result results)
  | [ _; "--log"; log_path; path ] ->
      let src = read_all path in
      let tier, features = resolve_profile ~requested:`Auto ~src in
      print_profile_banner tier features;
      ignore (setup_all ~path ~src ~log_path:(Some log_path));
      let policy = Latex_parse_lib.Execution_policy.with_build in
      Fun.protect ~finally:cleanup (fun () ->
          let results = Latex_parse_lib.Validators.run_with_policy policy src in
          List.iter print_result results)
  | [ _; "--layer"; layer; path ] ->
      let src = read_all path in
      ignore (setup_all ~path ~src ~log_path:None);
      let ly = parse_layer layer in
      Fun.protect ~finally:cleanup (fun () ->
          let results, total_ms, timings =
            Latex_parse_lib.Validators.run_all_with_timings_for_layer src ly
          in
          printf "# layer=%s\ttotal_ms=%.3f\n" layer total_ms;
          List.iter (fun (id, ms) -> printf "# %s\t%.3f\n" id ms) timings;
          List.iter print_result results)
  | [ _; "--extensions"; path ] ->
      (* WS12: load extension contracts, print the effective support level plus
         per-extension risk and downgrade. *)
      exit (run_extensions ~strict:false ~path ())
  | [ _; "--extensions"; "--strict"; path ]
  | [ _; "--extensions"; path; "--strict" ]
  | [ _; "--extensions-strict"; path ] ->
      (* WS12: --strict variant — nonzero exit if any extension downgrades the
         effective support below the base guarantee. Accept the flag on either
         side of the path so the documented `--extensions <path> --strict` and
         the `--extensions --strict <path>` forms both work. *)
      exit (run_extensions ~strict:true ~path ())
  | [ _; "--project"; path ] ->
      let graph = Latex_parse_lib.Project_graph.build ~root:path in
      let ps = Latex_parse_lib.Project_state.build graph in
      Latex_parse_lib.Project_context.set ps;
      Fun.protect
        ~finally:(fun () ->
          Latex_parse_lib.Project_context.clear ();
          cleanup ())
        (fun () ->
          (* Run single-file validators on each file *)
          List.iter
            (fun (fs : Latex_parse_lib.Project_state.file_state) ->
              let src = read_all fs.path in
              ignore (setup_all ~path:fs.path ~src ~log_path:None);
              let results = Latex_parse_lib.Validators.run_all src in
              List.iter
                (fun (r : Latex_parse_lib.Validators.result) ->
                  printf "[%s] %s\t%s\t%d\t%s\n"
                    (Filename.basename fs.path)
                    r.id
                    (Latex_parse_lib.Validators.severity_to_string r.severity)
                    r.count r.message)
                results)
            ps.file_states)
  | [ _; "--places"; path ] ->
      (* The plain run, and after each finding one line per place. Without the
         lines that start with two spaces and AT the output is the plain
         run's. *)
      let src = read_all path in
      let tier, features = resolve_profile ~requested:`Auto ~src in
      print_profile_banner tier features;
      let bp = setup_all ~path ~src ~log_path:None in
      let starts = line_starts src in
      Fun.protect ~finally:cleanup (fun () ->
          if Latex_parse_lib.Build_profile.has_log bp then
            let policy = Latex_parse_lib.Execution_policy.with_build in
            let results =
              Latex_parse_lib.Validators.run_with_policy policy src
            in
            List.iter
              (fun (r : Latex_parse_lib.Validators.result) ->
                print_result r;
                print_places ~path ~src ~starts r.places)
              results
          else
            let scored = Latex_parse_lib.Validators.run_all_scored src in
            List.iter
              (fun (r : Latex_parse_lib.Evidence_scoring.scored_result) ->
                printf "%s\t%s\t%d\t%s\n" r.id
                  (Latex_parse_lib.Validators_common.severity_to_string
                     r.severity)
                  r.count r.message;
                print_places ~path ~src ~starts r.places)
              scored)
  | [ _; "--places"; "--advisory"; path ] ->
      (* The advisory run, and after each finding one line per place. *)
      let src = read_all path in
      let tier, features = resolve_profile ~requested:`Auto ~src in
      print_profile_banner tier features;
      ignore (setup_all ~path ~src ~log_path:None);
      let starts = line_starts src in
      let policy = Latex_parse_lib.Execution_policy.with_advisory in
      Fun.protect ~finally:cleanup (fun () ->
          let results = Latex_parse_lib.Validators.run_with_policy policy src in
          List.iter
            (fun (r : Latex_parse_lib.Validators.result) ->
              print_result r;
              print_places ~path ~src ~starts r.places)
            results)
  | _ ->
      eprintf
        "Usage: %s [--apply-fixes | --apply-fixes-all | --apply-fixes-for \
         RULE-ID | --apply-fixes-best-effort | --apply-fixes-best-effort-all | \
         --apply-fixes-best-effort-for RULE-ID] [--profile \
         auto|lp-core|lp-extended|lp-foreign] [--advisory] [--policy \
         <file.lppolicy> [--audit <file>]] [--explain <RULE-ID>] \
         [--list-candidate-fixes <file.tex>] [--review <file.lpreview>] \
         [--report [--json] <file.tex>... | --report [--json] --manifest \
         <list>] [--project <root.tex>] [--layer l0|l1|l2|l3|l4] [--log \
         <file.log>] [--extensions <manifest.json> [--strict]] \
         [--extensions-registry] <file.tex>\n\n\
         [--policy <file.lppolicy> [--audit <file>]] [--review \
         <file.lpreview>] [--report [--json] <file.tex>... | --report [--json] \
         --manifest <list>] [--project <root.tex>] [--layer l0|l1|l2|l3|l4] \
         [--log <file.log>] [--extensions <manifest.json> [--strict]] \
         [--extensions-registry] [--compile-check <file.tex>] <file.tex>\n\n\
         --compile-check <file.tex>  run the T0–T5 pre-compile readiness \
         contract\n\
        \               (real Parser_l2 acceptance + language-profile gate for \
         T0, include-graph\n\
        \               closure for T2, engine/feature compat for T3, .aux \
         semantic coherence\n\
        \               (duplicate labels are advisory only), and \
         compile-blocking DELIM/ENC/PRT Error rules for T5). Prints\n\
        \               READY (exit 0) or NOT-READY with the failing reasons \
         (exit 1). READY is a\n\
        \               HEURISTIC premise check: not a proof, and not sound. \
         It can be wrong in the\n\
        \               dangerous direction (the standing battery \
         corpora/strict_battery: READY on 17\n\
        \               of 22 documents pdflatex rejects; the rate on \
         certified real papers is\n\
        \               generated in docs/v27/PROJECT_STATE.md section 1).\n\
        \               Uses the FAST kernel by default (parse once, run only \
         the 36\n\
        \               compile-blocking rules, of which 12 can actually \
         produce NOT-READY);\n\
        \               use --compile-check-full (or LP_COMPILE_CHECK_FULL=1)\n\
        \               to force the full path for differential validation.\n\
        \               ADR-012: every verdict today is HEURISTIC. A TIER line \
         after the verdict\n\
        \               says so (LIKELY OK / LIKELY FAIL / FOREIGN; nothing is \
         proven yet), followed\n\
        \               by up to three why-not-strict lines with fix-it nudges.\n\
        \               FOREIGN = an LP-Foreign construct anywhere in the \
         closure; the exit code\n\
        \               is unchanged in M0, so FOREIGN with exit 0 means \
         outside every tier.\n\
         --compile-check --require-proof <file.tex>  the same check, but exit \
         4 unless the\n\
        \               verdict is proven (in milestone M0 it always exits 4).\n\
         --strict-boundary <file.tex>  list every construct in the project \
         closure that keeps\n\
        \               it out of the strict tier (diagnostic; exit 0).\n\
         --policy <file.lppolicy>  apply a named house-style profile \
         (enable/disable rule ids,\n\
        \               override severities) and scoped waivers. Waived \
         findings are removed\n\
        \               from output and recorded in an audit trail. With \
         --audit <file> the\n\
        \               audit records are written there; otherwise they follow \
         the findings\n\
        \               in a `# --- waiver audit ---` stdout section. No \
         --policy = unchanged output.\n\
         --explain <RULE-ID>  WS9: print the rule's message, rationale (why it \
         matters),\n\
        \               manual remediation (how to fix it yourself — the ~211 \
         diagnose-only\n\
        \               rules cannot be auto-fixed), and a catalogue doc link. \
         The --policy\n\
        \               output also carries a one-line `# why <id>: ...` \
         explanation per finding.\n\
         --review <file.lpreview> <file.tex>  WS9 Stage 2: annotate findings \
         with their\n\
        \               review state (new/acknowledged/resolved/wontfix) + \
         owner; resolved\n\
        \               findings are hidden and every state assignment is \
         recorded in a\n\
        \               `# --- review audit ---` trail (who/what/why).\n\
         --report [--json] <file.tex>...  WS9 Stage 2: batch editorial report \
         aggregating\n\
        \               finding counts by rule / severity / file across the \
         given files (or\n\
        \               --manifest <list>); TSV by default, JSON with --json.\n\
         [--project <root.tex>] [--layer l0|l1|l2|l3|l4] [--log <file.log>] \
         --extensions MANIFEST  WS12: load the extension contract manifest and \
         print the\n\
        \               effective support level plus per-extension risk and \
         downgrade.\n\
        \               An extension classified foreign/unsafe downgrades the \
         guarantee\n\
        \               and can never upgrade it; an extension claiming a \
         support level\n\
        \               stronger than its risk allows is REJECTED (nonzero \
         exit). With\n\
        \               --strict, exits nonzero if the effective support drops \
         below the\n\
        \               base guarantee.\n\
         --apply-fixes  run validators, apply the fix edits of the ALLOW-LIST\n\
        \               only (Fix_policy.default_allowlist: rules whose fixes \
         passed the\n\
        \               OPEN-112 meaning review on real papers, enforced by \
         check_fix_allowlist), and emit the\n\
        \               modified source to stdout. Every other rule's fix is \
         explicit opt-in:\n\
        \               use --apply-fixes-for RULE-ID for one rule. \
         LP_FIX_ONLY=A,B replaces the\n\
        \               allow-list with an explicit set; LP_FIX_EXCLUDE=A,B \
         subtracts from it.\n\
        \               Iterates to a fixpoint (P1a) so\n\
        \               cross-rule cascades resolve in one run; cycle-safe. \
         Each pass\n\
        \               applies the maximal NON-CONFLICTING subset \
         (deterministic\n\
        \               best-effort, rule-order priority), so overlapping \
         fixes from\n\
        \               different rules never abort the document (v27.1.2). \
         L0_APPLY_FIXES=1\n\
        \               is equivalent when no other flag is given.\n\
         --apply-fixes-all  NOT RECOMMENDED. Same as --apply-fixes but applies \
         EVERY rule's\n\
        \               fix, as --apply-fixes did before the allow-list. \
         Measured on real compiling\n\
        \               arXiv papers it breaks the build of roughly 10-12%% of \
         them and silently\n\
        \               changes the mathematics of some that still compile \
         (OPEN-110).\n\
         --apply-fixes-for RULE-ID  the per-rule OPT-IN: applies only the \
         fixes of\n\
        \               RULE-ID, whether or not it is on the allow-list (one \
         pass, strict; a single\n\
        \               rule's edits must not self-overlap). Useful for \
         incremental adoption (v26.3).\n\
         --apply-fixes-best-effort  v26.4: applies the maximal non-conflicting \
         subset of the\n\
        \               allow-listed fixes in one pass via \
         Cst_edit.apply_best_effort. Reports the\n\
        \               skipped subset to stderr. Exit 0 even when some edits \
         were skipped (the\n\
        \               partial-fix output is the contract).\n\
         --apply-fixes-best-effort-all  NOT RECOMMENDED. Same as \
         --apply-fixes-best-effort\n\
        \               over EVERY rule's fix (see --apply-fixes-all).\n\
         --apply-fixes-best-effort-for RULE-ID  same as \
         --apply-fixes-best-effort, for the\n\
        \               single opted-in rule RULE-ID (v26.4).\n"
        Sys.argv.(0);
      exit 2
