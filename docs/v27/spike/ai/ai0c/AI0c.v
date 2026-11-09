(* AI-0c part 1 (OPEN-129): the Coq STATEMENTS of the multi-pass and output-routine
   treatment, as row AI-0c of AI-scoping.md §8.2 lists them (spike/v27165-ai-scoping,
   b3828c3b): `decide` with the protocol's retry loop and per-pass start states (§2.3),
   `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
   output-routine summaries keyed by read set (§2.4, §3.3), over the types of Interp.v
   (h2/coq at f4f50725), with `step*` as a parameter.

   VERSION 5. Reviews 1 and 2 found versions 1 and 2 MISLEADING: each built, in Coq, a
   kernel that met every obligation and answered READY on a job that fails. Version 3
   closed both routes, and review 3 PROVED its composition (Proofs.v, ported here). Review
   3 also found that version 3 could not state the scoping's own holes (\emph's #1, a
   macro's second argument, an argument scanned before the page builder runs), that its
   stack coherence forced AI-7's step to be atomic over pdfTeX's multi-statement stack
   windows, and that its PASS and KILL did not discriminate; version 4 answered that.
   Review 4 found no wrong verdict in version 4; version 5 answers its corrections: a KILL
   that fired without layout being the obstacle, an observer equivalence that could hide
   a boundary, traces that were not LaTeX's, a gate that a module name could fool, and
   protocol tests that three wrong loops passed (NOTE.md §2). Here:
   (i) the world owns the job; (ii) a hole is the j-th push, after the current
   configuration, of a parameter level holding argument i's tokens, and it lasts until
   the first pop at its depth; (iii) the fold resumes a hole exactly there, by an observer
   that must report every pop at an open hole's depth; (iv) AI-7's stack events agree with
   the stack's HEIGHT on every reachable step; (v) segments stop at every open hole's pop
   and at the page builder's entry; (vi) a TREATMENT, what AI-0c's PASS (3) and KILL
   quantify over, is a kernel whose meaning cannot see past §3.1's observers, and the
   KILL fires only where a kernel that sees everything does decide the document.

   STATEMENTS ONLY. Every statement is a Definition of a Prop, so nothing here can be
   mistaken for proved. The only proof terms are the tests of §11. The theorems of §10 are
   proved from the Obligations in Proofs.v, a separate file; Holes.v shows that the
   scoping's holes can be stated; Toy.v that the Obligations hold together.

   PARAMETERS, in records: [Engine] (the translated program), [World] (a document's job),
   [Observation] (what the oracle reads), [Layout] (readers of TeX's data structures from a
   PS state), [Resumable] (AI-7's `step*` and the control events it must expose), [Kernel]
   (the static kernel and the meaning it claims). [Obligations] are what the theorems rest
   on; some of their conjuncts only decide which summaries are ADMISSIBLE and are marked
   so (exactness comes from the run semantics alone). [DesignRequirements] are whole
   properties the theorems do not need (each says why it is there). NOTE.md maps every
   definition to AI-scoping.md, lists what is trusted (§5), and records the report's gaps. *)

From Coq Require Import ZArith List Bool PArray.
From PS Require Import Syntax Values Interp.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================== §0 engine *)

(* Main.v's `run` is `callp procs_array nglobals ext fuel P_mainbody [] (initial_state x)`. *)
Record Engine : Type := mkEngine {
  e_procs : array proc;
  e_strings_base : Z;
  e_ext : (Z -> list cell -> state -> eres) -> Z -> list xarg -> state -> eres;
  e_main : Z;                         (* P_mainbody *)
  e_init : io -> state;               (* Main.initial_state *)
  e_rev : list Z }.                   (* the pdfTeX source revision it was translated from *)

Definition job (E : Engine) (fuel : nat) (x : io) : eres :=
  callp (e_procs E) (e_strings_base E) (e_ext E) fuel (e_main E) [] (e_init E x).

Fixpoint stuck_is_fuel (s : stuck) : bool :=
  match s with StFuel => true | StIn _ s' => stuck_is_fuel s' | _ => false end.

Definition out_of_fuel (r : eres) : bool :=
  match r with EStk s _ => stuck_is_fuel s | _ => false end.

(* §2.1: "Protocol must be stated with ∃ fuel, with a fuel-monotonicity lemma". *)
Definition fuel_monotone_stmt (E : Engine) : Prop :=
  forall x f1 f2, (f1 <= f2)%nat -> out_of_fuel (job E f1 x) = false ->
    job E f2 x = job E f1 x.

(* ======================================================================== §1 the world *)

Definition fsnap : Type := list (list Z * list Z).   (* io_fs: name, contents *)

Record Doc : Type := mkDoc { d_files : fsnap; d_main : list Z }.

(* The world fixes what a job IS; the kernel never chooses it (review 1, H1). World and
   Observation are DEFINITIONS the verdict trusts: only FaithfulEngine connects them to
   the oracle (NOTE.md §5). *)
Record World : Type := mkWorld {
  (* the job's io: argv `-interaction=nonstopmode -halt-on-error main`, the oracle's
     environment, the installation's kpathsea tables, io_fs = the installation's tree
     with the document's directory *)
  w_doc_io : Doc -> io;
  (* the io of a pass that starts from file system fs: it re-derives everything the C
     boundary computes from the files. On f4f50725 `io_kpsefind` is a per-run table (a
     lookup of job.aux is NULL on pass 1 and ./job.aux on pass 2), so replacing io_fs
     alone is wrong; on spike/v27165-boundary the lookups search io_fs (review 1, M1) *)
  w_next_pass : io -> fsnap -> io;
  (* the files the oracle removes before EVERY pass, pass 1 included:
     <job>.pdf, .log, .fls, .fmt (`_oracle.run_pdflatex`, C-95; review 2, F-6) *)
  w_clear : Doc -> fsnap -> fsnap;
  w_tree_digest : io -> list Z }.

(* Every pass, pass 1 included, starts from the files with the job's outputs cleared. *)
Definition pass_io (W : World) (d : Doc) (fs : fsnap) : io :=
  w_next_pass W (w_doc_io W d) (w_clear W d fs).

Record ErrInfo : Type := mkErr {
  er_msg : list Z;                    (* the bytes print_err printed *)
  er_context : list (list Z);         (* show_context's lines *)
  er_line : option Z }.               (* the l.N it printed, if any *)

Record Observation : Type := mkObs {
  ob_pdf : state -> bool;             (* OracleRun.pdf: "Output written on" (C-99) *)
  ob_err : state -> option ErrInfo;   (* the first error, from the pass's log *)
  ob_files : state -> fsnap }.        (* the file system after the pass, every file it
                                         wrote included (a direct exit through
                                         pdftex_fail as well as do_final_end) *)

(* The oracle GRADES only (rc, PDF written): `OracleRun.compiles` is `rc == 0 and pdf`,
   and `_oracle.py` l.2295-2302 calls the first-error text "A DIAGNOSTIC, NOT EVIDENCE".
   The cause rides beside the verdict (review 1, M2). *)
Inductive Verdict : Type := VCompiles | VFails (rc : Z) (pdf : bool).

Definition verdict_of (rc : Z) (pdf : bool) : Verdict :=
  if (rc =? 0) && pdf then VCompiles else VFails rc pdf.

Definition max_passes : nat := 3.     (* _oracle.MAX_PASSES *)

Inductive PassOut (St : Type) : Type := PO (rc : Z) (pdf : bool) (err : option ErrInfo) (next : St).
Arguments PO {St} rc pdf err next.

(* _oracle.run_to_fixpoint (origin/main 15c59737, scripts/tools/_oracle.py l.1673-1699),
   as a relation over a pass relation [P]: up to 3 passes, stopping at the first rc 0; if
   none had rc 0 the verdict is the 3rd pass's (rc, pdf); otherwise ONE confirming pass,
   whose (rc, pdf) is the verdict. The last pass's first error rides beside. [k] counts
   the passes already run. The oracle's per-pass timeout is its caller's parameter (300 s
   in regrade_sample) and has no model counterpart. *)
Inductive LoopRel {St : Type} (P : St -> PassOut St -> Prop)
  : nat -> St -> Verdict -> option ErrInfo -> Prop :=
| lr_fail_last : forall k s rc pdf err s',
    P s (PO rc pdf err s') -> rc <> 0 -> S k = max_passes ->
    LoopRel P k s (VFails rc pdf) err
| lr_retry : forall k s rc pdf err s' v e,
    P s (PO rc pdf err s') -> rc <> 0 -> (S k < max_passes)%nat ->
    LoopRel P (S k) s' v e -> LoopRel P k s v e
| lr_confirm : forall k s pdf err s' rc2 pdf2 err2 s'',
    P s (PO 0 pdf err s') -> P s' (PO rc2 pdf2 err2 s'') ->
    LoopRel P k s (verdict_of rc2 pdf2) err2.

(* One pass of document d from files fs: the job HALTS (web2c's do_final_end exits 1 if
   history is error_message_issued or worse, else 0, tex.ch l.858-865; pdfTeX's
   pdftex_fail exits directly; both are EHalt here). The process has other exits
   (texmfmp.c's buffer and pool overflows, a failed format dump, kpathsea's FATAL); the
   model makes the ones it reaches Stuck (review 4, FA-5). A run that is Stuck, out of
   fuel at every fuel, or returns without halting has no outcome. *)
Definition Pass (E : Engine) (O : Observation) (W : World) (d : Doc) (fs : fsnap)
    (r : PassOut fsnap) : Prop :=
  exists fuel code st, job E fuel (pass_io W d fs) = EHalt code st /\
    r = PO code (ob_pdf O st) (ob_err O st) (ob_files O st).

(* Pass 1 starts from the document's job's own files: a stale .aux in the document's
   directory is read (F22: the scoping's `aux#_empty` is not the oracle's pass 1). *)
Definition Protocol (E : Engine) (O : Observation) (W : World) (d : Doc)
    (v : Verdict) (err : option ErrInfo) : Prop :=
  LoopRel (Pass E O W d) 0 (io_fs (w_doc_io W d)) v err.

Definition protocol_functional_stmt (E : Engine) (O : Observation) (W : World) : Prop :=
  forall d v1 e1 v2 e2, Protocol E O W d v1 e1 -> Protocol E O W d v2 e2 -> v1 = v2 /\ e1 = e2.

(* The real pdflatex under the oracle; it may also time out or refuse a nondeterministic
   run (C-196, on the oracle-measure-clock branch; origin/main refuses through
   OracleError, C-99). *)
Inductive OracleOut : Type := OVerdict (v : Verdict) | OTimeout | ORefused.

(* How the work root's FILE SYSTEM resolves names. The model's file-system operations
   compare names byte for byte (e.g. the output-name check, Boundary.v l.386-395). Name
   LOOKUP is a separate layer: kpathsea retries an exact miss case-insensitively
   (texmf_casefold_search = 1 in the pinned texmf.cnf; pathsearch.c), which is engine
   behaviour, modelled in Kpse.v on spike/v27165-boundary; on f4f50725 kpse_find_file is
   the measured table io_kpsefind and TeX input files are not opened at all. The oracle's
   container work root on the Mac folds case and Unicode normalisation in the file system
   itself (_oracle.py l.906-921, measured there); CI's Linux root is asserted
   case-sensitive there, not measured (review 4, FA-4). *)
Record FsSem : Type := mkFsSem { fs_case_fold : bool; fs_normalise : bool }.
Definition fs_exact : FsSem := mkFsSem false false.

(* Owner ruling of 2026-11-07, item 5: a verdict names its installation: the pdfTeX
   revision, the architecture's char signedness, the tree's digest, and the work root's
   file-system semantics, which must be the model's. These are LABELS: [Installed]
   compares them with the engine's revision, the world's io and digest, and fs_exact, and
   nothing else reads [inst_fs]. That an oracle's runs were made on the installation it is
   indexed by (§10's corollaries) is a trusted binding (NOTE.md §5; review 4, M4-3). *)
Record Installation : Type := mkInst {
  inst_rev : list Z; inst_char_signed : bool; inst_tree : list Z; inst_fs : FsSem }.

Definition Installed (E : Engine) (W : World) (inst : Installation) (d : Doc) : Prop :=
  e_rev E = inst_rev inst /\
  io_char_signed (w_doc_io W d) = inst_char_signed inst /\
  w_tree_digest W (w_doc_io W d) = inst_tree inst /\
  inst_fs inst = fs_exact.

(* ADR-015's one premise about the world: wherever the model has a verdict, the oracle
   has no other one. Stuck models, timeouts and refusals do not falsify it; an oracle
   that only ever times out satisfies it, so the corollary claims nothing about such
   runs (F12). *)
Definition FaithfulEngine (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle : Doc -> OracleOut -> Prop) : Prop :=
  forall d, Installed E W inst d ->
    forall v e, Protocol E O W d v e ->
      (oracle d (OVerdict v) \/ oracle d OTimeout \/ oracle d ORefused) /\
      (forall v', oracle d (OVerdict v') -> v' = v).

(* The cause: the real log's first error (as the oracle's extractor reads it) is the
   model's. Needed only to call a reported cause the real one. *)
Definition FaithfulCause (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle_cause : Doc -> option ErrInfo -> Prop) : Prop :=
  forall d, Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall e', oracle_cause d e' -> e' = e.

(* What §10's corollaries USE of those premises: on the one document d, the oracle has no
   verdict (cause) other than the model's. FaithfulEngine (FaithfulCause) gives it for
   every installed document (Proofs.v), so stating the corollaries with it makes them
   stronger (review 4, M4-5). *)
Definition OracleAgreesAt (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle : Doc -> OracleOut -> Prop) (d : Doc) : Prop :=
  Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall v', oracle d (OVerdict v') -> v' = v.

Definition CauseAgreesAt (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle_cause : Doc -> option ErrInfo -> Prop) (d : Doc) : Prop :=
  Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall e', oracle_cause d e' -> e' = e.

(* ======================================================================== §2 layout *)

(* tex.web's token_type codes (pdftex.web l.7948-7954) and history codes (l.1936-1939). *)
Definition tt_parameter : Z := 0.
Definition tt_backed_up : Z := 3.
Definition tt_output_text : Z := 6.
Definition warning_issued : Z := 1.

Inductive LevelView : Type :=
| LvTerminal                                  (* level 0: the terminal / first line *)
| LvFile (name line col scan : Z)             (* name field, line, loc - start, state_field *)
| LvToks (ttype startp : Z) (rest : list Z).  (* token_type, start pointer, unread tokens *)

(* A token as the kernel sees it: a character with its category, or a control sequence
   BY NAME (a concrete cs token is a hash address, AI-2). *)
Inductive ktok : Type := KChar (cat chr : Z) | KCs (name : list Z).

Record Layout : Type := mkLayout {
  l_stack : state -> option (list LevelView);  (* top first; None if unreadable *)
  l_tok : state -> Z -> option ktok;
  l_toklist : state -> Z -> option (list Z);   (* the token list at a mem pointer *)
  l_cat : state -> Z -> option Z;              (* \catcode of byte b *)
  l_endlinechar : state -> option Z;
  l_history : state -> option Z;
  l_caps : list (Z * Z) }.                     (* capacity globals and their limits *)

Fixpoint decode (L : Layout) (st : state) (ts : list Z) : option (list ktok) :=
  match ts with
  | [] => Some []
  | t :: ts' =>
    match l_tok L st t, decode L st ts' with
    | Some k, Some ks => Some (k :: ks)
    | _, _ => None
    end
  end.

Definition cap_val (st : state) (g : Z) : option Z :=
  match cell_at st g 0 with Some (KInt z) => Some z | _ => None end.

(* ======================================================================== §3 step* *)

Inductive StepRes (C : Type) : Type :=
| SNext (c : C)
| SHalted (code : Z) (st : state)
| SStuck (s : stuck) (st : state).
Arguments SNext {C} c.
Arguments SHalted {C} code st.
Arguments SStuck {C} s st.

(* The input-stack event of the step that PRODUCED a configuration: a level pushed or
   popped, with [depth] = the number of levels below it. *)
Inductive LevelEvent : Type :=
| EvPush (lv : LevelView) (depth : nat)
| EvPop (lv : LevelView) (depth : nat).

(* The report's `step*` (§2.1), the subject of AI-7, with the control events the kernel
   needs. A configuration may hold control state outside the PS store (AI-7's KILL (c)).
   [dispatch], [lev], [scan] and [pb] are AI-7's to define against the program text.
   [lev_coherent_stmt] (§9) ties [lev]'s depths to the stack's height; [lev]'s level
   labels, [dispatch], [scan], [pb], and R's step and store between a job's start and its
   outcome are TRUSTED for what the side claims mean (a hole is this argument's level,
   the table is the scanner's, the page builder is its own segment). The verdict trusts
   none of them: §10's theorems are proved for every Layout and Resumable that meet the
   Obligations (NOTE.md §5). At statement granularity a push is push_input's
   incr(input_ptr), after which cur_input still holds the old top until begin_token_list
   sets state, start and token_type (pdftex.web l.8206, l.8223): [lev]'s label for it
   comes from begin_token_list's arguments, not from the stack (review 4, FA-8). *)
Record Resumable : Type := mkRes {
  conf : Type;
  store : conf -> state;
  start : io -> conf;
  step : conf -> StepRes conf;
  (* main_control's dispatch points (pdftex.web l.28752-28753): Some None at big_switch;
     Some (Some (cmd, chr, cs)) at reswitch with that token fetched *)
  dispatch : conf -> option (option (Z * Z * Z));
  lev : conf -> option LevelEvent;
  (* the step that produced c finished scanning one macro argument: macro_call stored
     the pointer p to its token list ts in pstack (pdftex.web l.9391-9542, "Tidy up the
     parameter just scanned"; later copied into param_stack, l.9362-9369) *)
  scan : conf -> option (Z * list Z);
  (* Some true: at build_page's entry; Some false: just returned from it *)
  pb : conf -> option bool }.

Section Runs.
Variable R : Resumable.

(* c' is reached from c in zero or more steps. *)
Inductive Reach : conf R -> conf R -> Prop :=
| reach_refl : forall c, Reach c c
| reach_step : forall c c1 c', step R c = SNext c1 -> Reach c1 c' -> Reach c c'.

(* c' is the first configuration after c (at least one step) where P holds; Q holds at c
   and at every configuration strictly between. *)
Inductive Until (P Q : conf R -> Prop) : conf R -> conf R -> Prop :=
| until_one : forall c c1, Q c -> step R c = SNext c1 -> P c1 -> Until P Q c c1
| until_more : forall c c1 c', Q c -> step R c = SNext c1 -> ~ P c1 ->
    Until P Q c1 c' -> Until P Q c c'.

(* c' is the n-th configuration after c (from 0) where P holds; Q holds at every
   configuration STRICTLY between c and c' (not at c: a segment may start where its own
   end condition holds, e.g. at the page builder's entry; review 3, PORT-L1). *)
Inductive NthAfter (P Q : conf R -> Prop) : nat -> conf R -> conf R -> Prop :=
| nth_here : forall c c1, step R c = SNext c1 -> P c1 -> NthAfter P Q 0 c c1
| nth_skip : forall n c c1 c', step R c = SNext c1 -> ~ P c1 -> Q c1 ->
    NthAfter P Q n c1 c' -> NthAfter P Q n c c'
| nth_count : forall n c c1 c', step R c = SNext c1 -> P c1 -> Q c1 ->
    NthAfter P Q n c1 c' -> NthAfter P Q (S n) c c'.

Inductive HaltsBefore (P Q : conf R -> Prop) : conf R -> Z -> state -> Prop :=
| hb_now : forall c code st, Q c -> step R c = SHalted code st -> HaltsBefore P Q c code st
| hb_more : forall c c1 code st, Q c -> step R c = SNext c1 -> ~ P c1 ->
    HaltsBefore P Q c1 code st -> HaltsBefore P Q c code st.

Inductive StuckFrom : conf R -> stuck -> state -> Prop :=
| sf_now : forall c s st, step R c = SStuck s st -> StuckFrom c s st
| sf_more : forall c c1 s st, step R c = SNext c1 -> StuckFrom c1 s st -> StuckFrom c s st.

End Runs.

(* AI-7's step* agrees with the engine at the start and on the outcome. It says nothing
   about the configurations in between: that they are pdfTeX's program points is AI-7's
   construction and is trusted for the side claims' meaning (review 3, M4; NOTE.md §5). *)
Definition ai7_agrees_stmt (E : Engine) (R : Resumable) : Prop :=
  forall x,
    store R (start R x) = e_init E x /\
    (forall code st,
       (exists fuel, job E fuel x = EHalt code st) <->
       HaltsBefore R (fun _ => False) (fun _ => True) (start R x) code st) /\
    (forall s st,
       (exists fuel, job E fuel x = EStk s st /\ stuck_is_fuel s = false) <->
       StuckFrom R (start R x) s st).

(* ======================================================================== §4 boundaries *)

Section Boundaries.
Variables (L : Layout) (R : Resumable).

(* Bnd(s, p, τ) of §2.1: at a dispatch point, the main file's level at (line, col) over
   the terminal level, with backed-up token lists τ on top (F4: position is (line, col);
   input_ln strips trailing spaces and next_line's file branch appends \endlinechar,
   pdftex.web l.8862-8863). *)
Definition Bnd (c : conf R) (main line col scan : Z) (tau : list (Z * list Z))
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  l_stack L (store R c) =
    Some (map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau
          ++ [LvFile main line col scan; LvTerminal]).

(* BndTok(s, ℓ, k) of §2.1: at a dispatch point, the top of the input stack is a
   token-list level of type [ty] with [rest] unread, over [depth] levels. This is where a
   kernel is meant to cut inside a hole; nothing requires it (AtBoundary also admits
   every stack and page-builder event). *)
Definition BndTok (c : conf R) (ty startp : Z) (rest : list Z) (depth : nat)
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  exists below, l_stack L (store R c) = Some (LvToks ty startp rest :: below) /\
                List.length below = depth.

Definition AtBoundary (c : conf R) : Prop :=
  (exists m l co s t p, Bnd c m l co s t p) \/ (exists ty sp r d p, BndTok c ty sp r d p) \/
  (exists e, lev R c = Some e) \/ (exists b, pb R c = Some b).

Definition hist_ok (c : conf R) : Prop :=
  exists h, l_history L (store R c) = Some h /\ h <= warning_issued.

(* The page builder is entered: from here to its return is a segment of its own
   (build_page and fire_up; review 2, F-3). *)
Definition PageStart (c : conf R) : Prop := pb R c = Some true.
Definition PageEnd (c : conf R) : Prop := pb R c = Some false.

(* The level at depth d is popped. With the stack's height coherent (§9), the first such
   pop after a push at depth d is that level's own pop, whatever [lev] calls the level;
   one step may hide a matched pop and push (review 3, F3), which only lengthens what a
   hole spans. *)
Definition HoleEnd (d : nat) (c : conf R) : Prop :=
  exists lv, lev R c = Some (EvPop lv d).

End Boundaries.

(* ======================================================================== §5 tokens, Copy *)

(* The tokenization-time environment of §2.1: what get_next reads besides the bytes.
   §2.1 also lists the scanner's state; the state that shapes an argument's first token
   is the one at the scan's START, which no event marks, so it is not stated (review 3,
   F7). *)
Record TokEnv : Type := mkTokEnv {
  te_cat : list Z;                    (* \catcode of bytes 0..255 *)
  te_endlinechar : Z }.

(* An argument as the kernel cut it: its tokens, the environment the kernel derived them
   under, and where the engine scans it: [Some n], the n-th argument scan (from 0) after
   the segment's start; [None], scanned before this segment began (by a command whose
   execution a page-builder segment or a hole's pop interrupted; review 3, F2). A hole
   ties to its argument by these tokens (§9), not by the scan. *)
Record Arg : Type := mkArg { arg_toks : list ktok; arg_env : TokEnv; arg_scan : option nat }.

(* Copy(Arg i, C_i) of §2.2, as a template. A copy made through \protected@write holds
   the \edef-expansion of the argument, with protected and unexpandable tokens kept (for
   \label, \thepage stays a token); a [CArgCopy] piece is valid only where guards make
   the argument's expansion equal its tokens (F17). *)
Inductive CTok : Type := CLit (t : ktok) | CArgCopy (a : Arg).
Definition CopyVal : Type := list CTok.

Fixpoint flatten (cv : CopyVal) : list ktok :=
  match cv with
  | [] => []
  | CLit t :: cv' => t :: flatten cv'
  | CArgCopy a :: cv' => arg_toks a ++ flatten cv'
  end.

(* ======================================================================== §6 read sets *)

(* The observation set of §4.1 (the scoping's M3): every cell read through cell_at, plus
   hp, fp, fsp, every block size consulted, and every field of the I/O record consulted. *)
Inductive iofield : Type :=
| FOut | FStdin | FArgv | FCharSigned | FFiles | FNextHandle | FFs | FEnv | FKpse
| FKpsefind | FIn | FGz | FClock | FCstate.

Inductive obsloc : Type :=
| OCell (b o : Z) | OHp | OFp | OFsp | OBsize (b : Z) | OIo (f : iofield).

Definition io_agree (f : iofield) (x y : io) : Prop :=
  match f with
  | FOut => io_out x = io_out y
  | FStdin => io_stdin x = io_stdin y
  | FArgv => io_argv x = io_argv y
  | FCharSigned => io_char_signed x = io_char_signed y
  | FFiles => io_files x = io_files y
  | FNextHandle => io_next_handle x = io_next_handle y
  | FFs => io_fs x = io_fs y
  | FEnv => io_env x = io_env y
  | FKpse => io_kpse x = io_kpse y
  | FKpsefind => io_kpsefind x = io_kpsefind y
  | FIn => io_in x = io_in y
  | FGz => io_gz x = io_gz y
  | FClock => io_clock x = io_clock y
  | FCstate => io_cstate x = io_cstate y
  end.

(* Two states agree at a location: the meaning of a read-set location. *)
Definition obs_agree (l : obsloc) (s1 s2 : state) : Prop :=
  match l with
  | OCell b o => cell_at s1 b o = cell_at s2 b o
  | OHp => hp s1 = hp s2
  | OFp => fp s1 = fp s2
  | OFsp => fsp s1 = fsp s2
  | OBsize b => bsize (hget s1 b) = bsize (hget s2 b)
  | OIo f => io_agree f (st_io s1) (st_io s2)
  end.

Record Key (SK AV : Type) : Type := mkKey { key_kind : SK; key_reads : list (obsloc * AV) }.
Arguments mkKey {SK AV}.
Arguments key_kind {SK AV}.
Arguments key_reads {SK AV}.

(* ======================================================================== §7 summaries *)

Definition Delta : Type := list (Z * (Z * Z)).   (* capacity global, (peak, end) increment *)

(* R of §2.2, RELATIVE to the use-site state (review 1, H4):
   - [Post w d]: the segment runs to its end; the state there is the use-site state with
     the abstract write set w applied; d gives the capacity increments FROM the use-site
     state, so they may grow with the arguments' sizes (§2.2: "affine in the argument's
     size"; review 3, F10);
   - [Ends rc pdf err w]: the job halts inside the segment, and the pass's abstract files
     are the use-site state's with w applied (earlier \immediate\writes kept, F8);
   - [Hole i j w_h k]: the j-th time from here that the engine pushes a parameter level
     holding argument i's tokens, in the state the use-site state becomes under w_h; k
     gives the rest of the segment from the state where that level is popped. *)
Inductive Res (Wr A : Type) : Type :=
| Post (w : Wr) (d : A -> Delta)
| Ends (rc : Z) (pdf : bool) (err : option ErrInfo) (w : Wr)
| Hole (i j : nat) (w_h : Wr) (k : A -> Res Wr A).
Arguments Post {Wr A} w d.
Arguments Ends {Wr A} rc pdf err w.
Arguments Hole {Wr A} i j w_h k.

Record Seg (SK : Type) : Type := mkSeg { sg_kind : SK; sg_args : list Arg }.
Arguments mkSeg {SK}.
Arguments sg_kind {SK}.
Arguments sg_args {SK}.

Definition Summary (G Wr A : Type) : Type := list (G * Res Wr A).
Definition K_cases : nat := 64.

Inductive CutRes (SK : Type) : Type :=
| CutSeg (u : Seg SK) | CutBodyEnd | CutStuck.
Arguments CutSeg {SK} u.
Arguments CutBodyEnd {SK}.
Arguments CutStuck {SK}.

(* ======================================================================== §8 the kernel *)

Record Kernel (L : Layout) (R : Resumable) : Type := mkKernel {
  kA : Type; kF : Type; kWr : Type; kSK : Type; kG : Type; kAV : Type;
  kCfg : Type; kBody : Type; kCopyId : Type;
  (* computable side *)
  k_parse : Doc -> option (kCfg * kBody);         (* None: outside the tier *)
  k_init_files : kCfg -> kF;
  k_a0 : kCfg -> kF -> option kA;
  k_apply : kA -> kWr -> kA;
  k_files : kA -> kF;
  k_cut : kBody -> kA -> CutRes kSK;
  k_cache : list (Key kSK kAV * Summary kG kWr kA);
  k_key_agrees : kA -> Key kSK kAV -> bool;
  k_sk_eqb : kSK -> kSK -> bool;
  k_geval : kG -> kA -> Seg kSK -> option bool;
  k_cap_ok : kA -> Delta -> bool;
  k_depth : kA -> nat;                            (* levels below the input stack's top *)
  k_open : kA -> list nat;                        (* depths of the open holes, innermost first *)
  k_popped : kA -> option nat;                    (* the level at this depth was just popped *)
  k_copies : kA -> list (kCopyId * CopyVal);
  k_fuel : nat;
  (* meaning side *)
  k_gamma : kA -> conf R -> Prop;
  k_gamma_files : kF -> fsnap -> Prop;
  k_av_gamma : kAV -> obsloc -> state -> Prop;
  k_gmean : kG -> conf R -> Seg kSK -> Prop;
  k_occurs : kBody -> Seg kSK -> conf R -> Prop;
  k_segend : kBody -> Seg kSK -> conf R -> conf R -> Prop;
  k_body_start : kCfg -> kBody -> conf R -> Prop;
  k_inst : kCfg -> Installation;
  k_copy_ptr : conf R -> kCopyId -> option Z }.

Arguments kA {L R} k.          Arguments kF {L R} k.          Arguments kWr {L R} k.
Arguments kSK {L R} k.         Arguments kG {L R} k.          Arguments kAV {L R} k.
Arguments kCfg {L R} k.        Arguments kBody {L R} k.       Arguments kCopyId {L R} k.
Arguments k_parse {L R} k _.           Arguments k_init_files {L R} k _.
Arguments k_a0 {L R} k _ _.            Arguments k_apply {L R} k _ _.
Arguments k_files {L R} k _.           Arguments k_cut {L R} k _ _.
Arguments k_cache {L R} k.             Arguments k_key_agrees {L R} k _ _.
Arguments k_sk_eqb {L R} k _ _.        Arguments k_geval {L R} k _ _ _.
Arguments k_cap_ok {L R} k _ _.        Arguments k_depth {L R} k _.
Arguments k_open {L R} k _.            Arguments k_popped {L R} k _.
Arguments k_copies {L R} k _.          Arguments k_fuel {L R} k.
Arguments k_gamma {L R} k _ _.         Arguments k_gamma_files {L R} k _ _.
Arguments k_av_gamma {L R} k _ _ _.    Arguments k_gmean {L R} k _ _ _.
Arguments k_occurs {L R} k _ _ _.      Arguments k_segend {L R} k _ _ _ _.
Arguments k_body_start {L R} k _ _ _.  Arguments k_inst {L R} k _.
Arguments k_copy_ptr {L R} k _ _.

Inductive Why : Type :=
| WFuel | WCut | WNoEnd | WHole | WNoSummary | WTooManyCases | WNoCase | WUndecided
| WCapacity | WPreamble | WParse.

Inductive PassRes (F : Type) : Type :=
| POutside (w : Why)
| PEnded (rc : Z) (pdf : bool) (err : option ErrInfo) (files : F).
Arguments POutside {F} w.
Arguments PEnded {F} rc pdf err files.

Inductive KVerdict : Type :=
| KReady | KNotReady (rc : Z) (pdf : bool) (err : option ErrInfo) | KOutside (w : Why).

Definition kverdict_of (rc : Z) (pdf : bool) (err : option ErrInfo) : KVerdict :=
  if (rc =? 0) && pdf then KReady else KNotReady rc pdf err.

(* The protocol's loop over an abstract pass, case for case as run_to_fixpoint. *)
Fixpoint retry {Fx : Type} (pass : Fx -> PassRes Fx) (left : nat) (f : Fx) : KVerdict :=
  match left with
  | O => KOutside WFuel
  | S left' =>
    match pass f with
    | POutside w => KOutside w
    | PEnded rc pdf err f' =>
      if rc =? 0 then
        match pass f' with
        | POutside w => KOutside w
        | PEnded rc2 pdf2 err2 _ => kverdict_of rc2 pdf2 err2
        end
      else
        match left' with
        | O => KNotReady rc pdf err
        | S _ => retry pass left' f'
        end
    end
  end.

Definition protocol_loop {Fx : Type} (pass : Fx -> PassRes Fx) (f0 : Fx) : KVerdict :=
  retry pass max_passes f0.

Fixpoint nat_list_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Nat.eqb x y && nat_list_eqb xs' ys'
  | _, _ => false
  end.

Section Fold.
Variables (L : Layout) (R : Resumable) (K : Kernel L R).

Definition lookup (sk : kSK K) (a : kA K) : option (Summary (kG K) (kWr K) (kA K)) :=
  match find (fun e => k_sk_eqb K (key_kind (fst e)) sk && k_key_agrees K a (fst e))
             (k_cache K) with
  | Some e => Some (snd e)
  | None => None
  end.

Inductive Sel (X : Type) : Type := SelOk (x : X) | SelNone | SelUndecided.
Arguments SelOk {X} x.
Arguments SelNone {X}.
Arguments SelUndecided {X}.

Fixpoint select (a : kA K) (u : Seg (kSK K)) (cs : Summary (kG K) (kWr K) (kA K))
  : Sel (Res (kWr K) (kA K)) :=
  match cs with
  | [] => SelNone
  | (g, r) :: cs' =>
    match k_geval K g a u with
    | Some true => SelOk r
    | Some false => select a u cs'
    | None => SelUndecided
    end
  end.

Definition Frame : Type := (nat * (kA K -> Res (kWr K) (kA K)))%type.

(* §2.3's fold, ONE pass. At each boundary the fold first asks whether the level at some
   depth was just popped (k_popped, exact at every open hole's depth by
   popped_exact_stmt): if so it MUST be the innermost frame's depth, and that frame's
   continuation resumes here and nowhere else (review 2, S1). Otherwise the abstract
   open-hole depths must equal the frames'. *)
Fixpoint fold (n : nat) (B : kBody K) (fr : list Frame) (a : kA K) {struct n}
  : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match k_popped K a with
    | Some d =>
      match fr with
      | (d', k) :: fr' => if Nat.eqb d d' then res n' B fr' a (k a) else POutside WHole
      | [] => POutside WHole
      end
    | None =>
      if negb (nat_list_eqb (k_open K a) (map fst fr)) then POutside WHole else
      match k_cut K B a with
      | CutStuck => POutside WCut
      | CutBodyEnd => POutside WNoEnd
      | CutSeg u =>
        match lookup (sg_kind u) a with
        | None => POutside WNoSummary
        | Some cs =>
          if Nat.ltb K_cases (List.length cs) then POutside WTooManyCases else
          match select a u cs with
          | SelOk r => res n' B fr a r
          | SelNone => POutside WNoCase
          | SelUndecided => POutside WUndecided
          end
        end
      end
    end
  end
with res (n : nat) (B : kBody K) (fr : list Frame) (a : kA K) (r : Res (kWr K) (kA K))
  {struct n} : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match r with
    | Post w d =>
        if k_cap_ok K a (d a) then fold n' B fr (k_apply K a w) else POutside WCapacity
    | Ends rc pdf err w => PEnded rc pdf err (k_files K (k_apply K a w))
    | Hole _ _ w_h k =>
      let a_h := k_apply K a w_h in fold n' B ((k_depth K a_h, k) :: fr) a_h
    end
  end.

Definition kpass (cfg : kCfg K) (B : kBody K) (f : kF K) : PassRes (kF K) :=
  match k_a0 K cfg f with
  | None => POutside WPreamble
  | Some a => fold (k_fuel K) B [] a
  end.

Definition decide (cfg : kCfg K) (B : kBody K) : KVerdict :=
  protocol_loop (kpass cfg B) (k_init_files K cfg).

Definition decide_doc (d : Doc) : KVerdict :=
  match k_parse K d with
  | None => KOutside WParse
  | Some (cfg, B) => decide cfg B
  end.

End Fold.

(* ======================================================================== §9 the judgement *)

Section Judgement.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (K : Kernel L R).

Definition caps_complete (d : Delta) : Prop :=
  forall g lim, In (g, lim) (l_caps L) -> exists pk en, In (g, (pk, en)) d.

Definition caps_fit (d : Delta) (c : conf R) : Prop :=
  forall g pk en, In (g, (pk, en)) d ->
    exists v lim, cap_val (store R c) g = Some v /\ In (g, lim) (l_caps L) /\ v + pk <= lim.

Definition caps_within (d : Delta) (c0 c : conf R) : Prop :=
  forall g pk en, In (g, (pk, en)) d ->
    exists v0 v, cap_val (store R c0) g = Some v0 /\ cap_val (store R c) g = Some v /\
                 v <= v0 + pk.

Definition caps_end (d : Delta) (c0 c : conf R) : Prop :=
  forall g pk en, In (g, (pk, en)) d ->
    exists v0 v, cap_val (store R c0) g = Some v0 /\ cap_val (store R c) g = Some v /\
                 v = v0 + en.

Definition is_scan (c : conf R) : Prop := exists p ts, scan R c = Some (p, ts).

(* The engine's environment at configuration c, as the kernel's TokEnv states it: all 256
   catcodes (a shorter table would assert catcode 0 for the bytes it omits; review 4, A5)
   and \endlinechar. *)
Definition env_holds (env : TokEnv) (c : conf R) : Prop :=
  List.length (te_cat env) = 256%nat /\
  (forall b, 0 <= b < 256 -> l_cat L (store R c) b = Some (nth (Z.to_nat b) (te_cat env) 0)) /\
  l_endlinechar L (store R c) = Some (te_endlinechar env).

(* The n-th argument scan after the segment's start c, before the segment's end: the
   tokens it stored decode to the kernel's, and if it read from a file level, the
   catcodes and \endlinechar are the ones the kernel derived them under. This is the
   TOKENIZATION-TIME TABLE (§2.1, the scoping's M2), stated where the scanner reads
   (review 2, F-1). It is read at the scan's END: exact for catcodes, since macro_call
   scans without expansion and no assignment can run. Three exceptions: tokens made before
   the scan began (a look-ahead backed up by \futurelet); a line next_line loaded, with
   its \endlinechar, before an assignment to \endlinechar (review 3, F7, L4); and a
   delimited argument that mixes tokens from a token-list level, made earlier, with tokens
   from the file, when the file is the top level at the scan's end (review 4, FA-9). *)
Definition ArgScanned (endP : conf R -> Prop) (n : nat) (arg : Arg) (c c_s : conf R) : Prop :=
  exists p ts, NthAfter R is_scan (fun x => ~ endP x) n c c_s /\
    scan R c_s = Some (p, ts) /\ decode L (store R c_s) ts = Some (arg_toks arg) /\
    (forall nm ln co st lvs, l_stack L (store R c_s) = Some (LvFile nm ln co st :: lvs) ->
       env_holds (arg_env arg) c_s).

(* Where a segment's summary must stop: its own end, the page builder's entry (so the
   page builder, fire_up and the \output tokens it pushes are always outside the
   triggering summary, looked up per state: no page-safety assumption anywhere), or a
   pop at an OPEN hole's depth, which the use-site state lists (review 2, F-5). *)
Definition SegEnd (opens : list nat) (B : kBody K) (u : Seg (kSK K)) (c c' : conf R) : Prop :=
  k_segend K B u c c' \/ PageStart R c' \/ (exists d, In d opens /\ HoleEnd R d c').

(* The step that produced x pushed a parameter level whose token list decodes to toks:
   the start pointer is [lev]'s label, the list at it is read through the Layout. *)
Definition PushOf (toks : list ktok) (x : conf R) : Prop :=
  exists p r d ts, lev R x = Some (EvPush (LvToks tt_parameter p r) d) /\
    l_toklist L (store R x) p = Some ts /\ decode L (store R x) ts = Some toks.

(* What one case of a summary promises from c, which the use-site state a describes.
   Conjuncts marked [admission] decide which summaries are admissible; no theorem of §10
   uses them (Proofs.v), since exactness comes from the run semantics alone. *)
Fixpoint SoundRes (endP : conf R -> Prop) (u : Seg (kSK K)) (a : kA K) (c : conf R)
    (r : Res (kWr K) (kA K)) {struct r} : Prop :=
  match r with
  | Post w d =>
      caps_complete (d a) -> caps_fit (d a) c ->
      exists c', Until R endP (fun x => hist_ok L R x /\ caps_within (d a) c x) c c' /\
                 hist_ok L R c' /\ caps_end (d a) c c' /\      (* [admission] *)
                 k_gamma K (k_apply K a w) c'
  | Ends rc pdf err w =>
      (* halts before the segment's end [admission: "before the end"] *)
      exists st, HaltsBefore R endP (fun _ => True) c rc st /\
                 ob_pdf O st = pdf /\ ob_err O st = err /\
                 k_gamma_files K (k_files K (k_apply K a w)) (ob_files O st)
  | Hole i j w_h k =>
      (* the j-th push from c, before the segment's end, of a parameter level holding
         argument i's tokens [admission: which push, and its tokens]; it is pushed in
         γ(a under w_h), at depth d. The continuation is kept from the first pop at
         depth d after the push, which is that level's own (lev_coherent_stmt).
         - j counts every push of a level holding these tokens, other macros' copies
           included, so it depends on the argument's shape: \emph{x}'s execution is the
           6th (j = 5), \emph{ab}'s the 5th (review 4, FA-1). Any j that names a push
           of these tokens is admissible; that the kernel's j is the execution is its
           choice, and two arguments with equal tokens are told apart only by it
           (review 4, M4-8, A4).
         - The hole spans the LEVEL's life, not the argument's execution: the level is
           popped at the first get_next, back_input or macro_call that finds it
           exhausted. That can be mid-command (a number, dimen, glue or keyword scan, an
           optional space, \expandafter, \futurelet's second token, a macro whose
           arguments lie beyond), in main_loop's look-ahead with a ligature or kern
           pending (pdftex.web l.28952-28965), at back_input's cleanup for a \futurelet
           peek (l.8276-8277), or in macro_call's conserve-stack-space loop before a
           final macro's body is pushed (l.9358-9359). \aftergroup and \afterassignment
           tokens act after it. So the argument's last command may finish in the
           continuation (review 3, F1, F8; review 4, FA-3, FA-6). *)
      exists arg c_h lv d,
        nth_error (sg_args u) i = Some arg /\
        NthAfter R (PushOf (arg_toks arg)) (fun x => hist_ok L R x /\ ~ endP x) j c c_h /\
        lev R c_h = Some (EvPush lv d) /\
        k_gamma K (k_apply K a w_h) c_h /\
        forall c_after, Until R (HoleEnd R d) (fun _ => True) c_h c_after ->
          forall a_after, k_gamma K a_after c_after ->
            SoundRes endP u a_after c_after (k a_after)
  end.

Definition FirstCase (c : conf R) (u : Seg (kSK K)) (cs : Summary (kG K) (kWr K) (kA K))
    (r : Res (kWr K) (kA K)) : Prop :=
  exists pre g post, cs = pre ++ (g, r) :: post /\ k_gmean K g c u /\
                     Forall (fun e => ~ k_gmean K (fst e) c u) pre.

Definition KeyHolds (key : Key (kSK K) (kAV K)) (c : conf R) : Prop :=
  Forall (fun p => k_av_gamma K (snd p) (fst p) (store R c)) (key_reads key).

(* Sound Σ (§2.2), KEYED BY READ SET: from every configuration at a boundary whose
   observations satisfy the key, where an occurrence of u starts, and from every abstract
   state describing it, the case it selects is kept. The occurrence predicate and γ are
   the kernel's, so "keyed by read set" binds only together with av_local_stmt and, for
   AI-0c's PASS and KILL, the Treatment of §10b. *)
Definition SoundEntry (key : Key (kSK K) (kAV K)) (cs : Summary (kG K) (kWr K) (kA K))
  : Prop :=
  forall B u c a r,
    k_sk_eqb K (key_kind key) (sg_kind u) = true ->
    KeyHolds key c -> k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    FirstCase c u cs r -> SoundRes (SegEnd (k_open K a) B u c) u a c r.

(* ---- obligations: what the theorems rest on ---- *)

Definition cache_sound_stmt : Prop :=
  forall key cs, In (key, cs) (k_cache K) -> SoundEntry key cs.

Definition key_agrees_sound_stmt : Prop :=
  forall a key c, k_key_agrees K a key = true -> k_gamma K a c -> KeyHolds key c.

Definition guard_sound_stmt : Prop :=
  forall g a u b B, k_geval K g a u = Some b ->
    forall c, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
      (k_gmean K g c u <-> b = true).

Definition cut_sound_stmt : Prop :=
  forall B a c, k_gamma K a c -> AtBoundary L R c ->
    match k_cut K B a with CutSeg u => k_occurs K B u c | _ => True end.

(* What the kernel says was just popped was popped, and it reports every pop at an open
   hole's depth, so the fold cannot pass a hole's own pop and resume at a later one
   (review 2, S1). It need not report pops at other depths (review 3, COMP-2), so a
   kernel may cut at the pop of an argument it runs inline. *)
Definition popped_exact_stmt : Prop :=
  forall a c, k_gamma K a c ->
    (forall d, k_popped K a = Some d -> HoleEnd R d c) /\
    (forall d, In d (k_open K a) -> HoleEnd R d c -> k_popped K a = Some d).

Definition segend_boundary_stmt : Prop :=
  forall B u c c', k_segend K B u c c' -> AtBoundary L R c'.

Definition depth_sound_stmt : Prop :=
  forall a c, k_gamma K a c ->
    exists lvs, l_stack L (store R c) = Some lvs /\ List.length lvs = S (k_depth K a).

Definition cap_ok_sound_stmt : Prop :=
  forall a d c, k_cap_ok K a d = true -> k_gamma K a c -> caps_complete d /\ caps_fit d c.

(* AI-7's stack events agree with the stack's HEIGHT on every step of a job: a push at
   depth d goes from d levels to d+1, a pop at depth d from d+1 to d, and a step with no
   event keeps the height. Only heights: pdfTeX changes the top level's fields in place
   inside push_input/begin_token_list, begin_file_reading/start_input, back_input's
   callers and show_context's walk, so comparing the levels' identities would force
   AI-7's step to be atomic over each such window (review 3, PORT-M1, COMP-4). Quantified
   over reachable configurations only, so unreadable states never reached are free. *)
Definition lev_coherent_stmt : Prop :=
  forall x c c1, Reach R (start R x) c -> step R c = SNext c1 ->
    exists lvs lvs1, l_stack L (store R c) = Some lvs /\ l_stack L (store R c1) = Some lvs1 /\
    match lev R c1 with
    | Some (EvPush _ d) => List.length lvs = d /\ List.length lvs1 = S d
    | Some (EvPop _ d) => List.length lvs = S d /\ List.length lvs1 = d
    | None => List.length lvs1 = List.length lvs
    end.

(* Per-pass start states (§2.4, §5): for every file system the abstract files allow, the
   pass's run of the WORLD's job reaches the body start in γ(a0). No history condition
   on the way: history is fatal_error_stop during initialization (pdftex.web l.33384,
   then spotless at l.33402; review 2, S2); under -halt-on-error any error halts. The
   body start is the kernel's predicate: nothing here says it is \begin{document}
   (review 3, L3). *)
Definition a0_sound_stmt : Prop :=
  forall d cfg B f fs a,
    k_parse K d = Some (cfg, B) -> k_gamma_files K f fs -> k_a0 K cfg f = Some a ->
    exists c, Until R (k_body_start K cfg B) (fun _ => True) (start R (pass_io W d fs)) c /\
              AtBoundary L R c /\ hist_ok L R c /\ k_gamma K a c.

Definition init_files_sound_stmt : Prop :=
  forall d cfg B, k_parse K d = Some (cfg, B) ->
    k_gamma_files K (k_init_files K cfg) (io_fs (w_doc_io W d)).

Definition parse_installed_stmt : Prop :=
  forall d cfg B, k_parse K d = Some (cfg, B) -> Installed E W (k_inst K cfg) d.

Record Obligations : Prop := mkObligations {
  ob_fuel : fuel_monotone_stmt E;
  ob_ai7 : ai7_agrees_stmt E R;
  ob_lev : lev_coherent_stmt;
  ob_cache : cache_sound_stmt;
  ob_keys : key_agrees_sound_stmt;
  ob_guard : guard_sound_stmt;
  ob_cut : cut_sound_stmt;
  ob_popped : popped_exact_stmt;
  ob_segend : segend_boundary_stmt;
  ob_depth : depth_sound_stmt;
  ob_caps : cap_ok_sound_stmt;
  ob_a0 : a0_sound_stmt;
  ob_init : init_files_sound_stmt;
  ob_inst : parse_installed_stmt }.

(* ---- design requirements: stated, but not needed by the theorems ---- *)

(* A read-set location's meaning: an abstract value constrains a state only through the
   location it was read at. This is what "keyed by read set" means; soundness does not
   need it (SoundEntry is quantified over KeyHolds whatever it means), reuse does. *)
Definition av_local_stmt : Prop :=
  forall av l s1 s2, obs_agree l s1 s2 -> (k_av_gamma K av l s1 <-> k_av_gamma K av l s2).

(* The engine's argument scans in a segment agree with the kernel's declarations: the
   tokenization-time table for shape-tested and copied arguments (guards and Copy rely on
   the tokens, the composition does not).
   - [arg_scan] = Some n: the n-th scan after the segment's start is this argument's,
     with the declared tokens and table.
   - [arg_scan] = None, "scanned before this segment began": then every scan in the
     segment that stores these tokens comes at or after a push of a level holding them,
     so it is a re-scan of a copy (\text@command's of \emph's #1), not the argument's
     own scan. A kernel cannot declare None for an argument the engine scans inside the
     segment, since that scan stores its tokens before any push of them (review 4, M4-4).
   Nothing states the table of an argument scanned before the segment; its tokens are
   checked where a hole pushes them. *)
Definition args_scanned_stmt : Prop :=
  forall B u c a, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    forall i arg, nth_error (sg_args u) i = Some arg ->
      let endP := SegEnd (k_open K a) B u c in
      match arg_scan arg with
      | Some n => exists c_s, ArgScanned endP n arg c c_s
      | None =>
          forall n c_s p ts, NthAfter R is_scan (fun x => ~ endP x) n c c_s ->
            scan R c_s = Some (p, ts) -> decode L (store R c_s) ts = Some (arg_toks arg) ->
            exists c_p, NthAfter R (PushOf (arg_toks arg)) (fun x => ~ endP x) 0 c c_p /\
                        Reach R c_p c_s
      end.

(* γ keeps every Copy it records: the token list in mem decodes to the template, so a
   shipout or .aux read executes exactly those tokens. Consumed by output-routine
   summaries' design, not by the theorems. *)
Definition gamma_copies_stmt : Prop :=
  forall a c, k_gamma K a c ->
    forall cid cv, In (cid, cv) (k_copies K a) ->
      exists p ts, k_copy_ptr K c cid = Some p /\ l_toklist L (store R c) p = Some ts /\
                   decode L (store R c) ts = Some (flatten cv).

(* The page builder is a segment of its own: from build_page's entry to its return. *)
Definition page_segments_stmt : Prop :=
  forall B u c c', PageStart R c -> (k_segend K B u c c' <-> PageEnd R c').

Definition world_clears_stmt : Prop :=
  forall d fs, io_fs (pass_io W d fs) = w_clear W d fs.

Record DesignRequirements : Prop := mkDesign {
  dr_av_local : av_local_stmt;
  dr_args : args_scanned_stmt;
  dr_copies : gamma_copies_stmt;
  dr_page : page_segments_stmt;
  dr_world : world_clears_stmt }.

(* ======================================================================== §10 theorems *)

Definition kpass_exact_stmt : Prop :=
  Obligations ->
  forall d cfg B f rc pdf err f',
    k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = PEnded rc pdf err f' ->
    forall fs, k_gamma_files K f fs ->
      exists fs', Pass E O W d fs (PO rc pdf err fs') /\ k_gamma_files K f' fs'.

Definition is_outside (v : KVerdict) : bool :=
  match v with KOutside _ => true | _ => false end.

(* §2.3's static_decider_exact, over EVERY document. *)
Definition static_decider_exact_stmt : Prop :=
  Obligations ->
  forall d, is_outside (decide_doc L R K d) = false ->
    (decide_doc L R K d = KReady <-> exists e, Protocol E O W d VCompiles e) /\
    (forall rc pdf err,
       decide_doc L R K d = KNotReady rc pdf err <-> Protocol E O W d (VFails rc pdf) err).

(* The pdflatex corollaries. The oracle is indexed by the installation its runs were made
   on, and the corollary is about the oracle on the installation the kernel names; that
   the index is true of the runs is trusted (NOTE.md §5; review 4, M4-3). The premise is
   the one the proofs use, agreement at d; FaithfulEngine implies it (Proofs.v). *)
Definition static_ready_iff_pdflatex_stmt : Prop :=
  forall oracle : Installation -> Doc -> OracleOut -> Prop,
    Obligations ->
    forall d cfg B, k_parse K d = Some (cfg, B) ->
      OracleAgreesAt E O W (k_inst K cfg) (oracle (k_inst K cfg)) d ->
      (decide L R K cfg B = KReady ->
         forall v, oracle (k_inst K cfg) d (OVerdict v) -> v = VCompiles) /\
      (oracle (k_inst K cfg) d (OVerdict VCompiles) -> is_outside (decide L R K cfg B) = false ->
         decide L R K cfg B = KReady).

Definition static_not_ready_pdflatex_stmt : Prop :=
  forall oracle : Installation -> Doc -> OracleOut -> Prop,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      OracleAgreesAt E O W (k_inst K cfg) (oracle (k_inst K cfg)) d ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall v, oracle (k_inst K cfg) d (OVerdict v) -> v = VFails rc pdf.

(* "Exactly why", against the real log (review 2, L-C3). *)
Definition static_cause_pdflatex_stmt : Prop :=
  forall oracle_cause : Installation -> Doc -> option ErrInfo -> Prop,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      CauseAgreesAt E O W (k_inst K cfg) (oracle_cause (k_inst K cfg)) d ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall e', oracle_cause (k_inst K cfg) d e' -> e' = err.

(* AI-0c part 2's PASS clause "0 contradictions with the oracle on the battery". *)
Record Witness : Type := mkWitness { w_doc : Doc; w_grade : OracleOut }.

Definition agrees_with (v : KVerdict) (g : OracleOut) : Prop :=
  match v, g with
  | KOutside _, _ => True
  | _, (OTimeout | ORefused) => True
  | KReady, OVerdict VCompiles => True
  | KNotReady rc pdf _, OVerdict (VFails rc' pdf') => rc = rc' /\ pdf = pdf'
  | _, _ => False
  end.

Definition ai0c_no_contradiction_stmt (battery : list Witness) : Prop :=
  forall w, In w battery -> agrees_with (decide_doc L R K (w_doc w)) (w_grade w).

End Judgement.

(* ======================================================================== §10b treatment *)

(* What AI-0c's PASS (3) and KILL quantify over (row AI-0c of §8.2; reviews 3, H1, and 4).
   §10's theorems hold for EVERY kernel that meets the Obligations, an engine-simulating
   one included (γ = equality of configurations, one cache entry with an empty key). So
   "a sound treatment exists" is met trivially, and "the only sound treatment is Outside"
   can never fire against such a kernel. The KILL's own words name the restriction:
   "without concrete layout".
   - [same_obs] is §3.1's observer equivalence: two configurations every observer reads
     alike. It is a parameter part (3) must fix. It must be ADMISSIBLE: it keeps what the
     Obligations read at a boundary (the control events, the stack, the history), or a
     treatment could be wrong on a class it cannot see (review 4, M4-2). Equality is
     admissible, and then a treatment is just a kernel meeting the Obligations and the
     DesignRequirements; [same_obs] constrains only if it forgets node-list contents.
   - A TREATMENT meets the Obligations and the DesignRequirements, and its γ, occurrence
     predicate and cached keys are closed under [same_obs], so the case it selects at a
     configuration is sound at every configuration [same_obs] relates to it (Proofs.v,
     treatment_case_blind).
   - PASS (2) and (3) are about ONE kernel (review 4, M4-10): no contradiction on the
     battery, and a verdict for each listed member. That the kernel was frozen before the
     sealed witnesses were drawn is protocol, not Coq: a kernel keyed on one document's
     text is otherwise admitted.
   - The KILL fires only where layout is the obstacle (review 4, M4-1): SOME kernel that
     meets the Obligations and the DesignRequirements, with no observer restriction,
     decides d, and EVERY treatment is Outside on d. Without the first conjunct the KILL
     held whenever the model has no verdict on d (a Stuck site, F21) or a world obligation
     fails, whatever [same_obs] is.
   - All of it binds only with a step* that is not coarser than pdfTeX's program (Toy.v:
     a step* that runs the whole job in one step makes every configuration alike;
     NOTE.md §5). *)
Section Treatment.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (same_obs : conf R -> conf R -> Prop).

Definition ObsClosed (P : conf R -> Prop) : Prop :=
  forall c c', same_obs c c' -> P c -> P c'.

Definition ObsAdmissible : Prop :=
  forall c c', same_obs c c' ->
    dispatch R c = dispatch R c' /\ lev R c = lev R c' /\ scan R c = scan R c' /\
    pb R c = pb R c' /\ l_stack L (store R c) = l_stack L (store R c') /\
    l_history L (store R c) = l_history L (store R c').

Definition Treatment (K : Kernel L R) : Prop :=
  Obligations E O W L R K /\ DesignRequirements W L R K /\
  (forall a, ObsClosed (k_gamma K a)) /\
  (forall B u, ObsClosed (k_occurs K B u)) /\
  (forall key cs, In (key, cs) (k_cache K) -> ObsClosed (KeyHolds L R K key)).

(* PASS (2) and (3): one treatment, no contradiction with the oracle's grades on the
   battery, and a verdict on each member listed (the simplest member of each witness
   class). *)
Definition ai0c_pass_stmt (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible /\
  exists K : Kernel L R,
    Treatment K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => is_outside (decide_doc L R K d) = false) members.

(* KILL: a kernel that may see everything decides d, and every treatment is Outside. *)
Definition ai0c_kill_stmt (d : Doc) : Prop :=
  ObsAdmissible /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           is_outside (decide_doc L R K0 d) = false) /\
  (forall K : Kernel L R, Treatment K -> is_outside (decide_doc L R K d) = true).

End Treatment.

(* ======================================================================== §11 tests *)

(* The functional loop on run_to_fixpoint's cases; the abstract file system is a pass
   counter. *)

(* h1-multipass.tex: pass 1 fails (no .aux yet), pass 2 compiles, the confirming pass 3
   compiles: Compiles. The scoping's first version said NOT-READY. *)
Definition toy_h1 (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => PEnded 0 true None (S f) end.
Example h1_retry : protocol_loop toy_h1 O = KReady := eq_refl.

(* rc 0 with no PDF ("No pages of output."): not Compiles. *)
Definition toy_nopages (f : nat) : PassRes nat := PEnded 0 false None (S f).
Example nopages : protocol_loop toy_nopages O = KNotReady 0 false None := eq_refl.

(* Three failures: the THIRD pass's (rc, pdf) and cause. *)
Definition toy_fail (f : nat) : PassRes nat :=
  PEnded (Z.of_nat f + 1) false (Some (mkErr [Z.of_nat f] [] None)) (S f).
Example third_pass : protocol_loop toy_fail O = KNotReady 3 false (Some (mkErr [2] [] None))
  := eq_refl.

(* Compiles on pass 1, then the confirming pass fails (an oscillating .aux). *)
Definition toy_osc (f : nat) : PassRes nat :=
  match f with O => PEnded 0 true None 1%nat | _ => PEnded 1 false None (S f) end.
Example oscillating : protocol_loop toy_osc O = KNotReady 1 false None := eq_refl.

(* An Outside pass anywhere is Outside for the job. *)
Definition toy_out (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => POutside WNoSummary end.
Example outside_later : protocol_loop toy_out O = KOutside WNoSummary := eq_refl.

(* The FOUR-pass branch: fails, fails, rc 0 on pass 3, confirming pass 4 compiles. Passes
   3 and 4 agree here, so this test does not show that a 4th pass is run; toy_fourth_fails
   does. *)
Definition toy_four (f : nat) : PassRes nat :=
  match f with O | 1%nat => PEnded 1 false None (S f) | _ => PEnded 0 true None (S f) end.
Example four_passes : protocol_loop toy_four O = KReady := eq_refl.

(* A failing third pass that wrote a PDF: the verdict keeps pdf = true, still not READY. *)
Definition toy_fail_pdf (f : nat) : PassRes nat := PEnded 1 true None (S f).
Example fail_with_pdf : protocol_loop toy_fail_pdf O = KNotReady 1 true None := eq_refl.

(* Three wrong loops passed every test above (review 4, A3); each test below refuses one.
   - The loop stops on rc 0, not on "a PDF was written": pass 1 fails WITH a PDF, pass 2
     has rc 0, the confirming pass 3 fails. *)
Definition toy_pdf_then_rc0 (f : nat) : PassRes nat :=
  match f with
  | O => PEnded 1 true None 1%nat | 1%nat => PEnded 0 true None 2%nat
  | _ => PEnded 1 false None (S f) end.
Example rc0_not_pdf : protocol_loop toy_pdf_then_rc0 O = KNotReady 1 false None := eq_refl.

(* - A first rc 0 on pass 3 is confirmed by a 4th pass (_oracle.py l.1686-1699), here
     failing. *)
Definition toy_fourth_fails (f : nat) : PassRes nat :=
  match f with
  | O | 1%nat => PEnded 1 false None (S f) | 2%nat => PEnded 0 true None 3%nat
  | _ => PEnded 1 false None (S f) end.
Example fourth_pass_runs : protocol_loop toy_fourth_fails O = KNotReady 1 false None := eq_refl.

(* - The cause beside a failing confirming pass is the confirming pass's own. *)
Definition toy_confirm_cause (f : nat) : PassRes nat :=
  match f with
  | O => PEnded 0 true None 1%nat | _ => PEnded 1 false (Some (mkErr [9] [] None)) (S f) end.
Example confirming_cause :
  protocol_loop toy_confirm_cause O = KNotReady 1 false (Some (mkErr [9] [] None)) := eq_refl.

(* The relational loop over a deterministic pass function. *)
Definition rel_of {Fx : Type} (p : Fx -> PassRes Fx) (s : Fx) (o : PassOut Fx) : Prop :=
  match p s, o with
  | PEnded rc pdf err s', PO rc' pdf' err' s'' => rc = rc' /\ pdf = pdf' /\ err = err' /\ s' = s''
  | _, _ => False
  end.

(* The relation and the function agree for EVERY deterministic pass, so no relational
   test can pass with a wrong LoopRel that the functional tests would catch (review 3,
   F4: two wrong LoopRels passed all of version 3's tests). Proved in Proofs.v. So the
   functional tests above are the only machine check that the loop is run_to_fixpoint's:
   mutants/mutants.sh changes retry three ways and checks that they refuse each. Proofs.v
   also shows, from LoopRel's functionality, that no toy has a second verdict. *)
Definition loop_rel_agrees_stmt : Prop :=
  forall (Fx : Type) (p : Fx -> PassRes Fx) (f0 : Fx),
    (protocol_loop p f0 = KReady <-> exists e, LoopRel (rel_of p) 0 f0 VCompiles e) /\
    (forall rc pdf err,
       protocol_loop p f0 = KNotReady rc pdf err <-> LoopRel (rel_of p) 0 f0 (VFails rc pdf) err).

Example h1_rel : LoopRel (rel_of toy_h1) 0 0%nat VCompiles None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (pdf := true) (err := None) (s' := 2%nat) (s'' := 3%nat);
      repeat split.
Qed.

Example nopages_rel : LoopRel (rel_of toy_nopages) 0 0%nat (VFails 0 false) None.
Proof.
  change (VFails 0 false) with (verdict_of 0 false).
  eapply lr_confirm with (pdf := false) (err := None) (s' := 1%nat) (s'' := 2%nat);
    repeat split.
Qed.

Example third_pass_rel :
  LoopRel (rel_of toy_fail) 0 0%nat (VFails 3 false) (Some (mkErr [2] [] None)).
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := Some (mkErr [0] [] None)) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 2) (pdf := false) (err := Some (mkErr [1] [] None)) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + eapply lr_fail_last with (s' := 3%nat).
      * repeat split.
      * discriminate.
      * reflexivity.
Qed.

(* The oscillating .aux: the confirming pass's verdict, not the first rc-0 pass's. *)
Example oscillating_rel : LoopRel (rel_of toy_osc) 0 0%nat (VFails 1 false) None.
Proof.
  change (VFails 1 false) with (verdict_of 1 false).
  eapply lr_confirm with (pdf := true) (err := None) (s' := 1%nat) (s'' := 2%nat);
    repeat split.
Qed.

Example four_passes_rel : LoopRel (rel_of toy_four) 0 0%nat VCompiles None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + change VCompiles with (verdict_of 0 true).
      eapply lr_confirm with (pdf := true) (err := None) (s' := 3%nat) (s'' := 4%nat);
        repeat split.
Qed.

Example fail_with_pdf_rel : LoopRel (rel_of toy_fail_pdf) 0 0%nat (VFails 1 true) None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := true) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 1) (pdf := true) (err := None) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + eapply lr_fail_last with (s' := 3%nat).
      * repeat split.
      * discriminate.
      * reflexivity.
Qed.

Example rc0_not_pdf_rel : LoopRel (rel_of toy_pdf_then_rc0) 0 0%nat (VFails 1 false) None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := true) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - change (VFails 1 false) with (verdict_of 1 false).
    eapply lr_confirm with (pdf := true) (err := None) (s' := 2%nat) (s'' := 3%nat);
      repeat split.
Qed.

Example fourth_pass_runs_rel : LoopRel (rel_of toy_fourth_fails) 0 0%nat (VFails 1 false) None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + change (VFails 1 false) with (verdict_of 1 false).
      eapply lr_confirm with (pdf := true) (err := None) (s' := 3%nat) (s'' := 4%nat);
        repeat split.
Qed.

Example confirming_cause_rel :
  LoopRel (rel_of toy_confirm_cause) 0 0%nat (VFails 1 false) (Some (mkErr [9] [] None)).
Proof.
  change (VFails 1 false) with (verdict_of 1 false).
  eapply lr_confirm with (pdf := true) (err := None) (s' := 1%nat) (s'' := 2%nat);
    repeat split.
Qed.
