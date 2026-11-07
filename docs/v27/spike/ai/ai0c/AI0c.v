(* AI-0c part 1 (OPEN-129): the Coq STATEMENTS of the multi-pass and output-routine
   treatment, as row AI-0c of AI-scoping.md §8.2 lists them (spike/v27165-ai-scoping,
   b3828c3b): `decide` with the protocol's retry loop and per-pass start states (§2.3),
   `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
   output-routine summaries keyed by read set (§2.4, §3.3), over the types of Interp.v
   (h2/coq at f4f50725), with `step*` as a parameter.

   VERSION 3. Two adversarial reviews found versions 1 and 2 MISLEADING; each built, in
   Coq, a kernel that satisfies every obligation and answers READY on a job that fails
   (NOTE.md §2). Version 1: the kernel chose which jobs its theorem spoke about. Version 2:
   a hole's continuation could be resumed at a LATER pop at the same depth, where it was
   never checked. Here (i) the world owns the job; (ii) the fold resumes a hole exactly
   where the engine pops that hole's level, by an observer that must be exact both ways;
   (iii) segments stop at every open hole's pop and at the page builder's entry; and
   (iv) AI-7's stack events must agree with the stack, one level change per step.

   NO PROOFS. Every statement is a Definition of a Prop, so nothing can be mistaken for
   proved and `Print Assumptions` has nothing to report. The only proof terms are the
   tests of §11: the protocol loops on run_to_fixpoint's cases.

   PARAMETERS, in records: [Engine] (the translated program), [World] (a document's job),
   [Observation] (what the oracle reads), [Layout] (readers of TeX's data structures from a
   PS state), [Resumable] (AI-7's `step*` and the control events it must expose), [Kernel]
   (the static kernel and the meaning it claims). [Obligations] are what the theorems rest
   on; [DesignRequirements] are stated properties the theorems do not need (each says
   why it is there). NOTE.md maps every definition to AI-scoping.md and records the
   report's gaps. *)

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

(* The world fixes what a job IS; the kernel never chooses it (review 1, H1). *)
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
   pdftex_fail exits directly; both are EHalt here). A run that is Stuck, out of fuel at
   every fuel, or returns without halting has no outcome. *)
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

(* Owner ruling of 2026-11-07, item 5: a verdict names its installation. *)
Record Installation : Type := mkInst {
  inst_rev : list Z; inst_char_signed : bool; inst_tree : list Z }.

Definition Installed (E : Engine) (W : World) (inst : Installation) (d : Doc) : Prop :=
  e_rev E = inst_rev inst /\
  io_char_signed (w_doc_io W d) = inst_char_signed inst /\
  w_tree_digest W (w_doc_io W d) = inst_tree inst.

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

(* A level's identity, unchanged while it is read from. *)
Definition same_level (l1 l2 : LevelView) : Prop :=
  match l1, l2 with
  | LvTerminal, LvTerminal => True
  | LvFile n _ _ _, LvFile n' _ _ _ => n = n'
  | LvToks ty sp _, LvToks ty' sp' _ => ty = ty' /\ sp = sp'
  | _, _ => False
  end.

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
   [dispatch], [lev], [scan] and [pb] are AI-7's to define against the program text;
   [lev_coherent_stmt] (§9) ties [lev] to the stack, the rest are trusted (NOTE.md §5). *)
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
     the pointer p to its token list ts in pstack (pdftex.web §392 ff.; later copied
     into param_stack, l.9362-9369) *)
  scan : conf -> option (Z * list Z);
  (* Some true: at build_page's entry; Some false: just returned from it *)
  pb : conf -> option bool }.

Section Runs.
Variable R : Resumable.

(* c' is the first configuration after c (at least one step) where P holds; Q holds at c
   and at every configuration strictly between. *)
Inductive Until (P Q : conf R -> Prop) : conf R -> conf R -> Prop :=
| until_one : forall c c1, Q c -> step R c = SNext c1 -> P c1 -> Until P Q c c1
| until_more : forall c c1 c', Q c -> step R c = SNext c1 -> ~ P c1 ->
    Until P Q c1 c' -> Until P Q c c'.

(* c' is the n-th configuration after c (from 0) where P holds; Q holds before it. *)
Inductive NthAfter (P Q : conf R -> Prop) : nat -> conf R -> conf R -> Prop :=
| nth_here : forall c c1, Q c -> step R c = SNext c1 -> P c1 -> NthAfter P Q 0 c c1
| nth_skip : forall n c c1 c', Q c -> step R c = SNext c1 -> ~ P c1 ->
    NthAfter P Q n c1 c' -> NthAfter P Q n c c'
| nth_count : forall n c c1 c', Q c -> step R c = SNext c1 -> P c1 ->
    NthAfter P Q n c1 c' -> NthAfter P Q (S n) c c'.

Inductive HaltsBefore (P Q : conf R -> Prop) : conf R -> Z -> state -> Prop :=
| hb_now : forall c code st, Q c -> step R c = SHalted code st -> HaltsBefore P Q c code st
| hb_more : forall c c1 code st, Q c -> step R c = SNext c1 -> ~ P c1 ->
    HaltsBefore P Q c1 code st -> HaltsBefore P Q c code st.

Inductive StuckFrom : conf R -> stuck -> state -> Prop :=
| sf_now : forall c s st, step R c = SStuck s st -> StuckFrom c s st
| sf_more : forall c c1 s st, step R c = SNext c1 -> StuckFrom c1 s st -> StuckFrom c s st.

End Runs.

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
   input_ln strips trailing spaces and next_line appends \endlinechar, l.8811). *)
Definition Bnd (c : conf R) (main line col scan : Z) (tau : list (Z * list Z))
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  l_stack L (store R c) =
    Some (map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau
          ++ [LvFile main line col scan; LvTerminal]).

(* BndTok(s, ℓ, k) of §2.1: at a dispatch point, the top of the input stack is a
   token-list level of type [ty] with [rest] unread, over [depth] levels. Inside a hole,
   every segment after the first starts at such a boundary. *)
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

(* A hole's level (a parameter level at depth d) is popped. *)
Definition HoleEnd (d : nat) (c : conf R) : Prop :=
  exists sp r, lev R c = Some (EvPop (LvToks tt_parameter sp r) d).

End Boundaries.

(* ======================================================================== §5 tokens, Copy *)

(* The tokenization-time environment of §2.1: what get_next reads besides the bytes. *)
Record TokEnv : Type := mkTokEnv {
  te_cat : list Z;                    (* \catcode of bytes 0..255 *)
  te_endlinechar : Z;
  te_scan_state : Z }.

(* An argument as the kernel cut it: its tokens; the environment the kernel derived them
   under; and WHICH scan reads it: the [arg_scan]-th argument scan (from 0) after the
   segment's start (review 1, H2: naming the scan, rather than every scan, is what makes
   the statement satisfiable; review 2, F-2: it ties a hole to THIS command's argument). *)
Record Arg : Type := mkArg { arg_toks : list ktok; arg_env : TokEnv; arg_scan : nat }.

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

(* R of §2.2, RELATIVE to the use-site state (review 1, H4): [Post w d] applies the
   abstract write set w; [Ends rc pdf err w]: the job halts inside the segment, and the
   pass's abstract files are the use-site state's with w applied (earlier
   \immediate\writes kept, F8); [Hole i w_h k]: the engine executes argument i as a
   parameter level pushed in the state the use-site state becomes under w_h, and k gives
   the rest of the segment from the state where that level is popped. *)
Inductive Res (Wr A : Type) : Type :=
| Post (w : Wr) (d : Delta)
| Ends (rc : Z) (pdf : bool) (err : option ErrInfo) (w : Wr)
| Hole (i : nat) (w_h : Wr) (k : A -> Res Wr A).
Arguments Post {Wr A} w d.
Arguments Ends {Wr A} rc pdf err w.
Arguments Hole {Wr A} i w_h k.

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
  k_popped : kA -> option nat;                    (* a parameter level at this depth was just popped *)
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

(* §2.3's fold, ONE pass. At each boundary the fold first asks whether a hole's level
   was just popped (k_popped, exact by popped_exact_stmt): if so it MUST be the innermost
   frame's, and that frame's continuation resumes here and nowhere else (review 2, S1).
   The abstract open-hole depths must equal the frames' at every step. *)
Fixpoint fold (n : nat) (B : kBody K) (fr : list Frame) (a : kA K) {struct n}
  : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match k_popped K a with
    | Some d =>
      match fr with
      | (d', k) :: fr' =>
        if Nat.eqb d d' && nat_list_eqb (k_open K a) (map fst fr')
        then res n' B fr' a (k a) else POutside WHole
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
    | Post w d => if k_cap_ok K a d then fold n' B fr (k_apply K a w) else POutside WCapacity
    | Ends rc pdf err w => PEnded rc pdf err (k_files K (k_apply K a w))
    | Hole _ w_h k =>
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

(* The engine's environment at configuration c, as the kernel's TokEnv states it. *)
Definition env_holds (env : TokEnv) (c : conf R) : Prop :=
  (forall b, 0 <= b < 256 -> l_cat L (store R c) b = Some (nth (Z.to_nat b) (te_cat env) 0)) /\
  l_endlinechar L (store R c) = Some (te_endlinechar env).

(* The scan of argument arg, reached from the segment's start c before its end:
   the tokens it stored decode to the kernel's, and if it read from a file level, the
   environment is the one the kernel derived them under. This is the TOKENIZATION-TIME
   TABLE (§2.1, the scoping's M2), stated where the scanner reads (review 2, F-1). *)
Definition ArgScanned (endP : conf R -> Prop) (arg : Arg) (c c_s : conf R) (p : Z) : Prop :=
  exists ts, NthAfter R is_scan (fun x => ~ endP x) (arg_scan arg) c c_s /\
    scan R c_s = Some (p, ts) /\ decode L (store R c_s) ts = Some (arg_toks arg) /\
    (forall nm ln co st lvs, l_stack L (store R c_s) = Some (LvFile nm ln co st :: lvs) ->
       env_holds (arg_env arg) c_s /\ st = te_scan_state (arg_env arg)).

(* Where a segment's summary must stop: its own end, the page builder's entry (so the
   page builder, fire_up and the \output tokens it pushes are always outside the
   triggering summary, looked up per state: no page-safety assumption anywhere), or the
   pop of an OPEN hole's level, whose depths the use-site state lists (review 2, F-5). *)
Definition SegEnd (opens : list nat) (B : kBody K) (u : Seg (kSK K)) (c c' : conf R) : Prop :=
  k_segend K B u c c' \/ PageStart R c' \/ (exists d, In d opens /\ HoleEnd R d c').

(* What one case of a summary promises from c, which the use-site state a describes. *)
Fixpoint SoundRes (endP : conf R -> Prop) (u : Seg (kSK K)) (a : kA K) (c : conf R)
    (r : Res (kWr K) (kA K)) {struct r} : Prop :=
  match r with
  | Post w d =>
      caps_complete d -> caps_fit d c ->
      exists c', Until R endP (fun x => hist_ok L R x /\ caps_within d c x) c c' /\
                 hist_ok L R c' /\ caps_end d c c' /\ k_gamma K (k_apply K a w) c'
  | Ends rc pdf err w =>
      exists st, HaltsBefore R endP (fun _ => True) c rc st /\
                 ob_pdf O st = pdf /\ ob_err O st = err /\
                 k_gamma_files K (k_files K (k_apply K a w)) (ob_files O st)
  | Hole i w_h k =>
      (* argument i is scanned (tokens and table as declared), then the engine pushes
         THAT token list as a parameter level, at depth d, in γ(a under w_h); the
         continuation is kept from the first pop at depth d after the push, which is
         that level's own (lev_coherent_stmt) *)
      exists arg c_s p c_h d ts,
        nth_error (sg_args u) i = Some arg /\
        ArgScanned endP arg c c_s p /\
        Until R (fun x => exists ts', lev R x = Some (EvPush (LvToks tt_parameter p ts') d))
              (fun x => hist_ok L R x /\ ~ endP x) c_s c_h /\
        lev R c_h = Some (EvPush (LvToks tt_parameter p ts) d) /\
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
   state describing it, the case it selects is kept. *)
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

(* The kernel knows EXACTLY when a parameter level has just been popped (both ways), so
   the fold cannot pass a hole's own pop and resume at a later one (review 2, S1). *)
Definition popped_exact_stmt : Prop :=
  forall a c, k_gamma K a c ->
    forall d, k_popped K a = Some d <-> HoleEnd R d c.

Definition segend_boundary_stmt : Prop :=
  forall B u c c', k_segend K B u c c' -> AtBoundary L R c'.

Definition depth_sound_stmt : Prop :=
  forall a c, k_gamma K a c ->
    exists lvs, l_stack L (store R c) = Some lvs /\ List.length lvs = S (k_depth K a).

Definition cap_ok_sound_stmt : Prop :=
  forall a d c, k_cap_ok K a d = true -> k_gamma K a c -> caps_complete d /\ caps_fit d c.

(* AI-7's stack events agree with the stack, one level change per step (review 2, S1b,
   H-C2, F-4). This forces AI-7's step to expose each pop of back_input's and
   macro_call's cleanup loops separately (pdftex.web: back_input; "Feed the macro body"). *)
Definition lev_coherent_stmt : Prop :=
  forall c c1, step R c = SNext c1 ->
    exists lvs lvs1, l_stack L (store R c) = Some lvs /\ l_stack L (store R c1) = Some lvs1 /\
    match lev R c1 with
    | Some (EvPush lv d) => lvs1 = lv :: lvs /\ List.length lvs = d
    | Some (EvPop lv d) =>
        (exists top, lvs = top :: lvs1 /\ same_level top lv) /\ List.length lvs1 = d
    | None =>
        List.length lvs1 = List.length lvs /\
        match lvs, lvs1 with
        | top :: below, top1 :: below1 => same_level top top1 /\ below = below1
        | [], [] => True
        | _, _ => False
        end
    end.

(* Per-pass start states (§2.4, §5): for every file system the abstract files allow, the
   pass's run of the WORLD's job reaches the body start in γ(a0). No history condition
   on the way: history is fatal_error_stop during initialization (pdftex.web l.33384,
   then spotless at l.33402; review 2, S2); under -halt-on-error any error halts. *)
Definition a0_sound_stmt : Prop :=
  forall d cfg B f fs a,
    k_parse K d = Some (cfg, B) -> k_gamma_files K f fs -> k_a0 K cfg f = Some a ->
    exists c, Until R (k_body_start K cfg B) (fun _ => True) (start R (pass_io W d fs)) c /\
              AtBoundary L R c /\ hist_ok L R c /\ k_gamma K a c /\ k_open K a = [].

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

(* Every argument the kernel cut, not only a hole's, is the one the engine scanned, with
   the declared table: the tokenization-time table for shape-tested and copied
   arguments (guards and Copy rely on the tokens, the composition does not). *)
Definition args_scanned_stmt : Prop :=
  forall B u c a, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    forall i arg, nth_error (sg_args u) i = Some arg ->
      exists c_s p, ArgScanned (SegEnd (k_open K a) B u c) arg c c_s p.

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

Definition static_ready_iff_pdflatex_stmt : Prop :=
  forall oracle,
    Obligations ->
    forall d cfg B, k_parse K d = Some (cfg, B) ->
      FaithfulEngine E O W (k_inst K cfg) oracle ->
      (decide L R K cfg B = KReady -> forall v, oracle d (OVerdict v) -> v = VCompiles) /\
      (oracle d (OVerdict VCompiles) -> is_outside (decide L R K cfg B) = false ->
         decide L R K cfg B = KReady).

Definition static_not_ready_pdflatex_stmt : Prop :=
  forall oracle,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      FaithfulEngine E O W (k_inst K cfg) oracle ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall v, oracle d (OVerdict v) -> v = VFails rc pdf.

(* "Exactly why", against the real log (review 2, L-C3). *)
Definition static_cause_pdflatex_stmt : Prop :=
  forall oracle_cause,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      FaithfulCause E O W (k_inst K cfg) oracle_cause ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall e', oracle_cause d e' -> e' = err.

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

(* The FOUR-pass branch: fails, fails, rc 0 on pass 3, confirming pass 4 compiles. *)
Definition toy_four (f : nat) : PassRes nat :=
  match f with O | 1%nat => PEnded 1 false None (S f) | _ => PEnded 0 true None (S f) end.
Example four_passes : protocol_loop toy_four O = KReady := eq_refl.

(* A failing third pass that wrote a PDF: the verdict keeps pdf = true, still not READY. *)
Definition toy_fail_pdf (f : nat) : PassRes nat := PEnded 1 true None (S f).
Example fail_with_pdf : protocol_loop toy_fail_pdf O = KNotReady 1 true None := eq_refl.

(* The relational loop, as derivations on the same patterns. *)
Definition rel_of (p : nat -> PassRes nat) (s : nat) (o : PassOut nat) : Prop :=
  match p s, o with
  | PEnded rc pdf err s', PO rc' pdf' err' s'' => rc = rc' /\ pdf = pdf' /\ err = err' /\ s' = s''
  | _, _ => False
  end.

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
