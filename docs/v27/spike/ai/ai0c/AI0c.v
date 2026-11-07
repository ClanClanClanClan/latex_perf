(* AI-0c part 1 (OPEN-129): the Coq STATEMENTS of the multi-pass and output-routine
   treatment, as row AI-0c of AI-scoping.md §8.2 lists them (spike/v27165-ai-scoping,
   b3828c3b): `decide` with the protocol's retry loop and per-pass start states (§2.3),
   `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
   output-routine summaries keyed by read set (§2.4, §3.3), over the types of Interp.v
   (h2/coq at f4f50725), with `step*` as a parameter.

   VERSION 2, after an adversarial review that found version 1 MISLEADING (NOTE.md §2):
   its headline theorems held for a kernel that answers READY on every body, because
   the relation linking a document to its job was the kernel's own. Here everything that
   links a document to the engine is the WORLD's ([World], [Pass], [Protocol]), and the
   kernel only parses a document, decides, and states obligations about the real run.

   NO PROOFS. Every statement is a Definition of a Prop (`..._stmt`, `FaithfulEngine`,
   `Obligations`), so nothing can be mistaken for proved and `Print Assumptions` has
   nothing to report. The only proof terms are the tests of §11: the protocol loops, the
   functional one and the relational one, on run_to_fixpoint's cases.

   PARAMETERS (objects that do not exist yet), in records:
   - [Engine]      the translated program and its C boundary (Main.v's `run` is one);
   - [World]       a document's job: argv, environment, file system, next pass's io;
   - [Observation] what the oracle reads at the end of a pass;
   - [Layout]      readers of TeX's data structures from a PS state (ProgGlobals.v);
   - [Resumable]   AI-7's resumable semantics, the report's `step*`, and the control
                   events it must expose (dispatch points, token-list pushes and pops);
   - [Kernel]      the abstract domain, the parser, the cut, the summary cache.
   Section 0-1 are the engine and the world; 2-6 the vocabulary; 7 summaries; 8 the
   kernel; 9 the judgement and obligations; 10 the theorems; 11 tests. NOTE.md maps every
   definition to AI-scoping.md and records the report's gaps (F1-F21). *)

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

(* A document: its directory's files and the name of its main file. *)
Record Doc : Type := mkDoc { d_files : fsnap; d_main : list Z }.

(* The world fixes what a job IS; the kernel never chooses it (review H1). *)
Record World : Type := mkWorld {
  (* pass 1 of a document's job: argv `-interaction=nonstopmode -halt-on-error main`,
     the oracle's environment, the installation's kpathsea tables, and as io_fs the
     installation's tree together with the document's directory *)
  w_doc_io : Doc -> io;
  (* the io of a later pass, from the job's io and the files the previous pass left. It
     must re-derive everything the C boundary computes from the file system: on
     f4f50725 `io_kpsefind` is a per-run table (a kpse_find_file of job.aux is NULL on
     pass 1 and ./job.aux on pass 2), so replacing io_fs alone is wrong; on
     spike/v27165-boundary the lookups search io_fs, and replacing io_fs is right
     (review M1) *)
  w_next_pass : io -> fsnap -> io;
  w_tree_digest : io -> list Z }.     (* digest of the TeX tree a job reads *)

(* Pass 1 is a pass like any other: from the job's own files. *)
Definition world_pass1_stmt (W : World) : Prop :=
  forall d, w_next_pass W (w_doc_io W d) (io_fs (w_doc_io W d)) = w_doc_io W d.

Definition pass_io (W : World) (d : Doc) (fs : fsnap) : io :=
  w_next_pass W (w_doc_io W d) fs.

(* "Exactly why": the first error a pass printed, as its log shows it. *)
Record ErrInfo : Type := mkErr {
  er_msg : list Z;                    (* the bytes print_err printed *)
  er_context : list (list Z);         (* show_context's lines *)
  er_line : option Z }.               (* the l.N it printed, if any *)

Record Observation : Type := mkObs {
  ob_pdf : state -> bool;             (* OracleRun.pdf: "Output written on" (C-99) *)
  ob_err : state -> option ErrInfo;   (* the first error, from the pass's log *)
  ob_files : state -> fsnap }.        (* the files the next pass sees: the pass's files
                                         with every file it wrote replaced, and the .pdf
                                         and .log removed (run_pdflatex, C-95) *)

(* The oracle GRADES only (rc, PDF written): `OracleRun.compiles` is `rc == 0 and pdf`,
   and `_oracle.py` l.2295-2302 says the first-error text is "A DIAGNOSTIC, NOT
   EVIDENCE … no grade may be decided from this text". So the cause is not part of the
   verdict; it is carried beside it, exact against the model's own log (review M2). *)
Inductive Verdict : Type := VCompiles | VFails (rc : Z) (pdf : bool).

Definition verdict_of (rc : Z) (pdf : bool) : Verdict :=
  if (rc =? 0) && pdf then VCompiles else VFails rc pdf.

Definition max_passes : nat := 3.     (* _oracle.MAX_PASSES *)

Inductive PassOut (St : Type) : Type := PO (rc : Z) (pdf : bool) (err : option ErrInfo) (next : St).
Arguments PO {St} rc pdf err next.

(* _oracle.run_to_fixpoint (origin/main 15c59737, scripts/tools/_oracle.py l.1673-1699),
   as a relation over any pass relation [P]: up to 3 passes, stopping at the first rc 0;
   if none had rc 0 the verdict is the 3rd pass's (rc, pdf); otherwise ONE confirming
   pass, whose (rc, pdf) is the verdict. The last pass's first error rides beside. [k]
   counts the passes already run. Timeouts have no model counterpart (§1, F12). *)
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

(* One pass of document d from files fs: the job halts (web2c's do_final_end: uexit 1 if
   history is error_message_issued or worse, else 0; tex.ch l.858-865). A run that is
   Stuck, out of fuel at every fuel, or returns without halting has no outcome. *)
Definition Pass (E : Engine) (O : Observation) (W : World) (d : Doc) (fs : fsnap)
    (r : PassOut fsnap) : Prop :=
  exists fuel code st, job E fuel (pass_io W d fs) = EHalt code st /\
    r = PO code (ob_pdf O st) (ob_err O st) (ob_files O st).

Definition Protocol (E : Engine) (O : Observation) (W : World) (d : Doc)
    (v : Verdict) (err : option ErrInfo) : Prop :=
  LoopRel (Pass E O W d) 0 (io_fs (w_doc_io W d)) v err.

Definition protocol_functional_stmt (E : Engine) (O : Observation) (W : World) : Prop :=
  forall d v1 e1 v2 e2, Protocol E O W d v1 e1 -> Protocol E O W d v2 e2 -> v1 = v2 /\ e1 = e2.

(* The real pdflatex under the oracle. It may also time out (300 s per pass) or refuse a
   nondeterministic run (C-196, on spike/oracle-measure-clock; origin/main refuses
   through OracleError, C-99); neither has a model counterpart. *)
Inductive OracleOut : Type := OVerdict (v : Verdict) | OTimeout | ORefused.

(* Owner ruling of 2026-11-07, item 5: a verdict names its installation. *)
Record Installation : Type := mkInst {
  inst_rev : list Z;                  (* pdfTeX source revision *)
  inst_char_signed : bool;            (* the architecture's plain char (x86_64: signed) *)
  inst_tree : list Z }.               (* digest of the TeX tree the job reads *)

Definition Installed (E : Engine) (W : World) (inst : Installation) (d : Doc) : Prop :=
  e_rev E = inst_rev inst /\
  io_char_signed (w_doc_io W d) = inst_char_signed inst /\
  w_tree_digest W (w_doc_io W d) = inst_tree inst.

(* ADR-015's one premise about the world, per (engine revision, image, architecture):
   wherever the model has a verdict, the oracle has no other one. It does not ask the
   model to decide every document (Stuck is outside the tier), and timeouts or refusals
   do not falsify it; an oracle that only ever times out satisfies it, which is why the
   corollary below says nothing about such runs (NOTE.md F12). *)
Definition FaithfulEngine (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle : Doc -> OracleOut -> Prop) : Prop :=
  forall d, Installed E W inst d ->
    forall v e, Protocol E O W d v e ->
      (oracle d (OVerdict v) \/ oracle d OTimeout \/ oracle d ORefused) /\
      (forall v', oracle d (OVerdict v') -> v' = v).

(* The cause, as a separate premise: the real log's first error (as the oracle's
   extractor reads it, C-181 on the track branches) is the model's. Not needed for the
   READY/NOT-READY corollary; needed to call a reported cause the real one. *)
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
| LvFile (name line col scan : Z)             (* name field, line number, loc - start,
                                                 state_field *)
| LvToks (ttype startp : Z) (rest : list Z).  (* token_type, start pointer, the tokens
                                                 not yet read *)

(* A token as the kernel sees it: a character with its category, or a control sequence
   BY NAME. A concrete cs token is cs_token_flag + a hash address, which depends on every
   name in the table (AI-2); the kernel never sees addresses. *)
Inductive ktok : Type := KChar (cat chr : Z) | KCs (name : list Z).

Record Layout : Type := mkLayout {
  l_stack : state -> option (list LevelView);  (* top first; None if unreadable *)
  l_tok : state -> Z -> option ktok;           (* decode one token (cs by name) *)
  l_toklist : state -> Z -> option (list Z);   (* the token list at a mem pointer *)
  l_cat : state -> Z -> option Z;              (* \catcode of byte b, from eqtb *)
  l_endlinechar : state -> option Z;           (* \endlinechar *)
  l_history : state -> option Z;               (* the global `history` *)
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

(* A scalar global is block g, cell 0 (Main.v: global_block). *)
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

(* A token-list level event: the step that PRODUCED a configuration pushed or popped a
   level, at [depth] = the number of levels below it. Holes and the output routine start
   at a push and end at a pop: macro_call's "Insert macro parameter" pushes the level
   and `goto restart` reads its first token in the same get_next (pdftex.web
   l.8781-8783), so no dispatch point ever sees an argument whole (review H3); and the
   pop of a level can happen inside a character loop's lookahead (review M5, F7). *)
Inductive LevelEvent : Type :=
| EvPush (ty startp : Z) (toks : list Z) (depth : nat)
| EvPop (ty startp : Z) (depth : nat).

(* The report's `step*` (§2.1), the subject of AI-7. A configuration may hold control
   state outside the PS store (AI-7's KILL line (c) is the case where it must). The
   observations [dispatch] and [lev] are AI-7's to define against the program text (its
   exposed control points); nothing here can check them, which NOTE.md lists. *)
Record Resumable : Type := mkRes {
  conf : Type;
  store : conf -> state;
  start : io -> conf;
  step : conf -> StepRes conf;
  (* main_control's dispatch points (pdftex.web l.28752-28753): Some None at big_switch,
     before get_x_token; Some (Some (cmd, chr, cs)) at reswitch, with that token already
     fetched; the character loop leaves by `goto reswitch` (l.28771) *)
  dispatch : conf -> option (option (Z * Z * Z));
  lev : conf -> option LevelEvent }.

Section Runs.
Variable R : Resumable.

(* [Until P Q c c']: c' is the first configuration after c (at least one step) where P
   holds; Q holds at c and at every configuration strictly between. *)
Inductive Until (P Q : conf R -> Prop) : conf R -> conf R -> Prop :=
| until_one : forall c c1, Q c -> step R c = SNext c1 -> P c1 -> Until P Q c c1
| until_more : forall c c1 c', Q c -> step R c = SNext c1 -> ~ P c1 ->
    Until P Q c1 c' -> Until P Q c c'.

Inductive HaltsBefore (P Q : conf R -> Prop) : conf R -> Z -> state -> Prop :=
| hb_now : forall c code st, Q c -> step R c = SHalted code st -> HaltsBefore P Q c code st
| hb_more : forall c c1 code st, Q c -> step R c = SNext c1 -> ~ P c1 ->
    HaltsBefore P Q c1 code st -> HaltsBefore P Q c code st.

Inductive StuckFrom : conf R -> stuck -> state -> Prop :=
| sf_now : forall c s st, step R c = SStuck s st -> StuckFrom c s st
| sf_more : forall c c1 s st, step R c = SNext c1 -> StuckFrom c1 s st -> StuckFrom c s st.

End Runs.

(* AI-7's agreement with exec under ∃ fuel: the first store is the job's, and halting and
   non-fuel Stuck coincide (review L3: this constrains `store` and `step`, not the
   observations `dispatch` and `lev`). *)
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

(* Bnd(s, p, τ) of §2.1: at a dispatch point, the input stack is the main file's level at
   (line, col) over the terminal level, with backed-up token lists τ on top (one
   \futurelet leaves two). Position is (line, col): input_ln strips trailing spaces and
   next_line appends \endlinechar (pdftex.web l.8811) (F4). *)
Definition Bnd (c : conf R) (main line col scan : Z) (tau : list (Z * list Z))
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  l_stack L (store R c) =
    Some (map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau
          ++ [LvFile main line col scan; LvTerminal]).

(* BndTok(s, ℓ, k) of §2.1: at a dispatch point, the top of the input stack is a
   token-list level of type [ty] with [rest] not yet read, over [depth] levels. *)
Definition BndTok (c : conf R) (ty startp : Z) (rest : list Z) (depth : nat)
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  exists below, l_stack L (store R c) = Some (LvToks ty startp rest :: below) /\
                List.length below = depth.

(* The third and fourth forms: right after a token-list level was pushed (a hole's or
   the output routine's start) or popped (their end). *)
Definition BndEvent (c : conf R) : Prop := exists e, lev R c = Some e.

Definition AtBoundary (c : conf R) : Prop :=
  (exists m l co s t p, Bnd c m l co s t p) \/ (exists ty sp r d p, BndTok c ty sp r d p) \/
  BndEvent c.

Definition hist_ok (c : conf R) : Prop :=
  exists h, l_history L (store R c) = Some h /\ h <= warning_issued.

Definition OutputStart (c : conf R) : Prop :=
  exists sp ts d, lev R c = Some (EvPush tt_output_text sp ts d).

(* A run from c pops a parameter level that was already on the stack at c. At a kernel
   boundary every parameter level belongs to an open hole (a macro whose arguments are
   not holes runs inside one summary), so this is a hole's end. *)
Definition PopsOwnParam (c c' : conf R) : Prop :=
  exists sp dp lvs, lev R c' = Some (EvPop tt_parameter sp dp) /\
    l_stack L (store R c) = Some lvs /\ (dp < List.length lvs)%nat.

End Boundaries.

(* ======================================================================== §5 tokens, Copy *)

(* The tokenization-time environment of §2.1 (review M2 of the scoping): what get_next
   reads besides the bytes. The catcodes alone do not fix the tokens (F5). *)
Record TokEnv : Type := mkTokEnv {
  te_cat : list Z;                    (* \catcode of bytes 0..255 *)
  te_endlinechar : Z;
  te_scan_state : Z }.                (* state_field when the scan began *)

(* An argument as the kernel cut it. [arg_toks] is what soundness rests on: a hole's
   tokens must equal the tokens the engine pushes (HoleStart, §9), which is the scoping's
   M2 correction made exact: never re-cut under a later table. [arg_env] records the
   environment the kernel derived them under; it is checked by a design requirement
   (arg_env_honest_stmt, §9), not by the composition (review M3). *)
Record Arg : Type := mkArg { arg_toks : list ktok; arg_env : TokEnv; arg_from_file : bool }.

(* Copy(Arg i, C_i) of §2.2, as a template. A copy made through \protected@write holds the
   \edef-EXPANSION of the argument, not its tokens (\label: only \thepage stays a token);
   a [CArgCopy] piece is therefore valid only where the summary's guards make the
   argument's expansion equal its tokens, e.g. a label key of characters (F17). *)
Inductive CTok : Type := CLit (t : ktok) | CArgCopy (a : Arg).
Definition CopyVal : Type := list CTok.

Fixpoint flatten (cv : CopyVal) : list ktok :=
  match cv with
  | [] => []
  | CLit t :: cv' => t :: flatten cv'
  | CArgCopy a :: cv' => arg_toks a ++ flatten cv'
  end.

(* ======================================================================== §6 read sets *)

(* The observation set of §4.1 (review M3 of the scoping): every cell read through
   cell_at, plus hp, fp, fsp, every block size consulted, and every field of the I/O
   record consulted. *)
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

Definition obs_agree (l : obsloc) (s1 s2 : state) : Prop :=
  match l with
  | OCell b o => cell_at s1 b o = cell_at s2 b o
  | OHp => hp s1 = hp s2
  | OFp => fp s1 = fp s2
  | OFsp => fsp s1 = fsp s2
  | OBsize b => bsize (hget s1 b) = bsize (hget s2 b)
  | OIo f => io_agree f (st_io s1) (st_io s2)
  end.

Definition agree_on (ls : list obsloc) (s1 s2 : state) : Prop :=
  Forall (fun l => obs_agree l s1 s2) ls.

(* key(Σ) = (segment kind, {(location, abstract value read)}). The guards are the
   summary's cases (§7), so they are not repeated in the key. *)
Record Key (SK AV : Type) : Type := mkKey { key_kind : SK; key_reads : list (obsloc * AV) }.
Arguments mkKey {SK AV}.
Arguments key_kind {SK AV}.
Arguments key_reads {SK AV}.

(* ======================================================================== §7 summaries *)

Definition Delta : Type := list (Z * (Z * Z)).   (* capacity global, (peak, end) increment *)

(* R of §2.2, RELATIVE to the state where the summary is used (review H4): [Post w d]
   applies the abstract write set w to the use-site state, so the post-state keeps the
   position in the body, everything the segment did not write, and the files written so
   far; [Ends rc pdf err w]: the job halts inside the segment, and the pass's abstract
   files are those of the use-site state with w applied (so earlier \immediate\writes
   are kept, F8); [Hole i w_h k]: the engine pushes argument i as a parameter level, in
   the state the use-site state becomes under w_h, and k gives the rest of the segment
   from the state where that level is popped. *)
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
| CutSeg (u : Seg SK)        (* the next segment, cut under the exact environment *)
| CutHoleEnd (depth : nat)   (* the parameter level at this depth was just popped *)
| CutBodyEnd                 (* no input left: a body must end its pass in a segment *)
| CutStuck.                  (* Stuck(catcode) and the like: outside the tier *)
Arguments CutSeg {SK} u.
Arguments CutHoleEnd {SK} depth.
Arguments CutBodyEnd {SK}.
Arguments CutStuck {SK}.

(* ======================================================================== §8 the kernel *)

Record Kernel (L : Layout) (R : Resumable) : Type := mkKernel {
  kA : Type;                     (* abstract states (they include the abstract files) *)
  kF : Type;                     (* abstract file systems (aux#) *)
  kWr : Type;                    (* abstract write sets *)
  kSK : Type;                    (* segment kinds; some are output-routine kinds *)
  kG : Type;                     (* guards *)
  kAV : Type;                    (* abstract values recorded in read sets *)
  kCfg : Type;                   (* a configuration: installation, class, preamble *)
  kBody : Type;                  (* a body, from \begin{document} on (F9) *)
  kCopyId : Type;
  (* computable side: the static kernel *)
  k_parse : Doc -> option (kCfg * kBody);         (* None: outside the tier *)
  k_init_files : kCfg -> kF;
  k_a0 : kCfg -> kF -> option kA;                 (* body-start state per pass (§5) *)
  k_apply : kA -> kWr -> kA;
  k_files : kA -> kF;
  k_cut : kBody -> kA -> CutRes kSK;
  k_cache : list (Key kSK kAV * Summary kG kWr kA);
  k_key_agrees : kA -> Key kSK kAV -> bool;       (* §4.1's reuse rule *)
  k_sk_eqb : kSK -> kSK -> bool;
  k_geval : kG -> kA -> Seg kSK -> option bool;   (* None: undecided *)
  k_cap_ok : kA -> Delta -> bool;
  k_depth : kA -> nat;                            (* levels below the input stack's top *)
  k_copies : kA -> list (kCopyId * CopyVal);
  k_is_output : kSK -> bool;
  k_fuel : nat;
  (* meaning side *)
  k_gamma : kA -> conf R -> Prop;
  k_gamma_files : kF -> fsnap -> Prop;
  k_av_gamma : kAV -> obsloc -> state -> Prop;    (* the observation at loc is in av *)
  k_gmean : kG -> conf R -> Seg kSK -> Prop;
  k_occurs : kBody -> Seg kSK -> conf R -> Prop;  (* the input at c is an occurrence of u *)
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
Arguments k_copies {L R} k _.          Arguments k_is_output {L R} k _.
Arguments k_fuel {L R} k.              Arguments k_gamma {L R} k _ _.
Arguments k_gamma_files {L R} k _ _.   Arguments k_av_gamma {L R} k _ _ _.
Arguments k_gmean {L R} k _ _ _.       Arguments k_occurs {L R} k _ _ _.
Arguments k_segend {L R} k _ _ _ _.    Arguments k_body_start {L R} k _ _ _.
Arguments k_inst {L R} k _.            Arguments k_copy_ptr {L R} k _ _.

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

(* The protocol's loop over an abstract pass, case for case as run_to_fixpoint, the
   cause of the last pass carried beside the verdict. Generic so that §11 can test it. *)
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

(* An open hole: the depth of its parameter level, and the rest of its summary. *)
Definition Frame : Type := (nat * (kA K -> Res (kWr K) (kA K)))%type.

(* §2.3's fold, ONE pass. [res] interprets a summary case at the use-site state [a]. *)
Fixpoint fold (n : nat) (B : kBody K) (fr : list Frame) (a : kA K) {struct n}
  : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match k_cut K B a with
    | CutStuck => POutside WCut
    | CutBodyEnd => POutside WNoEnd
    | CutHoleEnd d =>
      match fr with
      | [] => POutside WHole
      | (d', k) :: fr' => if Nat.eqb d d' then res n' B fr' a (k a) else POutside WHole
      end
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

(* §2.3's decide: the protocol's retry loop, one abstract start state per pass. *)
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

(* A hole starts where the engine pushes argument i as a parameter level whose tokens
   decode to the kernel's tokens for it (M2: the engine's own tokens, never a re-cut). *)
Definition HoleStart (u : Seg (kSK K)) (i : nat) (c : conf R) : Prop :=
  exists arg sp ts d,
    nth_error (sg_args u) i = Some arg /\
    lev R c = Some (EvPush tt_parameter sp ts d) /\
    decode L (store R c) ts = Some (arg_toks arg).

(* A hole ends where its level, at depth d, is popped: the first pop at that depth after
   its push is necessarily its own (a level pushed later sits deeper; review M4, M5). *)
Definition HoleEnd (d : nat) (c : conf R) : Prop :=
  exists sp, lev R c = Some (EvPop tt_parameter sp d).

Definition push_depth (c : conf R) : option nat :=
  match lev R c with Some (EvPush _ _ _ d) => Some d | _ => None end.

(* Where a segment's summary must stop: its own end, the output routine's start (so the
   routine is always a segment of its own, looked up at the state where it fires: there
   is no per-configuration page-safety assumption anywhere, review H2 of the scoping and
   L2 of this file's review), or the pop of a hole's level (so the continuation of the
   enclosing summary starts exactly there). *)
Definition SegEnd (B : kBody K) (u : Seg (kSK K)) (c c' : conf R) : Prop :=
  k_segend K B u c c' \/
  (k_is_output K (sg_kind u) = false /\ OutputStart R c') \/
  PopsOwnParam L R c c'.

(* What one case of a summary promises, from a configuration [c] that the use-site state
   [a] describes, for a segment whose end predicate is [endP]. *)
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
      exists c_h d,
        Until R (HoleStart u i) (fun x => hist_ok L R x /\ ~ endP x) c c_h /\
        push_depth c_h = Some d /\ k_gamma K (k_apply K a w_h) c_h /\
        forall c_after, Until R (HoleEnd d) (fun _ => True) c_h c_after ->
          forall a_after, k_gamma K a_after c_after ->
            SoundRes endP u a_after c_after (k a_after)
  end.

Definition FirstCase (c : conf R) (u : Seg (kSK K)) (cs : Summary (kG K) (kWr K) (kA K))
    (r : Res (kWr K) (kA K)) : Prop :=
  exists pre g post, cs = pre ++ (g, r) :: post /\ k_gmean K g c u /\
                     Forall (fun e => ~ k_gmean K (fst e) c u) pre.

Definition KeyHolds (key : Key (kSK K) (kAV K)) (c : conf R) : Prop :=
  Forall (fun p => k_av_gamma K (snd p) (fst p) (store R c)) (key_reads key).

(* Sound Σ (§2.2), KEYED BY READ SET (review M3): from EVERY configuration at a
   boundary whose observations match the key, where an occurrence of u starts, and from
   every abstract state describing it, the case it selects is kept. *)
Definition SoundEntry (key : Key (kSK K) (kAV K)) (cs : Summary (kG K) (kWr K) (kA K))
  : Prop :=
  forall B u c a r,
    k_sk_eqb K (key_kind key) (sg_kind u) = true ->
    KeyHolds key c -> k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    FirstCase c u cs r -> SoundRes (SegEnd B u c) u a c r.

(* ---- the obligations decide rests on ---- *)

(* Every cached entry is sound wherever its read set holds (summarize_sound and the
   frame lemma, AI-1; cache integrity §4.4). Output-routine entries included. *)
Definition cache_sound_stmt : Prop :=
  forall key cs, In (key, cs) (k_cache K) -> SoundEntry key cs.

(* The reuse rule is sound: where the kernel says a key agrees, the read set holds. *)
Definition key_agrees_sound_stmt : Prop :=
  forall a key c, k_key_agrees K a key = true -> k_gamma K a c -> KeyHolds key c.

Definition guard_sound_stmt : Prop :=
  forall g a u b B, k_geval K g a u = Some b ->
    forall c, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
      (k_gmean K g c u <-> b = true).

(* The cut is exact, per state (this also states the hole end that version 1 could not,
   review F11): CutHoleEnd d means the engine has just popped a parameter level at d. *)
Definition cut_sound_stmt : Prop :=
  forall B a c, k_gamma K a c -> AtBoundary L R c ->
    match k_cut K B a with
    | CutSeg u => k_occurs K B u c
    | CutHoleEnd d => HoleEnd d c
    | _ => True
    end.

Definition segend_boundary_stmt : Prop :=
  forall B u c c', k_segend K B u c c' -> AtBoundary L R c'.

(* The output routine is cut as an output kind where it starts, and such a segment ends
   where its own level is popped ("Resume the page builder", pdftex.web l.28645-28666;
   the routine may fire again from build_page there, as a new segment). *)
Definition output_segments_stmt : Prop :=
  (forall B a c u, k_gamma K a c -> OutputStart R c -> k_cut K B a = CutSeg u ->
     k_is_output K (sg_kind u) = true) /\
  (forall B u c c', k_is_output K (sg_kind u) = true ->
     (k_segend K B u c c' <->
      exists sp ts dp sp', lev R c = Some (EvPush tt_output_text sp ts dp) /\
                           lev R c' = Some (EvPop tt_output_text sp' dp))).

Definition gamma_copies_stmt : Prop :=
  forall a c, k_gamma K a c ->
    forall cid cv, In (cid, cv) (k_copies K a) ->
      exists p ts, k_copy_ptr K c cid = Some p /\ l_toklist L (store R c) p = Some ts /\
                   decode L (store R c) ts = Some (flatten cv).

Definition depth_sound_stmt : Prop :=
  forall a c, k_gamma K a c ->
    exists lvs, l_stack L (store R c) = Some lvs /\ List.length lvs = S (k_depth K a).

Definition cap_ok_sound_stmt : Prop :=
  forall a d c, k_cap_ok K a d = true -> k_gamma K a c -> caps_complete d /\ caps_fit d c.

(* Per-pass start states (§2.4, §5): for every file system the abstract files allow, the
   pass's run of the WORLD's job reaches the body start, without an error, in γ(a0). *)
Definition a0_sound_stmt : Prop :=
  forall d cfg B f fs a,
    k_parse K d = Some (cfg, B) -> k_gamma_files K f fs -> k_a0 K cfg f = Some a ->
    exists c, Until R (k_body_start K cfg B) (hist_ok L R) (start R (pass_io W d fs)) c /\
              AtBoundary L R c /\ k_gamma K a c.

Definition init_files_sound_stmt : Prop :=
  forall d cfg B, k_parse K d = Some (cfg, B) ->
    k_gamma_files K (k_init_files K cfg) (io_fs (w_doc_io W d)).

(* The kernel names the installation the world's job runs on (ruling 2026-11-07, item 5). *)
Definition parse_installed_stmt : Prop :=
  forall d cfg B, k_parse K d = Some (cfg, B) -> Installed E W (k_inst K cfg) d.

Record Obligations : Prop := mkObligations {
  ob_world : world_pass1_stmt W;
  ob_fuel : fuel_monotone_stmt E;
  ob_ai7 : ai7_agrees_stmt E R;
  ob_cache : cache_sound_stmt;
  ob_keys : key_agrees_sound_stmt;
  ob_guard : guard_sound_stmt;
  ob_cut : cut_sound_stmt;
  ob_segend : segend_boundary_stmt;
  ob_output : output_segments_stmt;
  ob_copies : gamma_copies_stmt;
  ob_depth : depth_sound_stmt;
  ob_caps : cap_ok_sound_stmt;
  ob_a0 : a0_sound_stmt;
  ob_init : init_files_sound_stmt;
  ob_inst : parse_installed_stmt }.

(* A DESIGN REQUIREMENT, not used by the composition: the environment an argument read
   from the main file was tokenized under is the engine's at the segment's start (no
   assignment runs between a command's dispatch and macro_call's scan of its arguments).
   It makes the kernel's derivation of arg_toks checkable; soundness rests on HoleStart's
   token equality, not on this (review M3). *)
Definition env_holds (env : TokEnv) (c : conf R) : Prop :=
  (forall b, 0 <= b < 256 -> l_cat L (store R c) b = Some (nth (Z.to_nat b) (te_cat env) 0)) /\
  l_endlinechar L (store R c) = Some (te_endlinechar env) /\
  exists lvs nm ln co, l_stack L (store R c) = Some lvs /\
    In (LvFile nm ln co (te_scan_state env)) lvs.

Definition arg_env_honest_stmt : Prop :=
  forall B u c i arg, k_occurs K B u c -> nth_error (sg_args u) i = Some arg ->
    arg_from_file arg = true -> env_holds (arg_env arg) c.

(* ======================================================================== §10 theorems *)

(* One pass is exact (the induction on segments of §2.3). *)
Definition kpass_exact_stmt : Prop :=
  Obligations ->
  forall d cfg B f rc pdf err f',
    k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = PEnded rc pdf err f' ->
    forall fs, k_gamma_files K f fs ->
      exists fs', Pass E O W d fs (PO rc pdf err fs') /\ k_gamma_files K f' fs'.

Definition is_outside (v : KVerdict) : bool :=
  match v with KOutside _ => true | _ => false end.

(* §2.3's static_decider_exact, over EVERY document: inside the tier, the kernel's
   verdict is the protocol's, and the cause it reports is the model's last-pass error. *)
Definition static_decider_exact_stmt : Prop :=
  Obligations ->
  forall d, is_outside (decide_doc L R K d) = false ->
    (decide_doc L R K d = KReady <-> exists e, Protocol E O W d VCompiles e) /\
    (forall rc pdf err,
       decide_doc L R K d = KNotReady rc pdf err <-> Protocol E O W d (VFails rc pdf) err).

(* §2.3's corollary, against the real pdflatex (review L1: READY rules out every other
   verdict the oracle may give; a timeout or refusal is not a verdict). *)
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

(* AI-0c part 2's PASS clause "0 contradictions with the oracle on the battery". The
   oracle grades (rc, PDF) only, so only those are compared. *)
Record Witness : Type := mkWitness { w_doc : Doc; w_grade : OracleOut }.

Definition agrees_with (v : KVerdict) (g : OracleOut) : Prop :=
  match v, g with
  | KOutside _, _ => True
  | _, (OTimeout | ORefused) => True      (* no grade: no contradiction possible; such a
                                             witness does not count toward the PASS *)
  | KReady, OVerdict VCompiles => True
  | KNotReady rc pdf _, OVerdict (VFails rc' pdf') => rc = rc' /\ pdf = pdf'
  | _, _ => False
  end.

Definition ai0c_no_contradiction_stmt (battery : list Witness) : Prop :=
  forall w, In w battery -> agrees_with (decide_doc L R K (w_doc w)) (w_grade w).

End Judgement.

(* ======================================================================== §11 tests *)

(* Computations, not theorems: the functional loop on run_to_fixpoint's cases. The
   abstract file system is a pass counter. *)

(* h1-multipass.tex: pass 1 fails (no .aux yet), pass 2 compiles, the confirming pass 3
   compiles: Compiles. The scoping's first version ("every pass compiles") said NOT-READY. *)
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

(* An Outside pass anywhere is Outside for the job, even after a failure. *)
Definition toy_out (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => POutside WNoSummary end.
Example outside_later : protocol_loop toy_out O = KOutside WNoSummary := eq_refl.

(* The relational loop, on the same patterns, as derivations (review: ProtocolFrom was
   untested). Each test applies LoopRel's constructors to a toy pass relation. *)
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
