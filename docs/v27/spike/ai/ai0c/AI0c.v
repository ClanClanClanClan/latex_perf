(* AI-0c part 1 (OPEN-129): the Coq STATEMENTS of the multi-pass and output-routine
   treatment, as row AI-0c of AI-scoping.md §8.2 lists them (spike/v27165-ai-scoping,
   b3828c3b): `decide` with the protocol's retry loop and per-pass start states (§2.3),
   `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
   output-routine summaries keyed by read set (§2.4, §3.3), over the types of Interp.v
   (h2/coq at f4f50725), with `step*` as a parameter.

   NO PROOFS. Every statement is a Definition of a Prop (`..._stmt`), so nothing here can
   be mistaken for a proved result, and `Print Assumptions` has nothing to report. The
   only proof terms are the `Example`s of §11: computations that test this file's own
   definitions (the retry loop against run_to_fixpoint's cases), closed by eq_refl.

   What is a PARAMETER (does not exist yet), gathered in records:
   - [Engine]      the translated program and its C boundary (Main.v's `run` is one);
   - [Observation] what the oracle reads at the end of a pass (PDF written, first error,
                   the files the next pass sees);
   - [Layout]      readers of TeX's data structures from a PS [state] (from ProgGlobals.v);
   - [Resumable]   AI-7's resumable semantics, the report's `step*` (§2.1: none exists);
   - [Kernel]      the abstract domain, the cut, the summary cache (AI-1, AI-2, AI-3).
   What is DEFINED here, and so fixed by this file:
   - the protocol, exactly as _oracle.run_to_fixpoint runs it, over Interp.v's `callp`,
     with ∃ fuel per pass (§0-§1);
   - the boundary forms Bnd and BndTok over the input stack, including a pending token
     (§4); the hole start and end (§4);
   - the tokenization-time environment and the kernel's tokens (§3), Copy token lists and
     their concretisation (§5);
   - the observation set of §4.1 over PS's state, the read-set key and the cache lookup
     (§6);
   - the summary type and the judgement `Sound` (§7), the fold and `decide` with its
     retry loop (§8);
   - the obligations and the theorem statements, `FaithfulEngine` and the corollary
     (§9-§10).
   NOTE.md beside this file maps every definition to its section of AI-scoping.md and
   lists what the report leaves undefined or contradictory (findings F1-F16). *)

From Coq Require Import ZArith List Bool PArray.
From PS Require Import Syntax Values Interp.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================== §0 engine *)

(* The translated program and its C boundary: Main.v's `run` is
   `callp procs_array nglobals ext fuel P_mainbody [] (initial_state x)`. *)
Record Engine : Type := mkEngine {
  e_procs : array proc;
  e_strings_base : Z;
  e_ext : (Z -> list cell -> state -> eres) -> Z -> list xarg -> state -> eres;
  e_main : Z;                         (* P_mainbody *)
  e_init : io -> state;               (* Main.initial_state *)
  e_rev : list Z }.                   (* the pdfTeX source revision it was translated from *)

(* One pass: the whole job, run by exec with a fuel bound. *)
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

(* ======================================================================== §1 the protocol *)

Definition fsnap : Type := list (list Z * list Z).   (* io_fs: name, contents *)

(* A pass is a new process: the job's io with the file system the previous pass left.
   Everything else (argv, environment, kpathsea tables, clock readings under E10's fixed
   clock, C-internal state) is the job's own, the same for every pass. *)
Definition with_fs (x : io) (fs : fsnap) : io :=
  mkio (io_out x) (io_stdin x) (io_argv x) (io_char_signed x) (io_files x)
       (io_next_handle x) fs (io_env x) (io_kpse x) (io_kpsefind x) (io_in x)
       (io_gz x) (io_clock x) (io_cstate x).

(* "Exactly why": the first error the pass printed, as the log shows it. *)
Record ErrInfo : Type := mkErr {
  er_msg : list Z;                    (* the bytes print_err printed *)
  er_context : list (list Z);         (* show_context's lines *)
  er_line : option Z }.               (* the l.N it printed, if any *)

(* What the oracle observes at the end of a pass (scripts/tools/_oracle.py). *)
Record Observation : Type := mkObs {
  ob_pdf : state -> bool;             (* OracleRun.pdf: pdf_written, from the pass's own
                                         terminal output and log (C-99) *)
  ob_err : state -> option ErrInfo;   (* the first error (diff_real_roots, C-181) *)
  ob_files : state -> fsnap }.        (* the files the next pass sees: the pass's
                                         snapshot with every file it wrote replaced, and
                                         the .pdf and .log removed (run_pdflatex, C-95) *)

Inductive PassEnd : Type := PE (rc : Z) (pdf : bool) (err : option ErrInfo) (files : fsnap).

(* A pass ends when the job halts (web2c's do_final_end: uexit 1 if history is
   error_message_issued or worse, else 0; tex.ch l.858-865). A run that is Stuck, out of
   fuel at every fuel, or that returns without halting has no PassEnd. *)
Definition Pass (E : Engine) (O : Observation) (x : io) (fs : fsnap) (r : PassEnd) : Prop :=
  exists fuel code st, job E fuel (with_fs x fs) = EHalt code st /\
    r = PE code (ob_pdf O st) (ob_err O st) (ob_files O st).

(* The grade: OracleRun.compiles is `rc == 0 and pdf`. A pass with rc 0 and no PDF
   ("No pages of output.") is not Compiles. *)
Inductive Verdict : Type := VCompiles | VFails (rc : Z) (pdf : bool) (err : option ErrInfo).

Definition verdict_of (rc : Z) (pdf : bool) (err : option ErrInfo) : Verdict :=
  if (rc =? 0) && pdf then VCompiles else VFails rc pdf err.

Definition max_passes : nat := 3.     (* _oracle.MAX_PASSES *)

(* _oracle.run_to_fixpoint (origin/main 15c59737, scripts/tools/_oracle.py l.1673-1699):
   up to 3 passes, stopping at the first rc 0; if none had rc 0 the verdict is the 3rd
   pass's (rc, pdf); otherwise ONE confirming pass, whose (rc, pdf) is the verdict. Each
   pass starts from the files the previous one left, a failed pass's included. [k] counts
   the passes already run. *)
Inductive ProtocolFrom (E : Engine) (O : Observation) (x : io) : nat -> fsnap -> Verdict -> Prop :=
| pr_fail_last : forall k fs rc pdf err fs',
    Pass E O x fs (PE rc pdf err fs') -> rc <> 0 -> S k = max_passes ->
    ProtocolFrom E O x k fs (VFails rc pdf err)
| pr_retry : forall k fs rc pdf err fs' v,
    Pass E O x fs (PE rc pdf err fs') -> rc <> 0 -> (S k < max_passes)%nat ->
    ProtocolFrom E O x (S k) fs' v -> ProtocolFrom E O x k fs v
| pr_confirm : forall k fs pdf err fs' rc2 pdf2 err2 fs'',
    Pass E O x fs (PE 0 pdf err fs') -> Pass E O x fs' (PE rc2 pdf2 err2 fs'') ->
    ProtocolFrom E O x k fs (verdict_of rc2 pdf2 err2).

Definition Protocol (E : Engine) (O : Observation) (x : io) (v : Verdict) : Prop :=
  ProtocolFrom E O x 0 (io_fs x) v.

(* By determinism of exec and fuel monotonicity, the protocol has at most one verdict. *)
Definition protocol_functional_stmt (E : Engine) (O : Observation) : Prop :=
  forall x v1 v2, Protocol E O x v1 -> Protocol E O x v2 -> v1 = v2.

(* The world. The oracle may time out (300 s per pass) or refuse a run as
   nondeterministic (C-196, accepted 2026-11-07); neither has a model counterpart. *)
Inductive OracleOut : Type := OVerdict (v : Verdict) | OTimeout | ORefused.

(* Owner ruling of 2026-11-07, item 5: a verdict names its installation. *)
Record Installation : Type := mkInst {
  inst_rev : list Z;                  (* pdfTeX source revision *)
  inst_char_signed : bool;            (* the architecture's plain char (x86_64: signed) *)
  inst_tree : list Z }.               (* digest of the TeX tree the job reads *)

Definition Installed (E : Engine) (tree_digest : io -> list Z) (inst : Installation) (x : io)
  : Prop :=
  e_rev E = inst_rev inst /\ io_char_signed x = inst_char_signed inst /\
  tree_digest x = inst_tree inst.

(* ADR-015's one premise about the world, per (engine revision, image, architecture):
   wherever the model has a verdict, the oracle has no other verdict. It does not ask the
   model to have a verdict on every document (an unmodelled external is Stuck, which is
   outside the tier, not a fault of the premise), and a timeout or a refusal does not make
   it false by itself (NOTE.md F12). *)
Definition FaithfulEngine (E : Engine) (O : Observation) (tree_digest : io -> list Z)
    (inst : Installation) (oracle : io -> OracleOut -> Prop) : Prop :=
  forall x, Installed E tree_digest inst x ->
    forall v, Protocol E O x v ->
      (oracle x (OVerdict v) \/ oracle x OTimeout \/ oracle x ORefused) /\
      (forall v', oracle x (OVerdict v') -> v' = v).

(* ======================================================================== §2 layout *)

(* tex.web's token_type codes (pdftex.web l.7948-7954) and history codes (l.1936-1939). *)
Definition tt_parameter : Z := 0.
Definition tt_backed_up : Z := 3.
Definition tt_macro : Z := 5.
Definition tt_output_text : Z := 6.
Definition warning_issued : Z := 1.

(* One level of TeX's input stack, as the kernel needs to see it. *)
Inductive LevelView : Type :=
| LvTerminal                                  (* level 0: the terminal / first line *)
| LvFile (name line col scan : Z)             (* name field, line number, loc - start,
                                                 state_field (mid_line, skip_blanks,
                                                 new_line) *)
| LvToks (ttype startp : Z) (rest : list Z).  (* token_type, start pointer (the level's
                                                 identity), the tokens not yet read *)

(* A token as the kernel sees it: a character with its category, or a control sequence
   BY NAME. A concrete cs token is cs_token_flag + a hash address, which depends on every
   name in the table (AI-2); the kernel never sees addresses. *)
Inductive ktok : Type := KChar (cat chr : Z) | KCs (name : list Z).

Record Layout : Type := mkLayout {
  l_stack : state -> option (list LevelView);  (* top first; None if unreadable *)
  l_tok : state -> Z -> option ktok;           (* decode one token (cs by name, via text(p)) *)
  l_toklist : state -> Z -> option (list Z);   (* the token list at a mem pointer *)
  l_cat : state -> Z -> option Z;              (* \catcode of byte b, from eqtb *)
  l_history : state -> option Z;               (* the global `history` *)
  l_caps : list (Z * Z) }.                     (* capacity globals and their limits, §3.5 *)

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

(* The report's `step*` (§2.1): a resumable semantics, the subject of AI-7. A
   configuration may hold control state outside the PS store (AI-7's KILL line (c) is
   exactly the case where it must); [store] is its PS state. *)
Record Resumable : Type := mkRes {
  conf : Type;
  store : conf -> state;
  start : io -> conf;                     (* the job's first configuration *)
  step : conf -> StepRes conf;            (* one step: a function, so determinism is free *)
  (* main_control's dispatch points (pdftex.web l.28745-28749): Some None at big_switch,
     before get_x_token; Some (Some (cmd, chr, cs)) at reswitch, with that token already
     fetched; None elsewhere. The character loop leaves by `goto reswitch` when it fetches
     a non-character (l.28771), so big_switch alone misses every boundary after a run of
     characters (NOTE.md F3). *)
  dispatch : conf -> option (option (Z * Z * Z));
  (* at [c], macro_call has just stored its argument [i] (0-based), with token list [ts] *)
  arg_scanned : conf -> nat -> list Z -> Prop }.

Section Runs.
Variable R : Resumable.

(* [Until P Q c c']: c' is the first configuration after c (at least one step) where P
   holds; Q holds at c and at every configuration strictly between. *)
Inductive Until (P Q : conf R -> Prop) : conf R -> conf R -> Prop :=
| until_one : forall c c1, Q c -> step R c = SNext c1 -> P c1 -> Until P Q c c1
| until_more : forall c c1 c', Q c -> step R c = SNext c1 -> ~ P c1 ->
    Until P Q c1 c' -> Until P Q c c'.

(* The run from c halts, with no configuration after c satisfying P, Q all along. *)
Inductive HaltsBefore (P Q : conf R -> Prop) : conf R -> Z -> state -> Prop :=
| hb_now : forall c code st, Q c -> step R c = SHalted code st -> HaltsBefore P Q c code st
| hb_more : forall c c1 code st, Q c -> step R c = SNext c1 -> ~ P c1 ->
    HaltsBefore P Q c1 code st -> HaltsBefore P Q c code st.

Inductive StuckFrom : conf R -> stuck -> state -> Prop :=
| sf_now : forall c s st, step R c = SStuck s st -> StuckFrom c s st
| sf_more : forall c c1 s st, step R c = SNext c1 -> StuckFrom c1 s st -> StuckFrom c s st.

End Runs.

(* AI-7's agreement with exec under ∃ fuel: halting and non-fuel Stuck coincide. *)
Definition ai7_agrees_stmt (E : Engine) (R : Resumable) : Prop :=
  forall x,
    (forall code st,
       (exists fuel, job E fuel x = EHalt code st) <->
       HaltsBefore R (fun _ => False) (fun _ => True) (start R x) code st) /\
    (forall s st,
       (exists fuel, job E fuel x = EStk s st /\ stuck_is_fuel s = false) <->
       StuckFrom R (start R x) s st).

(* ======================================================================== §4 boundaries *)

Section Boundaries.
Variables (L : Layout) (R : Resumable).

(* Bnd(s, p, τ) of §2.1: at a dispatch point; the input stack is the main file's level at
   (line, col) over the terminal level, with backed-up token lists τ on top (one
   \futurelet leaves two, tex.web §1221); no macro or parameter level. Position is
   (line, col), not a byte offset: input_ln strips trailing spaces and appends
   \endlinechar when it loads a line (NOTE.md F4). [pend] is the token already fetched at
   reswitch, if any. *)
Definition Bnd (c : conf R) (main line col scan : Z) (tau : list (Z * list Z))
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  l_stack L (store R c) =
    Some (map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau
          ++ [LvFile main line col scan; LvTerminal]).

(* BndTok(s, ℓ, k) of §2.1, generalised: at a dispatch point, the top of the input stack
   is a token-list level of type [ty] (parameter for a hole, output_text for the output
   routine, every_par_text, ...), identified by its start pointer, with [rest] not yet
   read, over [depth] other levels. The offset k of the report is |ℓ₀| - |rest|. *)
Definition BndTok (c : conf R) (ty startp : Z) (rest : list Z) (depth : nat)
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  exists below, l_stack L (store R c) = Some (LvToks ty startp rest :: below) /\
                List.length below = depth.

Definition AtBoundary (c : conf R) : Prop :=
  (exists m l co s t p, Bnd c m l co s t p) \/ (exists ty sp r d p, BndTok c ty sp r d p).

Definition hist_ok (c : conf R) : Prop :=
  exists h, l_history L (store R c) = Some h /\ h <= warning_issued.

Definition on_stack (startp : Z) (c : conf R) : Prop :=
  exists lvs ty rest, l_stack L (store R c) = Some lvs /\ In (LvToks ty startp rest) lvs.

End Boundaries.

(* ======================================================================== §5 tokens, Copy *)

(* The tokenization-time environment of §2.1 (review M2): what get_next reads besides
   the bytes. The report calls it "the table"; the catcodes alone do not determine the
   tokens (NOTE.md F5). *)
Record TokEnv : Type := mkTokEnv {
  te_cat : list Z;                    (* \catcode of bytes 0..255 *)
  te_endlinechar : Z;                 (* appended by input_ln to each line it loads *)
  te_scan_state : Z }.                (* state_field when the scan began *)

(* An argument as the kernel cut it: its tokens, and the environment it derived them
   under. For an argument read from the file that is the environment at the moment the
   engine's scanner read it; for one read from a token list, the environment of the
   list's own tokenization (NOTE.md F6). The obligation is that the engine's tokens decode
   to [arg_toks] (HoleStart, §7; occurs_tokens_stmt, §9). *)
Record Arg : Type := mkArg { arg_toks : list ktok; arg_env : TokEnv }.

(* Copy(Arg i, C_i) of §2.2, generalised to a template: a token list some of whose pieces
   are copies of arguments (\label{#1} stores `\newlabel{#1}{{\@currentlabel}{\thepage}}`
   in a write whatsit, not #1 alone). *)
Inductive CTok : Type := CLit (t : ktok) | CArgCopy (a : Arg).
Definition CopyVal : Type := list CTok.

Fixpoint flatten (cv : CopyVal) : list ktok :=
  match cv with
  | [] => []
  | CLit t :: cv' => t :: flatten cv'
  | CArgCopy a :: cv' => arg_toks a ++ flatten cv'
  end.

(* ======================================================================== §6 read sets *)

(* The observation set of §4.1 (review M3): every cell read through cell_at, plus hp, fp,
   fsp, every block size consulted, and every field of the I/O record consulted. *)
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

(* key(Σ) = (segment kind, canonical {(location, abstract value read)}). The guards are
   the summary's cases (§7), so they are not repeated in the key. *)
Record Key (SK AV : Type) : Type := mkKey { key_kind : SK; key_reads : list (obsloc * AV) }.
Arguments mkKey {SK AV}.
Arguments key_kind {SK AV}.
Arguments key_reads {SK AV}.

(* ======================================================================== §7 summaries *)

(* Per capacity global: (peak increment, final increment), relative to the entry (§3.5;
   §3.5's corrections make some counters high-water marks or allocator bounds). *)
Definition Delta : Type := list (Z * (Z * Z)).

(* R of §2.2. [Ends] covers both `Fatal m c l` and `EndDoc`: the job halts inside the
   segment, with these observations, leaving these abstract files (a failed pass's partial
   output included, NOTE.md F8). [Hole i a_h k]: the engine starts executing argument i
   as body text, from a state in γ(a_h); k gives the rest of the segment from the state
   at the hole's end. *)
Inductive Res (A F : Type) : Type :=
| Post (a' : A) (d : Delta)
| Ends (rc : Z) (pdf : bool) (err : option ErrInfo) (files : F)
| Hole (i : nat) (a_h : A) (k : A -> Res A F).
Arguments Post {A F} a' d.
Arguments Ends {A F} rc pdf err files.
Arguments Hole {A F} i a_h k.

Record Seg (SK : Type) : Type := mkSeg { sg_kind : SK; sg_args : list Arg }.
Arguments mkSeg {SK}.
Arguments sg_kind {SK}.
Arguments sg_args {SK}.

(* Σ = Guarded [(g1, R1); ...; (gk, Rk)], k ≤ K. *)
Definition Summary (G A F : Type) : Type := list (G * Res A F).
Definition K_cases : nat := 64.

Inductive CutRes (SK : Type) : Type :=
| CutSeg (u : Seg SK)        (* the next segment, cut under the exact environment *)
| CutHoleEnd                 (* the innermost open hole's argument is exhausted *)
| CutBodyEnd                 (* no bytes left: a body must end its pass in a segment *)
| CutStuck.                  (* Stuck(catcode) and the like: outside the tier *)
Arguments CutSeg {SK} u.
Arguments CutHoleEnd {SK}.
Arguments CutBodyEnd {SK}.
Arguments CutStuck {SK}.

(* The static kernel and the meaning it claims. Computable fields first, then the
   relations that give them meaning; §9 states what must hold between the two. *)
Record Kernel (L : Layout) (R : Resumable) : Type := mkKernel {
  kA : Type;                     (* abstract states *)
  kF : Type;                     (* abstract file systems (aux#) *)
  kSK : Type;                    (* segment kinds; some are output-routine kinds *)
  kG : Type;                     (* guards *)
  kAV : Type;                    (* abstract values, as recorded in read sets *)
  kCfg : Type;                   (* a configuration: installation, class, preamble *)
  kBody : Type;                  (* a body B, from \begin{document} on (NOTE.md F9) *)
  kCopyId : Type;                (* where an abstract state keeps a Copy *)
  k_init_files : kCfg -> kF;                     (* pass 1: no .aux *)
  k_a0 : kCfg -> kF -> option kA;                (* body-start state per pass (§5) *)
  k_cut : kBody -> kA -> CutRes kSK;
  k_cache : list (Key kSK kAV * Summary kG kA kF);
  k_key_agrees : kA -> Key kSK kAV -> bool;      (* §4.1's reuse rule *)
  k_sk_eqb : kSK -> kSK -> bool;
  k_geval : kG -> kA -> Seg kSK -> option bool;  (* None: undecided (the report's fork) *)
  k_cap_ok : kA -> Delta -> bool;
  k_depth : kA -> nat;                           (* depth of the abstract input stack *)
  k_copies : kA -> list (kCopyId * CopyVal);
  k_is_output : kSK -> bool;                     (* output-routine segment kinds *)
  k_fuel : nat;                                  (* the fold's own bound *)
  k_gamma : kA -> conf R -> Prop;
  k_gamma_files : kF -> fsnap -> Prop;
  k_gmean : kG -> conf R -> Seg kSK -> Prop;     (* what a guard says of a configuration *)
  k_occurs : kBody -> Seg kSK -> conf R -> Prop; (* the input at c is an occurrence of u *)
  k_segend : kBody -> Seg kSK -> conf R -> conf R -> Prop;
                                                 (* c' is the boundary right after the
                                                    occurrence of u that starts at c *)
  k_body_start : kCfg -> kBody -> conf R -> Prop;
  k_job : kCfg -> kBody -> io -> Prop;           (* x is the job of P ++ B in cfg *)
  k_inst : kCfg -> Installation;
  k_copy_ptr : conf R -> kCopyId -> option Z }.  (* where the copy is in mem *)

Arguments kA {L R} k.            Arguments kF {L R} k.
Arguments kSK {L R} k.           Arguments kG {L R} k.
Arguments kAV {L R} k.           Arguments kCfg {L R} k.
Arguments kBody {L R} k.         Arguments kCopyId {L R} k.
Arguments k_init_files {L R} k _.        Arguments k_a0 {L R} k _ _.
Arguments k_cut {L R} k _ _.             Arguments k_cache {L R} k.
Arguments k_key_agrees {L R} k _ _.      Arguments k_sk_eqb {L R} k _ _.
Arguments k_geval {L R} k _ _ _.         Arguments k_cap_ok {L R} k _ _.
Arguments k_depth {L R} k _.             Arguments k_copies {L R} k _.
Arguments k_is_output {L R} k _.         Arguments k_fuel {L R} k.
Arguments k_gamma {L R} k _ _.           Arguments k_gamma_files {L R} k _ _.
Arguments k_gmean {L R} k _ _ _.         Arguments k_occurs {L R} k _ _ _.
Arguments k_segend {L R} k _ _ _ _.      Arguments k_body_start {L R} k _ _ _.
Arguments k_job {L R} k _ _ _.           Arguments k_inst {L R} k _.
Arguments k_copy_ptr {L R} k _ _.

(* ======================================================================== §8 fold, decide *)

Inductive Why : Type :=
| WFuel | WCut | WNoEnd | WHole | WNoSummary | WTooManyCases | WNoCase | WUndecided
| WCapacity | WPreamble.

Inductive PassRes (F : Type) : Type :=
| POutside (w : Why)
| PEnded (rc : Z) (pdf : bool) (err : option ErrInfo) (files : F).
Arguments POutside {F} w.
Arguments PEnded {F} rc pdf err files.

Inductive KVerdict : Type :=
| KReady | KNotReady (rc : Z) (pdf : bool) (err : option ErrInfo) | KOutside (w : Why).

Definition kverdict_of (rc : Z) (pdf : bool) (err : option ErrInfo) : KVerdict :=
  if (rc =? 0) && pdf then KReady else KNotReady rc pdf err.

(* The protocol's loop over an abstract pass, case for case as run_to_fixpoint: up to
   [left] passes to the first rc 0; the last failed pass's (rc, pdf) if none; else one
   confirming pass, whose (rc, pdf) decides. Each pass starts from the abstract files the
   previous pass left, a failed pass's included (review H1). An Outside pass is Outside
   for the job. Generic in the abstract file type so that §11 can test it. *)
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

(* Lookup by read-set key (§4.1): the first cache entry of the segment's kind whose key
   agrees with the abstract state here. An output-routine segment is looked up the same
   way, at the state where the routine fires: there is no per-configuration page-safety
   assumption anywhere in this file (review H2). *)
Definition lookup (sk : kSK K) (a : kA K) : option (Summary (kG K) (kA K) (kF K)) :=
  match find (fun e => k_sk_eqb K (key_kind (fst e)) sk && k_key_agrees K a (fst e))
             (k_cache K) with
  | Some e => Some (snd e)
  | None => None
  end.

Inductive Sel (X : Type) : Type := SelOk (x : X) | SelNone | SelUndecided.
Arguments SelOk {X} x.
Arguments SelNone {X}.
Arguments SelUndecided {X}.

(* "the first case of Σ whose guard holds"; a guard the kernel cannot decide before a
   true one stops the pass Outside. *)
Fixpoint select (a : kA K) (u : Seg (kSK K)) (cs : Summary (kG K) (kA K) (kF K))
  : Sel (Res (kA K) (kF K)) :=
  match cs with
  | [] => SelNone
  | (g, r) :: cs' =>
    match k_geval K g a u with
    | Some true => SelOk r
    | Some false => select a u cs'
    | None => SelUndecided
    end
  end.

Definition Frame : Type := (nat * (kA K -> Res (kA K) (kF K)))%type.

(* §2.3's fold, ONE pass. Frames are the open holes, innermost first, each with the
   abstract input-stack depth at its start and the continuation of its summary. *)
Fixpoint fold (n : nat) (B : kBody K) (fr : list Frame) (a : kA K) {struct n}
  : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match k_cut K B a with
    | CutStuck => POutside WCut
    | CutBodyEnd => POutside WNoEnd
    | CutHoleEnd =>
      match fr with
      | [] => POutside WHole
      | (d, k) :: fr' =>
        if Nat.eqb (k_depth K a) d then res n' B fr' a (k a) else POutside WHole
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
with res (n : nat) (B : kBody K) (fr : list Frame) (a : kA K) (r : Res (kA K) (kF K))
  {struct n} : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match r with
    | Post a' d => if k_cap_ok K a d then fold n' B fr a' else POutside WCapacity
    | Ends rc pdf err f => PEnded rc pdf err f
    | Hole _ a_h k => fold n' B ((k_depth K a_h, k) :: fr) a_h
    end
  end.

(* One abstract pass, from the abstract files the previous pass left (§2.4 (i)-(iii)). *)
Definition kpass (cfg : kCfg K) (B : kBody K) (f : kF K) : PassRes (kF K) :=
  match k_a0 K cfg f with
  | None => POutside WPreamble
  | Some a => fold (k_fuel K) B [] a
  end.

(* §2.3's decide: the protocol's retry loop, one abstract start state per pass. *)
Definition decide (cfg : kCfg K) (B : kBody K) : KVerdict :=
  protocol_loop (kpass cfg B) (k_init_files K cfg).

End Fold.

(* ======================================================================== §9 the judgement *)

Section Judgement.
Variables (E : Engine) (O : Observation) (L : Layout) (R : Resumable) (K : Kernel L R).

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

(* The engine has started executing argument i of u as body text: a parameter level
   whose tokens decode to the kernel's tokens for that argument, under the environment
   the kernel derived them with (M2: never re-cut from bytes under a later table). *)
Definition HoleStart (u : Seg (kSK K)) (i : nat) (c : conf R) : Prop :=
  exists arg sp rest d p,
    nth_error (sg_args u) i = Some arg /\
    BndTok L R c tt_parameter sp rest d p /\
    decode L (store R c) rest = Some (arg_toks arg).

(* A token-list level has ended at a dispatch point where it is no longer on the input
   stack. Used with Until, "the first such point" of one run. For a hole: look-ahead past
   the argument's last token (the character loop's lookahead, keyword and number
   scanning) pops the level inside a step, so the end is not "an exhausted level on top"
   (NOTE.md F7). For the output routine: "Resume the page builder" pops the output_text
   level and calls build_page, which may fire again (pdftex.web l.28645-28666). *)
Definition LevelGone (startp : Z) (c : conf R) : Prop :=
  dispatch R c <> None /\ ~ on_stack L R startp c.

Definition top_startp (c : conf R) : option Z :=
  match l_stack L (store R c) with Some (LvToks _ sp _ :: _) => Some sp | _ => None end.

(* The output routine starts: fire_up has pushed \output's tokens as an output_text
   level and main_control is about to read them. *)
Definition OutputStart (c : conf R) : Prop :=
  exists sp ts d p, BndTok L R c tt_output_text sp ts d p.

(* What one case of a summary promises, from a configuration [c] at the segment's start,
   for the segment whose end predicate is [endP]. *)
Fixpoint SoundRes (endP : conf R -> Prop) (u : Seg (kSK K)) (c : conf R)
    (r : Res (kA K) (kF K)) {struct r} : Prop :=
  match r with
  | Post a' d =>
      (* capacity is a premise, so that one summary serves states whose counters differ
         (NOTE.md F10): when it fits, the run reaches the next boundary, issues no error,
         stays within the peaks and ends at the stated increments *)
      caps_complete d -> caps_fit d c ->
      exists c', Until R endP (fun x => hist_ok L R x /\ caps_within d c x) c c' /\
                 hist_ok L R c' /\ caps_end d c c' /\ k_gamma K a' c'
  | Ends rc pdf err f =>
      exists st, HaltsBefore R endP (fun _ => True) c rc st /\
                 ob_pdf O st = pdf /\ ob_err O st = err /\
                 k_gamma_files K f (ob_files O st)
  | Hole i a_h k =>
      (* the run reaches the hole without error and inside γ(a_h); and in THIS run,
         wherever the argument's level is first gone, the rest of the summary is kept
         from any abstract state that holds there *)
      exists c_h sp,
        Until R (HoleStart u i) (fun x => hist_ok L R x /\ ~ endP x) c c_h /\
        top_startp c_h = Some sp /\ k_gamma K a_h c_h /\
        forall c_after,
          Until R (LevelGone sp) (fun _ => True) c_h c_after ->
          forall a_after, k_gamma K a_after c_after -> SoundRes endP u c_after (k a_after)
  end.

(* The case a configuration selects: the first whose guard holds. *)
Definition FirstCase (c : conf R) (u : Seg (kSK K)) (cs : Summary (kG K) (kA K) (kF K))
    (r : Res (kA K) (kF K)) : Prop :=
  exists pre g post, cs = pre ++ (g, r) :: post /\ k_gmean K g c u /\
                     Forall (fun e => ~ k_gmean K (fst e) c u) pre.

(* Sound Σ (§2.2): from EVERY configuration in γ(a) at a boundary where an occurrence of
   u starts, the case it selects is kept. No guard holding means no claim (the kernel
   then says Outside). *)
Definition Sound (B : kBody K) (u : Seg (kSK K)) (cs : Summary (kG K) (kA K) (kF K))
    (a : kA K) : Prop :=
  forall c, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    forall r, FirstCase c u cs r -> SoundRes (k_segend K B u c) u c r.

(* ---- the obligations decide rests on, each a Prop to be discharged later ---- *)

(* Every cached summary is sound wherever its read-set key agrees (summarize_sound and
   the frame lemma, AI-1; cache integrity §4.4). This includes the output-routine kinds:
   their summaries are per state, keyed by what they read (\thepage, \@oddfoot, the
   counters, every whatsit's token list), never one proof per configuration. *)
Definition cache_sound_stmt : Prop :=
  forall key cs, In (key, cs) (k_cache K) ->
    forall a B u, k_key_agrees K a key = true ->
      k_sk_eqb K (key_kind key) (sg_kind u) = true -> Sound B u cs a.

Definition guard_sound_stmt : Prop :=
  forall g a u b B, k_geval K g a u = Some b ->
    forall c, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
      (k_gmean K g c u <-> b = true).

(* The cut is exact: what it returns describes the engine's next input.
   MISSING, by design of the report (NOTE.md F11): the obligation for CutHoleEnd ("in the
   run the fold follows, the innermost open hole's level is gone here") relates two
   configurations of one run, so it cannot be stated over a per-state γ. It needs γ to
   carry a valuation of symbols fixed along a run, which §3.1's `Sym x` ("an unknown but
   fixed value") also needs and the report never gives. *)
Definition cut_sound_stmt : Prop :=
  forall B a c, k_gamma K a c -> AtBoundary L R c ->
    match k_cut K B a with
    | CutSeg u => k_occurs K B u c
    | _ => True
    end.

(* A segment's end is a boundary, so the fold can cut again there. *)
Definition segend_boundary_stmt : Prop :=
  forall B u c c', k_segend K B u c c' -> AtBoundary L R c'.

(* The output routine is a segment of its own, from the point where it fires to the
   first point where its level is gone; it is always cut as an output kind, so its
   summary is the cache's per-state entry for that kind, looked up by read set at the
   abstract state where it fires (§2.4, §3.3; review H2). *)
Definition output_segments_stmt : Prop :=
  (forall B a c u, k_gamma K a c -> OutputStart c -> k_cut K B a = CutSeg u ->
     k_is_output K (sg_kind u) = true) /\
  (forall B u c c', k_is_output K (sg_kind u) = true ->
     (k_segend K B u c c' <->
      exists sp ts d p, BndTok L R c tt_output_text sp ts d p /\ LevelGone sp c')).

(* The tokenization-time obligation (M2): every argument the engine scans inside an
   occurrence of u decodes to the tokens the kernel cut for it. *)
Definition occurs_tokens_stmt : Prop :=
  forall B u c c' i ts arg,
    k_occurs K B u c -> Until R (fun y => y = c') (fun _ => True) c c' ->
    ~ (exists c'', Until R (k_segend K B u c) (fun _ => True) c c'' /\
                   Until R (fun y => y = c') (fun _ => True) c'' c') ->
    arg_scanned R c' i ts -> nth_error (sg_args u) i = Some arg ->
    decode L (store R c') ts = Some (arg_toks arg).

(* γ keeps every Copy it records (§2.2 use (3)): the concrete token list in mem decodes
   to the template, argument copies included, so a shipout or .aux read that executes it
   executes exactly those tokens. *)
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

(* Per-pass start states (§2.4, §5): for every file system the abstract files allow,
   the pass's run reaches the body start, without an error, inside γ(a0). *)
Definition a0_sound_stmt : Prop :=
  forall cfg B x f fs a,
    k_job K cfg B x -> k_gamma_files K f fs -> k_a0 K cfg f = Some a ->
    exists c, Until R (k_body_start K cfg B) (hist_ok L R) (start R (with_fs x fs)) c /\
              AtBoundary L R c /\ k_gamma K a c.

Definition init_files_sound_stmt : Prop :=
  forall cfg B x, k_job K cfg B x -> k_gamma_files K (k_init_files K cfg) (io_fs x).

(* The job is on the configuration's installation (owner ruling 2026-11-07, item 5). *)
Definition job_installed_stmt (tree_digest : io -> list Z) : Prop :=
  forall cfg B x, k_job K cfg B x -> Installed E tree_digest (k_inst K cfg) x.

Record Obligations (tree_digest : io -> list Z) : Prop := mkObligations {
  ob_fuel : fuel_monotone_stmt E;
  ob_ai7 : ai7_agrees_stmt E R;
  ob_cache : cache_sound_stmt;
  ob_guard : guard_sound_stmt;
  ob_cut : cut_sound_stmt;
  ob_segend : segend_boundary_stmt;
  ob_output : output_segments_stmt;
  ob_tokens : occurs_tokens_stmt;
  ob_copies : gamma_copies_stmt;
  ob_depth : depth_sound_stmt;
  ob_caps : cap_ok_sound_stmt;
  ob_a0 : a0_sound_stmt;
  ob_init : init_files_sound_stmt;
  ob_inst : job_installed_stmt tree_digest }.

(* ======================================================================== §10 theorems *)

(* One pass is exact (the induction on segments of §2.3): an abstract pass that ends
   says how EVERY concrete pass from the allowed files ends, and the files it leaves. *)
Definition kpass_exact_stmt (tree_digest : io -> list Z) : Prop :=
  Obligations tree_digest ->
  forall cfg B x f rc pdf err f',
    k_job K cfg B x -> kpass L R K cfg B f = PEnded rc pdf err f' ->
    forall fs, k_gamma_files K f fs ->
      exists fs', Pass E O x fs (PE rc pdf err fs') /\ k_gamma_files K f' fs'.

Definition is_outside (v : KVerdict) : bool :=
  match v with KOutside _ => true | _ => false end.

(* §2.3's static_decider_exact, with the verdict's cause: inside the tier, decide is
   the protocol's verdict, (rc, PDF written, first error) included. *)
Definition static_decider_exact_stmt (tree_digest : io -> list Z) : Prop :=
  Obligations tree_digest ->
  forall cfg B x, k_job K cfg B x -> is_outside (decide L R K cfg B) = false ->
    (decide L R K cfg B = KReady <-> Protocol E O x VCompiles) /\
    (forall rc pdf err,
       decide L R K cfg B = KNotReady rc pdf err <-> Protocol E O x (VFails rc pdf err)).

(* §2.3's corollary, against the real pdflatex. Under FaithfulEngine as stated in §1, a
   READY can still meet an oracle timeout or refusal: those are the oracle's, not the
   engine's, and the corollary says so instead of hiding it (NOTE.md F12). *)
Definition static_ready_iff_pdflatex_stmt (tree_digest : io -> list Z) : Prop :=
  forall oracle,
    Obligations tree_digest ->
    forall cfg B x, k_job K cfg B x ->
      FaithfulEngine E O tree_digest (k_inst K cfg) oracle ->
      (decide L R K cfg B = KReady ->
         oracle x (OVerdict VCompiles) \/ oracle x OTimeout \/ oracle x ORefused) /\
      (oracle x (OVerdict VCompiles) -> is_outside (decide L R K cfg B) = false ->
         decide L R K cfg B = KReady).

Definition static_not_ready_pdflatex_stmt (tree_digest : io -> list Z) : Prop :=
  forall oracle,
    Obligations tree_digest ->
    forall cfg B x rc pdf err, k_job K cfg B x ->
      FaithfulEngine E O tree_digest (k_inst K cfg) oracle ->
      decide L R K cfg B = KNotReady rc pdf err ->
      oracle x (OVerdict (VFails rc pdf err)) \/ oracle x OTimeout \/ oracle x ORefused.

(* AI-0c part 2's PASS clause "0 contradictions with the oracle on the battery", as a
   statement: on every witness, decide is Outside or agrees with the recorded grade. *)
Record Witness : Type := mkWitness {
  w_cfg : kCfg K; w_body : kBody K; w_io : io; w_grade : OracleOut }.

Definition agrees_with (v : KVerdict) (g : OracleOut) : Prop :=
  match v, g with
  | KOutside _, _ => True
  | KReady, OVerdict VCompiles => True
  | KNotReady rc pdf err, OVerdict (VFails rc' pdf' err') =>
      rc = rc' /\ pdf = pdf' /\ err = err'
  | _, (OTimeout | ORefused) => True      (* no grade: no contradiction possible; such a
                                             witness does not count toward the PASS *)
  | _, _ => False
  end.

Definition ai0c_no_contradiction_stmt (battery : list Witness) : Prop :=
  forall w, In w battery -> agrees_with (decide L R K (w_cfg w) (w_body w)) (w_grade w).

End Judgement.

(* ======================================================================== §11 tests *)

(* Computations, not theorems: the retry loop on the run_to_fixpoint cases the report's
   witnesses exercise. The abstract file system is a pass counter. *)

(* h1-multipass.tex: pass 1 fails (no .aux yet), pass 2 compiles, the confirming pass 3
   compiles: Compiles. The first version's "every pass compiles" rule said NOT-READY. *)
Definition toy_h1 (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => PEnded 0 true None (S f) end.
Example h1_retry : protocol_loop toy_h1 O = KReady := eq_refl.

(* rc 0 with no PDF ("No pages of output."): the loop stops at rc 0, the confirming
   pass decides, and it is not Compiles (OracleRun.compiles = rc == 0 and pdf). *)
Definition toy_nopages (f : nat) : PassRes nat := PEnded 0 false None (S f).
Example nopages : protocol_loop toy_nopages O = KNotReady 0 false None := eq_refl.

(* Three failures: the verdict is the THIRD pass's (rc, pdf). *)
Definition toy_fail (f : nat) : PassRes nat := PEnded (Z.of_nat f + 1) false None (S f).
Example third_pass : protocol_loop toy_fail O = KNotReady 3 false None := eq_refl.

(* Compiles on pass 1, then the confirming pass fails (an oscillating .aux): the
   confirming pass's verdict, NOT-READY. *)
Definition toy_osc (f : nat) : PassRes nat :=
  match f with O => PEnded 0 true None 1%nat | _ => PEnded 1 false None (S f) end.
Example oscillating : protocol_loop toy_osc O = KNotReady 1 false None := eq_refl.

(* An Outside pass anywhere is Outside for the job, even after a failure. *)
Definition toy_out (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => POutside WNoSummary end.
Example outside_later : protocol_loop toy_out O = KOutside WNoSummary := eq_refl.
