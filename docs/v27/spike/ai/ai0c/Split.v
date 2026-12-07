(* AI-0c part 1, version 25 (version 24's but for this header; version 24 was version 23's but for its header; version 23 was version 22's but for its header; version 22 was version 21's but for its header; version 21 was version 20's but for its header; version 20
   was version 19's but for its header; version 19 was version 18's but for its header; version 18 was version 17's but for
   its header; version 17 was version 16's but for its header and Rsplit's dstuck field, fun _ _ => False; version 16 was
   version 15's but for its header and split_decision14's proof, NoCapOut by nocap_of_obs; version 15 was version 14's but
   for the header). Version 14, part 2b: the toy is also stated under VERSION 14's statements (at the end: split_decision14,
   split_kill14, split_no_pass14, the lower bounds split_eq_not_admissible14 and split_reached_not_admissible14,
   no_kill_under_eq14, and k0_not_covered14 for k0_treatment_eq), its call being its return. Version 14, part 2a: VERSION 13
   RECORDS. Every statement here is version 13's, under its *13 name (AI0c.v §10d; twinD13, LReached13, DecisionSplit13,
   Treatment13, DesignRequirements13), and the toy's Resumable makes its decision return its own call (dcall = dret, the
   version 13 jump being from a return) with dout its version 13 twin (bit_twin) as returns and no halt (twin13 = bit_twin);
   part 2b states it under version 14 as well (above). Nothing else changed but the proof steps the new conjuncts ask
   (Keeps' dcall). Version 13 (part 2b; review 12, brief §2): the toy under pdfTeX_L. The body start
   (pc 1) is the toy's decision return (dret DLine), so twin0 is a twinD13 of body0, the other
   decision of the same call; Isplit is what pdfTeX_L reaches (LReached13), obs_split is twinD13 there
   and the identity elsewhere (split_admissible); d0's graded outcome depends on the decision
   (split_decision, both strengths), so the KILL fires at either legality without examining a
   treatment (split_kill, kill_iff_decision_split13) and no PASS lists d0 (split_no_pass); the upper
   bounds are written out over twinD13 and LReached13 (split_kill_with_upper); under equality K0 is a
   treatment (k0_treatment_eq, with DecAfterBody13) and no KILL holds (no_kill_under_eq); equality
   and pdfTeX's own Reached are not admissible (split_eq_not_admissible,
   split_reached_not_admissible: the lower bounds bind under pdfTeX_L). BodySplit is retired, so
   version 12's split_body is gone. What follows down to "A toy step*" is version 12's text.
   Version 12 (review 11, R11F-1): the split is in the GRADED outcome, on d0's
   CONFIRMING pass (split_confirm, split_body): there the unreached twin's rc 1 is the verdict
   VFails 1 true against VCompiles. On d0's first pass the same twin is no split: the loop
   retries its rc 1 and the next passes are d0's own, which compile (no toy pass writes a
   file). Version 12 (part 2; review 11, R11F-2): ObsAdmissible's bounds are over twinK, the
   twins that keep what same_obs must keep; here every twin keeps (split_twin_keeps), so twinK
   is bit_twin, Isplit is written over it (body0_twinK), and split_kill_with_upper states the
   two upper bounds over it. Everything else below is version 11's.
   Version 11 (as version 10 but for this header's twin sentence and dr13_page's
   second conjunct in k0_design; version 10 added its records' eliminators, l.48-50): the
   KILL FIRES where, and only because, what the observer equivalence forgets decides the
   outcome, over a twin in part (3)'s invariant that NO RUN REACHES (review 5, R5M-1,
   R5M-2, R5C-3; review 6, R6C-2, R6M-2, F6-3, A6-1); the two lower bounds of ObsAdmissible13
   bind (review 7, R7F-2); and the KILL survives its two upper bounds (review 8, R8F-2).

   A toy step* with a configuration the Layout cannot read: a one-bit "node list" built
   from the PREAMBLE's text, which stays in the io. The job's io carries the main file's
   text (the toys' binding of d_main, Toy.v) and no step changes the io, as pdfTeX never
   changes io_fs. The first step sets the bit from the preamble's first byte ('Z' sets
   it) and moves the main file's position to the END of the literal \begin{document},
   where the body starts (PINNED); the run then halts with rc 0 if the bit is set, else 1.
   d0 is `Z` ++ the literal and d1 is `Y` ++ the literal ('Z' and 'Y' are not in it; the
   literal's line has no doubled byte and no `%`, so body_pos is (1, 17) for both).
   Version 6's toy erased the text from the io at its first step, so that d1's run
   reached a twin of d0's body start; for pdfTeX, whose io_fs is constant, no reached
   twin of a configuration shares its io unless it is on the same run (review 6's
   no_reached_split). Here AI-7's twin relation (AI0c.v §3) is [bit_twin]: two
   configurations are twins iff they differ at most in the bit. This is the toy's own
   instance of the abstract relation, for its own step*, not pdfTeX_L's generated twin of
   AI0c.v §3 (since version 11). The twin of d0's body
   start, [twin0], has the same program point, position and io and the other bit: no run
   reaches it (twin_unreached). Inv is the one admissible invariant for this [twin]
   (Proofs.v, inv_determined): the configurations a run reaches from a reached
   configuration or from one of its twins, so twin0 is in it (twin0_inv). Version 8's
   Inv := every configuration is not admissible since version 9 (it holds configurations
   at a program point no run has, which adm13_inv_upper refuses). The observer equivalence
   forgets the bit and nothing else: it IS the twin relation (obs_split_twin), so both
   upper bounds hold.
   - A kernel that sees the bit is Pinned, meets the Obligations and the
     DesignRequirements13, and decides d0 (k0_decides).
   - Under that admissible [same_obs], d0's body-start class is split by the unreached
     twin, whose run halts with rc 1 (split_body), so every treatment is Outside on d0
     and the KILL fires (split_kill), with both upper bounds written out
     (split_kill_with_upper; review 8's split_kill_with_upper).
   - Equality is NOT admissible here, whatever Inv: d0's body start is reached and has a
     twin other than itself (split_eq_not_admissible, from Proofs.v's eq_not_admissible),
     so review 7's pass_under_eq, which needed ObsAdmissible13 Inv eq, gives no PASS here
     (split_no_pass_under_eq). Nor is Inv := Reached, whatever same_obs: the twin is
     unreached (split_reached_not_admissible). The KILL still does not fire under
     equality (no_kill_under_eq), now also because ObsAdmissible13 fails.
   So whether the KILL fires is decided by what [same_obs] forgets, on Inv, between the two
   bounds Coq now checks relative to [twin]; that what is forgotten is LAYOUT is [twin]'s
   meaning (AI0c.v §3), AI-7's trusted obligation (AI0c.v §10b, NOTE.md §5). *)
From Coq Require Import ZArith List Bool PArray Uint63 Lia Relation_Operators.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c Proofs Toy.
Import ListNotations.
Local Open Scope Z_scope.
(* Version 10: this file's records get eliminators too, which Check.v binds (as in
   AI0c.v, after its imports). *)
Set Nonrecursive Elimination Schemes.

(* ------------------------------------------------------------ the engine and step* *)

(* The bit: the main file's first byte is 'Z'. For a text whose literal \begin{document}
   is not at its start, that byte is the preamble's. *)
Definition pre_bit (t : list Z) : bool := match t with b :: _ => b =? 90 | [] => false end.

Definition halt_st (x : io) : state := mkst (PArray.make 4%uint63 empty_block) 0 0 0 x.
Definition code_of (b : bool) : Z := if b then 0 else 1.

(* main calls one external, which exits with the bit's code; the io is kept *)
Definition Esplit : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => EHalt (code_of (pre_bit (io_stdin (st_io st)))) (halt_st (st_io st))) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

Lemma split_job0 : forall x, job Esplit 0 x = EStk StFuel (e_init Esplit x).
Proof. reflexivity. Qed.
Lemma split_job1 : forall x, exists st, job Esplit 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma split_job2 : forall x, exists st, job Esplit 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma split_job3 : forall f x,
  job Esplit (S (S (S f))) x = EHalt (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof. reflexivity. Qed.

Theorem split_fuel : fuel_monotone_stmt Esplit.
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite split_job0 in Hnf. discriminate.
  - destruct (split_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (split_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !split_job3. reflexivity.
Qed.

Record SC : Type := mkSC { sc_pc : nat; sc_bit : bool; sc_line : Z; sc_col : Z; sc_io : io }.

Definition pos_of (t : list Z) : Z * Z := match body_pos t with Some p => p | None => (0, 0) end.

(* pc 0: set the bit from the preamble and move the main file's position to the literal's
   end; pc 1: halt with the bit's code. The io is never changed. *)
Definition sstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

(* AI-7's twin relation here: two configurations differ at most in the bit, the toy's
   node list (same program point, position and io). *)
Definition bit_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.

(* The position is kept in the store (hp, fp) for the Layout; the bit is not. *)
Definition Rsplit : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) sstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

Definition Lsplit : Layout :=
  mkLayout (fun st => Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Definition Osplit : Observation := mkObs (fun _ => true) (fun _ => None) (fun _ => []).

(* the configuration after the first step of the job from x *)
Definition c1_of (x : io) : SC :=
  mkSC 1 (pre_bit (io_stdin x)) (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))) x.

Lemma halts_from_c1 : forall x, HaltsBefore Rsplit (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. eapply hb_more with (c1 := c1_of x); [exact I|reflexivity|intros []|].
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma halts_inv : forall (P Q : SC -> Prop) c code st rc st',
  sstep c = SHalted code st -> HaltsBefore Rsplit P Q c rc st' -> rc = code /\ st' = st.
Proof.
  intros P Q c code st rc st' Hs H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _];
    subst; cbn in Hs0; rewrite Hs in Hs0; [injection Hs0 as -> ->; auto|discriminate].
Qed.

Theorem split_ai7 : ai7_agrees_stmt Esplit Rsplit.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply halts_from_c1.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (halts_inv _ _ (c1_of x) _ _ _ _ eq_refl H1) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. inversion H as [c0 s0 st0 Hs0 | c0 c10 s0 st0 Hs0 H1]; subst; cbn in Hs0;
        [discriminate|]. injection Hs0 as <-.
      inversion H1 as [c2 s2 st2 Hs2 | c2 c3 s2 st2 Hs2 _]; subst; cbn in Hs2; discriminate.
Qed.

(* Every step keeps the stack's height: two levels, no events. *)
Lemma split_height : forall c c1, step Rsplit c = SNext c1 -> HeightStep Lsplit Rsplit c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Theorem split_lev : lev_coherent_stmt Lsplit Rsplit.
Proof. intros x c c1 _ Hs. exact (split_height c c1 Hs). Qed.

(* ------------------------------------------------------------ two documents *)

Definition d0 : Doc := mkDoc [] ([90] ++ begin_document).   (* Z...: the bit set *)
Definition d1 : Doc := mkDoc [] ([89] ++ begin_document).   (* Y...: the bit clear *)

Lemma pos_d0 : body_pos (d_main d0) = Some (1, 17).
Proof. reflexivity. Qed.

Lemma pos_d1 : body_pos (d_main d1) = Some (1, 17).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------ a kernel that sees the bit *)

Definition kparse (d : Doc) : option (Doc * unit) :=
  match body_pos (d_main d) with Some _ => Some (d, tt) | None => None end.

Definition K0 : Kernel Lsplit Rsplit :=
  mkKernel Lsplit Rsplit bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (pre_bit (d_main d))) (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt); (false, Ends 1 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 1%nat /\ sc_bit c = a)                  (* γ sees the bit *)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => sc_bit c = g)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rsplit d c)                    (* PINNED *)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kparse_some : forall d cfg B, kparse d = Some (cfg, B) ->
  cfg = d /\ exists bl bc, body_pos (d_main d) = Some (bl, bc).
Proof.
  intros d cfg B H. unfold kparse in H. destruct (body_pos (d_main d)) as [[bl bc]|] eqn:E;
    [|discriminate]. injection H as <- _. eauto.
Qed.

Lemma c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rsplit d (c1_of (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs)).
  { unfold c1_of, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Theorem k0_obligations : Obligations Esplit Osplit Wtoy Lsplit Rsplit K0.
Proof.
  constructor.
  - exact split_fuel.
  - exact split_ai7.
  - exact split_lev.
  - (* cache_sound: the two cases, one per bit *)
    intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc Hbit] _ _ [pre [g [post [Hcs [Hg Hpre]]]]].
    cbn in Hg. destruct c as [pc bit l co x]. cbn in Hpc, Hbit, Hg. subst pc.
    destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
    + injection Hcs as <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|reflexivity]|auto].
    + injection Hcs as <- <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|reflexivity]|auto].
    + destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c [_ Hbit] _ _. injection Hg as <-. cbn.
    destruct g, a; cbn; split; intros H; congruence.
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - (* a0_sound: the body starts at the configuration after the first step *)
    intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. destruct (c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1_of (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k0_design : DesignRequirements13 Wtoy Lsplit Rsplit K0.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13. intros a. split; reflexivity.
Qed.

(* The job's start has the main file's level at line 0, before any body position. *)
Lemma start_not_body : forall d x, ~ BodyStart Lsplit Rsplit d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* K0's body starts at the statement's body start, the first configuration after the
   job's start: never late. *)
Theorem k0_pinned : Pinned Wtoy Lsplit Rsplit K0.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (c1_body_start d fs bl bc E)).
Qed.

Theorem k0_decides : decide_doc Lsplit Rsplit K0 d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* ------------------------------------------------------------ the unreached twin *)

Definition x0 : io := pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)).

(* d0's body start, and its twin (bit_twin): same program point, position and io, the
   other bit. Version 13: the body start is the toy's DECISION RETURN (dret, DLine): the step
   that produced it decided the bit, the toy's layout, and twin0 is the return of the same
   call under the other decision. *)
Definition body0 : SC := mkSC 1 true 1 17 x0.
Definition twin0 : SC := mkSC 1 false 1 17 x0.

Lemma body0_c1 : c1_of x0 = body0.
Proof. reflexivity. Qed.

(* On every run, a configuration past the start holds the bit its own io's preamble
   gives. *)
Lemma reached_bit : forall x c, Reach Rsplit (mkSC 0 false 0 0 x) c ->
  c = mkSC 0 false 0 0 x \/ c = c1_of x.
Proof.
  intros x c H. inversion H as [c0 | c0 c1 c' Hs H1]; subst; [left; reflexivity|].
  cbn in Hs. injection Hs as <-. right.
  inversion H1 as [c2 | c2 c3 c4 Hs2 _]; subst; [reflexivity|]. cbn in Hs2. discriminate.
Qed.

(* NO RUN of pdfTeX's own step reaches the twin, from any io. *)
Theorem twin_unreached : forall x, ~ Reach Rsplit (start Rsplit x) twin0.
Proof.
  intros x H. destruct (reached_bit x twin0 H) as [E|E]; [discriminate|].
  unfold c1_of in E. injection E as Hbit _ _ Hx. subst x. discriminate.
Qed.

(* d0's body start is reached, and twin0 is its twin, other than itself. *)
Lemma body0_reached : Reached Wtoy Rsplit body0.
Proof. exists d0, (io_fs (w_doc_io Wtoy d0)). eapply reach_step; [reflexivity|constructor]. Qed.

Lemma body0_twin0 : twin13 Rsplit LegalAll body0 twin0 /\ twin0 <> body0.
Proof. split; [repeat split|discriminate]. Qed.

(* ------------------------------------------------------------ forgetting the bit *)

(* Every twin here keeps what same_obs must keep (the Layout reads only the position, which
   twins share, and dret reads the program point). *)
Lemma split_twin_keeps : forall lg c c', twin13 Rsplit lg c c' -> Keeps Lsplit Rsplit c c'.
Proof.
  intros lg c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

(* Version 13: twinD13 here is bit_twin at the decision return (pc 1), at either legality. *)
Lemma split_twinD : forall lg c c', twinD13 Lsplit Rsplit lg c c' <->
  bit_twin c c' /\ sc_pc c = 1%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|pc]]; [discriminate|reflexivity|discriminate].
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|].
    split; [|exact (split_twin_keeps lg _ _ Ht)].
    destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
Qed.

Lemma body0_twinD : forall lg, twinD13 Lsplit Rsplit lg body0 twin0.
Proof. intros lg. apply split_twinD. split; [repeat split|reflexivity]. Qed.

(* Inv: what pdfTeX_L reaches, the one admissible invariant (Proofs.v, inv_determinedL13). *)
Definition Isplit (lg : Legality) : SC -> Prop := LReached13 Wtoy Lsplit Rsplit lg.

(* What pdfTeX_L reaches: a start, or a configuration at the decision return. *)
Lemma split_lshape : forall lg x c, LReach13 Lsplit Rsplit lg (start Rsplit x) c ->
  c = mkSC 0 false 0 0 x \/ (sc_pc c = 1%nat /\ sc_io c = x).
Proof.
  intros lg x c H.
  refine (lreach_invariant13 Lsplit Rsplit lg
           (fun c => c = mkSC 0 false 0 0 x \/ (sc_pc c = 1%nat /\ sc_io c = x))
           _ _ _ _ H (or_introl eq_refl)).
  - intros a b Hs [->|[Hpc Hio]].
    + cbn in Hs. injection Hs as <-. right. split; reflexivity.
    + destruct a as [[|[|pc]] bb l co y]; cbn in Hs, Hpc; try discriminate.
  - intros a b Ht [->|[Hpc Hio]].
    + destruct (proj1 (split_twinD lg _ _) Ht) as [_ Hpc]. discriminate.
    + destruct Ht as [(H1 & _ & _ & H4) _]. right. split; congruence.
Qed.

Lemma twin0_inv : forall lg, Isplit lg twin0.
Proof.
  intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)).
  eapply rt_trans; [apply rt_step; left; reflexivity|].
  apply rt_step. right. exact (body0_twinD lg).
Qed.

(* Keeps the program point, the position and the whole io; forgets the node bit. *)
Definition obs_split (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.

(* It IS the twin relation (review 8: obs_split equals bit_twin). *)
Lemma obs_split_twin : forall c c', obs_split c c' <-> twin13 Rsplit LegalAll c c'.
Proof. intros c c'. apply iff_refl. Qed.

(* Version 13: (Isplit lg, obs_split) is admissible at either legality. On Isplit, obs_split
   relates two configurations off the decision return only if they are equal (both starts of
   one io), and at it, it is twinD13. *)
Lemma split_admissible : forall lg, ObsAdmissible13 Wtoy Lsplit Rsplit lg (Isplit lg) obs_split.
Proof.
  intros lg. constructor.
  - intros d fs. exists d, fs. apply rt_refl.
  - intros c c1 H Hs. exact (lreached_step13 _ _ _ _ _ _ H Hs).
  - intros c c1 _ Hs. exact (split_height c c1 Hs).
  - intros c c' H Ht. exact (lreached_jump13 _ _ _ _ _ _ H Ht).
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact (proj1 Ht).
  - intros c c' [d [fs Hl]] [d' [fs' Hl']] Hs.
    destruct (split_lshape lg _ _ Hl) as [->|[Hpc _]].
    + destruct (split_lshape lg _ _ Hl') as [->|[Hpc' _]].
      * destruct Hs as (_ & _ & _ & H4).
        assert (Ee : mkSC 0 false 0 0 (pass_io Wtoy d fs) = mkSC 0 false 0 0 (pass_io Wtoy d' fs'))
          by (f_equal; exact H4).
        rewrite Ee. apply rst_refl.
      * destruct Hs as (H1 & _). cbn in H1. rewrite Hpc' in H1. discriminate.
    + apply rst_step. apply split_twinD. split; [exact Hs|exact Hpc].
  - intros c c' Hs. exact (split_twin_keeps LegalAll c c' Hs).
Qed.

(* d0's first pass has rc 0, so the protocol confirms it with a second pass from the files
   the first leaves (none): that pass's role is RConfirm (version 12; review 11, R11F-1). *)
Lemma split_confirm : RunsAs Esplit Osplit Wtoy d0 RConfirm [].
Proof.
  exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None. split; [apply lp_first|].
  exists 3%nat, 0, (halt_st x0). split; reflexivity.
Qed.

(* VERSION 13: d0's graded outcome DEPENDS ON A LAYOUT DECISION. On d0's confirming pass the
   decision return body0 and its twinD13 twin0 (the other decision of the same call) are graded
   VCompiles and VFails 1 true: a DecisionSplit13 at either legality, of the verdict itself
   (DecisionSplitV13). On d0's FIRST pass the same pair is no split: twin0's rc 1 makes the loop
   retry, and the next passes compile. *)
Theorem split_decision : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lsplit Rsplit lg d0 /\
  DecisionSplitV13 Esplit Osplit Wtoy Lsplit Rsplit lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lsplit Rsplit lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lsplit Rsplit lg split_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lsplit Rsplit lg (start Rsplit (pass_io Wtoy d0 [])) body0)
    by (apply rt_step; left; reflexivity).
  assert (G1 : GradedIn Esplit Osplit Wtoy Rsplit d0 RConfirm body0 VCompiles None).
  { exists 0, (halt_st x0). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity. }
  assert (G2 : GradedIn Esplit Osplit Wtoy Rsplit d0 RConfirm twin0 (VFails 1 true) None).
  { exists 1, (halt_st x0). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity. }
  split.
  - exists RConfirm, [], body0, twin0. split; [exact Hr|]. split; [exact Hl|].
    split; [exact (body0_twinD lg)|]. exists VCompiles, None, (VFails 1 true), None.
    split; [exact G1|]. split; [exact G2|]. intros [H _]. discriminate.
  - exists RConfirm, [], body0, twin0. split; [exact Hr|]. split; [exact Hl|].
    split; [exact (body0_twinD lg)|]. exists VCompiles, None, (VFails 1 true), None.
    split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

(* The KILL's pinned kernel: K0 sees the bit, meets the Obligations and the DesignRequirements13
   and decides d0. *)
Lemma split_k0 :
  exists K0 : Kernel Lsplit Rsplit, Obligations Esplit Osplit Wtoy Lsplit Rsplit K0 /\
    DesignRequirements13 Wtoy Lsplit Rsplit K0 /\ Pinned Wtoy Lsplit Rsplit K0 /\
    is_outside (decide_doc Lsplit Rsplit K0 d0) = false.
Proof.
  exists K0. split; [exact k0_obligations|]. split; [exact k0_design|].
  split; [exact k0_pinned|]. rewrite k0_decides. reflexivity.
Qed.

(* So the KILL fires on d0 at either legality, at both strengths (kill_iff_decision_split13,
   kill_v_iff_decision_split13: no treatment is examined), and no PASS lists d0. *)
Theorem split_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split d0.
Proof.
  intros lg. destruct (split_decision lg) as [Hs Hv]. split.
  - apply kill_iff_decision_split13. split; [exact (split_admissible lg)|].
    split; [exact split_k0|exact Hs].
  - apply kill_v_iff_decision_split13. split; [exact (split_admissible lg)|].
    split; [exact split_k0|exact Hv].
Qed.

Theorem split_no_pass : forall lg battery members, In d0 members ->
  ~ ai0c_pass13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split battery members.
Proof.
  intros lg battery members Hin.
  exact (no_pass_of_split13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split battery
           members d0 Hin (proj1 (split_decision lg))).
Qed.

(* The KILL survives ObsAdmissible's two upper bounds, written out (version 9; review 8,
   R8F-2; version 13: over twinD13 and LReached13). *)
Theorem split_kill_with_upper : forall lg,
  (forall c c', Isplit lg c -> Isplit lg c' -> obs_split c c' ->
     clos_refl_sym_trans (conf Rsplit) (twinD13 Lsplit Rsplit lg) c c') /\
  (forall c, Isplit lg c -> LReached13 Wtoy Lsplit Rsplit lg c) /\
  ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split d0.
Proof.
  intros lg. split; [exact (adm13_obs_upper _ _ _ _ _ _ (split_admissible lg))|].
  split; [exact (adm13_inv_upper _ _ _ _ _ _ (split_admissible lg))|exact (proj1 (split_kill lg))].
Qed.

(* K0's body start is d0's first configuration after the start: no decision return before it. *)
Lemma k0_after_body : DecAfterBody13 Wtoy Lsplit Rsplit K0.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (c1_body_start d fs bl bc E)).
Qed.

(* ...and under equality it does not fire: the same kernel is then a treatment... *)
Theorem k0_treatment_eq : forall lg, Treatment13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) (@eq SC) K0.
Proof.
  intros lg.
  split; [exact k0_obligations|]. split; [exact k0_design|]. split; [exact k0_pinned|].
  split; [intros a c c' _ _ <- _ H; exact H|]. split; [intros B u c c' _ _ <- _ H; exact H|].
  split; [intros key cs _ c c' _ _ <- _ H; exact H|exact k0_after_body].
Qed.

(* ...which is Proofs.v's kill_never_under_eqL13 at this instance; it also follows from
   split_eq_not_admissible below: the KILL's ObsAdmissible13 fails under equality here. *)
Theorem no_kill_under_eq : forall lg,
  ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) (@eq SC) d0.
Proof. intros lg. exact (kill_never_under_eqL13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) d0). Qed.

(* ------------------------------------------------------------ the lower bounds bind *)

(* Equality is not admissible here, whatever Inv (review 7, R7F-2; version 13 under pdfTeX_L)... *)
Theorem split_eq_not_admissible : forall lg Inv, ~ ObsAdmissible13 Wtoy Lsplit Rsplit lg Inv (@eq SC).
Proof.
  intros lg.
  apply (eq_not_admissibleL13 Wtoy Lsplit Rsplit lg body0 twin0); [|exact (body0_twinD lg)|discriminate].
  exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity.
Qed.

(* ...so review 7's pass_under_eq gives no PASS here: there is none under equality... *)
Theorem split_no_pass_under_eq : forall lg Inv battery members,
  ~ ai0c_pass13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg Inv (@eq SC) battery members.
Proof. intros lg Inv battery members [Ha _]. exact (split_eq_not_admissible lg Inv Ha). Qed.

(* ...and Inv := Reached (pdfTeX's own) is not admissible either, whatever same_obs: twin0 is
   no configuration of a pdfTeX run. *)
Theorem split_reached_not_admissible : forall lg same_obs,
  ~ ObsAdmissible13 Wtoy Lsplit Rsplit lg (Reached Wtoy Rsplit) same_obs.
Proof.
  intros lg. apply (reached_not_admissibleL13 Wtoy Lsplit Rsplit lg body0 twin0).
  - exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity.
  - exact (body0_twinD lg).
  - intros [d [fs H]]. exact (twin_unreached _ H).
Qed.

(* ------------------------------------------------------------ version 14 *)

(* VERSION 14, PART 2B (brief §4): THE TOY UNDER VERSION 14's STATEMENTS, ported to dcall/dout. The
   toy's decision span is EMPTY: its call is its return (dcall = dret = DLine at the body start,
   pc 1), and dout gives the bit_twin configurations as the call's returns, body0 itself included;
   pdfTeX's own outcome of the call is the halt that follows it (OwnOut's DHalt: no decision
   return comes after the call). So version 14's pdfTeX_L jumps from body0 to twin0 (the other
   decision), and:
   - d0's graded outcome depends on the decision at the call, on the confirming pass, at both
     strengths (split_decision14: pdfTeX's own halt VCompiles against twin0's return VFails 1
     true), so the KILL fires at either legality through kill_v_iff_decision_split (split_kill14,
     with K0 meeting version 14's DesignRequirements, k0_design14), and no PASS lists d0
     (split_no_pass14), under EVERY pair;
   - the lower bounds bind under version 14's pdfTeX_L: equality is not admissible whatever Inv
     (split_eq_not_admissible14, through eq_not_admissibleL: body0 and twin0 are both reached,
     twin0 by the jump), nor pdfTeX's own Reached whatever same_obs (split_reached_not_admissible14),
     so no KILL holds under equality (no_kill_under_eq14);
   - what replaced version 13's k0_treatment_eq: K0 is no version 14 treatment whatever the pair,
     since its case at the call ends and covers no return (k0_not_covered14, CallsCovered).
   The version 13 records above are kept; Sentinels.v §L-§M carry the version 14 sentinels whose
   calls and returns are distinct configurations. *)

Lemma split_keepscall : forall c c', bit_twin c c' -> KeepsCall Lsplit Rsplit c c'.
Proof.
  intros c c' (H1 & H2 & H3 & H4). unfold KeepsCall. cbn. rewrite H1.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
  split; reflexivity.
Qed.

Lemma split_doutD : forall lg c c', sc_pc c = 1%nat -> bit_twin c c' -> doutD Lsplit Rsplit lg c (DRet c').
Proof.
  intros lg c c' Hpc Ht. split; [exact Ht|]. exists DLine.
  destruct c as [pc b l co x]. cbn in Hpc. subst pc.
  split; [reflexivity|]. split; [|exact (split_keepscall _ _ Ht)].
  destruct Ht as (H1 & _). destruct c' as [pc' b' l' co' x']. cbn in H1 |- *. subst pc'. reflexivity.
Qed.

Lemma body0_doutD : forall lg, doutD Lsplit Rsplit lg body0 (DRet twin0).
Proof. intros lg. apply split_doutD; [reflexivity|repeat split]. Qed.

Lemma body0_twinD14 : forall lg, twinD Lsplit Rsplit lg body0 twin0.
Proof.
  intros lg. split.
  - exists body0. split; right; apply split_doutD; try reflexivity; repeat split.
  - split; [exists DLine; split; reflexivity|exact (split_twin_keeps lg body0 twin0 (proj1 (body0_doutD lg)))].
Qed.

Lemma split_admissible14 : forall lg,
  ObsAdmissible Wtoy Lsplit Rsplit lg (LReached Wtoy Lsplit Rsplit lg) (clos_refl_sym_trans SC (twinD Lsplit Rsplit lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (split_height c c1 Hs). Qed.

Lemma body0_lreached : forall lg, LReached Wtoy Lsplit Rsplit lg body0.
Proof. intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity. Qed.

Lemma twin0_lreached : forall lg, LReached Wtoy Lsplit Rsplit lg twin0.
Proof.
  intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)).
  eapply rt_trans; [apply rt_step; left; reflexivity|exact (jump_lreach Lsplit Rsplit lg _ _ (body0_doutD lg))].
Qed.

Theorem split_decision14 : forall lg,
  DecisionSplit Esplit Osplit Wtoy Lsplit Rsplit lg d0 /\ DecisionSplitV Esplit Osplit Wtoy Lsplit Rsplit lg d0.
Proof.
  intros lg.
  assert (Hp : LPass Osplit Wtoy Lsplit Rsplit lg d0 [] (PO 0 true None [])).
  { exists body0, 0, (halt_st x0). split; [apply rt_step; left; reflexivity|].
    split; [left; reflexivity|reflexivity]. }
  assert (Hr : LRunsAs Osplit Wtoy Lsplit Rsplit lg d0 RConfirm []).
  { exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None. split; [apply llp_first|exact Hp]. }
  assert (Hl : LReach Lsplit Rsplit lg (start Rsplit (pass_io Wtoy d0 [])) body0)
    by (apply rt_step; left; reflexivity).
  assert (Ho : COut Lsplit Rsplit lg body0 (DHalt 0 (halt_st x0))).
  { left. exists DLine. split; [reflexivity|]. apply hb_now; [exact I|reflexivity]. }
  assert (Ho' : COut Lsplit Rsplit lg body0 (DRet twin0)) by (right; exact (body0_doutD lg)).
  assert (G1 : GradedOut Esplit Osplit Wtoy Rsplit d0 RConfirm (DHalt 0 (halt_st x0)) VCompiles None)
    by (split; reflexivity).
  assert (G2 : GradedOut Esplit Osplit Wtoy Rsplit d0 RConfirm (DRet twin0) (VFails 1 true) None).
  { exists 1, (halt_st x0). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity. }
  split.
  - exists RConfirm, [], body0, (DHalt 0 (halt_st x0)), (DRet twin0).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; intros st; exact caperro_none.
  - exists RConfirm, [], body0, (DHalt 0 (halt_st x0)), (DRet twin0).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    split; [discriminate|]. split; apply nocap_of_obs; intros st; exact caperro_none.
Qed.

Lemma k0_design14 : DesignRequirements Wtoy Lsplit Rsplit K0.
Proof. destruct k0_design. constructor; try assumption. intros B u c c' _ []. Qed.

Theorem split_kill14 : forall lg,
  ai0c_kill_v_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (LReached Wtoy Lsplit Rsplit lg)
    (clos_refl_sym_trans SC (twinD Lsplit Rsplit lg)) d0.
Proof.
  intros lg. apply kill_v_iff_decision_split. split; [exact (split_admissible14 lg)|].
  split; [|exact (proj2 (split_decision14 lg))].
  exists K0. split; [exact k0_obligations|]. split; [exact k0_design14|].
  split; [exact k0_pinned|]. rewrite k0_decides. reflexivity.
Qed.

Theorem split_no_pass14 : forall lg Inv same_obs battery members, In d0 members ->
  ~ ai0c_pass_stmt Esplit Osplit Wtoy Lsplit Rsplit lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin.
  exact (no_pass_of_split _ _ _ _ _ lg Inv same_obs battery members d0 Hin (proj1 (split_decision14 lg))).
Qed.

Theorem split_eq_not_admissible14 : forall lg Inv, ~ ObsAdmissible Wtoy Lsplit Rsplit lg Inv (@eq SC).
Proof.
  intros lg. exact (eq_not_admissibleL Wtoy Lsplit Rsplit lg body0 twin0 (body0_lreached lg)
                      (twin0_lreached lg) (body0_twinD14 lg) ltac:(discriminate)).
Qed.

Theorem split_reached_not_admissible14 : forall lg same_obs,
  ~ ObsAdmissible Wtoy Lsplit Rsplit lg (Reached Wtoy Rsplit) same_obs.
Proof.
  intros lg. apply (reached_not_admissibleL Wtoy Lsplit Rsplit lg body0 twin0 (body0_lreached lg) (body0_doutD lg)).
  intros [d [fs H]]. exact (twin_unreached _ H).
Qed.

Theorem no_kill_under_eq14 : forall lg Inv,
  ~ ai0c_kill_stmt Esplit Osplit Wtoy Lsplit Rsplit lg Inv (@eq SC) d0.
Proof. intros lg Inv [Ha _]. exact (split_eq_not_admissible14 lg Inv Ha). Qed.

Theorem k0_not_covered14 : forall lg, ~ CallsCovered Osplit Lsplit Rsplit lg (LReached Wtoy Lsplit Rsplit lg) K0.
Proof.
  intros lg Hcc.
  destruct (Hcc tt true body0 (mkSeg tt []) [(true, Ends 0 true None tt); (false, Ends 1 true None tt)]
              (Ends 0 true None tt) (DRet twin0) (body0_lreached lg) (conj eq_refl eq_refl)
              (ex_intro _ DLine eq_refl) eq_refl eq_refl eq_refl (body0_doutD lg)) as (br & [<-|[]] & Hout).
  exact Hout.
Qed.
