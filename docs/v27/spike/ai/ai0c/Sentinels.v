(* AI-0c part 1, version 10: SENTINELS (review 8, R8C-2, R8F-2, R8F-4; review 9, R9F-1,
   R9F-4). What each section PROVES is said below, and no more is claimed here:
   A refutes a PASS by TwinsHalt, on the document's FIRST pass; B refutes a PASS by
   ReachesBody's every-pass clause; C refutes Kill68's KILL by either upper bound, where
   twin is equality (so kill_needs_twin refutes it too: review 9, R9F-4); D (version 10)
   PROVES a PASS, and so no KILL, where twin is not equality; E (version 10) refutes a PASS
   by TwinsHalt's every-pass clause, where TwinsHalt on the first pass alone holds; F
   (version 10) refutes a KILL by adm_obs_upper where twin is not equality, every other
   field of ObsAdmissible and every other conjunct of the KILL holding. Each refutation has
   a companion (only_twins_halt_fails, only_every_pass_fails, kill68_rest,
   only_late_twins_fail, wide_rest) that proves the toy's other conditions, so that it rests
   on the one condition named. Which weakening makes which section fail is MEASURED
   (NOTE.md §7's discrimination table, from the D_, R8F4_plantK_L2 and R9F_obfield rows of
   ~/.cache/lp-ai0c/v10/plants/summary.txt: each weakening planted alone, then again with
   each catcher found before it taken out of the way): A fails when TwinsHalt is made
   vacuous, and not when it is narrowed to the document's first pass (E then fails); B
   when ReachesBody's every-pass clause is narrowed to the first pass, and when KPass is
   narrowed to the kernel's initial abstract files; C when adm_obs_upper, or adm_inv_upper,
   is made True; D when an added Obligations field forbids two distinct twins in a gamma
   (review 9's obfield); E when TwinsHalt is narrowed to the first pass or made vacuous; F
   when adm_obs_upper is made True. No section here catches a weakening of the lower
   bounds adm_inv_lower and adm_obs_lower (Proofs.v's inv_determined, eq_not_admissible
   and reached_not_admissible do), nor of body_pos's rules (a)-(d) (AI0c.v's Examples do).
   Once every catcher before it is out of the way, Check.v refuses each of these
   weakenings: at a definitional equation, an eliminator or field binding, or a binding of
   a theorem below, which Check.v writes with the statement it proves or refutes.

   A. TwinsHalt refutes review 7's Stuck-twin PASS (R7C-1). Review 7 proved PASS on d0 with
      the bit-reading kernel K0s, under the (Inv, obs_split) under which Split.v's KILL
      fires on d0, because the model is STUCK on d0's body-start twin. Ported from part 2
      of version 8 (~/.cache/lp-ai0c/v8/repro/R6MStuck8.v, R7StuckPass8.v; review 6's
      R6MStuck.v and review 7's R7StuckPass.v before them). Changes: Inv is the one
      admissible invariant for bit_twin (version 8's Inv := every configuration is not
      admissible since version 9), and only_twins_halt_fails also shows the pair
      ObsAdmissible, so the PASS is refuted by TwinsHalt alone.
   B. ReachesBody's every-pass clause refutes a PASS whose SECOND pass never reaches the
      body start (R7C-2, R7F-7; review 8, R8C-2, R8F-4). A two-pass toy: the first pass, from
      the document's own (empty) files, reaches the body start one step in, and its twins
      halt; it writes one file, and the second pass, from that file system, which only the
      kernel's NON-INITIAL abstract file state describes, never reaches a BodyStart (the
      toy's Layout puts the main file at line 0 when files exist). Every kernel that decides
      the document runs that second pass (Proofs.v, decided_kpass_next), so the PASS is
      refuted for every kernel (two_pass_refuted), while the toy's kernel K2 is a treatment
      that decides it, under an admissible pair, with halting twins and a body start on its
      first pass (only_every_pass_fails). Under review 8's plantK (KPass narrowed to the
      kernel's INITIAL abstract files) the refutation does not hold [M, in scratch copies
      under ~/.cache/lp-ai0c/v9/narrow/: with the narrowing, Proofs.v's decided_kpass_next
      no longer compiles (plantK.out, FAIL Proofs.v), and with that theorem removed,
      pass/docs/v27/spike/ai/ai0c/Narrow.v PROVES this toy's PASS,
      ai0c_pass_stmt Etoy O2 Wtoy L2 Rtoy I2 eq [] [d2], on Coq's primitives only].
   C. Kill68's no-layout KILL is REFUTED by either upper bound (R8F-2). Review 6's toy
      (Kill5.v, then Kill6/Kill67), ported to version 8 by part 2
      (~/.cache/lp-ai0c/v8/repro/v8/Kill68.v): a hidden bit no layout holds, so its twin
      relation is equality; Inv := every configuration and same_obs_b forgets the bit.
      Version 8 admitted the pair and the KILL fired (kill_fires_loose). Since version 9
      same_obs_b relates configurations no chain of twins joins (kill68_obs_upper_fails),
      and Iloose holds configurations no run from a reached one or a twin reaches
      (kill68_inv_upper_fails): either refutes the KILL (kill68_refuted,
      kill68_not_admissible), while everything else version 8's KILL used still holds
      (kill68_rest: the split over the unreached twin, and the pinned kernel that decides
      every document with a literal). Its twin is equality, so kill_needs_twin refutes the
      KILL too; F is the case where it does not.
   D. A relocation: PASS with a distinct, unreached, halting twin (review 9, R9F-1).
   E. A Stuck twin on the SECOND pass only (review 9, R9F-4).
   F. adm_obs_upper where twin is not equality (review 9, R9F-4).
   Each of D, E and F says more at its section. *)
From Coq Require Import ZArith List Bool PArray Uint63 Lia Relation_Operators.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c Proofs Toy Split.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= A. a Stuck twin *)

(* As Esplit, but the run is STUCK when the bit is clear. *)
Definition Est : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => if pre_bit (io_stdin (st_io st))
                            then EHalt 0 (halt_st (st_io st))
                            else EStk StCharSign (halt_st (st_io st))) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

Lemma st_job0 : forall x, job Est 0 x = EStk StFuel (e_init Est x).
Proof. reflexivity. Qed.
Lemma st_job1 : forall x, exists st, job Est 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma st_job2 : forall x, exists st, job Est 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma st_job3 : forall f x,
  job Est (S (S (S f))) x =
  if pre_bit (io_stdin x) then EHalt 0 (halt_st x) else EStk (StIn 0 StCharSign) (halt_st x).
Proof. intros f x. cbn. destruct (pre_bit (io_stdin x)); reflexivity. Qed.

Theorem st_fuel : fuel_monotone_stmt Est.
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite st_job0 in Hnf. discriminate.
  - destruct (st_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (st_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !st_job3. reflexivity.
Qed.

(* pc 0: as Split.sstep (the io kept); pc 1: halt with 0 if the bit is set, else STUCK. *)
Definition ststep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => if sc_bit c then SHalted 0 (halt_st (sc_io c))
           else SStuck (StIn 0 StCharSign) (halt_st (sc_io c))
  end.

Definition Rst : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) ststep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None) bit_twin.

Lemma st_halts_inv : forall (P Q : SC -> Prop) c rc st',
  sc_pc c = 1%nat -> HaltsBefore Rst P Q c rc st' ->
  sc_bit c = true /\ rc = 0 /\ st' = halt_st (sc_io c).
Proof.
  intros P Q c rc st' Hpc H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _]; subst;
    cbn in Hs0; unfold ststep in Hs0; rewrite Hpc in Hs0; destruct (sc_bit c) eqn:Hb;
    try discriminate; injection Hs0 as <- <-; auto.
Qed.

Theorem st_ai7 : ai7_agrees_stmt Est Rst.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite st_job0 in Hj. discriminate.
      * destruct (st_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (st_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite st_job3 in Hj. destruct (pre_bit (io_stdin x)) eqn:Hz; [|discriminate].
        injection Hj as <- <-.
        eapply hb_more with (c1 := c1_of x); [exact I|reflexivity|intros []|].
        apply hb_now; [exact I|]. cbn. unfold ststep, c1_of. cbn. rewrite Hz. reflexivity.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (st_halts_inv _ _ (c1_of x) _ _ eq_refl H1) as [Hb [-> ->]].
      exists 3%nat. rewrite st_job3. cbn in Hb. rewrite Hb. reflexivity.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite st_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (st_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (st_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite st_job3 in Hj. destruct (pre_bit (io_stdin x)) eqn:Hz; [discriminate|].
        injection Hj as <- <-. eapply sf_more with (c1 := c1_of x); [reflexivity|].
        apply sf_now. cbn. unfold ststep, c1_of. cbn. rewrite Hz. reflexivity.
    + intros H. inversion H as [c0 s0 st0 Hs0 | c0 c10 s0 st0 Hs0 H1]; subst; cbn in Hs0;
        [discriminate|]. injection Hs0 as <-.
      inversion H1 as [c2 s2 st2 Hs2 | c2 c3 s2 st2 Hs2 _]; subst; cbn in Hs2.
      * unfold ststep in Hs2. cbn in Hs2. destruct (pre_bit (io_stdin x)) eqn:Hz; [discriminate|].
        injection Hs2 as <- <-. exists 3%nat. rewrite st_job3, Hz. split; reflexivity.
      * unfold ststep in Hs2. cbn in Hs2. destruct (pre_bit (io_stdin x)); discriminate.
Qed.

Lemma st_height : forall c c1, step Rst c = SNext c1 -> HeightStep Lsplit Rst c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Theorem st_lev : lev_coherent_stmt Lsplit Rst.
Proof. intros x c c1 _ Hs. exact (st_height c c1 Hs). Qed.

(* The kernel with only the bit-set case; it declines (no a0) a document whose bit is clear. *)
Definition K0s : Kernel Lsplit Rst :=
  mkKernel Lsplit Rst bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => if pre_bit (d_main d) then Some true else None)
    (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 1%nat /\ sc_bit c = true /\ a = true)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => sc_bit c = g)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rst d c)
    (fun d => mkInst (e_rev Est) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma st_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rst d (c1_of (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs)).
  { unfold c1_of, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Theorem k0s_obligations : Obligations Est Osplit Wtoy Lsplit Rst K0s.
Proof.
  constructor.
  - exact st_fuel.
  - exact st_ai7.
  - exact st_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc [Hbit _]] _ _ [pre [g [post [Hcs [Hg Hpre]]]]].
    cbn in Hg. destruct c as [pc bit l co x]. cbn in Hpc, Hbit, Hg. subst pc bit.
    destruct pre as [|e1 pre]; cbn in Hcs.
    + injection Hcs as <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|reflexivity]|auto].
    + destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c [_ [Hbit ->]] _ _. injection Hg as <-. cbn. rewrite Hbit.
    destruct g; cbn; split; intros H; congruence.
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    cbn in Ha0. destruct (pre_bit (d_main d)) eqn:Hz; [|discriminate]. injection Ha0 as <-.
    destruct (st_c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1_of (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. cbn. rewrite Hz. auto.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k0s_design : DesignRequirements Wtoy Lsplit Rst K0s.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - intros B u c c' Hp. discriminate.
  - intros d fs. reflexivity.
Qed.

Lemma st_start_not_body : forall d x, ~ BodyStart Lsplit Rst d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Theorem k0s_pinned : Pinned Wtoy Lsplit Rst K0s.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply st_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (st_c1_body_start d fs bl bc E)).
Qed.

Theorem k0s_decides : decide_doc Lsplit Rst K0s d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The one admissible invariant for bit_twin here (Proofs.v, inv_determined). *)
Definition Ist (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rst c0 /\ (c1 = c0 \/ twin Rst c0 c1) /\ Reach Rst c1 c.

(* obs_split is admissible for Rst with Ist: every field, both upper bounds included. *)
Lemma st_admissible : ObsAdmissible Wtoy Lsplit Rst Ist obs_split.
Proof.
  constructor.
  - intros d fs. exists (start Rst (pass_io Wtoy d fs)), (start Rst (pass_io Wtoy d fs)).
    split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
  - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
    split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
  - intros c c1 _ Hs. exact (st_height c c1 Hs).
  - intros c c' Hr Ht. exists c, c'. split; [exact Hr|]. split; [right; exact Ht|constructor].
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ Hs. apply rst_step. exact Hs.
  - intros c c' (H1 & H2 & H3 & H4). cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; reflexivity.
Qed.

(* d0's pass from its own files reaches body0 in one step, and the model halts there. *)
Lemma reach_body0 : Reach Rst (start Rst (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) body0.
Proof. eapply reach_step; [reflexivity|constructor]. Qed.

Lemma halts_body0 : Halts Rst body0.
Proof. exists 0, (halt_st x0). apply hb_now; [exact I|reflexivity]. Qed.

(* d0's body start and its twin are related by obs_split, the twin is in Ist, and the
   model does not halt from it (it is GRAY). *)
Theorem stuck_twin : c1_of x0 = body0 /\ Ist twin0 /\ obs_split body0 twin0 /\ ~ Halts Rst twin0.
Proof.
  split; [reflexivity|]. split.
  - exists body0, twin0. split; [exists d0, (io_fs (w_doc_io Wtoy d0)); exact reach_body0|].
    split; [right; repeat split|constructor].
  - split; [repeat split|].
    intros (code & st & H). destruct (st_halts_inv _ _ twin0 _ _ eq_refl H) as [Hb _]. discriminate.
Qed.

(* K0s is a treatment: its γ, occurrence and keys are closed toward halting twins. *)
Theorem k0s_treatment : Treatment Est Osplit Wtoy Lsplit Rst Ist obs_split K0s.
Proof.
  split; [exact k0s_obligations|]. split; [exact k0s_design|]. split; [exact k0s_pinned|].
  split.
  - intros a c c' _ _ (H1 & _ & _ & _) [code [st Hh]] (Hpc & _ & Ha).
    cbn in Hpc. rewrite Hpc in H1.
    destruct (st_halts_inv _ _ c' _ _ (eq_sym H1) Hh) as [Hb _].
    split; [congruence|]. split; [exact Hb|exact Ha].
  - split; [intros B u c c' _ _ _ _ H; exact H|].
    intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

(* Every kernel that meets the Obligations and decides d0 runs d0's first pass, which
   reaches body0, from which the model halts; body0's twin twin0 is in Ist, related by
   obs_split, and the model is Stuck on it. *)
Theorem d0_fails_twins_halt : forall K : Kernel Lsplit Rst,
  Obligations Est Osplit Wtoy Lsplit Rst K ->
  is_outside (decide_doc Lsplit Rst K d0) = false ->
  ~ TwinsHalt Wtoy Lsplit Rst Ist obs_split K d0.
Proof.
  intros K Hob Ho Ht.
  pose proof (decided_kpass Est Osplit Wtoy Lsplit Rst K Hob d0 Ho) as Hk.
  destruct stuck_twin as [_ [Hi [Hs Hn]]].
  exact (Hn (Ht _ Hk body0 reach_body0 halts_body0 twin0 Hi Hs)).
Qed.

(* So review 7's stuck_pass does not hold: PASS with members [d0] is refuted, whatever the
   battery. *)
Theorem stuck_pass_refuted : forall battery,
  ~ ai0c_pass_stmt Est Osplit Wtoy Lsplit Rst Ist obs_split battery [d0].
Proof.
  intros battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [_ [Ht Ho]].
  exact (d0_fails_twins_halt K Hob Ho Ht).
Qed.

(* What still holds of review 7's construction: the pair is admissible, K0s is a treatment
   and decides d0, and d0 reaches its body start on its first pass and on every pass K0s
   may run. Only TwinsHalt fails. *)
Theorem only_twins_halt_fails :
  ObsAdmissible Wtoy Lsplit Rst Ist obs_split /\
  Treatment Est Osplit Wtoy Lsplit Rst Ist obs_split K0s /\
  is_outside (decide_doc Lsplit Rst K0s d0) = false /\
  ReachesBody Wtoy Lsplit Rst K0s d0 /\
  ~ TwinsHalt Wtoy Lsplit Rst Ist obs_split K0s d0.
Proof.
  split; [exact st_admissible|]. split; [exact k0s_treatment|].
  split; [rewrite k0s_decides; reflexivity|]. split.
  - split.
    + exists body0. split; [exact reach_body0|exact (proj2 (st_c1_body_start d0 _ 1 17 pos_d0))].
    + intros fs _. exists (c1_of (pass_io Wtoy d0 fs)). split.
      * eapply reach_step; [reflexivity|constructor].
      * exact (proj2 (st_c1_body_start d0 fs 1 17 pos_d0)).
  - apply d0_fails_twins_halt; [exact k0s_obligations|rewrite k0s_decides; reflexivity].
Qed.

(* ======================================================================= B. a later pass *)

(* The file the toy's first pass writes; every pass ends with exactly it on disk. *)
Definition fs1 : fsnap := [([97], [])].
Definition O2 : Observation := mkObs (fun _ => true) (fun _ => None) (fun _ => fs1).

(* As Ltoy, but the main file's level is at line 0 whenever the pass's file system is not
   empty: a pass from fs1 never passes the literal. *)
Definition pos2 (st : state) : Z * Z :=
  if fsp st =? 0 then (0, 0) else
  match io_fs (st_io st) with
  | [] => match body_pos (io_stdin (st_io st)) with Some p => p | None => (0, 0) end
  | e :: fs' => (0, 0)
  end.
Definition L2 : Layout :=
  mkLayout (fun st => Some [LvFile 0 (fst (pos2 st)) (snd (pos2 st)) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Definition d2 : Doc := mkDoc [] begin_document.

(* The abstract file state is a bool: false describes the document's own (empty) files,
   true describes fs1, the files a pass writes. The body starts at the first configuration
   after the job's start, on every pass. *)
Definition K2 : Kernel L2 Rtoy :=
  mkKernel L2 Rtoy bool bool unit unit unit unit Doc unit unit
    toy_parse                                                 (* k_parse *)
    (fun _ => false) (fun _ f => Some f) (fun _ _ => true) (fun a => a)
    (fun _ _ => CutSeg (mkSeg tt []))                         (* k_cut *)
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]              (* k_cache: an EMPTY read set *)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ _ => True)                                         (* k_gamma *)
    (fun f fs => fs = if f then fs1 else [])                  (* k_gamma_files *)
    (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])                            (* k_occurs: the cut segment *)
    (fun _ _ _ _ => False)                                    (* k_segend *)
    (fun _ _ c => snd c = 1%nat)                              (* k_body_start *)
    (fun d => mkInst (e_rev Etoy) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

(* The one admissible invariant for twin := eq. *)
Definition I2 : conf Rtoy -> Prop := Reached Wtoy Rtoy.

Lemma l2_start_not_body : forall d x, ~ BodyStart L2 Rtoy d (x, O).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack L2 (store Rtoy (x, O))) with (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* No configuration of a pass from fs1 is a body start. *)
Lemma l2_no_body_from_fs1 : forall d n, ~ BodyStart L2 Rtoy d (pass_io Wtoy d fs1, n).
Proof.
  intros d [|n]; [apply l2_start_not_body|].
  intros (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack L2 (store Rtoy (pass_io Wtoy d fs1, S n))) with
    (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* A run of the toy's step* keeps its io. *)
Lemma rtoy_reach_fst : forall a b, Reach Rtoy a b -> fst b = fst a.
Proof.
  intros a b H. induction H as [a|a a1 b Hs _ IH]; [reflexivity|].
  rewrite IH. exact (dstep_fst Etoy a a1 Hs).
Qed.

Lemma l2_body_fs0 : forall n, BodyStart L2 Rtoy d2 (pass_io Wtoy d2 [], S n).
Proof.
  intros n. exists 1, 16. split; [reflexivity|]. exists [], 0, 1, 16, 0. split.
  - reflexivity.
  - right. split; lia.
Qed.

Theorem k2_obligations : Obligations Etoy O2 Wtoy L2 Rtoy K2.
Proof.
  constructor.
  - exact toy_fuel.
  - exact (deep_ai7 Etoy toy_fuel).
  - apply (deep_lev Etoy L2 2%nat). intros st. eexists. split; reflexivity.
  - (* cache_sound: the one entry, empty key; every pass ends writing fs1 *)
    intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ _ _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct pre as [|e pre].
    + injection Hcs as _ <- _. cbn. destruct c as [x n].
      exists (toy_halt_state x). split; [|split; [reflexivity|split; reflexivity]].
      apply toy_halts_from. intros c' [Hs|[Hp|[d [Hd _]]]]; [exact Hs|discriminate|exact Hd].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - (* a0_sound: the body starts at the first configuration after the job's start *)
    intros d cfg B f fs a Hp _ _.
    exists (pass_io Wtoy d fs, 1%nat). split.
    + apply until_one; [exact I|reflexivity|reflexivity].
    + split.
      * left. exists 0, (fst (pos2 (store Rtoy (pass_io Wtoy d fs, 1%nat)))),
                (snd (pos2 (store Rtoy (pass_io Wtoy d fs, 1%nat)))), 0, [], None.
        split; reflexivity.
      * split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|exact I].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (toy_parse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k2_design : DesignRequirements Wtoy L2 Rtoy K2.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - intros B u c c' Hp. discriminate.
  - intros d fs. reflexivity.
Qed.

(* K2's body start is the first configuration after the job's start. On a pass from the
   document's own files that is the statement's body start; on a pass from fs1 no
   configuration is one, so the pin binds nothing there: the late-pass gap that
   ReachesBody's every-pass clause closes. *)
Theorem k2_pinned : Pinned Wtoy L2 Rtoy K2.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply l2_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. reflexivity.
Qed.

Theorem k2_decides : decide_doc L2 Rtoy K2 d2 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma i2_admissible : ObsAdmissible Wtoy L2 Rtoy I2 (@eq (conf Rtoy)).
Proof.
  constructor.
  - intros d fs. exists d, fs. constructor.
  - intros c c1 [d [fs Hr]] Hs. exists d, fs. exact (reach_snoc _ _ _ _ Hr Hs).
  - intros c c1 _ Hs. apply (deep_height Etoy L2 2%nat); [|exact Hs].
    intros st. eexists. split; reflexivity.
  - intros c c' Hr Ht. cbn in Ht. subst c'. exact Hr.
  - intros c Hr. exists c, c. split; [exact Hr|]. split; [left; reflexivity|constructor].
  - intros c; reflexivity.
  - intros c c' H; symmetry; exact H.
  - intros c1 c2 c3 H1 H2; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ <-. apply rst_refl.
  - intros c c' <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [tauto|]. split; [intros b; reflexivity|reflexivity].
Qed.

Theorem k2_treatment : Treatment Etoy O2 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2.
Proof.
  split; [exact k2_obligations|]. split; [exact k2_design|]. split; [exact k2_pinned|].
  split; [intros a c c' _ _ _ _ _; exact I|]. split; [intros B u c c' _ _ _ _ H; exact H|].
  intros key cs Hin c c' _ _ _ _ _. destruct Hin as [Heq|[]]. injection Heq as <- <-.
  unfold KeyHolds. constructor.
Qed.

(* fs1 is described by K2's NON-initial abstract file state only, and K2's second pass
   runs from it. *)
Theorem k2_second_pass_files :
  KPass L2 Rtoy K2 d2 fs1 /\ (forall cfg, ~ k_gamma_files K2 (k_init_files K2 cfg) fs1).
Proof.
  split.
  - exists d2, tt, true, true. split; [reflexivity|]. split; reflexivity.
  - intros cfg H. discriminate H.
Qed.

(* Every kernel that decides d2 runs its second pass from fs1, the file system the first
   pass writes, and no configuration of that pass is a body start: so ReachesBody fails
   for every such kernel, and the PASS is refuted, whatever Inv, same_obs and battery. *)
Theorem two_pass_refuted : forall Inv same_obs battery,
  ~ ai0c_pass_stmt Etoy O2 Wtoy L2 Rtoy Inv same_obs battery [d2].
Proof.
  intros Inv same_obs battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [[_ Hall] [_ Ho]].
  destruct (decided_kpass_next Etoy O2 Wtoy L2 Rtoy K Hob d2 Ho) as (rc & pdf & err & fs & Hpass & Hk).
  assert (Hfs : fs = fs1).
  { destruct Hpass as (fuel & code & st & _ & Heq). injection Heq as _ _ _ ->. reflexivity. }
  subst fs. destruct (Hall fs1 Hk) as [c [Hr Hb]].
  pose proof (rtoy_reach_fst _ _ Hr) as Hf. destruct c as [x n]. cbn in Hf. subst x.
  exact (l2_no_body_from_fs1 d2 n Hb).
Qed.

(* What holds of the toy: the pair is admissible, K2 is a treatment that decides d2, d2's
   twins halt on every pass, and its FIRST pass reaches its body start. Only the
   every-pass clause of ReachesBody fails. *)
Theorem only_every_pass_fails :
  ObsAdmissible Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) /\
  Treatment Etoy O2 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2 /\
  is_outside (decide_doc L2 Rtoy K2 d2) = false /\
  TwinsHalt Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2 d2 /\
  (exists c, Reach Rtoy (start Rtoy (pass_io Wtoy d2 (io_fs (w_doc_io Wtoy d2)))) c /\
             BodyStart L2 Rtoy d2 c) /\
  ~ (forall fs, KPass L2 Rtoy K2 d2 fs ->
       exists c, Reach Rtoy (start Rtoy (pass_io Wtoy d2 fs)) c /\ BodyStart L2 Rtoy d2 c).
Proof.
  split; [exact i2_admissible|]. split; [exact k2_treatment|].
  split; [rewrite k2_decides; reflexivity|]. split.
  - intros fs _ c _ _ [x n] _ _. exists 0, (toy_halt_state x).
    apply toy_halts_from. intros _ [].
  - split.
    + exists (pass_io Wtoy d2 [], 1%nat). split.
      * eapply reach_step; [reflexivity|constructor].
      * exact (l2_body_fs0 0).
    + intros Hall. destruct (Hall fs1 (proj1 k2_second_pass_files)) as [c [Hr Hb]].
      pose proof (rtoy_reach_fst _ _ Hr) as Hf. destruct c as [x n]. cbn in Hf. subst x.
      exact (l2_no_body_from_fs1 d2 n Hb).
Qed.

(* ======================================================================= C. Kill68 *)

Definition bconf : Type := ((io * nat) * bool)%type.

Definition bstep (c : bconf) : StepRes bconf :=
  match c with
  | ((x, n), true) => if Nat.ltb n 3 then SNext ((x, S n), true) else SHalted 0 (toy_halt_state x)
  | ((x, n), false) => SHalted 1 (e_init Etoy x)
  end.

(* As in Toy.v: every configuration but the job's start is a dispatch point. *)
Definition bstore (c : bconf) : state :=
  match snd (fst c) with O => e_init Etoy (fst (fst c)) | S _ => past (e_init Etoy (fst (fst c))) end.

(* The bit is control state no layout holds, so the twin relation is equality. *)
Definition Rb : Resumable :=
  mkRes bconf bstore (fun x => ((x, O), true)) bstep
        (fun c => if Nat.eqb (snd (fst c)) 0 then None else Some None)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c c' => c = c').

(* Forgets the bit. *)
Definition same_obs_b (c c' : conf Rb) : Prop := fst c = fst c'.

(* Version 8's loosest invariant. *)
Definition Iloose : conf Rb -> Prop := fun _ => True.

Lemma step_true : forall x n, step Rb ((x, n), true) =
  if Nat.ltb n 3 then SNext ((x, S n), true) else SHalted 0 (toy_halt_state x).
Proof. reflexivity. Qed.

Lemma job_halt_inv : forall f x code st, job Etoy f x = EHalt code st ->
  code = 0 /\ st = toy_halt_state x.
Proof.
  intros f x code st H. destruct f as [|[|[|f]]].
  - rewrite toy_job0 in H. discriminate.
  - destruct (toy_job1 x) as [s Hs]. rewrite Hs in H. discriminate.
  - destruct (toy_job2 x) as [s Hs]. rewrite Hs in H. discriminate.
  - rewrite toy_job3 in H. injection H as <- <-. auto.
Qed.

Lemma hb_true_inv : forall P Q c code st, HaltsBefore Rb P Q c code st -> snd c = true ->
  code = 0 /\ st = toy_halt_state (fst (fst c)).
Proof.
  intros P Q c code st H. induction H as [c code st _ Hs | c c1 code st _ Hs _ _ IH]; intros Hb.
  - destruct c as [[x n] b]. simpl in Hb. subst b. rewrite step_true in Hs.
    destruct (Nat.ltb n 3); [discriminate|]. injection Hs as <- <-. split; reflexivity.
  - destruct c as [[x n] b]. simpl in Hb. subst b. rewrite step_true in Hs.
    destruct (Nat.ltb n 3); [|discriminate]. injection Hs as <-. apply IH. reflexivity.
Qed.

Lemma sf_true_never : forall c s st, StuckFrom Rb c s st -> snd c = true -> False.
Proof.
  intros c s st H. induction H as [c s st Hs | c c1 s st Hs _ IH]; intros Hb;
    destruct c as [[x n] b]; simpl in Hb; subst b; rewrite step_true in Hs.
  - destruct (Nat.ltb n 3); discriminate.
  - destruct (Nat.ltb n 3); [|discriminate]. injection Hs as <-. apply IH. reflexivity.
Qed.

Lemma halts_from_true : forall x n endP, (forall c, ~ endP c) ->
  HaltsBefore Rb endP (fun _ => True) ((x, n), true) 0 (toy_halt_state x).
Proof.
  intros x n endP Hn.
  assert (G : forall k m, (m + k = 3)%nat \/ (3 <= m)%nat ->
            HaltsBefore Rb endP (fun _ => True) ((x, m), true) 0 (toy_halt_state x)).
  { induction k as [|k IH]; intros m Hm.
    - apply hb_now; [exact I|]. rewrite step_true.
      destruct (Nat.ltb m 3) eqn:E; [apply Nat.ltb_lt in E; lia|]. reflexivity.
    - destruct (Nat.ltb m 3) eqn:E.
      + eapply hb_more with (c1 := ((x, S m), true)); [exact I| |apply Hn|].
        * rewrite step_true, E. reflexivity.
        * apply IH. apply Nat.ltb_lt in E. lia.
      + apply hb_now; [exact I|]. rewrite step_true, E. reflexivity. }
  destruct (Nat.le_gt_cases 3 n) as [H3|H3]; [apply (G 0%nat n); right; exact H3|].
  apply (G (3 - n)%nat n). left; lia.
Qed.

Theorem b_ai7 : ai7_agrees_stmt Etoy Rb.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct (job_halt_inv _ _ _ _ Hj) as [-> ->].
      apply halts_from_true. intros _ [].
    + intros H. destruct (hb_true_inv _ _ _ _ _ H eq_refl) as [-> ->]. exists 3%nat. apply toy_job3.
  - intros s st. split.
    + intros [f [Hj Hs]]. exfalso. destruct f as [|[|[|f]]].
      * rewrite toy_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (toy_job1 x) as [s' Hs']. rewrite Hs' in Hj. injection Hj as <- _. discriminate.
      * destruct (toy_job2 x) as [s' Hs']. rewrite Hs' in Hj. injection Hj as <- _. discriminate.
      * rewrite toy_job3 in Hj. discriminate.
    + intros H. exfalso. exact (sf_true_never _ _ _ H eq_refl).
Qed.

Lemma b_height : forall c c1, step Rb c = SNext c1 -> HeightStep Ltoy Rb c c1.
Proof.
  intros c c1 _. eexists; eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. reflexivity.
Qed.

Theorem b_lev : lev_coherent_stmt Ltoy Rb.
Proof. intros x c c1 _ Hs. exact (b_height c c1 Hs). Qed.

(* Every configuration any run reaches has the bit true. *)
Lemma reach_true : forall a b, Reach Rb a b -> snd a = true -> snd b = true.
Proof.
  intros a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|].
  destruct a as [[y n] bb]. cbn in Ha. subst bb. rewrite step_true in Hs.
  destruct (Nat.ltb n 3); [injection Hs as <-; apply IH; reflexivity|discriminate].
Qed.

Lemma b_reached_true : forall c, Reached Wtoy Rb c -> snd c = true.
Proof. intros c [d [fs H]]. exact (reach_true _ _ H eq_refl). Qed.

(* same_obs_b relates two configurations of Iloose that no chain of twins (equality)
   joins: the upper bound adm_obs_upper fails. *)
Theorem kill68_obs_upper_fails :
  ~ (forall c c', Iloose c -> Iloose c' -> same_obs_b c c' ->
       clos_refl_sym_trans (conf Rb) (twin Rb) c c').
Proof.
  intros H.
  pose proof (rst_eq _ _ (fun c c' (h : twin Rb c c') => h) _ _
                (H ((io0, 1%nat), true) ((io0, 1%nat), false) I I eq_refl)) as E.
  discriminate E.
Qed.

(* Iloose holds a configuration no run from a reached configuration, or from one of its
   twins, reaches: the upper bound adm_inv_upper fails. *)
Theorem kill68_inv_upper_fails :
  ~ (forall c, Iloose c ->
       exists c0 c1, Reached Wtoy Rb c0 /\ (c1 = c0 \/ twin Rb c0 c1) /\ Reach Rb c1 c).
Proof.
  intros H. destruct (H ((io0, O), false) I) as (c0 & c1 & Hr & Ht & Hc).
  assert (H1 : snd c1 = true).
  { destruct Ht as [->|Ht]; [exact (b_reached_true _ Hr)|]. cbn in Ht. subst c1.
    exact (b_reached_true _ Hr). }
  pose proof (reach_true _ _ Hc H1) as E. discriminate E.
Qed.

(* So Kill68's KILL, which version 8 admitted, is refuted: its pair is not admissible,
   by adm_obs_upper... *)
Theorem kill68_refuted : forall d, ~ ai0c_kill_stmt Etoy Otoy Wtoy Ltoy Rb Iloose same_obs_b d.
Proof. intros d [Ha _]. exact (kill68_obs_upper_fails (adm_obs_upper _ _ _ _ _ Ha)). Qed.

(* ...and, independently, by adm_inv_upper. *)
Theorem kill68_not_admissible : ~ ObsAdmissible Wtoy Ltoy Rb Iloose same_obs_b.
Proof. intros Ha. exact (kill68_inv_upper_fails (adm_inv_upper _ _ _ _ _ Ha)). Qed.

(* Everything else version 8's KILL used still holds: a pinned kernel that meets the
   Obligations and the DesignRequirements decides every document with a literal, and its
   body-start classes are split over the twin no run reaches. *)
Definition K0b : Kernel Ltoy Rb :=
  mkKernel Ltoy Rb unit unit unit unit unit unit Doc unit unit
    toy_parse
    (fun _ => tt) (fun _ _ => Some tt) (fun _ _ => tt) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ c => snd c = true)
    (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Ltoy Rb d c)
    (fun d => mkInst (e_rev Etoy) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma stack_b : forall d fs n b bl bc, body_pos (d_main d) = Some (bl, bc) ->
  l_stack Ltoy (store Rb ((pass_io Wtoy d fs, S n), b)) = Some [LvFile 0 bl bc 0; LvTerminal].
Proof. intros d fs n b bl bc E. pose proof (toy_stack d fs n bl bc E) as H. exact H. Qed.

Lemma body_b : forall d fs n b bl bc, body_pos (d_main d) = Some (bl, bc) ->
  BodyStart Ltoy Rb d ((pass_io Wtoy d fs, S n), b).
Proof.
  intros d fs n b bl bc E. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split.
  - rewrite (stack_b d fs n b bl bc E). reflexivity.
  - right. split; lia.
Qed.

Lemma start_not_body_b : forall d x b, ~ BodyStart Ltoy Rb d ((x, O), b).
Proof.
  intros d x b (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack Ltoy (store Rb ((x, O), b))) with (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Theorem k0b_obligations : Obligations Etoy Otoy Wtoy Ltoy Rb K0b.
Proof.
  constructor.
  - exact toy_fuel.
  - exact b_ai7.
  - exact b_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ Hg _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct pre as [|e pre].
    + injection Hcs as _ <- _. cbn.
      destruct c as [[x n] b]. cbn in Hg. subst b.
      exists (toy_halt_state x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply halts_from_true. intros c' [Hs|[Hp|[d [Hd _]]]]; [exact Hs|discriminate|exact Hd].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ _. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
    exists ((pass_io Wtoy d fs, 1%nat), true). split.
    + apply until_one; [exact I|reflexivity|exact (body_b d fs 0 true bl bc E)].
    + split.
      * left. exists 0, bl, bc, 0, [], None. split; [reflexivity|].
        rewrite (stack_b d fs 0 true bl bc E). reflexivity.
      * split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (toy_parse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k0b_design : DesignRequirements Wtoy Ltoy Rb K0b.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - intros B u c c' Hp. discriminate.
  - intros d fs. reflexivity.
Qed.

Theorem k0b_pinned : Pinned Wtoy Ltoy Rb K0b.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply start_not_body_b|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (body_b d fs 0 true bl bc E).
Qed.

Theorem k0b_ready : forall d, body_pos (d_main d) <> None -> decide_doc Ltoy Rb K0b d = KReady.
Proof.
  intros d H. unfold decide_doc. cbn [k_parse K0b]. unfold toy_parse.
  destruct (body_pos (d_main d)); [reflexivity|contradiction].
Qed.

Definition flip (c : conf Rb) : conf Rb := (fst c, false).

Lemma until_reach_b : forall (P Q : conf Rb -> Prop) a b, Until Rb P Q a b -> Reach Rb a b.
Proof.
  intros P Q a b H. induction H as [a a1 _ Hs _ | a a1 b _ Hs _ _ IH].
  - econstructor; [exact Hs|constructor].
  - econstructor; [exact Hs|exact IH].
Qed.

(* Every NotLate boundary of every pass has a twin in Iloose, related by same_obs_b, whose
   run halts with rc 1 where the real run halts with rc 0 (version 7's split_b). *)
Lemma split_b : forall d, BodySplit Otoy Wtoy Ltoy Rb Iloose same_obs_b d.
Proof.
  intros d c Hnl _. exists (flip c). split; [exact I|]. split; [reflexivity|].
  assert (Hb : snd c = true) by exact (reach_true _ _ (until_reach_b _ _ _ _ Hnl) eq_refl).
  destruct c as [[x n] b]. cbn in Hb. subst b.
  exists 0, true, None, 1, true, None. split; [|split].
  - exists (toy_halt_state x). split; [apply halts_from_true; intros _ []|auto].
  - exists (e_init Etoy x). split; [apply hb_now; [exact I|reflexivity]|auto].
  - intros [H _]. discriminate.
Qed.

Theorem kill68_rest : forall d, body_pos (d_main d) <> None ->
  BodySplit Otoy Wtoy Ltoy Rb Iloose same_obs_b d /\
  Obligations Etoy Otoy Wtoy Ltoy Rb K0b /\ DesignRequirements Wtoy Ltoy Rb K0b /\
  Pinned Wtoy Ltoy Rb K0b /\ is_outside (decide_doc Ltoy Rb K0b d) = false.
Proof.
  intros d Hd. split; [exact (split_b d)|]. split; [exact k0b_obligations|].
  split; [exact k0b_design|]. split; [exact k0b_pinned|]. rewrite (k0b_ready d Hd). reflexivity.
Qed.

(* ======================================================================= D. a relocation *)

(* Version 10 (review 9, R9F-1, R9F-4): a POSITIVE sentinel with a NON-TRIVIAL twin. Ported
   from review 9's ~/.cache/lp-ai0c/review9/fresh/reloc/Reloc.v (comments and the Theorem
   or Lemma keyword of each helper changed only). Split.v's configurations, but the bit is
   an allocation effect that decides nothing: the run halts with the code the io's
   preamble gives, whatever the bit. AI-7's twin relation is bit_twin, and twin0 is a
   distinct, unreached twin of the reached body0 that halts: PASS holds on d0 under the
   determined Inv and obs_split (reloc_pass), and so the KILL does not (reloc_no_kill).
   So the eleven fields of ObsAdmissible do not make PASS impossible where twin is not
   equality; an added Obligations field that does (review 9's plant obfield) breaks this
   section's kr_obligations. *)
Definition rstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => SHalted (code_of (pre_bit (io_stdin (sc_io c)))) (halt_st (sc_io c))
  end.

Definition Rr : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) rstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None) bit_twin.

Lemma r_halts_from_c1 : forall x, HaltsBefore Rr (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. eapply hb_more with (c1 := c1_of x); [exact I|reflexivity|intros []|].
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma r_halts_inv : forall (P Q : SC -> Prop) c code st rc st',
  rstep c = SHalted code st -> HaltsBefore Rr P Q c rc st' -> rc = code /\ st' = st.
Proof.
  intros P Q c code st rc st' Hs H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _];
    subst; cbn in Hs0; rewrite Hs in Hs0; [injection Hs0 as -> ->; auto|discriminate].
Qed.

Lemma r_ai7 : ai7_agrees_stmt Esplit Rr.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply r_halts_from_c1.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (r_halts_inv _ _ (c1_of x) _ _ _ _ eq_refl H1) as [-> ->].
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

Lemma r_height : forall c c1, step Rr c = SNext c1 -> HeightStep Lsplit Rr c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma r_lev : lev_coherent_stmt Lsplit Rr.
Proof. intros x c c1 _ Hs. exact (r_height c c1 Hs). Qed.

(* Every configuration halts. *)
Lemma r_all_halt : forall c, Halts Rr c.
Proof.
  intros [[|pc] b l co x].
  - eexists. eexists. eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eexists. eexists. apply hb_now; [exact I|reflexivity].
Qed.

(* The treatment: gamma reads the preamble from the io, never the bit. *)
Definition Kr : Kernel Lsplit Rr :=
  mkKernel Lsplit Rr bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (pre_bit (d_main d))) (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt); (false, Ends 1 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rr d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma r_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rr d (c1_of (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs)).
  { unfold c1_of, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma kr_obligations : Obligations Esplit Osplit Wtoy Lsplit Rr Kr.
Proof.
  constructor.
  - exact split_fuel.
  - exact r_ai7.
  - exact r_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc Hbit] _ _ [pre [g [post [Hcs [Hg Hpre]]]]].
    cbn in Hg. destruct c as [pc bit l co x]. cbn in Hpc, Hbit, Hg. subst pc.
    destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
    + injection Hcs as <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|cbn; rewrite Hg; reflexivity]|auto].
    + injection Hcs as <- <- <- _. subst. cbn.
      assert (Hf : pre_bit (io_stdin x) = false).
      { inversion Hpre as [|e l0 Hn _]; subst. cbn in Hn. destruct (pre_bit (io_stdin x));
        [exfalso; apply Hn; reflexivity|reflexivity]. }
      exists (halt_st x). split; [apply hb_now; [exact I|cbn; rewrite Hf; reflexivity]|auto].
    + destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c [_ Hbit] _ _. injection Hg as <-. cbn.
    destruct g, a; cbn; split; intros H; congruence.
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. destruct (r_c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1_of (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kr_design : DesignRequirements Wtoy Lsplit Rr Kr.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - intros B u c c' Hp. discriminate.
  - intros d fs. reflexivity.
Qed.

Lemma r_start_not_body : forall d x, ~ BodyStart Lsplit Rr d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma kr_pinned : Pinned Wtoy Lsplit Rr Kr.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply r_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (r_c1_body_start d fs bl bc E)).
Qed.

Lemma kr_decides : decide_doc Lsplit Rr Kr d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The one admissible Inv for bit_twin here (inv_determined); obs_split is bit_twin. *)
Definition Ir (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rr c0 /\ (c1 = c0 \/ twin Rr c0 c1) /\ Reach Rr c1 c.

Lemma r_admissible : ObsAdmissible Wtoy Lsplit Rr Ir obs_split.
Proof.
  constructor.
  - intros d fs. exists (start Rr (pass_io Wtoy d fs)), (start Rr (pass_io Wtoy d fs)).
    split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
  - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
    split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
  - intros c c1 _ Hs. exact (r_height c c1 Hs).
  - intros c c' Hr Ht. exists c, c'. split; [exact Hr|]. split; [right; exact Ht|constructor].
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ Hs. apply rst_step. exact Hs.
  - intros c c' (H1 & H2 & H3 & H4). cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; reflexivity.
Qed.

Lemma kr_treatment : Treatment Esplit Osplit Wtoy Lsplit Rr Ir obs_split Kr.
Proof.
  split; [exact kr_obligations|]. split; [exact kr_design|]. split; [exact kr_pinned|].
  split; [|split].
  - intros a c c' _ _ (H1 & _ & _ & H4) _ [Hp Hb]. split; [congruence|]. rewrite <- H4. exact Hb.
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

Lemma r_body0_reached : Reached Wtoy Rr body0.
Proof. exists d0, (io_fs (w_doc_io Wtoy d0)). eapply reach_step; [reflexivity|constructor]. Qed.

(* The twin is real: body0 is reached, twin0 is a distinct twin in Ir, related by
   obs_split, and it halts. *)
Theorem r_nontrivial_twin :
  Reached Wtoy Rr body0 /\ twin Rr body0 twin0 /\ twin0 <> body0 /\ Ir twin0 /\
  obs_split body0 twin0 /\ Halts Rr twin0.
Proof.
  split; [exact r_body0_reached|]. split; [repeat split|]. split; [discriminate|].
  split; [exists body0, twin0; split; [exact r_body0_reached|]; split; [right; repeat split|constructor]|].
  split; [repeat split|exact (r_all_halt twin0)].
Qed.

(* PASS (2) and (3) hold on d0, with a non-trivial halting twin. *)
Theorem reloc_pass : ai0c_pass_stmt Esplit Osplit Wtoy Lsplit Rr Ir obs_split [] [d0].
Proof.
  split; [exact r_admissible|]. exists Kr. split; [exact kr_treatment|]. split.
  - intros w [].
  - constructor; [|constructor]. split; [|split].
    + split.
      * exists (c1_of (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 _ 1 17 pos_d0)).
      * intros fs _. exists (c1_of (pass_io Wtoy d0 fs)). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 fs 1 17 pos_d0)).
    + intros fs _ c _ _ c' _ _. exact (r_all_halt c').
    + rewrite kr_decides. reflexivity.
Qed.

(* So the KILL does not fire on d0 under this pair. *)
Theorem reloc_no_kill : ~ ai0c_kill_stmt Esplit Osplit Wtoy Lsplit Rr Ir obs_split d0.
Proof.
  exact (pass_kill_exclusive Esplit Osplit Wtoy Lsplit Rr Ir obs_split [] [d0] d0 reloc_pass
           (or_introl eq_refl)).
Qed.

(* ======================================================================= E. a later twin *)

(* Version 10 (review 9, R9F-4): TwinsHalt's EVERY-PASS clause refutes a PASS whose Stuck
   twin appears only on the SECOND pass, from §B's written file fs1. As Rr, but the run
   sets no bit, and a configuration with the bit SET is Stuck at program point 1 when the
   pass's file system is not empty. Every run halts with the preamble's code; on d0's
   first pass, from its own (empty) files, every configuration, twins included, halts
   (l_halts_nil); on its second pass, from fs1, the body start's twin [t1] is in the
   determined Inv, related by obs_split, and Stuck (late_twin_stuck). Every kernel that
   decides d0 runs that second pass (Proofs.v, decided_kpass_next), so TwinsHalt fails for
   it (late_fails_twins_halt) and the PASS is refuted (late_pass_refuted); the kernel Kl
   is a treatment that decides d0 under an admissible pair, d0 reaches its body start on
   every pass, and TwinsHalt restricted to the FIRST pass (review 9's TwinsHalt1, written
   out) holds: only the every-pass clause fails (only_late_twins_fail). §A's refutation,
   whose Stuck twin is on the first pass, survives that narrowing (review 9's
   d0_fails_twins_halt1); this one does not. *)
Definition lstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => match sc_bit c, io_fs (sc_io c) with
           | true, _ :: _ => SStuck (StIn 0 StCharSign) (halt_st (sc_io c))
           | _, _ => SHalted (code_of (pre_bit (io_stdin (sc_io c)))) (halt_st (sc_io c))
           end
  end.

Definition Rl : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) lstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None) bit_twin.

(* the configuration after the first step of the job from x: the bit clear *)
Definition c1l (x : io) : SC :=
  mkSC 1 false (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))) x.

Lemma l_halts_from_c1 : forall x, HaltsBefore Rl (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. eapply hb_more with (c1 := c1l x); [exact I|reflexivity|intros []|].
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma l_halts_inv : forall (P Q : SC -> Prop) c code st rc st',
  lstep c = SHalted code st -> HaltsBefore Rl P Q c rc st' -> rc = code /\ st' = st.
Proof.
  intros P Q c code st rc st' Hs H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _];
    subst; cbn in Hs0; rewrite Hs in Hs0; [injection Hs0 as -> ->; auto|discriminate].
Qed.

Lemma l_ai7 : ai7_agrees_stmt Esplit Rl.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply l_halts_from_c1.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (l_halts_inv _ _ (c1l x) _ _ _ _ eq_refl H1) as [-> ->].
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

Lemma l_height : forall c c1, step Rl c = SNext c1 -> HeightStep Lsplit Rl c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma l_lev : lev_coherent_stmt Lsplit Rl.
Proof. intros x c c1 _ Hs. exact (l_height c c1 Hs). Qed.

(* A configuration whose pass's file system is empty halts, whatever its bit. *)
Lemma l_halts_nil : forall c, io_fs (sc_io c) = [] -> Halts Rl c.
Proof.
  intros [[|pc] b l co x] Hx; cbn in Hx.
  - eexists. eexists. eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eexists. eexists. apply hb_now; [exact I|]. cbn. rewrite Hx. destruct b; reflexivity.
Qed.

(* At program point 1, with the bit set and a file on disk, the model is Stuck. *)
Lemma l_stuck : forall pc l co x e fs, io_fs x = e :: fs -> ~ Halts Rl (mkSC (S pc) true l co x).
Proof.
  intros pc l co x e fs Hx (code & st & H).
  inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _]; subst; cbn in Hs0;
    rewrite Hx in Hs0; discriminate.
Qed.

(* A run of Rl keeps its io. *)
Lemma l_reach_io : forall a b, Reach Rl a b -> sc_io b = sc_io a.
Proof.
  intros a b H. induction H as [a|a a1 b Hs _ IH]; [reflexivity|]. rewrite IH.
  destruct a as [[|pc] bit l co x]; cbn in Hs.
  - injection Hs as <-. reflexivity.
  - destruct bit, (io_fs x); discriminate.
Qed.

(* The treatment: its file state is a bool as K2's (false: the document's own, empty,
   files; true: fs1); gamma holds at program point 1 where the run halts with rc 0. *)
Definition Kl : Kernel Lsplit Rl :=
  mkKernel Lsplit Rl bool bool unit unit unit unit Doc unit unit
    kparse                                                    (* k_parse *)
    (fun _ => false) (fun d f => if pre_bit (d_main d) then Some f else None)
    (fun _ _ => true) (fun a => a)
    (fun _ _ => CutSeg (mkSeg tt []))                         (* k_cut *)
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]              (* k_cache *)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ c => sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = true /\
                (sc_bit c = false \/ io_fs (sc_io c) = []))   (* k_gamma *)
    (fun f fs => fs = if f then fs1 else [])                  (* k_gamma_files *)
    (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])                            (* k_occurs *)
    (fun _ _ _ _ => False)                                    (* k_segend *)
    (fun d _ c => BodyStart Lsplit Rl d c)                    (* PINNED *)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma l_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1l (pass_io Wtoy d fs) = mkSC 1 false bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rl d (c1l (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1l (pass_io Wtoy d fs) = mkSC 1 false bl bc (pass_io Wtoy d fs)).
  { unfold c1l, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma kl_obligations : Obligations Esplit O2 Wtoy Lsplit Rl Kl.
Proof.
  constructor.
  - exact split_fuel.
  - exact l_ai7.
  - exact l_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc [Hpb Hor]] _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct c as [pc bit l co x]. cbn in Hpc, Hpb, Hor. subst pc.
    destruct pre as [|e1 pre]; cbn in Hcs.
    + injection Hcs as _ <- _. cbn.
      exists (halt_st x). split; [|split; [reflexivity|split; reflexivity]].
      apply hb_now; [exact I|]. cbn. rewrite Hpb.
      destruct Hor as [ -> | Hn ]; [reflexivity|rewrite Hn; destruct bit; reflexivity].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    cbn in Ha0. destruct (pre_bit (d_main d)) eqn:Hz; [|discriminate].
    destruct (l_c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1l (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. cbn. split; [reflexivity|]. split; [exact Hz|left; reflexivity].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kl_design : DesignRequirements Wtoy Lsplit Rl Kl.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - intros B u c c' Hp. discriminate.
  - intros d fs. reflexivity.
Qed.

Lemma l_start_not_body : forall d x, ~ BodyStart Lsplit Rl d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma kl_pinned : Pinned Wtoy Lsplit Rl Kl.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply l_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (l_c1_body_start d fs bl bc E)).
Qed.

Lemma kl_decides : decide_doc Lsplit Rl Kl d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The one admissible Inv for bit_twin here (inv_determined). *)
Definition Il (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rl c0 /\ (c1 = c0 \/ twin Rl c0 c1) /\ Reach Rl c1 c.

Lemma l_admissible : ObsAdmissible Wtoy Lsplit Rl Il obs_split.
Proof.
  constructor.
  - intros d fs. exists (start Rl (pass_io Wtoy d fs)), (start Rl (pass_io Wtoy d fs)).
    split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
  - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
    split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
  - intros c c1 _ Hs. exact (l_height c c1 Hs).
  - intros c c' Hr Ht. exists c, c'. split; [exact Hr|]. split; [right; exact Ht|constructor].
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ Hs. apply rst_step. exact Hs.
  - intros c c' (H1 & H2 & H3 & H4). cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; reflexivity.
Qed.

Lemma kl_treatment : Treatment Esplit O2 Wtoy Lsplit Rl Il obs_split Kl.
Proof.
  split; [exact kl_obligations|]. split; [exact kl_design|]. split; [exact kl_pinned|].
  split; [|split].
  - intros a c c' _ _ (H1 & _ & _ & H4) Hh (Hp & Hb & Hor).
    split; [congruence|]. split; [rewrite <- H4; exact Hb|].
    destruct c' as [pc' bit' l' co' x']. cbn in H1, H4, Hh |- *. subst x'.
    destruct Hor as [_|Hn]; [|right; exact Hn].
    destruct (io_fs (sc_io c)) as [|e fs] eqn:Hx; [right; reflexivity|left].
    destruct bit'; [|reflexivity]. exfalso. rewrite Hp in H1. subst pc'.
    exact (l_stuck 0 l' co' (sc_io c) e fs Hx Hh).
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

(* d0's second pass, from fs1: its body start b1 is reached and halts; its twin t1, the
   bit set, is in Il, related by obs_split, and Stuck. *)
Definition b1 : SC := mkSC 1 false 1 17 (pass_io Wtoy d0 fs1).
Definition t1 : SC := mkSC 1 true 1 17 (pass_io Wtoy d0 fs1).

Lemma l_reach_b1 : Reach Rl (start Rl (pass_io Wtoy d0 fs1)) b1.
Proof. eapply reach_step; [reflexivity|constructor]. Qed.

Theorem late_twin_stuck :
  Reach Rl (start Rl (pass_io Wtoy d0 fs1)) b1 /\ Halts Rl b1 /\ Il t1 /\
  obs_split b1 t1 /\ ~ Halts Rl t1.
Proof.
  split; [exact l_reach_b1|]. split.
  - eexists. eexists. apply hb_now; [exact I|reflexivity].
  - split; [exists b1, t1; split; [exists d0, fs1; exact l_reach_b1|];
            split; [right; repeat split|constructor]|].
    split; [repeat split|]. exact (l_stuck 0 1 17 (pass_io Wtoy d0 fs1) ([97], []) [] eq_refl).
Qed.

(* Every kernel that meets the Obligations and decides d0 runs d0's second pass from fs1,
   where b1's twin t1 is Stuck: TwinsHalt fails. *)
Theorem late_fails_twins_halt : forall K : Kernel Lsplit Rl,
  Obligations Esplit O2 Wtoy Lsplit Rl K ->
  is_outside (decide_doc Lsplit Rl K d0) = false ->
  ~ TwinsHalt Wtoy Lsplit Rl Il obs_split K d0.
Proof.
  intros K Hob Ho Ht.
  destruct (decided_kpass_next Esplit O2 Wtoy Lsplit Rl K Hob d0 Ho) as (rc & pdf & err & fs & Hpass & Hk).
  assert (Hfs : fs = fs1).
  { destruct Hpass as (fuel & code & st & _ & Heq). injection Heq as _ _ _ ->. reflexivity. }
  subst fs. destruct late_twin_stuck as (Hr & Hh & Hi & Hs & Hn).
  exact (Hn (Ht fs1 Hk b1 Hr Hh t1 Hi Hs)).
Qed.

(* So the PASS with member d0 is refuted, whatever the battery. *)
Theorem late_pass_refuted : forall battery,
  ~ ai0c_pass_stmt Esplit O2 Wtoy Lsplit Rl Il obs_split battery [d0].
Proof.
  intros battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [_ [Ht Ho]].
  exact (late_fails_twins_halt K Hob Ho Ht).
Qed.

(* What holds: the pair is admissible, Kl is a treatment that decides d0, d0 reaches its
   body start on every pass Kl may run, and TwinsHalt on the FIRST pass alone (review 9's
   TwinsHalt1, written out) holds. Only the every-pass clause fails. *)
Theorem only_late_twins_fail :
  ObsAdmissible Wtoy Lsplit Rl Il obs_split /\
  Treatment Esplit O2 Wtoy Lsplit Rl Il obs_split Kl /\
  is_outside (decide_doc Lsplit Rl Kl d0) = false /\
  ReachesBody Wtoy Lsplit Rl Kl d0 /\
  (forall c, Reach Rl (start Rl (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) c -> Halts Rl c ->
     forall c', Il c' -> obs_split c c' -> Halts Rl c') /\
  ~ TwinsHalt Wtoy Lsplit Rl Il obs_split Kl d0.
Proof.
  split; [exact l_admissible|]. split; [exact kl_treatment|].
  split; [rewrite kl_decides; reflexivity|]. split; [split|split].
  - exists (c1l (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
    + eapply reach_step; [reflexivity|constructor].
    + exact (proj2 (l_c1_body_start d0 _ 1 17 pos_d0)).
  - intros fs _. exists (c1l (pass_io Wtoy d0 fs)). split.
    + eapply reach_step; [reflexivity|constructor].
    + exact (proj2 (l_c1_body_start d0 fs 1 17 pos_d0)).
  - intros c Hr _ c' _ (_ & _ & _ & H4). apply l_halts_nil.
    rewrite <- H4, (l_reach_io _ _ Hr). reflexivity.
  - apply late_fails_twins_halt; [exact kl_obligations|rewrite kl_decides; reflexivity].
Qed.

(* ======================================================================= F. a wider equivalence *)

(* Version 10 (review 9, R9F-4): adm_obs_upper refutes a pair whose twin relation is NOT
   equality. Split.v's toy (twin := bit_twin, twin0 a distinct twin of body0:
   split_twin_nontrivial, so Proofs.v's kill_needs_twin, whose premise is that every twin
   is equal, does not apply), under Split.v's determined Isplit, with an equivalence that
   forgets the io as well as the bit: obs_wide relates d0's body start to d1's, which no
   chain of twins joins (wide_obs_upper_fails), so the pair is not admissible and the KILL
   is refuted (wide_refuted). Every other field of ObsAdmissible holds (Isplit's are
   split_admissible's; obs_wide's are in wide_rest), and so do the KILL's other two
   conjuncts on d0 (wide_rest): without adm_obs_upper the KILL would fire, for a
   difference between documents that no layout computes. *)
Definition obs_wide (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c'.

(* d1's body start *)
Definition x1 : io := pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)).
Definition body1 : SC := mkSC 1 false 1 17 x1.

Theorem split_twin_nontrivial : ~ (forall c c', twin Rsplit c c' -> c = c').
Proof. intros H. pose proof (H body0 twin0 (proj1 body0_twin0)) as E. discriminate E. Qed.

Lemma rst_twin_io : forall c c', clos_refl_sym_trans SC (twin Rsplit) c c' -> sc_io c = sc_io c'.
Proof.
  intros c c' H. induction H as [x y (_ & _ & _ & H)|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

Lemma body0_isplit : Isplit body0.
Proof.
  exists body0, body0. split; [exact body0_reached|]. split; [left; reflexivity|constructor].
Qed.

Lemma body1_isplit : Isplit body1.
Proof.
  exists body1, body1. split; [|split; [left; reflexivity|constructor]].
  exists d1, (io_fs (w_doc_io Wtoy d1)). eapply reach_step; [reflexivity|constructor].
Qed.

Theorem wide_obs_upper_fails :
  ~ (forall c c', Isplit c -> Isplit c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twin Rsplit) c c').
Proof.
  intros H.
  pose proof (rst_twin_io _ _ (H body0 body1 body0_isplit body1_isplit
                                 (conj eq_refl (conj eq_refl eq_refl)))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_refuted : forall d,
  ~ ai0c_kill_stmt Esplit Osplit Wtoy Lsplit Rsplit Isplit obs_wide d.
Proof. intros d [Ha _]. exact (wide_obs_upper_fails (adm_obs_upper _ _ _ _ _ Ha)). Qed.

(* Everything else holds: obs_wide is an equivalence, relates every two twins in Isplit and
   keeps what adm_keeps asks (Isplit's own fields are split_admissible's); the pinned K0
   decides d0; and every treatment under obs_wide is Outside on d0 (one under obs_wide is
   one under obs_split, which obs_wide contains). *)
Theorem wide_rest :
  (forall c, obs_wide c c) /\
  (forall c c', obs_wide c c' -> obs_wide c' c) /\
  (forall c1 c2 c3, obs_wide c1 c2 -> obs_wide c2 c3 -> obs_wide c1 c3) /\
  (forall c c', Isplit c -> Isplit c' -> twin Rsplit c c' -> obs_wide c c') /\
  (forall c c', obs_wide c c' ->
     disp_shape (dispatch Rsplit c) = disp_shape (dispatch Rsplit c') /\
     ev_shape (lev Rsplit c) = ev_shape (lev Rsplit c') /\
     pb Rsplit c = pb Rsplit c' /\
     option_map (map lv_shape) (l_stack Lsplit (store Rsplit c)) =
       option_map (map lv_shape) (l_stack Lsplit (store Rsplit c')) /\
     (hist_ok Lsplit Rsplit c <-> hist_ok Lsplit Rsplit c') /\
     (forall b, l_cat Lsplit (store Rsplit c) b = l_cat Lsplit (store Rsplit c') b) /\
     l_endlinechar Lsplit (store Rsplit c) = l_endlinechar Lsplit (store Rsplit c')) /\
  (exists K0 : Kernel Lsplit Rsplit,
     Obligations Esplit Osplit Wtoy Lsplit Rsplit K0 /\ DesignRequirements Wtoy Lsplit Rsplit K0 /\
     Pinned Wtoy Lsplit Rsplit K0 /\ is_outside (decide_doc Lsplit Rsplit K0 d0) = false) /\
  (forall K : Kernel Lsplit Rsplit, Treatment Esplit Osplit Wtoy Lsplit Rsplit Isplit obs_wide K ->
     is_outside (decide_doc Lsplit Rsplit K d0) = true).
Proof.
  destruct split_kill as [_ [Hk0 Hall]].
  split; [intros c; repeat split|].
  split; [intros c c' (H1 & H2 & H3); repeat split; congruence|].
  split; [intros c1 c2 c3 (H1 & H2 & H3) (G1 & G2 & G3); repeat split; congruence|].
  split; [intros c c' _ _ (H1 & H2 & H3 & _); repeat split; assumption|].
  split.
  - intros c c' (H1 & H2 & H3). cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; reflexivity.
  - split; [exact Hk0|]. intros K (Hob & Hdr & Hpin & Hg & Ho & Hkeys). apply Hall.
    assert (Hmono : forall P, ObsClosed Rsplit Isplit obs_wide P -> ObsClosed Rsplit Isplit obs_split P).
    { intros P Hc c c' Hi Hi' (H1 & H2 & H3 & _). exact (Hc c c' Hi Hi' (conj H1 (conj H2 H3))). }
    split; [exact Hob|]. split; [exact Hdr|]. split; [exact Hpin|].
    split; [intros a; exact (Hmono _ (Hg a))|]. split; [intros B u; exact (Hmono _ (Ho B u))|].
    intros key cs Hin. exact (Hmono _ (Hkeys key cs Hin)).
Qed.
