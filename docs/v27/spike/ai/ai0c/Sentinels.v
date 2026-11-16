(* AI-0c part 1, version 13: SENTINELS (reviews 8-12). What each section PROVES is said
   below, and no more is claimed here.
   VERSION 14, part 2a: VERSION 13 RECORDS. Every version 13 statement here is under its *13
   name (AI0c.v §10d: twinD13, LReach13, LReached13, ObsAdmissible13, Treatment13,
   DecAfterBody13, DecisionSplit13, the KILLs and PASSes; Proofs.v's version 13 block, *13), and
   version 12's use DesignRequirements13; each toy's Resumable makes its decision returns its own
   calls (dcall = dret) with dout its version 13 twin as returns and no halt, so twin13 is that
   twin and twinK version 12's. §B's toy is Toy.v's, whose dout is now empty: its twinK is empty
   where it was equality, which no bound of §B's statements reads (closures are reflexive). Proof
   steps changed only where the new conjuncts ask (Keeps' dcall, SegEnd's and AtBoundary's
   DecCall, dec_segments_stmt's DecCall). The next part ports §A-§K to version 14's calls.
   VERSION 13, part 2b (review 12, R12C-1 = R12W-1, R12K-3; brief §2): C, D, F, G, H (a)-(c) and
   I are under pdfTeX_L (twinD13, LReached13, DecisionSplit13, version 13's Treatment13 with
   DecAfterBody13), each toy's decision return marked by dret where layout sets its bit, the KILLs
   through kill_iff_decision_split13 and the PASSes through Proofs.v's no_split_of_decided13 and
   pass_excludes_kill13, at either legality. Each section's version-13 paragraph, after its toy,
   says what it proves and what replaced its version-12 discrimination; in short: C's no-layout
   KILL now fails three ways (kill68_refuted, kill68_not_admissible, kill68_no_split), so neither
   upper bound alone decides it; D is THE PASS MEANING SENTINEL (reloc_meaning: two different
   pdfTeX_L runs, pass_meaning13 applied); F's flip through adm13_obs_upper is impossible (a PASS
   member is a KILL under no pair: wide_reloc_no_flip; the flip needs version 12's split
   conjunct too, wide_reloc_flip12); G's KILL is a DecisionSplit13 at the entry and its weakening
   breaks dr13_dec with dr13_page (page_weak_rest, page_dec_kill_refuted); H (a) and (c) are PASSes
   whose weakened classes lose them (lo_v11_no_pass, rc_v12_outside, rc_kill12), H (b) a
   DecisionSplit13 through the second pass's files (fw_split, fw_kill); I's KILL needs no point
   before the \catcode change (cq_kill). New: J ports review 12's EscapeK.v with the cp0/cp1
   shape (KILL under version 13, e_kill; under version 12's fold points a PASS that pass_meaning13
   refutes, e_pass_W, e_meaning_fails_W; without γ's closure, e_meaning_needs_closed), and K shows
   DecAfterBody13 discriminates (k_weak_rest, k_meaning_fails). A, B and E are still on version
   12's statements (the *12 names of AI0c.v §10b); the version-12 text below describes them and
   the history of the others.
   Version 12 (part 1; review 11, R11F-1): C's, F's and
   G's splits are in the GRADED outcome, on the confirming pass (b_confirm, Split.v's
   split_confirm); H proves, on lo0's shape (twins differing only in the first pass's
   error), that the graded PageSplit fails and a treatment ending that pass with EndsRc
   decides the document, so no KILL, while under version 11's class (every pass's triple
   exact) the KILL holds (lo_no_page_split, lo_treatment, lo_no_kill, lo_v11_kill); and, on
   a split shown only through the second pass's files, the graded PageSplit and the KILL
   where version 11's first-pass split fails (fw_page_split, fw_kill, fw_no_split11).
   Version 13 (part 1; review 12, R12K-1): H (c) ports review 12's Rc.v: on a document whose
   first-pass rc moves with layout while its graded outcome does not, neither split holds
   and version 13's KILL fails by its split conjunct (rc_no_kill_split), a treatment ending
   that pass with two alternatives decides it (rc_treatment, rc_no_kill) and PASS holds on
   [d0] (rc_pass), while under version 12's class and version 12's KILL, the weakening, the
   KILL holds (rc_kill12, rc_summary). Part
   2 (R11F-2, R11X-1): I ports CatConflict.v under version 11's bounds (one reached
   configuration with a twin of another \catcode: no admissible pair, no PASS, no KILL;
   cat_conflict11, cat_conflict11_no_pass_no_kill), its premise unsatisfiable on twinK
   (cat_conflict12_unsat), and cq0's shape: no admissible pair under version 11's bounds
   (cq_no_admissible11, cq_no_pass_no_kill11); under version 12's, after the output
   routine's \catcode assignment no twin but itself (cq_no_twin_after), before it a twin
   (cq_twin_before), and the KILL from there (cq_admissible, cq_page_split, cq_kill). C's
   and F's bound sentinels are over twinK, the toys' twin. MEASURED (part 3; rows V12_*,
   G_drpage_* and R9F_obsfield* of ~/.cache/lp-ai0c/v12/plants/summary.txt): H fails under
   version 11's class (klo_obligations) and in G's dr13_page row
   (v11_outside_if_page_split11, after page_weak_rest); I when keeps is dropped, twinK's
   shape kept (obs_q_twinK, after Proofs.v's keeps_chain and *_conflict_unsat), and under
   obsfield (cq_admissible, after keeps_admissible and page_admissible). Version 11's text:
   A refutes a PASS by TwinsHalt, on the document's FIRST pass; B refutes a PASS by
   ReachesBody's every-pass clause; C refutes Kill68's KILL by either upper bound, where
   twin is equality (so kill_needs_twin refutes it too: review 9, R9F-4); D (version 10)
   PROVES a PASS, and so no KILL, where twin is not equality; E (version 10) refutes a PASS
   by TwinsHalt's every-pass clause, where TwinsHalt on the first pass alone holds; F
   (version 10) refutes, by adm13_obs_upper, the KILL statement under obs_wide on Split.v's
   toy, where twin is not equality; that d0's KILL also holds under the admissible
   obs_split, so there the weakening changes no verdict (review 10, R10F-4), and wide_rest's
   last conjunct is split_kill moved to obs_wide; version 11 rebuilds F on D's relocation
   toy, where the weakening turns D's PASS on d0 into a KILL on the same d0
   (wide_reloc_flip), which adm13_obs_upper refutes (wide_reloc_refuted); G (version 11) proves
   a KILL through a page builder entry, kill_of_page_split, where BodySplit fails at the
   first boundary, and refutes it with page_segments_stmt at version 10's
   (page_v10_kill_refuted). Each refutation has a companion (only_twins_halt_fails,
   only_every_pass_fails, kill68_rest, only_late_twins_fail, wide_rest, wide_reloc_flip,
   page_weak_rest) that proves the toy's other conditions, so that it rests on the one
   condition named. Which weakening makes which section fail is MEASURED (NOTE.md §7's
   discrimination tables, from the D_, G_, R8F4_plantK_L2, R9F_obfield and R9F_obsfield rows of
   ~/.cache/lp-ai0c/v11/plants/summary.txt: each weakening planted alone, then with each catcher
   found before it taken out of the way): A fails when TwinsHalt is made vacuous, and not when it is
   narrowed to the document's first pass (E then fails); B when ReachesBody's every-pass clause is
   narrowed to the first pass, and when KPass is narrowed to the kernel's initial abstract files; C
   when adm13_obs_upper, or adm13_inv_upper, is made True; D when an added Obligations field forbids two
   distinct twins in a gamma (review 9's obfield); E when TwinsHalt is narrowed to the first pass or
   made vacuous; F and F rebuilt when adm13_obs_upper is True (wide_refuted, wide_reloc_refuted); G
   when dr13_page is version 10's (page_weak_rest), and when an added ObsAdmissible13 field asks lev to
   be None on Inv (review 9's obsfield: page_admissible). No section here catches a weakening of the
   lower bounds adm13_inv_lower and adm13_obs_lower (Proofs.v's inv_determined, eq_not_admissible and
   reached_not_admissible do), nor of body_pos's rules (a)-(d) (AI0c.v's Examples do).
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
      ObsAdmissible13, so the PASS is refuted by TwinsHalt alone.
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
      ai0c_pass13_stmt Etoy O2 Wtoy L2 Rtoy I2 eq [] [d2], on Coq's primitives only].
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
   F. adm13_obs_upper where twin is not equality (review 9, R9F-4).
   F, rebuilt (version 11): adm13_obs_upper flips a verdict (review 10, R10F-4).
   G. A page split: a KILL through a page builder entry (review 10, R10F-3).
   H. The graded outcome (version 12; review 11, R11F-1).
   Each of D, E, F, G and H says more at its section. The toys' twin relations are instances of
   AI-7's abstract one for their own step*, not pdfTeX's (AI0c.v §3). *)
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
        (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => None)
        (fun _ => None)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end).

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

Theorem k0s_design : DesignRequirements13 Wtoy Lsplit Rst K0s.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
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
  exists c0 c1, Reached Wtoy Rst c0 /\ (c1 = c0 \/ twin13 Rst LegalAll c0 c1) /\ Reach Rst c1 c.

(* obs_split is admissible for Rst with Ist: every field, both upper bounds included. *)
Lemma st_admissible : ObsAdmissible12 Wtoy Lsplit Rst Ist obs_split.
Proof.
  apply admissible_of_so; [intros c c' H; exact H|..].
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
  - intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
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
Theorem k0s_treatment : Treatment12 Est Osplit Wtoy Lsplit Rst Ist obs_split K0s.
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
  ~ ai0c_pass12_stmt Est Osplit Wtoy Lsplit Rst Ist obs_split battery [d0].
Proof.
  intros battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [_ [Ht Ho]].
  exact (d0_fails_twins_halt K Hob Ho Ht).
Qed.

(* What still holds of review 7's construction: the pair is admissible, K0s is a treatment
   and decides d0, and d0 reaches its body start on its first pass and on every pass K0s
   may run. Only TwinsHalt fails. *)
Theorem only_twins_halt_fails :
  ObsAdmissible12 Wtoy Lsplit Rst Ist obs_split /\
  Treatment12 Est Osplit Wtoy Lsplit Rst Ist obs_split K0s /\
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
      apply toy_halts_from. intros c' [Hs|[Hp|[[d [Hd _]]|[[k Hk]|[k Hk]]]]]; [exact Hs|discriminate|exact Hd|discriminate|discriminate].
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

Theorem k2_design : DesignRequirements13 Wtoy L2 Rtoy K2.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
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

Lemma i2_admissible : ObsAdmissible12 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)).
Proof.
  apply admissible_of_so; [intros c c' []|..].
  - intros d fs. exists d, fs. constructor.
  - intros c c1 [d [fs Hr]] Hs. exists d, fs. exact (reach_snoc _ _ _ _ Hr Hs).
  - intros c c1 _ Hs. apply (deep_height Etoy L2 2%nat); [|exact Hs].
    intros st. eexists. split; reflexivity.
  - intros c c' Hr [].
  - intros c Hr. exists c, c. split; [exact Hr|]. split; [left; reflexivity|constructor].
  - intros c; reflexivity.
  - intros c c' H; symmetry; exact H.
  - intros c1 c2 c3 H1 H2; congruence.
  - intros c c' _ _ [].
  - intros c c' _ _ <-. apply rst_refl.
  - intros c c' <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [tauto|]. split; [intros b; reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem k2_treatment : Treatment12 Etoy O2 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2.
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
  ~ ai0c_pass12_stmt Etoy O2 Wtoy L2 Rtoy Inv same_obs battery [d2].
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
  ObsAdmissible12 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) /\
  Treatment12 Etoy O2 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2 /\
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
        (fun _ => None)
        (fun _ => None)
        (fun _ c o => match o with DRet c' => c = c' | DHalt _ _ => False end).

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

(* Version 13: the toy has no decision return (dret None), so twinD13 is empty: a chain of it is
   equality, and pdfTeX_L is pdfTeX. same_obs_b relates two configurations of Iloose that no
   chain of twins joins: the upper bound adm13_obs_upper fails. *)
Theorem kill68_obs_upper_fails : forall lg,
  ~ (forall c c', Iloose c -> Iloose c' -> same_obs_b c c' ->
       clos_refl_sym_trans (conf Rb) (twinD13 Ltoy Rb lg) c c').
Proof.
  intros lg H.
  destruct (rst_twinD_dec13 Ltoy Rb lg _ _ (H ((io0, 1%nat), true) ((io0, 1%nat), false) I I eq_refl))
    as [E|[[k Hk] _]]; discriminate.
Qed.

(* Iloose holds a configuration no pdfTeX_L run from a pass's start reaches: the upper bound
   adm13_inv_upper fails. *)
Theorem kill68_inv_upper_fails : forall lg,
  ~ (forall c, Iloose c -> LReached13 Wtoy Ltoy Rb lg c).
Proof.
  intros lg H. destruct (H ((io0, O), false) I) as [d [fs Hl]].
  pose proof (reach_true _ _ (nodec_lreach13 Ltoy Rb lg (fun _ => eq_refl) _ _ Hl) eq_refl) as E.
  discriminate E.
Qed.

(* So Kill68's KILL, which version 8 admitted, is refuted: its pair is not admissible, by
   adm13_obs_upper... *)
Theorem kill68_refuted : forall lg d, ~ ai0c_kill13_stmt Etoy Otoy Wtoy Ltoy Rb lg Iloose same_obs_b d.
Proof. intros lg d [Ha _]. exact (kill68_obs_upper_fails lg (adm13_obs_upper _ _ _ _ _ _ Ha)). Qed.

(* ...and, independently, by adm13_inv_upper. *)
Theorem kill68_not_admissible : forall lg, ~ ObsAdmissible13 Wtoy Ltoy Rb lg Iloose same_obs_b.
Proof. intros lg Ha. exact (kill68_inv_upper_fails lg (adm13_inv_upper _ _ _ _ _ _ Ha)). Qed.

(* ...and, version 13, by its split conjunct alone, whatever the pair: with no decision return
   there is no twinD13, so no DecisionSplit13 (Proofs.v, kill_needs_twinD13). A no-layout KILL now
   fails three ways, and each upper bound alone no longer decides it (NOTE.md §6). *)
Theorem kill68_no_split : forall lg d, ~ DecisionSplit13 Etoy Otoy Wtoy Ltoy Rb lg d.
Proof.
  intros lg d (ro & fs & c & c' & _ & _ & Ht & _).
  exact (nodec_twinD13 Ltoy Rb lg (fun _ => eq_refl) c c' Ht).
Qed.

(* Everything else version 8's KILL used still holds: a pinned kernel that meets the
   Obligations and the DesignRequirements13 decides every document with a literal, and its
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
      apply halts_from_true. intros c' [Hs|[Hp|[[d [Hd _]]|[[k Hk]|[k Hk]]]]]; [exact Hs|discriminate|exact Hd|discriminate|discriminate].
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

Theorem k0b_design : DesignRequirements13 Wtoy Ltoy Rb K0b.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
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

(* d's first pass has rc 0 (Etoy always does), so the protocol confirms it with a second pass
   from the files the first leaves (none): that pass's role is RConfirm (version 12; review
   11, R11F-1). *)
Lemma b_confirm : forall d, RunsAs Etoy Otoy Wtoy d RConfirm [].
Proof.
  intros d. exists 0%nat, (io_fs (w_doc_io Wtoy d)), true, None. split; [apply lp_first|].
  exists 3%nat, 0, (toy_halt_state (pass_io Wtoy d (io_fs (w_doc_io Wtoy d)))).
  split; reflexivity.
Qed.

(* Every NotLate boundary of the confirming pass has a twin in Iloose, related by
   same_obs_b, whose run halts with rc 1 where the real run halts with rc 0, so the graded
   verdicts are VFails 1 true and VCompiles (version 7's split_b; version 12: on the
   confirming pass, in the graded outcome). *)
Lemma split_b : forall d, BodySplit Etoy Otoy Wtoy Ltoy Rb Iloose same_obs_b d.
Proof.
  intros d. exists RConfirm, []. split; [exact (b_confirm d)|].
  intros c Hnl _. exists (flip c). split; [exact I|]. split; [reflexivity|].
  assert (Hb : snd c = true) by exact (reach_true _ _ (until_reach_b _ _ _ _ Hnl) eq_refl).
  destruct c as [[x n] b]. cbn in Hb. subst b.
  exists VCompiles, None, (VFails 1 true), None. split; [|split].
  - exists 0, (toy_halt_state x). split; [apply halts_from_true; intros _ []|].
    split; reflexivity.
  - exists 1, (e_init Etoy x). split; [apply hb_now; [exact I|reflexivity]|].
    split; reflexivity.
  - intros [H _]. discriminate.
Qed.

Theorem kill68_rest : forall d, body_pos (d_main d) <> None ->
  BodySplit Etoy Otoy Wtoy Ltoy Rb Iloose same_obs_b d /\
  Obligations Etoy Otoy Wtoy Ltoy Rb K0b /\ DesignRequirements13 Wtoy Ltoy Rb K0b /\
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
   determined Inv and obs_split (reloc_pass12), and so the KILL does not (reloc_no_kill12).
   So the eleven fields of ObsAdmissible13 do not make PASS impossible where twin is not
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
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end).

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

Lemma kr_design : DesignRequirements13 Wtoy Lsplit Rr Kr.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13. intros a. split; reflexivity.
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
Definition Ir12 (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rr c0 /\ (c1 = c0 \/ twin13 Rr LegalAll c0 c1) /\ Reach Rr c1 c.

Lemma r_admissible12 : ObsAdmissible12 Wtoy Lsplit Rr Ir12 obs_split.
Proof.
  apply admissible_of_so; [intros c c' H; exact H|..].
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
  - intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma kr_treatment12 : Treatment12 Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split Kr.
Proof.
  split; [exact kr_obligations|]. split; [exact kr_design|]. split; [exact kr_pinned|].
  split; [|split].
  - intros a c c' _ _ (H1 & _ & _ & H4) _ [Hp Hb]. split; [congruence|]. rewrite <- H4. exact Hb.
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

Lemma r_body0_reached : Reached Wtoy Rr body0.
Proof. exists d0, (io_fs (w_doc_io Wtoy d0)). eapply reach_step; [reflexivity|constructor]. Qed.

(* The twin is real: body0 is reached, twin0 is a distinct twin in Ir12, related by
   obs_split, and it halts. *)
Theorem r_nontrivial_twin12 :
  Reached Wtoy Rr body0 /\ twin13 Rr LegalAll body0 twin0 /\ twin0 <> body0 /\ Ir12 twin0 /\
  obs_split body0 twin0 /\ Halts Rr twin0.
Proof.
  split; [exact r_body0_reached|]. split; [repeat split|]. split; [discriminate|].
  split; [exists body0, twin0; split; [exact r_body0_reached|]; split; [right; repeat split|constructor]|].
  split; [repeat split|exact (r_all_halt twin0)].
Qed.

(* PASS (2) and (3) hold on d0, with a non-trivial halting twin. *)
Theorem reloc_pass12 : ai0c_pass12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split [] [d0].
Proof.
  split; [exact r_admissible12|]. exists Kr. split; [exact kr_treatment12|]. split.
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
Theorem reloc_no_kill12 : ~ ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split d0.
Proof.
  exact (pass_kill_exclusive Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split [] [d0] d0 reloc_pass12
           (or_introl eq_refl)).
Qed.

(* VERSION 13 (review 12; brief §2): D under pdfTeX_L. The body start is the toy's decision
   return (dret DLine), so twin0, the other decision of the same call, is a twinD13 of body0 and
   pdfTeX_L reaches it (a JUMP), while pdfTeX's own run does not. Kr, whose γ reads the
   preamble from the io and never the bit, is closed along twinD13, so it is a treatment under
   (Ir, obs_split) and decides d0 (kr_treatment, reloc_pass); no pair gives a KILL on d0
   (reloc_no_kill, Proofs.v's pass_excludes_kill13). THE PASS MEANING SENTINEL (brief §2, part
   2b's item 3): d0 has two DIFFERENT pdfTeX_L runs of its first pass, pdfTeX's own, which halts
   at body0, and the one that jumps to twin0 and halts there, and pass_meaning13, applied to Kr,
   gives every pdfTeX_L run of d0's protocol the outcome Kr gives, VCompiles with no cause
   (reloc_meaning). Its weakenings are in §J, where the alternatives do not agree: there the
   theorem fails once a forced fold (SegEnd's DecRet) or γ's closure is taken away
   (e_meaning_fails_W, e_meaning_needs_closed). *)
Lemma r_twin_keeps : forall c c', bit_twin c c' -> Keeps Lsplit Rr c c'.
Proof.
  intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma r_twinD : forall lg c c', twinD13 Lsplit Rr lg c c' <-> bit_twin c c' /\ sc_pc c = 1%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|pc]]; [discriminate|reflexivity|discriminate].
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|].
    split; [|exact (r_twin_keeps _ _ Ht)].
    destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
Qed.

Lemma r_lshape : forall lg x c, LReach13 Lsplit Rr lg (start Rr x) c ->
  c = mkSC 0 false 0 0 x \/ (sc_pc c = 1%nat /\ sc_io c = x).
Proof.
  intros lg x c H.
  refine (lreach_invariant13 Lsplit Rr lg
           (fun c => c = mkSC 0 false 0 0 x \/ (sc_pc c = 1%nat /\ sc_io c = x))
           _ _ _ _ H (or_introl eq_refl)).
  - intros a b Hs [->|[Hpc Hio]].
    + cbn in Hs. injection Hs as <-. right. split; reflexivity.
    + destruct a as [[|[|pc]] bb l co y]; cbn in Hs, Hpc; try discriminate.
  - intros a b Ht [->|[Hpc Hio]].
    + destruct (proj1 (r_twinD lg _ _) Ht) as [_ Hpc]. discriminate.
    + destruct Ht as [(H1 & _ & _ & H4) _]. right. split; congruence.
Qed.

(* The one admissible Inv under pdfTeX_L (inv_determinedL13); obs_split is twinD13 there. *)
Definition Ir (lg : Legality) : SC -> Prop := LReached13 Wtoy Lsplit Rr lg.

Lemma r_admissible : forall lg, ObsAdmissible13 Wtoy Lsplit Rr lg (Ir lg) obs_split.
Proof.
  intros lg. constructor.
  - intros d fs. exists d, fs. apply rt_refl.
  - intros c c1 H Hs. exact (lreached_step13 _ _ _ _ _ _ H Hs).
  - intros c c1 _ Hs. exact (r_height c c1 Hs).
  - intros c c' H Ht. exact (lreached_jump13 _ _ _ _ _ _ H Ht).
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact (proj1 Ht).
  - intros c c' [d [fs Hl]] [d' [fs' Hl']] Hs.
    destruct (r_lshape lg _ _ Hl) as [->|[Hpc _]].
    + destruct (r_lshape lg _ _ Hl') as [->|[Hpc' _]].
      * destruct Hs as (_ & _ & _ & H4).
        assert (Ee : mkSC 0 false 0 0 (pass_io Wtoy d fs) = mkSC 0 false 0 0 (pass_io Wtoy d' fs'))
          by (f_equal; exact H4).
        rewrite Ee. apply rst_refl.
      * destruct Hs as (H1 & _). cbn in H1. rewrite Hpc' in H1. discriminate.
    + apply rst_step. apply r_twinD. split; [exact Hs|exact Hpc].
  - intros c c' Hs. exact (r_twin_keeps c c' Hs).
Qed.

Lemma kr_after_body : DecAfterBody13 Wtoy Lsplit Rr Kr.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (r_c1_body_start d fs bl bc E)).
Qed.

(* Kr is a TREATMENT under pdfTeX_L: γ, the occurrence predicate and the keys are closed along
   twinD13 (the same program point and io), which is all ObsClosed13 asks under the bounds
   (Proofs.v, obs_closed_of_twinD13). *)
Theorem kr_treatment : forall lg, Treatment13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split Kr.
Proof.
  intros lg. pose proof (r_admissible lg) as Ha.
  split; [exact kr_obligations|]. split; [exact kr_design|]. split; [exact kr_pinned|].
  split; [|split; [|split]].
  - intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit Rr lg _ _ _ Ha).
    intros c c' Ht. destruct (proj1 (r_twinD lg c c') Ht) as [(H1 & _ & _ & H4) _].
    cbn. rewrite H1, H4. apply iff_refl.
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - exact kr_after_body.
Qed.

(* PASS (2) and (3) hold on d0, under pdfTeX_L, at either legality. *)
Theorem reloc_pass : forall lg, ai0c_pass13_stmt Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split [] [d0].
Proof.
  intros lg. split; [exact (r_admissible lg)|]. exists Kr. split; [exact (kr_treatment lg)|]. split.
  - intros w [].
  - constructor; [|constructor]. split; [|split].
    + split.
      * exists (c1_of (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 _ 1 17 pos_d0)).
      * intros fs _. exists (c1_of (pass_io Wtoy d0 fs)). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 fs 1 17 pos_d0)).
    + intros fs _ c _. exact (r_all_halt c).
    + rewrite kr_decides. reflexivity.
Qed.

(* So no pair, admissible or not, gives a KILL on d0 (Proofs.v, pass_excludes_kill13). *)
Theorem reloc_no_kill : forall lg Inv' same_obs',
  ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rr lg Inv' same_obs' d0.
Proof.
  intros lg. exact (proj2 (pass_excludes_kill13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split
                             [] [d0] d0 (reloc_pass lg) (or_introl eq_refl))).
Qed.

(* THE PASS MEANING SENTINEL: two different pdfTeX_L runs of d0's first pass (pdfTeX's own, to
   body0, and the jump to twin0, which pdfTeX never reaches), both halting; and pass_meaning13,
   applied to the treatment Kr, gives EVERY pdfTeX_L run of d0's protocol Kr's outcome. *)
Theorem reloc_meaning : forall lg,
  LReach13 Lsplit Rr lg (start Rr x0) body0 /\ LReach13 Lsplit Rr lg (start Rr x0) twin0 /\
  twin0 <> body0 /\ ~ Reach Rr (start Rr x0) twin0 /\
  step Rr body0 = SHalted 0 (halt_st x0) /\ step Rr twin0 = SHalted 0 (halt_st x0) /\
  pass_meaning13_stmt Osplit Wtoy Lsplit Rr lg Kr d0 /\
  (forall v e, LProtocol13 Osplit Wtoy Lsplit Rr lg d0 v e -> v = VCompiles /\ e = None).
Proof.
  intros lg.
  assert (Hb : LReach13 Lsplit Rr lg (start Rr x0) body0) by (apply rt_step; left; reflexivity).
  assert (Hm : pass_meaning13_stmt Osplit Wtoy Lsplit Rr lg Kr d0)
    by exact (pass_meaning13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split Kr d0
                (r_admissible lg) (kr_treatment lg)).
  split; [exact Hb|]. split.
  - eapply rt_trans; [exact Hb|]. apply rt_step. right. apply r_twinD.
    split; [repeat split|reflexivity].
  - split; [discriminate|]. split.
    + intros H. inversion H as [c0 | c0 c1 c' Hs H1]; subst. cbn in Hs. injection Hs as <-.
      inversion H1 as [c2 | c2 c3 c4 Hs2 _]; subst; cbn in *; discriminate.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hm|].
      assert (Ho : is_outside (decide_doc Lsplit Rr Kr d0) = false) by (rewrite kr_decides; reflexivity).
      destruct (Hm Ho) as [_ [_ Huniq]].
      assert (H0 : LProtocol13 Osplit Wtoy Lsplit Rr lg d0 VCompiles None).
      { apply (protocol_lprotocol13 Esplit Osplit Wtoy Lsplit Rr lg r_ai7).
        change VCompiles with (verdict_of 0 true).
        eapply lr_confirm with (s' := []) (s'' := []) (pdf := true) (err := None);
          exists 3%nat, 0, (halt_st x0); split; reflexivity. }
      intros v e Hl. exact (Huniq v e VCompiles None Hl H0).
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
        (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => None)
        (fun _ => None)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end).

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

Lemma kl_design : DesignRequirements13 Wtoy Lsplit Rl Kl.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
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
  exists c0 c1, Reached Wtoy Rl c0 /\ (c1 = c0 \/ twin13 Rl LegalAll c0 c1) /\ Reach Rl c1 c.

Lemma l_admissible : ObsAdmissible12 Wtoy Lsplit Rl Il obs_split.
Proof.
  apply admissible_of_so; [intros c c' H; exact H|..].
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
  - intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma kl_treatment : Treatment12 Esplit O2 Wtoy Lsplit Rl Il obs_split Kl.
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
  ~ ai0c_pass12_stmt Esplit O2 Wtoy Lsplit Rl Il obs_split battery [d0].
Proof.
  intros battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [_ [Ht Ho]].
  exact (late_fails_twins_halt K Hob Ho Ht).
Qed.

(* What holds: the pair is admissible, Kl is a treatment that decides d0, d0 reaches its
   body start on every pass Kl may run, and TwinsHalt on the FIRST pass alone (review 9's
   TwinsHalt1, written out) holds. Only the every-pass clause fails. *)
Theorem only_late_twins_fail :
  ObsAdmissible12 Wtoy Lsplit Rl Il obs_split /\
  Treatment12 Esplit O2 Wtoy Lsplit Rl Il obs_split Kl /\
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

(* Version 10 (review 9, R9F-4): adm13_obs_upper refutes a pair whose twin relation is NOT
   equality. Version 13: Split.v's toy under pdfTeX_L (twinD13 is bit_twin at the decision
   return, twin0 a distinct twinD13 of body0: split_twin_nontrivial, so Proofs.v's
   kill_needs_twinD13 does not apply), under Split.v's determined Isplit, with an equivalence that
   forgets the io as well as the bit: obs_wide relates d0's body start to d1's, which no chain
   of twinD13 joins (twinD13 keeps the io: wide_obs_upper_fails), so the pair is not admissible and
   the KILL is refuted (wide_refuted). Everything else holds (wide_rest): obs_wide is an
   equivalence, contains twinD13 on Isplit and keeps what adm13_keeps asks; K0 decides d0; d0's
   DecisionSplit13, which names no observer equivalence, holds; and every treatment under
   obs_wide is Outside on d0 (one under obs_wide is one under obs_split). So, as in version
   11, without adm13_obs_upper this d0's verdict would be the KILL it already is under obs_split:
   F refutes only the obs_wide statement and changes no verdict. The section after wide_rest
   rebuilds F on D's relocation toy; there, since version 13, no weakening of adm13_obs_upper
   flips a verdict either (wide_reloc_no_flip). *)
Definition obs_wide (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c'.

(* d1's body start *)
Definition x1 : io := pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)).
Definition body1 : SC := mkSC 1 false 1 17 x1.

Theorem split_twin_nontrivial : forall lg, ~ (forall c c', twinD13 Lsplit Rsplit lg c c' -> c = c').
Proof. intros lg H. pose proof (H body0 twin0 (body0_twinD lg)) as E. discriminate E. Qed.

Lemma rst_twin_io : forall lg c c', clos_refl_sym_trans SC (twinD13 Lsplit Rsplit lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y [(_ & _ & _ & H) _]|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

(* version 12's, over every twin (twin, not twinD13), for §F rebuilt's version-12 flip *)
Lemma rst_twin_io12 : forall c c', clos_refl_sym_trans SC (twin13 Rsplit LegalAll) c c' -> sc_io c = sc_io c'.
Proof.
  intros c c' H. induction H as [x y (_ & _ & _ & H)|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

Lemma body0_isplit : forall lg, Isplit lg body0.
Proof. intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity. Qed.

Lemma body1_isplit : forall lg, Isplit lg body1.
Proof. intros lg. exists d1, (io_fs (w_doc_io Wtoy d1)). apply rt_step. left. reflexivity. Qed.

Theorem wide_obs_upper_fails : forall lg,
  ~ (forall c c', Isplit lg c -> Isplit lg c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinD13 Lsplit Rsplit lg) c c').
Proof.
  intros lg H.
  pose proof (rst_twin_io lg _ _ (H body0 body1 (body0_isplit lg) (body1_isplit lg)
                                    (conj eq_refl (conj eq_refl eq_refl)))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_refuted : forall lg d,
  ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_wide d.
Proof. intros lg d [Ha _]. exact (wide_obs_upper_fails lg (adm13_obs_upper _ _ _ _ _ _ Ha)). Qed.

Lemma wide_keeps : forall c c', obs_wide c c' -> Keeps Lsplit Rsplit c c'.
Proof.
  intros [pc b l co x] [pc' b' l' co' x'] (H1 & H2 & H3). cbn in H1, H2, H3. subst pc' l' co'.
  unfold Keeps. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem wide_rest : forall lg,
  (forall c, obs_wide c c) /\
  (forall c c', obs_wide c c' -> obs_wide c' c) /\
  (forall c1 c2 c3, obs_wide c1 c2 -> obs_wide c2 c3 -> obs_wide c1 c3) /\
  (forall c c', Isplit lg c -> Isplit lg c' -> twinD13 Lsplit Rsplit lg c c' -> obs_wide c c') /\
  (forall c c', obs_wide c c' -> Keeps Lsplit Rsplit c c') /\
  (exists K0 : Kernel Lsplit Rsplit,
     Obligations Esplit Osplit Wtoy Lsplit Rsplit K0 /\ DesignRequirements13 Wtoy Lsplit Rsplit K0 /\
     Pinned Wtoy Lsplit Rsplit K0 /\ is_outside (decide_doc Lsplit Rsplit K0 d0) = false) /\
  DecisionSplit13 Esplit Osplit Wtoy Lsplit Rsplit lg d0 /\
  (forall K : Kernel Lsplit Rsplit, Treatment13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_wide K ->
     is_outside (decide_doc Lsplit Rsplit K d0) = true).
Proof.
  intros lg.
  split; [intros c; repeat split|].
  split; [intros c c' (H1 & H2 & H3); repeat split; congruence|].
  split; [intros c1 c2 c3 (H1 & H2 & H3) (G1 & G2 & G3); repeat split; congruence|].
  split; [intros c c' _ _ [(H1 & H2 & H3 & _) _]; repeat split; assumption|].
  split; [exact wide_keeps|].
  split; [exact split_k0|]. split; [exact (proj1 (split_decision lg))|].
  intros K (Hob & Hdr & Hpin & Hg & Ho & Hkeys & Hdab).
  apply (kill_of_decision_split13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split d0
           (split_admissible lg) (proj1 (split_decision lg))).
  assert (Hmono : forall P, ObsClosed13 Lsplit Rsplit lg (Isplit lg) obs_wide P ->
                            ObsClosed13 Lsplit Rsplit lg (Isplit lg) obs_split P).
  { intros P Hc c c' Hi Hi' (H1 & H2 & H3 & _). exact (Hc c c' Hi Hi' (conj H1 (conj H2 H3))). }
  split; [exact Hob|]. split; [exact Hdr|]. split; [exact Hpin|].
  split; [intros a; exact (Hmono _ (Hg a))|]. split; [intros B u; exact (Hmono _ (Ho B u))|].
  split; [intros key cs Hin; exact (Hmono _ (Hkeys key cs Hin))|exact Hdab].
Qed.

(* Version 11 (review 10, R10F-4): F rebuilt on D's RELOCATION toy, so that weakening
   adm13_obs_upper flips a verdict. Review 10 found that the KILL on Split.v's d0 above also
   holds under the admissible obs_split (review10/fresh/frepro/FSame.v), so weakening
   adm13_obs_upper changed no verdict there: wide_refuted refutes the obs_wide statement only,
   and wide_rest's last conjunct is split_kill moved to obs_wide. Here, on D's Rr, whose bit
   decides nothing, d0 is a PASS under (Ir12, obs_split) (reloc_pass12), and obs_wide relates
   d0's body start to d1's, two documents that differ only in their io (the preamble's
   first byte), which no chain of twins joins (wide_reloc_upper_fails12). Every field of
   ObsAdmissible13 but adm13_obs_upper holds for (Ir12, obs_wide), BodySplit holds on d0 under it
   (body1's run halts with rc 1), and Kr decides d0, so with the upper bound the KILL would
   fire on the very d0 that is a PASS under obs_split, through kill_of_split
   (wide_reloc_flip's second conjunct: the bound as a premise, everything else proved). In
   the build adm13_obs_upper refutes that KILL (wide_reloc_refuted12). Review 10's
   review10/fresh/weak/repro/WeakReloc.v is this section's measurement: under the plant
   adm13_obs_upper := True it proves PASS on d0 under (Ir12, obs_split) and the KILL on d0 under
   (Ir12, obs_wide). *)
Lemma body1_ir12 : Ir12 body1.
Proof.
  exists body1, body1. split; [|split; [left; reflexivity|constructor]].
  exists d1, (io_fs (w_doc_io Wtoy d1)). eapply reach_step; [reflexivity|constructor].
Qed.

Lemma body0_ir12 : Ir12 body0.
Proof. exists body0, body0. split; [exact r_body0_reached|]. split; [left; reflexivity|constructor]. Qed.

Theorem wide_reloc_upper_fails12 :
  ~ (forall c c', Ir12 c -> Ir12 c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinK Lsplit Rr) c c').
Proof.
  intros H.
  pose proof (rst_twin_io12 _ _ (rst_twinK_twin Lsplit Rr _ _
                (H body0 body1 body0_ir12 body1_ir12 (conj eq_refl (conj eq_refl eq_refl))))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_reloc_refuted12 : ~ ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0.
Proof. intros [Ha _]. exact (wide_reloc_upper_fails12 (adm12_obs_upper _ _ _ _ _ Ha)). Qed.

(* d0's only boundary where a pinned body can start on its confirming pass is body0 (the
   confirming pass starts from the same files, none, as the first); obs_wide relates it to
   d1's body start body1, whose run halts with rc 1 where d0's halts with rc 0, so the graded
   verdicts are VFails 1 true and VCompiles (version 12: on the confirming pass, in the
   graded outcome; Split.v's split_confirm). *)
Lemma wide_reloc_body_split12 : BodySplit Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0.
Proof.
  exists RConfirm, []. split; [exact split_confirm|].
  intros c Hnl _.
  assert (Hc : c = body0).
  { inversion Hnl as [c0 c2 _ Hs Heq | c0 c2 c' _ Hs _ Hu]; subst; cbn in Hs; injection Hs as <-.
    - reflexivity.
    - exfalso. inversion Hu as [c3 c4 Hq _ _ | c3 c4 c5 Hq _ _ _]; subst;
        exact (Hq (proj2 (r_c1_body_start d0 _ 1 17 pos_d0))). }
  subst c. exists body1. split; [exact body1_ir12|]. split; [repeat split|].
  exists VCompiles, None, (VFails 1 true), None. split; [|split].
  - exists 0, (halt_st x0). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity.
  - exists 1, (halt_st x1). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity.
  - intros [H _]. discriminate.
Qed.

(* The verdict that adm13_obs_upper flips: d0 is a PASS under (Ir12, obs_split); with the upper
   bound as a premise (the one field of ObsAdmissible13 that fails here), the KILL fires on
   d0 under (Ir12, obs_wide); and in the build it does not. *)
Theorem wide_reloc_flip12 :
  ai0c_pass12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split [] [d0] /\
  ((forall c c', Ir12 c -> Ir12 c' -> obs_wide c c' -> clos_refl_sym_trans SC (twinK Lsplit Rr) c c') ->
   ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0) /\
  ~ ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0.
Proof.
  split; [exact reloc_pass12|]. split; [|exact wide_reloc_refuted12].
  intros Hup.
  assert (Ha : ObsAdmissible12 Wtoy Lsplit Rr Ir12 obs_wide).
  { constructor.
    - intros d fs. exists (start Rr (pass_io Wtoy d fs)), (start Rr (pass_io Wtoy d fs)).
      split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
    - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
      split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
    - intros c c1 _ Hs. exact (r_height c c1 Hs).
    - exact (adm12_inv_lower _ _ _ _ _ r_admissible12).
    - exact (adm12_inv_upper _ _ _ _ _ r_admissible12).
    - intros c; repeat split.
    - intros c c' (H1 & H2 & H3); repeat split; congruence.
    - intros c1 c2 c3 (H1 & H2 & H3) (G1 & G2 & G3); repeat split; congruence.
    - intros c c' _ _ [(H1 & H2 & H3 & _) _]. repeat split; assumption.
    - exact Hup.
    - intros c c' (H1 & H2 & H3). unfold Keeps. cbn. rewrite H1.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|].
      split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]]. }
  apply kill_of_split; [exact Ha|exact wide_reloc_body_split12|].
  exists Kr. split; [exact kr_obligations|]. split; [exact kr_design|].
  split; [exact kr_pinned|]. rewrite kr_decides. reflexivity.
Qed.

(* VERSION 13: F rebuilt, under pdfTeX_L. obs_wide still relates d0's body start to d1's, which
   no chain of twinD13 joins, so adm13_obs_upper refutes the KILL under (Ir, obs_wide)
   (wide_reloc_upper_fails, wide_reloc_refuted). But the flip is gone, whatever the bound:
   version 12's flip went through BodySplit, which obs_wide makes hold by relating
   configurations of two documents; version 13's KILL holds DecisionSplit13 as a conjunct, a
   property of d0 and pdfTeX_L that names no observer equivalence, and d0 is a PASS member, so
   it has none (Proofs.v, pass_excludes_kill13, whose proof does not use adm13_obs_upper [M]). So no KILL
   holds on d0 under ANY pair, and a weakening of adm13_obs_upper changes no verdict here
   (wide_reloc_no_flip). That is what replaced F's discrimination (brief §2 asked that the
   weakening still flip a verdict; under version 13 it cannot, NOTE.md §6): the version-12 flip
   needs BOTH weakenings, adm13_obs_upper and version 12's split conjunct (wide_reloc_flip12). *)
Lemma body1_ir : forall lg, Ir lg body1.
Proof. intros lg. exists d1, (io_fs (w_doc_io Wtoy d1)). apply rt_step. left. reflexivity. Qed.

Lemma body0_ir : forall lg, Ir lg body0.
Proof. intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity. Qed.

Lemma rst_twin_io_r : forall lg c c', clos_refl_sym_trans SC (twinD13 Lsplit Rr lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y [(_ & _ & _ & H) _]|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

Theorem wide_reloc_upper_fails : forall lg,
  ~ (forall c c', Ir lg c -> Ir lg c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinD13 Lsplit Rr lg) c c').
Proof.
  intros lg H.
  pose proof (rst_twin_io_r lg _ _ (H body0 body1 (body0_ir lg) (body1_ir lg)
                                      (conj eq_refl (conj eq_refl eq_refl)))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_reloc_refuted : forall lg, ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_wide d0.
Proof. intros lg [Ha _]. exact (wide_reloc_upper_fails lg (adm13_obs_upper _ _ _ _ _ _ Ha)). Qed.

Theorem wide_reloc_no_flip : forall lg,
  ai0c_pass13_stmt Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split [] [d0] /\
  ~ DecisionSplit13 Esplit Osplit Wtoy Lsplit Rr lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rr lg Inv' same_obs' d0).
Proof.
  intros lg. split; [exact (reloc_pass lg)|].
  exact (pass_excludes_kill13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split [] [d0] d0
           (reloc_pass lg) (or_introl eq_refl)).
Qed.

(* ======================================================================= G. a page split *)

(* Version 11 (review 10, R10F-3): a KILL that BodySplit cannot give and PageSplit does. Under
   version 12's twin, aligned on the input ((A1)-(A3), gone in version 13), the twins of a
   pass's first boundary had consumed the same input and differed only in what layout had done
   before it, which for real LaTeX is \@arstrutbox and allocation (NOTE.md §6), so BodySplit,
   which needs a split at EVERY boundary from the first, fails there. This toy has that
   shape. Its configurations are Split.v's SC; its run is: the start (pc 0), the body start
   at the end of the literal (pc 1: a dispatch point, nothing laid out, no twin but itself),
   the push of a parameter level (pc 2), build_page's entry (pc 3), where LAYOUT has just
   set the node bit from the material (the preamble's first byte), the level's pop (pc 4),
   and a halt with the bit's code. AI-7's twin relation here, pg_twin, lets the bit differ
   from pc 3 on only: before it nothing is laid out. The toy's twins are an instance of the
   abstract relation, not pdfTeX's.
   - BodySplit fails: d0's first boundary is its body start, whose only twin in Ip is itself
     (page_first_boundary, page_no_body_split).
   - PageSplit holds at d0's page builder entry: its twin with the other bit halts with rc 1
     (page_split), so the KILL fires through kill_of_page_split (page_kill), with K0p, a
     pinned kernel that reads the bit at the entry.
   - The weakening loses it: with dr13_page at version 10's (its first conjunct only), K1p,
     which holds the argument's hole open across the entry and reads the preamble from the
     io, never the bit, is a treatment that decides d0 (page_weak_rest, page_v10_kill_refuted);
     it breaks the second conjunct, which is what version 11 adds. *)
Definition pstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | 3%nat => SNext (mkSC 4 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

(* The toy's own twin (not pdfTeX's): pc, position and io equal, the bit free once layout set it. *)
Definition pg_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c' /\
  ((sc_pc c < 3)%nat -> sc_bit c = sc_bit c').

Definition Rp : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) pstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun c => match sc_pc c with
                  | 2%nat => Some (EvPush (LvToks tt_parameter 0 []) 2)
                  | 4%nat => Some (EvPop (LvToks tt_parameter 0 []) 2)
                  | _ => None
                  end)
        (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun _ c o => match o with DRet c' => pg_twin c c' | DHalt _ _ => False end).

(* The parameter level is on the stack at pc 2 and 3. *)
Definition Lp : Layout :=
  mkLayout (fun st => if (fsp st =? 2) || (fsp st =? 3)
                      then Some [LvToks tt_parameter 0 []; LvFile 0 (hp st) (fp st) 0; LvTerminal]
                      else Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => Some []) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Lemma p_halts_from_start : forall x, HaltsBefore Rp (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x.
  do 4 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma hb_not_stuck : forall (R : Resumable) (P Q : conf R -> Prop) c code st,
  HaltsBefore R P Q c code st -> forall s st', ~ StuckFrom R c s st'.
Proof.
  intros R P Q c code st H. induction H as [c code st _ Hs | c c1 code st _ Hs _ _ IH];
    intros s st' Hst; destruct Hst as [c0 s0 st0 Hs0 | c0 c2 s0 st0 Hs0 H1];
    rewrite Hs in Hs0; try discriminate.
  injection Hs0 as <-. exact (IH _ _ H1).
Qed.

Lemma p_ai7 : ai7_agrees_stmt Esplit Rp.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply p_halts_from_start.
    + intros H.
      destruct (halts_functional Rp _ _ _ _ _ _ _ _ _ H (p_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (p_halts_from_start x) _ _ H).
Qed.

Lemma p_height : forall c c1, step Rp c = SNext c1 -> HeightStep Lp Rp c c1.
Proof.
  intros [[|[|[|[|pc]]]] b l co x] c1 Hs; cbn in Hs; try discriminate; injection Hs as <-;
    (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; auto).
Qed.

Lemma p_lev : lev_coherent_stmt Lp Rp.
Proof. intros x c c1 _ Hs. exact (p_height c c1 Hs). Qed.

Lemma p_start_not_body : forall d x, ~ BodyStart Lp Rp d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* The first step reaches the body start, a dispatch point at the literal's end. *)
Lemma p_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rp (start Rp (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lp Rp d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma p_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rp (BodyStart Lp Rp d) (fun _ => True) (start Rp (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (p_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma p_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lp Rp d c') ->
  Until Rp P (fun _ => True) (start Rp (pass_io Wtoy d fs)) c ->
  Until Rp P (fun y => ~ BodyStart Lp Rp d y) (start Rp (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (p_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply p_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* The kernel of the KILL: it reads the bit at the page builder's entry. *)
Definition K0p : Kernel Lp Rp :=
  mkKernel Lp Rp (bool * bool) unit bool bool bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (false, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None true); (false, Ends 1 true None true)])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => if fst a then 2%nat else 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => if fst a then sc_pc c = 3%nat /\ sc_bit c = snd a
                else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => if sg_kind u then sc_bit c = g else pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 3%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart Rp c /\ PageEnd Rp c')
    (fun d _ c => BodyStart Lp Rp d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma p_hist : forall c, hist_ok Lp Rp c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma k0p_obligations : Obligations Esplit Osplit Wtoy Lp Rp K0p.
Proof.
  constructor.
  - exact split_fuel.
  - exact p_ai7.
  - exact p_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: the run reaches the entry, where the bit is the preamble's *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [discriminate|].
      assert (Hr : r = Post true (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply p_hist|split]].
      * eapply until_more; [split; [apply p_hist|intros g' pk en []]|reflexivity| |].
        -- intros [[Hp _]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate.
        -- apply until_one; [split; [apply p_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hb].
    + (* the entry's segment: the run halts with the bit's code *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk, Hgm. rewrite <- Hsk in Hocc, Hgm.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg, Hgm. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [|discriminate]. subst b.
      assert (Hend : ~ SegEnd Lp Rp K0p [] B u (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn.
        exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] u bb B Hge [pc bit l co x] Hg _ [_ Hocc]. injection Hge as <-. cbn in *.
    destruct (sg_kind u); subst pc; destruct ph; destruct Hg as [Hpc Hb]; try discriminate;
      (destruct g, b; cbn; split; intros H; congruence).
  - intros B [ph b] c Hg _. cbn. split; [reflexivity|]. destruct ph; exact (proj1 Hg).
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c Hg. destruct c as [pc bit l co x]. cbn in Hg.
    destruct ph; destruct Hg as [Hpc _]; subst pc; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (p_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply p_hist|]. cbn. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0p_design : DesignRequirements13 Wtoy Lp Rp K0p.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0p_pinned : Pinned Wtoy Lp Rp K0p.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (p_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0p_decides : decide_doc Lp Rp K0p d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Definition c0p : SC := mkSC 1 false 1 17 x0.   (* d0's body start: nothing laid out yet *)

Lemma p_step0 : step Rp (start Rp x0) = SNext c0p.
Proof. reflexivity. Qed.

(* d0's page builder entry and its twin with the other bit *)
Definition p0 : SC := mkSC 3 true 1 17 x0.
Definition p0' : SC := mkSC 3 false 1 17 x0.

Lemma p_reach_p0 : Reach Rp c0p p0.
Proof. do 2 (eapply reach_step; [reflexivity|]). constructor. Qed.

(* The weakening: a kernel that holds the argument's hole open across the entry. γ reads the
   phase from the program point and the preamble from the io, never the bit, so it is closed
   under pg_twin; the hole's continuation gives the preamble's code, which is right on every
   run from the push, and is sound nowhere else. *)
Definition parg : Arg := mkArg [] (mkTokEnv [] 0) None.

Definition K1p : Kernel Lp Rp :=
  mkKernel Lp Rp (nat * bool) unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (0%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => match fst a with
                | 0%nat => CutSeg (mkSeg 0%nat [parg])
                | 1%nat => CutSeg (mkSeg 1%nat [])
                | 2%nat => CutSeg (mkSeg 2%nat [])
                | _ => CutStuck
                end)
    [(mkKey 0%nat [], [(tt, Hole 0 0 1%nat (fun a => Ends (code_of (snd a)) true None 3%nat))]);
     (mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => match fst a with 1%nat | 2%nat => 2%nat | _ => 1%nat end)
    (fun a => match fst a with 1%nat | 2%nat => [2%nat] | _ => [] end)
    (fun a => match fst a with 3%nat => Some 2%nat | _ => None end)
    (fun _ => []) 20%nat
    (fun a c => sc_pc c = S (fst a) /\ (fst a <= 3)%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u c => (sg_kind u = 0%nat /\ sg_args u = [parg] /\ sc_pc c = 1%nat) \/
                  (sg_kind u = 1%nat /\ sg_args u = [] /\ sc_pc c = 2%nat) \/
                  (sg_kind u = 2%nat /\ sg_args u = [] /\ sc_pc c = 3%nat))
    (fun _ _ c c' => PageStart Rp c /\ PageEnd Rp c')
    (fun d _ c => BodyStart Lp Rp d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

(* From the push, the hole's level is popped two steps on, at pc 4. *)
Lemma p_until_pop : forall b l co x c',
  Until Rp (HoleEnd Rp 2) (fun _ => True) (mkSC 2 b l co x) c' ->
  c' = mkSC 4 (pre_bit (io_stdin x)) l co x.
Proof.
  intros b l co x c' H.
  inversion H as [c0 c1 _ Hs Hp | c0 c1 c2 _ Hs Hnp Hu]; subst; cbn in Hs; injection Hs as <-.
  - destruct Hp as [lv Hlv]. discriminate.
  - inversion Hu as [c3 c4 _ Hs3 Hp3 | c3 c4 c5 _ Hs3 Hnp3 _]; subst; cbn in Hs3;
      injection Hs3 as <-; [reflexivity|].
    exfalso. apply Hnp3. eexists. reflexivity.
Qed.

Lemma k1p_obligations : Obligations Esplit Osplit Wtoy Lp Rp K1p.
Proof.
  constructor.
  - exact split_fuel.
  - exact p_ai7.
  - exact p_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B [k args] [pc bit l co x] [ph b] r Hsk _ [Hpc [Hle Hb]] _ Hocc
             [pre [g [post [Hcs _]]]];
      (destruct pre as [|e1 pre]; [|destruct pre; discriminate]);
      cbn in Hcs; inversion Hcs; subst; clear Hcs;
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hle, Hb, Hocc; subst k pc;
      (destruct Hocc as [(Hk & Ha & Hpc')|[(Hk & Ha & Hpc')|(Hk & Ha & Hpc')]];
       try discriminate; subst args); injection Hpc' as ->.
    + (* the hole: the push one step on, and the pop two steps after it *)
      cbn. exists parg, (mkSC 2 bit l co x), (LvToks tt_parameter 0 []), 2%nat.
      split; [reflexivity|]. split; [|split; [reflexivity|split]].
      * apply nth_here; [reflexivity|]. exists 0, [], 2%nat, [].
        split; [reflexivity|split; reflexivity].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
      * intros c_after Hu [ph' b'] [Hpc' [_ Hb']]. rewrite (p_until_pop _ _ _ _ _ Hu) in Hpc', Hb'.
        cbn in Hpc', Hb'. injection Hpc' as <-. rewrite (p_until_pop _ _ _ _ _ Hu). cbn.
        exists (halt_st x). split; [|auto]. apply hb_now; [exact I|cbn; rewrite Hb'; reflexivity].
    + (* from the push to the entry *)
      cbn. intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x).
      split; [|split; [apply p_hist|split]].
      * apply until_one; [split; [apply p_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
    + (* from the entry to the pop, at the open hole's depth *)
      cbn. intros _ _. exists (mkSC 4 bit l co x).
      split; [|split; [apply p_hist|split]].
      * apply until_one; [split; [apply p_hist|intros g' pk en []]|reflexivity|].
        right; right; left. exists 2%nat. split; [left; reflexivity|eexists; reflexivity].
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B [ph b] c [Hpc [Hle _]] _. cbn in *.
    destruct ph as [|[|[|ph]]]; cbn; auto.
  - intros [ph b] c [Hpc [Hle _]]. destruct c as [pc bit l co x]. cbn in *. subst pc. split.
    + intros d Hp. destruct ph as [|[|[|[|ph]]]]; try discriminate.
      injection Hp as <-. eexists. reflexivity.
    + intros d Hin [lv Hlv]. destruct ph as [|[|[|ph]]]; cbn in Hin, Hlv; try contradiction;
        discriminate.
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c [Hpc [Hle _]]. destruct c as [pc bit l co x]. cbn in Hpc, Hle. subst pc.
    destruct ph as [|[|[|[|ph]]]]; [| | | |lia]; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (p_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply p_hist|]. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k1p_pinned : Pinned Wtoy Lp Rp K1p.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (p_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k1p_decides : decide_doc Lp Rp K1p d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* VERSION 13: G under pdfTeX_L. The toy's decision return (dret DPage) is build_page's entry
   at pc 3, where layout has just set the bit (in pdfTeX a D2 return lies inside build_page,
   after the entry; the toy has one configuration for both). twinD13 is pg_twin there and nowhere
   else, so the body start, a pass's first boundary, has no twinD13 at all (page_first_boundary:
   BodySplit, which needs a split there, cannot hold, and is retired). DecisionSplit13 holds at
   d0's entry (page_split), and the KILL with it, under the canonical admissible pair
   (LReached13, the closure of twinD13), with K0p (page_kill). THE WEAKENING (page_weak_rest,
   page_dec_kill_refuted): K1p holds the argument's hole open across the entry, so it breaks
   dr13_page's second conjunct AND dr13_dec (the entry is a decision return); it meets every other
   conjunct of version 13's Treatment13 and decides d0, while d0's DecisionSplit13 gives a
   pdfTeX_L run that fails. Since version 13 pass_meaning13 rests on dr13_dec, not on dr13_page
   (Proofs.v, lmain13): here, where the decision return IS the entry, either catches K1p; §J's
   toy, whose decision return is no entry, shows dr13_dec's weakening alone. *)
Lemma p_twin_keeps : forall c c', pg_twin c c' -> Keeps Lp Rp c c'.
Proof.
  intros [pc b l co x] [pc' b' l' co' x'] (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4.
  subst. unfold Keeps. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [split; intros _; apply p_hist|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma p_twinD : forall lg c c', twinD13 Lp Rp lg c c' <-> pg_twin c c' /\ sc_pc c = 3%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|[|pc]]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|].
    split; [|exact (p_twin_keeps _ _ Ht)].
    destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DPage. split; reflexivity.
Qed.

Lemma p_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lp Rp d c') ->
  Until Rp P (fun _ => True) (start Rp (pass_io Wtoy d fs)) c ->
  Until Rp P (fun y => ~ DecRet Rp y) (start Rp (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (p_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Theorem page_admissible : forall lg,
  ObsAdmissible13 Wtoy Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (p_height c c1 Hs). Qed.

(* d0's first boundary, its body start, is no decision return: it has no twinD13. *)
Theorem page_first_boundary : forall lg,
  NotLate Lp Rp d0 x0 c0p /\ AtBoundary Lp Rp c0p /\ (forall c', ~ twinD13 Lp Rp lg c0p c').
Proof.
  intros lg. split; [|split].
  - apply until_one; [apply p_start_not_body|exact p_step0|reflexivity].
  - left. exists 0, 1, 17, 0, [], None. split; reflexivity.
  - intros c' Ht. destruct (proj1 (p_twinD lg _ _) Ht) as [_ H]. discriminate.
Qed.

Lemma p0_graded : GradedIn Esplit Osplit Wtoy Rp d0 RConfirm p0 VCompiles None /\
                  GradedIn Esplit Osplit Wtoy Rp d0 RConfirm p0' (VFails 1 true) None.
Proof.
  split.
  - exists 0, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
  - exists 1, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
Qed.

(* d0's graded outcome depends on the decision at its page builder entry, on its confirming
   pass: p0 grades VCompiles, its twinD13 p0' VFails 1 true. *)
Theorem page_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lp Rp lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Lp Rp lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lp Rp lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lp Rp lg p_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lp Rp lg (start Rp (pass_io Wtoy d0 [])) p0)
    by exact (reach_lreach13 Lp Rp lg _ _ (reach_step _ _ _ _ p_step0 p_reach_p0)).
  assert (Ht : twinD13 Lp Rp lg p0 p0') by (apply p_twinD; split; [repeat split; cbn; lia|reflexivity]).
  destruct p0_graded as [G1 G2]. split.
  - exists RConfirm, [], p0, p0'. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], p0, p0'. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

(* So the KILL fires on d0 at both strengths, and no PASS lists d0. *)
Theorem page_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) d0.
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Lp Rp, Obligations Esplit Osplit Wtoy Lp Rp K0 /\
             DesignRequirements13 Wtoy Lp Rp K0 /\ Pinned Wtoy Lp Rp K0 /\
             is_outside (decide_doc Lp Rp K0 d0) = false).
  { exists K0p. split; [exact k0p_obligations|]. split; [exact k0p_design|].
    split; [exact k0p_pinned|]. rewrite k0p_decides. reflexivity. }
  split.
  - apply kill_iff_decision_split13. split; [exact (page_admissible lg)|].
    split; [exact HK|exact (proj1 (page_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (page_admissible lg)|].
    split; [exact HK|exact (proj2 (page_split lg))].
Qed.

Lemma k1p_after_body : DecAfterBody13 Wtoy Lp Rp K1p.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (p_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* THE WEAKENING: K1p meets every conjunct of version 13's Treatment13 under the canonical pair but
   dr13_page's second conjunct and dr13_dec, which it breaks (its hole is open at p0, an entry and a
   decision return), and decides d0. *)
Theorem page_weak_rest : forall lg,
  Obligations Esplit Osplit Wtoy Lp Rp K1p /\
  av_local_stmt Lp Rp K1p /\ args_scanned_stmt Lp Rp K1p /\ gamma_copies_stmt Lp Rp K1p /\
  (forall B u c c', PageStart Rp c -> (k_segend K1p B u c c' <-> PageEnd Rp c')) /\
  world_clears_stmt Wtoy /\ Pinned Wtoy Lp Rp K1p /\
  (forall a, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_gamma K1p a)) /\
  (forall B u, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_occurs K1p B u)) /\
  (forall key cs, In (key, cs) (k_cache K1p) ->
     ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (KeyHolds Lp Rp K1p key)) /\
  DecAfterBody13 Wtoy Lp Rp K1p /\
  is_outside (decide_doc Lp Rp K1p d0) = false /\
  ~ page_segments_stmt Lp Rp K1p /\ ~ dec_segments_stmt Lp Rp K1p.
Proof.
  intros lg. pose proof (page_admissible lg) as Ha.
  split; [exact k1p_obligations|]. split; [intros av l s1 s2 _; split; intros _; exact I|].
  split.
  { intros B [k args] c a _ _ Hocc i arg Hn. cbn in Hocc, Hn |- *.
    destruct Hocc as [(_ & Ha' & _)|[(_ & Ha' & _)|(_ & Ha' & _)]]; subst args.
    - destruct i as [|[|i]]; try discriminate. injection Hn as <-. cbn.
      intros c_s (n & p & ts & _ & Hsc & _). discriminate.
    - destruct i; discriminate.
    - destruct i; discriminate. }
  split; [intros a c _ cid cv []|].
  split; [intros B u c c' Hp; split; [intros [_ H]; exact H|intros H; split; assumption]|].
  split; [intros d fs; reflexivity|]. split; [exact k1p_pinned|].
  split.
  { intros a. apply (obs_closed_of_twinD13 Wtoy Lp Rp lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (p_twinD lg c c') Ht) as [(H1 & _ & _ & H4 & _) _].
    cbn. rewrite H1, H4. apply iff_refl. }
  split.
  { intros B u. apply (obs_closed_of_twinD13 Wtoy Lp Rp lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (p_twinD lg c c') Ht) as [(H1 & _) _].
    cbn. rewrite H1. apply iff_refl. }
  split; [intros key cs _ c c' _ _ _ _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [exact k1p_after_body|].
  split; [rewrite k1p_decides; reflexivity|].
  split.
  - intros [_ H]. destruct (H (2%nat, true) p0) as [Hop _];
      [cbn; split; [reflexivity|split; [lia|reflexivity]]|reflexivity|discriminate].
  - intros H. destruct (H (2%nat, true) p0) as [Hop _];
      [cbn; split; [reflexivity|split; [lia|reflexivity]]|left; exists DPage; reflexivity|discriminate].
Qed.

(* So with dr13_page at version 10's and dr13_dec dropped, the KILL's last conjunct is lost (a
   weakened treatment decides d0) and pass_meaning13 fails: K1p gives KReady, and a pdfTeX_L run of
   d0's protocol fails (page_split, Proofs.v's split_runs13). *)
Theorem page_dec_kill_refuted : forall lg,
  ~ (forall K : Kernel Lp Rp,
       Obligations Esplit Osplit Wtoy Lp Rp K /\
       av_local_stmt Lp Rp K /\ args_scanned_stmt Lp Rp K /\ gamma_copies_stmt Lp Rp K /\
       (forall B u c c', PageStart Rp c -> (k_segend K B u c c' <-> PageEnd Rp c')) /\
       world_clears_stmt Wtoy /\ Pinned Wtoy Lp Rp K /\
       (forall a, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_gamma K a)) /\
       (forall B u, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_occurs K B u)) /\
       (forall key cs, In (key, cs) (k_cache K) ->
          ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (KeyHolds Lp Rp K key)) /\
       DecAfterBody13 Wtoy Lp Rp K ->
       is_outside (decide_doc Lp Rp K d0) = true) /\
  ~ pass_meaning13_stmt Osplit Wtoy Lp Rp lg K1p d0.
Proof.
  intros lg.
  destruct (page_weak_rest lg) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _).
  split.
  - intros Hall.
    rewrite (Hall K1p (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
               (conj H8 (conj H9 (conj H10 H11))))))))))) in H12.
    discriminate.
  - intros Hm. destruct (Hm H12) as [_ [_ Hu]].
    destruct (split_runs13 Esplit Osplit Wtoy Lp Rp lg p_ai7 d0 (proj1 (page_split lg)))
      as (v & e & v' & e' & Hl1 & Hl2 & Hne).
    exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* ======================================================================= H. the graded outcome *)

(* Version 12 (review 11, R11F-1): the kernel class states only what the protocol consumes,
   and a split counts only in what the protocol GRADES. Review 11's lo0 and lo1
   (~/.cache/lp-ai0c/review11/fresh/tex/e1/, which differ only in \looseness=0 against
   \looseness=1) have a first pass that stops at `! no aux yet.` with a context that moves
   with the line breaks (l.17 against l.15), then two passes that write the same 2-page PDF
   [M, review 11's pass1.log of each]: their verdict and cause do not depend on layout,
   only an error the protocol throws away does. Two toys of that kind, on one step*: the
   start (pc 0), the body start at the literal's end (pc 1: a dispatch point, nothing laid
   out), build_page's entry (pc 2), where LAYOUT has just set the node bit from the material
   (the preamble's first byte), and a halt whose outcome [out] gives from the bit and the io
   (the pass's files). The halting state holds the first error's code in hp (0: none), the
   PDF in fp, and the files the pass leaves in its io (Oh). AI-7's twin relation hg_twin
   lets the bit differ from pc 2 on; Inv is the admissible one (inv_determined) and same_obs
   is hg_twin. The toys' twins are an instance of the abstract relation, not pdfTeX's.
   (a) lo0's shape (out_lo): a pass from no files fails with rc 1, writes the aux file and
       an error whose code is the bit's; a pass from the aux file compiles. The twins at d0's
       first page builder entry differ only in that first error (lo_page_split11), and the
       graded outcome is VCompiles with no cause on every pass the protocol runs, for every
       twin (lo_graded), so there is no PageSplit (lo_no_page_split). Klo, which ends the
       first pass with EndsRc false and never reads the bit, is a treatment that decides d0
       (lo_treatment), so no KILL holds (lo_no_kill). Under version 11's class, every pass's
       triple exact (stated here as the weakening: a treatment with no PEndedRc pass), the
       KILL holds on the same d0 (lo_v11_kill, through version 11's first-pass split,
       PageSplit11, and v11_outside_if_page_split11): the weakening is refuted.
   (b) A split that shows only through a later pass's files (out_fw): a pass from no files
       fails with rc 1, no PDF and no error, and writes an aux file holding the bit; a pass
       from an aux file compiles if it holds 1 and fails otherwise, and leaves it as it is.
       The twins at d0's first page builder entry end alike (rc 1, no PDF, no error) and
       leave different files, so version 11's first-pass split misses them
       (fw_no_split11); their graded outcomes are VCompiles and VFails 1 false
       (fw_page_split), so the KILL fires through kill_of_page_split (fw_kill), with K0fw, a
       pinned kernel that reads the bit at the entry. *)

(* The halting state of hstep's toys. *)
Definition hst (e : Z) (pdf : bool) (fs : fsnap) (x : io) : state :=
  mkst (PArray.make 4%uint63 empty_block) e (if pdf then 1 else 0) 0 (with_fs x fs).

Definition Oh : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else Some (mkErr [hp st] [] None))
        (fun st => io_fs (st_io st)).

(* main calls one external, which ends the pass as [out] says for the bit layout sets on
   the real run, the preamble's *)
Definition Eh (out : bool -> io -> Z * state) : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => EHalt (fst (out (pre_bit (io_stdin (st_io st))) (st_io st)))
                                  (snd (out (pre_bit (io_stdin (st_io st))) (st_io st)))) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

Definition hstep (out : bool -> io -> Z * state) (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | _ => SHalted (fst (out (sc_bit c) (sc_io c))) (snd (out (sc_bit c) (sc_io c)))
  end.

(* The toy's own twin (not pdfTeX's): pc, position and io equal, the bit free once layout set it. *)
Definition hg_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c' /\
  ((sc_pc c < 2)%nat -> sc_bit c = sc_bit c').

Definition Rh (out : bool -> io -> Z * state) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (hstep out)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 2%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DPage | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DPage | _ => None end)
        (fun _ c o => match o with DRet c' => hg_twin c c' | DHalt _ _ => False end).

Section HToys.
Variable out : bool -> io -> Z * state.

Lemma h_job0 : forall x, job (Eh out) 0 x = EStk StFuel (e_init (Eh out) x).
Proof. reflexivity. Qed.
Lemma h_job1 : forall x, exists st, job (Eh out) 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma h_job2 : forall x, exists st, job (Eh out) 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma h_job3 : forall f x, job (Eh out) (S (S (S f))) x =
  EHalt (fst (out (pre_bit (io_stdin x)) x)) (snd (out (pre_bit (io_stdin x)) x)).
Proof. reflexivity. Qed.

Lemma h_fuel : fuel_monotone_stmt (Eh out).
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite h_job0 in Hnf. discriminate.
  - destruct (h_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (h_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !h_job3. reflexivity.
Qed.

Lemma h_halts_from_start : forall x, HaltsBefore (Rh out) (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (fst (out (pre_bit (io_stdin x)) x)) (snd (out (pre_bit (io_stdin x)) x)).
Proof.
  intros x.
  do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma h_ai7 : ai7_agrees_stmt (Eh out) (Rh out).
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite h_job0 in Hj. discriminate.
      * destruct (h_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (h_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite h_job3 in Hj. injection Hj as <- <-. apply h_halts_from_start.
    + intros H.
      destruct (halts_functional (Rh out) _ _ _ _ _ _ _ _ _ H (h_halts_from_start x)) as [-> ->].
      exists 3%nat. apply h_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite h_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (h_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (h_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite h_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (h_halts_from_start x) _ _ H).
Qed.

Lemma h_height : forall c c1, step (Rh out) c = SNext c1 -> HeightStep Lsplit (Rh out) c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma h_lev : lev_coherent_stmt Lsplit (Rh out).
Proof. intros x c c1 _ Hs. exact (h_height c c1 Hs). Qed.

Lemma h_hist : forall c, hist_ok Lsplit (Rh out) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma h_start_not_body : forall d x, ~ BodyStart Lsplit (Rh out) d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* The first step reaches the body start, a dispatch point at the literal's end. *)
Lemma h_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step (Rh out) (start (Rh out) (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit (Rh out) d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma h_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rh out) (BodyStart Lsplit (Rh out) d) (fun _ => True) (start (Rh out) (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (h_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma h_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit (Rh out) d c') ->
  Until (Rh out) P (fun _ => True) (start (Rh out) (pass_io Wtoy d fs)) c ->
  Until (Rh out) P (fun y => ~ BodyStart Lsplit (Rh out) d y) (start (Rh out) (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (h_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply h_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* No step changes the io. *)
Lemma h_io : forall c c', Reach (Rh out) c c' -> sc_io c' = sc_io c.
Proof.
  intros c c' H. induction H as [c|c c1 c' Hs _ IH]; [reflexivity|].
  rewrite IH. destruct c as [[|[|pc]] b l co x]; cbn in Hs; try discriminate;
    injection Hs as <-; reflexivity.
Qed.

(* A run halts as [out] says for the io and SOME bit. *)
Lemma h_halt_out : forall (P Q : SC -> Prop) c rc st, HaltsBefore (Rh out) P Q c rc st ->
  exists b, rc = fst (out b (sc_io c)) /\ st = snd (out b (sc_io c)).
Proof.
  intros P Q c rc st H. induction H as [c rc st _ Hs | c c1 rc st _ Hs _ _ IH].
  - destruct c as [[|[|pc]] b l co x]; cbn in Hs; try discriminate.
    injection Hs as <- <-. exists b. auto.
  - destruct IH as [b' [-> ->]]. exists b'.
    destruct c as [[|[|pc]] b l co x]; cbn in Hs; try discriminate; injection Hs as <-; auto.
Qed.

(* A pass of the engine ends as [out] says for the io and the preamble's bit. *)
Lemma h_pass : forall d fs,
  Pass (Eh out) Oh Wtoy d fs
    (PO (fst (out (pre_bit (d_main d)) (pass_io Wtoy d fs)))
        (ob_pdf Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
        (ob_err Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
        (ob_files Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))).
Proof.
  intros d fs. exists 3%nat, (fst (out (pre_bit (d_main d)) (pass_io Wtoy d fs))),
    (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))). split; [apply h_job3|reflexivity].
Qed.

Lemma h_pass_only : forall d fs po, Pass (Eh out) Oh Wtoy d fs po ->
  po = PO (fst (out (pre_bit (d_main d)) (pass_io Wtoy d fs)))
          (ob_pdf Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
          (ob_err Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
          (ob_files Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs)))).
Proof.
  intros d fs po H. exact (pass_functional (Eh out) Oh Wtoy h_fuel d fs _ _ H (h_pass d fs)).
Qed.

(* ---- version 13: the toys under pdfTeX_L. The decision return (dret DPage) is build_page's
   entry at pc 2, where layout has just set the bit; twinD13 is hg_twin there and nowhere else. *)
Lemma h_twinD : forall lg c c', twinD13 Lsplit (Rh out) lg c c' <-> hg_twin c c' /\ sc_pc c = 2%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|pc]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DPage. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply h_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma h_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit (Rh out) d c') ->
  Until (Rh out) P (fun _ => True) (start (Rh out) (pass_io Wtoy d fs)) c ->
  Until (Rh out) P (fun y => ~ DecRet (Rh out) y) (start (Rh out) (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (h_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* the canonical admissible pair under pdfTeX_L (Proofs.v, lreached_admissible13) *)
Lemma h_admissible : forall lg, ObsAdmissible13 Wtoy Lsplit (Rh out) lg
  (LReached13 Wtoy Lsplit (Rh out) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out) lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (h_height c c1 Hs). Qed.

Lemma h_rst_io : forall lg c c', clos_refl_sym_trans SC (twinD13 Lsplit (Rh out) lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y [(_ & _ & _ & H & _) _]|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

(* A pdfTeX_L run of a pass of d0, for EITHER decision at its entry: the step to the entry, the
   jump to the return with bit b, and the halt [out] gives for b. *)
Lemma h_lpass_bit : forall lg fs b,
  LPass13 Oh Wtoy Lsplit (Rh out) lg d0 fs
    (PO (fst (out b (pass_io Wtoy d0 fs))) (ob_pdf Oh (snd (out b (pass_io Wtoy d0 fs))))
        (ob_err Oh (snd (out b (pass_io Wtoy d0 fs)))) (ob_files Oh (snd (out b (pass_io Wtoy d0 fs))))).
Proof.
  intros lg fs b.
  exists (mkSC 2 b 1 17 (pass_io Wtoy d0 fs)), (fst (out b (pass_io Wtoy d0 fs))),
    (snd (out b (pass_io Wtoy d0 fs))). split; [|split; reflexivity].
  destruct (h_c1_body_start d0 fs 1 17 pos_d0) as [Hs1 _].
  eapply rt_trans; [apply rt_step; left; exact Hs1|].
  eapply rt_trans; [apply rt_step; left; reflexivity|].
  apply rt_step. right. apply h_twinD. split; [repeat split; cbn; lia|reflexivity].
Qed.

(* Every configuration of hstep's toys halts. *)
Lemma h_all_halt : forall c, Halts (Rh out) c.
Proof.
  intros [[|[|pc]] b l co x]; do 2 eexists.
  - do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
  - apply hb_now; [exact I|reflexivity].
Qed.

(* d0 reaches its body start on every pass. *)
Lemma h_reaches_body : forall (K : Kernel Lsplit (Rh out)), ReachesBody Wtoy Lsplit (Rh out) K d0.
Proof.
  intros K. split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
    + eapply reach_step; [exact (proj1 (h_c1_body_start d0 _ 1 17 pos_d0))|constructor].
    + exact (proj2 (h_c1_body_start d0 _ 1 17 pos_d0)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d0 fs)). split.
    + eapply reach_step; [exact (proj1 (h_c1_body_start d0 fs 1 17 pos_d0))|constructor].
    + exact (proj2 (h_c1_body_start d0 fs 1 17 pos_d0)).
Qed.

End HToys.

Lemma h_kparse : forall (out : bool -> io -> Z * state) d cfg B fs c,
  kparse d = Some (cfg, B) ->
  Until (Rh out) (BodyStart Lsplit (Rh out) cfg) (fun _ => True)
        (start (Rh out) (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until (Rh out) (BodyStart Lsplit (Rh out) cfg) (fun y => ~ BodyStart Lsplit (Rh out) d y)
        (start (Rh out) (pass_io Wtoy d fs)) c.
Proof.
  intros out d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (h_pinned_gen out _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* Version 11's PageSplit, verbatim: the FIRST pass's (rc, pdf, err) compared. *)
Definition PageSplit11 (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (d : Doc) : Prop :=
  exists c_b c_s,
    Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c_b /\ BodyStart L R d c_b /\
    Reach R c_b c_s /\ PageStart R c_s /\
    exists c', Inv c' /\ same_obs c_s c' /\
      exists rc pdf err rc' pdf' err',
        RunEnds O R c_s rc pdf err /\ RunEnds O R c' rc' pdf' err' /\
        ~ (rc = rc' /\ pdf = pdf' /\ err = err').

(* ------------------------------------------------------------- (a) lo0's shape *)

Definition aux1 : list Z * list Z := ([97], [1]).

Definition out_lo (b : bool) (x : io) : Z * state :=
  match io_fs x with
  | [] => (1, hst (if b then 1 else 2) false [aux1] x)
  | _ :: _ => (0, hst 0 true (io_fs x) x)
  end.

Definition files_lo (h : bool) : fsnap := if h then [aux1] else [].

(* The treatment: its abstract state is the phase (at the page builder's entry or not) and
   whether the pass starts from the aux file; it never reads the bit. From no aux file it
   ends the pass with EndsRc false: the job halts, rc is not 0, the aux file is written,
   and nothing is said of the error. *)
Definition Klo : Kernel Lsplit (Rh out_lo) :=
  mkKernel Lsplit (Rh out_lo) (bool * bool) bool (bool * option bool) bool bool unit Doc unit unit
    kparse (fun _ => false) (fun _ f => Some (false, f))
    (fun a w => (fst w, match snd w with Some h => h | None => snd a end)) (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post (true, None) (fun _ => []));
                       (false, Post (true, None) (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None (true, Some true));
                      (false, EndsRc false (true, Some true))])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst a then sc_pc c = 2%nat else sc_pc c = 1%nat) /\
                io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c _ => io_fs (sc_io c) = files_lo g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_lo) c /\ PageEnd (Rh out_lo) c')
    (fun d _ c => BodyStart Lsplit (Rh out_lo) d c)
    (fun d => mkInst (e_rev (Eh out_lo)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma files_lo_inj : forall g h, files_lo g = files_lo h -> g = h.
Proof. intros [|] [|] H; cbn in H; congruence. Qed.

Lemma klo_obligations : Obligations (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) Klo.
Proof.
  constructor.
  - exact (h_fuel out_lo).
  - exact (h_ai7 out_lo).
  - exact (h_lev out_lo).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: one step to the page builder's entry *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf. subst pc.
      destruct ph; [discriminate Hpc|].
      assert (Hr : r = Post (true, None) (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + (* the entry's segment: the run halts as out_lo says *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf, Hgm. subst pc.
      destruct ph; [|discriminate Hpc].
      rewrite Hf in Hgm. apply files_lo_inj in Hgm.
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_lo. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists 1, (hst (if bit then 1 else 2) false [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_lo. rewrite Hf. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph h] u bb B Hge [pc bit l co x] [_ Hf] _ _. injection Hge as <-. cbn in *.
    rewrite Hf. split; [intros H; apply files_lo_inj in H; subst; apply Bool.eqb_reflx|].
    intros H. apply Bool.eqb_prop in H. subst. reflexivity.
  - intros B [ph h] c [Hpc _] _. cbn. split; [reflexivity|]. destruct ph; exact Hpc.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph h] c [Hpc _]. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_lo d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma klo_design : DesignRequirements13 Wtoy Lsplit (Rh out_lo) Klo.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma klo_pinned : Pinned Wtoy Lsplit (Rh out_lo) Klo.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_lo d cfg B fs c Hp H). Qed.

Lemma klo_decides : decide_doc Lsplit (Rh out_lo) Klo d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* d0's first page builder entry and its twin with the other bit: version 11's split holds,
   in the first pass's error alone. *)
Definition q0 : SC := mkSC 2 true 1 17 x0.
Definition q0' : SC := mkSC 2 false 1 17 x0.

Lemma h_reach_q0 : forall out, Reach (Rh out) (start (Rh out) x0) q0.
Proof. intros out. do 2 (eapply reach_step; [reflexivity|]). constructor. Qed.

Lemma h_c0_q0 : forall out,
  Reach (Rh out) (start (Rh out) (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) (mkSC 1 false 1 17 x0) /\
  BodyStart Lsplit (Rh out) d0 (mkSC 1 false 1 17 x0) /\ Reach (Rh out) (mkSC 1 false 1 17 x0) q0 /\
  PageStart (Rh out) q0.
Proof.
  intros out. destruct (h_c1_body_start out d0 (io_fs (w_doc_io Wtoy d0)) 1 17 pos_d0) as [Hs Hb].
  split; [eapply reach_step; [exact Hs|constructor]|]. split; [exact Hb|].
  split; [eapply reach_step; [reflexivity|constructor]|reflexivity].
Qed.

(* VERSION 13 (a): lo0's shape under pdfTeX_L, with the canonical admissible pair. Klo is a
   treatment (closed along twinD13, no decision return before its body start) that decides d0
   (lo_treatment), so PASS holds on [d0] (lo_pass) and d0 has no DecisionSplit13 and is a KILL
   under no pair (lo_no_kill). THE WEAKENING, version 11's class (every pass's triple exact,
   StatesTriple, as a premise): every such treatment is Outside on d0 (lo_v11_outside), because
   two pdfTeX_L runs of d0's first pass, pdfTeX's own and the one that takes the other decision
   at the entry, end with different errors (h_lpass_bit; Proofs.v, outside_if_first_triple_differs13).
   So under the weakening the PASS on d0 is lost (lo_v11_no_pass): the verdict flips from PASS
   to none, and, under version 12's KILL form (no split conjunct), to a KILL (lo_v11_kill);
   version 13's KILL, which holds DecisionSplit13, stays refuted (lo_no_kill). *)
Lemma klo_after_body : DecAfterBody13 Wtoy Lsplit (Rh out_lo) Klo.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (h_after_gen out_lo _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Theorem lo_treatment : forall lg,
  Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) Klo /\
  is_outside (decide_doc Lsplit (Rh out_lo) Klo d0) = false /\
  ~ (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) Klo cfg B f)).
Proof.
  intros lg. pose proof (h_admissible out_lo lg) as Ha.
  split; [|split; [rewrite klo_decides; reflexivity|]].
  - split; [exact klo_obligations|]. split; [exact klo_design|]. split; [exact klo_pinned|].
    split; [|split; [|split]].
    + intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_lo) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_lo lg c c') Ht) as [(H1 & _ & _ & H4 & _) _].
      cbn. rewrite H1, H4. apply iff_refl.
    + intros B u. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_lo) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_lo lg c c') Ht) as [(H1 & _) _]. cbn. rewrite H1. apply iff_refl.
    + intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
    + exact klo_after_body.
  - intros H. specialize (H d0 tt false). vm_compute in H. exact H.
Qed.

Theorem lo_pass : forall lg, ai0c_pass13_stmt (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) [] [d0].
Proof.
  intros lg. split; [exact (h_admissible out_lo lg)|]. exists Klo.
  split; [exact (proj1 (lo_treatment lg))|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (h_reaches_body out_lo Klo)|].
  split; [intros fs _ c _; exact (h_all_halt out_lo c)|rewrite klo_decides; reflexivity].
Qed.

Theorem lo_no_kill : forall lg,
  ~ DecisionSplit13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg Inv' same_obs' d0).
Proof.
  intros lg. exact (pass_excludes_kill13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg _ _ [] [d0] d0
                      (lo_pass lg) (or_introl eq_refl)).
Qed.

Theorem lo_v11_outside : forall lg (K : Kernel Lsplit (Rh out_lo)),
  Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) K ->
  (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) K cfg B f)) ->
  is_outside (decide_doc Lsplit (Rh out_lo) K d0) = true.
Proof.
  intros lg K HT Hx.
  apply (outside_if_first_triple_differs13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg _ _ K d0
           (h_admissible out_lo lg) HT Hx _ _ _ _ _ _ _ _
           (h_lpass_bit out_lo lg _ true) (h_lpass_bit out_lo lg _ false)).
  cbn. intros (_ & _ & H). discriminate H.
Qed.

Theorem lo_v11_no_pass : forall lg,
  ~ exists K : Kernel Lsplit (Rh out_lo),
      Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) K /\
      (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) K cfg B f)) /\
      is_outside (decide_doc Lsplit (Rh out_lo) K d0) = false.
Proof.
  intros lg (K & HT & Hx & Hd). rewrite (lo_v11_outside lg K HT Hx) in Hd. discriminate.
Qed.

Theorem lo_v11_kill : forall lg,
  ObsAdmissible13 Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) /\
  (exists K0 : Kernel Lsplit (Rh out_lo),
     Obligations (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) K0 /\
     DesignRequirements13 Wtoy Lsplit (Rh out_lo) K0 /\ Pinned Wtoy Lsplit (Rh out_lo) K0 /\
     is_outside (decide_doc Lsplit (Rh out_lo) K0 d0) = false) /\
  (forall K : Kernel Lsplit (Rh out_lo),
     Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) K ->
     (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) K cfg B f)) ->
     is_outside (decide_doc Lsplit (Rh out_lo) K d0) = true).
Proof.
  intros lg. split; [exact (h_admissible out_lo lg)|]. split; [|exact (lo_v11_outside lg)].
  exists Klo. split; [exact klo_obligations|]. split; [exact klo_design|].
  split; [exact klo_pinned|]. rewrite klo_decides. reflexivity.
Qed.

(* ------------------------------------------- (b) a split through a later pass's files *)

Definition auxb (b : bool) : list Z * list Z := ([97], [if b then 1 else 0]).
Definition aux_ok (e : list Z * list Z) : bool := match snd e with v :: _ => v =? 1 | [] => false end.

Definition out_fw (b : bool) (x : io) : Z * state :=
  match io_fs x with
  | [] => (1, hst 0 false [auxb b] x)
  | e :: _ => if aux_ok e then (0, hst 0 true (io_fs x) x) else (1, hst 0 false (io_fs x) x)
  end.

Definition files_fw (f : option bool) : fsnap := match f with None => [] | Some b => [auxb b] end.

(* The KILL's kernel: it reads the bit at the page builder's entry, and the aux file. Its
   abstract state is the phase, the bit it expects at the entry (the preamble's), and the
   files the pass starts from; w = 0 moves to the entry, 1 writes the aux file with the bit,
   2 keeps the files. *)
Definition K0fw : Kernel Lsplit (Rh out_fw) :=
  mkKernel Lsplit (Rh out_fw) (bool * bool * option bool) (option bool) nat bool (option bool)
    unit Doc unit unit
    kparse (fun _ => None) (fun d f => Some (false, pre_bit (d_main d), f))
    (fun a w => match w with
                | O => (true, snd (fst a), snd a)
                | 1%nat => (fst (fst a), snd (fst a), Some (snd (fst a)))
                | _ => a
                end)
    (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst (fst a)) []))
    [(mkKey false [], [(None, Post 0%nat (fun _ => [])); (Some true, Post 0%nat (fun _ => []));
                       (Some false, Post 0%nat (fun _ => []))]);
     (mkKey true [], [(None, Ends 1 false None 1%nat); (Some true, Ends 0 true None 2%nat);
                      (Some false, Ends 1 false None 2%nat)])]
    (fun _ _ => true) Bool.eqb
    (fun g a _ => Some (match g, snd a with
                        | None, None => true
                        | Some x, Some y => Bool.eqb x y
                        | _, _ => false
                        end))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst (fst a) then sc_pc c = 2%nat /\ sc_bit c = snd (fst a)
                 else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd (fst a)) /\
                io_fs (sc_io c) = files_fw (snd a))
    (fun f fs => fs = files_fw f) (fun _ _ _ => True)
    (fun g c _ => io_fs (sc_io c) = files_fw g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_fw) c /\ PageEnd (Rh out_fw) c')
    (fun d _ c => BodyStart Lsplit (Rh out_fw) d c)
    (fun d => mkInst (e_rev (Eh out_fw)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma files_fw_inj : forall g h, files_fw g = files_fw h -> g = h.
Proof. intros [[|]|] [[|]|] H; unfold files_fw, auxb in H; try discriminate H; reflexivity. Qed.

Lemma k0fw_obligations : Obligations (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) K0fw.
Proof.
  constructor.
  - exact (h_fuel out_fw).
  - exact (h_ai7 out_fw).
  - exact (h_lev out_fw).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: one step to the page builder's entry, where layout sets the bit *)
      intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf. subst pc.
      destruct ph; [destruct Hpb as [Hpb _]; discriminate Hpb|]. destruct Hpb as [_ Hb].
      assert (Hr : r = Post 0%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 [|e3 pre]]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [split; [reflexivity|exact Hb]|exact Hf].
    + (* the entry's segment: the run halts as out_fw says *)
      intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf, Hgm. subst pc.
      destruct ph; [|destruct Hpb as [Hpb _]; discriminate Hpb]. destruct Hpb as [_ Hb].
      subst bit. rewrite Hf in Hgm. apply files_fw_inj in Hgm.
      destruct pre as [|e1 [|e2 [|e3 pre]]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 false [auxb b] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_fw. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [auxb true] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_fw. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 false [auxb false] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_fw. rewrite Hf. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [[ph b] h] u bb B Hge [pc bit l co x] [_ Hf] _ _. injection Hge as <-. cbn in *.
    rewrite Hf. destruct g as [[|]|], h as [[|]|]; cbn; split; intros H;
      try reflexivity; try discriminate; try (apply files_fw_inj in H; discriminate).
  - intros B [[ph b] h] c [Hpc _] _. cbn. split; [reflexivity|]. destruct ph; [exact (proj1 Hpc)|exact (proj1 Hpc)].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_fw d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [split; reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0fw_design : DesignRequirements13 Wtoy Lsplit (Rh out_fw) K0fw.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0fw_pinned : Pinned Wtoy Lsplit (Rh out_fw) K0fw.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_fw d cfg B fs c Hp H). Qed.

Lemma k0fw_decides : decide_doc Lsplit (Rh out_fw) K0fw d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* VERSION 13 (b): the split through the second pass's files is a DecisionSplit13 at d0's entry,
   on the loop's first pass (fw_split), so the KILL fires at both strengths with K0fw
   (fw_kill); version 11's first-pass split, under the canonical pair, misses it
   (fw_no_split11). *)
Theorem fw_split : forall lg,
  DecisionSplit13 (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg d0 /\
  DecisionSplitV13 (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg d0.
Proof.
  intros lg.
  assert (Hl : LReach13 Lsplit (Rh out_fw) lg (start (Rh out_fw) (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) q0)
    by exact (reach_lreach13 _ _ lg _ _ (h_reach_q0 out_fw)).
  assert (Ht : twinD13 Lsplit (Rh out_fw) lg q0 q0')
    by (apply h_twinD; split; [repeat split; cbn; lia|reflexivity]).
  assert (G1 : GradedIn (Eh out_fw) Oh Wtoy (Rh out_fw) d0 (RLoop 0) q0 VCompiles None).
  { exists 1, (hst 0 false [auxb true] x0). split; [apply hb_now; [exact I|reflexivity]|].
    apply la_retry; [discriminate|unfold max_passes; lia|].
    change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := [auxb true]) (s'' := [auxb true]) (pdf := true) (err := None);
      exact (h_pass out_fw d0 [auxb true]). }
  assert (G2 : GradedIn (Eh out_fw) Oh Wtoy (Rh out_fw) d0 (RLoop 0) q0' (VFails 1 false) None).
  { exists 1, (hst 0 false [auxb false] x0). split; [apply hb_now; [exact I|reflexivity]|].
    apply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := [auxb false]);
      [exact (h_pass out_fw d0 [auxb false])|discriminate|unfold max_passes; lia|].
    eapply lr_fail_last with (s' := [auxb false]);
      [exact (h_pass out_fw d0 [auxb false])|discriminate|reflexivity]. }
  split.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), q0, q0'. split; [apply llp13_first|].
    split; [exact Hl|]. split; [exact Ht|]. exists VCompiles, None, (VFails 1 false), None.
    split; [exact G1|]. split; [exact G2|]. intros [H _]. discriminate.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), q0, q0'. split; [apply llp13_first|].
    split; [exact Hl|]. split; [exact Ht|]. exists VCompiles, None, (VFails 1 false), None.
    split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

Theorem fw_kill : forall lg,
  ai0c_kill13_stmt (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg (LReached13 Wtoy Lsplit (Rh out_fw) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_fw) lg)) d0 /\
  ai0c_kill13_v_stmt (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg (LReached13 Wtoy Lsplit (Rh out_fw) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_fw) lg)) d0.
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Lsplit (Rh out_fw), Obligations (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) K0 /\
             DesignRequirements13 Wtoy Lsplit (Rh out_fw) K0 /\ Pinned Wtoy Lsplit (Rh out_fw) K0 /\
             is_outside (decide_doc Lsplit (Rh out_fw) K0 d0) = false).
  { exists K0fw. split; [exact k0fw_obligations|]. split; [exact k0fw_design|].
    split; [exact k0fw_pinned|]. rewrite k0fw_decides. reflexivity. }
  split.
  - apply kill_iff_decision_split13. split; [exact (h_admissible out_fw lg)|].
    split; [exact HK|exact (proj1 (fw_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (h_admissible out_fw lg)|].
    split; [exact HK|exact (proj2 (fw_split lg))].
Qed.

(* Version 11's first-pass split misses it: every first-pass run of d0, and every same_obs
   partner of one, ends with rc 1, no PDF and no error. *)
Theorem fw_no_split11 : forall lg, ~ PageSplit11 Oh Wtoy Lsplit (Rh out_fw) (LReached13 Wtoy Lsplit (Rh out_fw) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_fw) lg)) d0.
Proof.
  intros lg (c_b & c_s & Hrb & _ & Hbcs & _ & c' & _ & Hs &
          rc & pdf & err & rc' & pdf' & err' & [st [Hh [Hp He]]] & [st' [Hh' [Hp' He']]] & Hne).
  assert (Hio : sc_io c_s = x0) by exact (h_io out_fw _ _ (reach_trans _ _ _ _ Hrb Hbcs)).
  assert (Hio' : sc_io c' = x0) by (rewrite <- (h_rst_io out_fw lg _ _ Hs); exact Hio).
  destruct (h_halt_out out_fw _ _ _ _ _ Hh) as [b [-> ->]].
  destruct (h_halt_out out_fw _ _ _ _ _ Hh') as [b' [-> ->]].
  rewrite Hio in Hp, He, Hne. rewrite Hio' in Hp', He', Hne. subst.
  apply Hne. destruct b, b'; cbn; repeat split.
Qed.

(* ------------------------------------------------- (c) an rc bit that layout moves *)

(* Version 13 (review 12, R12K-1; review 12's ~/.cache/lp-ai0c/review12/killmeaning/coq/Rc.v,
   sha256 58ab3912..., ported): version 12's class made a kernel fix, of every pass of the loop
   it ended, whether its rc is 0 (EndsRc rc0, PEndedRc rc0), while the graded outcome need
   not depend on that bit, since a confirmed pass and a retried one can reach the same
   (verdict, cause). On review 12's constructed rg0/rg1 (\looseness=0 against =1 over review
   10's pt0 with lo0's \seen gate) the first pass's rc moves with layout and both continuations
   compile [M: review12/killmeaning/tex/proto.out]. The toy, on §H's step*: on a pass from no
   files the bit layout sets decides the rc only, 0 with a PDF or 1 with an error and no PDF;
   both write the aux file; every pass from the aux file compiles.
   - Neither version 12 split holds: every configuration of every pass the protocol runs, in
     either role, grades VCompiles with no cause (rc_graded, rc_no_page_split,
     rc_no_body_split), so version 13's KILL, which holds a split as a conjunct, fails by that
     conjunct alone (rc_no_kill_split).
   - Krc ends the first pass with TWO alternatives (rc 0 with a PDF; rc 1 with the error), the
     same files, and never reads the bit: it is a treatment that decides d0, outside version
     12's class (rc_treatment), so no treatment is Outside and the KILL fails by its last
     conjunct too (rc_no_kill), and PASS holds on [d0] (rc_pass).
   - Under version 12's class (no set of alternatives, stated as the premise) and version 12's
     KILL (no split conjunct), the weakening: the KILL holds (rc_kill12, through
     rc_v12_outside, review 12's rc_every_treatment_outside, and K0rc, review 12's pinned
     kernel that reads the bit). rc_summary collects it. *)

Definition out_rc (b : bool) (x : io) : Z * state :=
  match io_fs x with
  | [] => if b then (0, hst 0 true [aux1] x) else (1, hst 1 false [aux1] x)
  | _ :: _ => (0, hst 0 true (io_fs x) x)
  end.

(* The treatment: Klo's states (the phase, and whether the pass starts from the aux file), on
   out_rc. From no aux file it ends the pass with TWO alternatives, rc 0 with a PDF and no
   error, or rc 1 with no PDF and the error [1], the aux file written either way; it never
   reads the bit. *)
Definition Krc : Kernel Lsplit (Rh out_rc) :=
  mkKernel Lsplit (Rh out_rc) (bool * bool) bool (bool * option bool) bool bool unit Doc unit unit
    kparse (fun _ => false) (fun _ f => Some (false, f))
    (fun a w => (fst w, match snd w with Some h => h | None => snd a end)) (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post (true, None) (fun _ => []));
                       (false, Post (true, None) (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None (true, Some true));
                      (false, EndsAlt [AExact 0 true None (true, Some true);
                                       AExact 1 false (Some (mkErr [1] [] None)) (true, Some true)])])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst a then sc_pc c = 2%nat else sc_pc c = 1%nat) /\
                io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c _ => io_fs (sc_io c) = files_lo g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_rc) c /\ PageEnd (Rh out_rc) c')
    (fun d _ c => BodyStart Lsplit (Rh out_rc) d c)
    (fun d => mkInst (e_rev (Eh out_rc)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krc_obligations : Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) Krc.
Proof.
  constructor.
  - exact (h_fuel out_rc).
  - exact (h_ai7 out_rc).
  - exact (h_lev out_rc).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: one step to the page builder's entry *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf. subst pc.
      destruct ph; [discriminate Hpc|].
      assert (Hr : r = Post (true, None) (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + (* the entry's segment: the run halts as out_rc says, in one of the alternatives *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf, Hgm. subst pc.
      destruct ph; [|discriminate Hpc].
      rewrite Hf in Hgm. apply files_lo_inj in Hgm.
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *. destruct bit.
        -- exists 0, (hst 0 true [aux1] x). split.
           ++ apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
           ++ exists (AExact 0 true None (true, Some true)). split; [left; reflexivity|].
              cbn. auto.
        -- exists 1, (hst 1 false [aux1] x). split.
           ++ apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
           ++ exists (AExact 1 false (Some (mkErr [1] [] None)) (true, Some true)).
              split; [right; left; reflexivity|]. cbn. auto.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph h] u bb B Hge [pc bit l co x] [_ Hf] _ _. injection Hge as <-. cbn in *.
    rewrite Hf. split; [intros H; apply files_lo_inj in H; subst; apply Bool.eqb_reflx|].
    intros H. apply Bool.eqb_prop in H. subst. reflexivity.
  - intros B [ph h] c [Hpc _] _. cbn. split; [reflexivity|]. destruct ph; exact Hpc.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph h] c [Hpc _]. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_rc d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krc_design : DesignRequirements13 Wtoy Lsplit (Rh out_rc) Krc.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma krc_pinned : Pinned Wtoy Lsplit (Rh out_rc) Krc.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_rc d cfg B fs c Hp H). Qed.

Lemma krc_decides : decide_doc Lsplit (Rh out_rc) Krc d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* A pinned kernel that may see everything decides d0: it reads the bit at the entry. Its
   abstract state is (phase, bit, aux file present); w = 0 moves to the entry, 1 writes the
   aux file, 2 keeps the files. Review 12's K0rc, verbatim but for its name's file. *)
Definition K0rc : Kernel Lsplit (Rh out_rc) :=
  mkKernel Lsplit (Rh out_rc) (bool * bool * bool) bool nat bool (bool * bool) unit Doc unit unit
    kparse (fun _ => false) (fun d f => Some (false, pre_bit (d_main d), f))
    (fun a w => match w with
                | O => (true, snd (fst a), snd a)
                | 1%nat => (fst (fst a), snd (fst a), true)
                | _ => a
                end)
    (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst (fst a)) []))
    [(mkKey false [], [((false, false), Post 0%nat (fun _ => []));
                       ((false, true), Post 0%nat (fun _ => []));
                       ((true, false), Post 0%nat (fun _ => []));
                       ((true, true), Post 0%nat (fun _ => []))]);
     (mkKey true [], [((false, true), Ends 0 true None 1%nat);
                      ((false, false), Ends 1 false (Some (mkErr [1] [] None)) 1%nat);
                      ((true, true), Ends 0 true None 2%nat);
                      ((true, false), Ends 0 true None 2%nat)])]
    (fun _ _ => true) Bool.eqb
    (fun g a _ => Some (Bool.eqb (fst g) (snd a) && Bool.eqb (snd g) (snd (fst a))))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst (fst a) then sc_pc c = 2%nat /\ sc_bit c = snd (fst a)
                 else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd (fst a)) /\
                io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c u => io_fs (sc_io c) = files_lo (fst g) /\
                  (if sg_kind u then sc_bit c else pre_bit (io_stdin (sc_io c))) = snd g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_rc) c /\ PageEnd (Rh out_rc) c')
    (fun d _ c => BodyStart Lsplit (Rh out_rc) d c)
    (fun d => mkInst (e_rev (Eh out_rc)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma k0rc_obligations : Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) K0rc.
Proof.
  constructor.
  - exact (h_fuel out_rc).
  - exact (h_ai7 out_rc).
  - exact (h_lev out_rc).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf. subst pc.
      destruct ph; [destruct Hpb as [Hpb _]; discriminate Hpb|]. destruct Hpb as [_ Hb].
      assert (Hr : r = Post 0%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 [|e3 [|e4 pre]]]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [split; [reflexivity|exact Hb]|exact Hf].
    + intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf, Hgm.
      rewrite <- Hsk in Hgm. subst pc.
      destruct ph; [|destruct Hpb as [Hpb _]; discriminate Hpb]. destruct Hpb as [_ Hb].
      subst bit. destruct Hgm as [Hgf Hgb]. rewrite Hf in Hgf. apply files_lo_inj in Hgf.
      destruct pre as [|e1 [|e2 [|e3 [|e4 pre]]]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 1 false [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros [g1 g2] [[ph b] h] [sk args] bb B Hge [pc bit l co x] [Hpb Hf] _ [_ Hocc].
    injection Hge as <-. cbn in Hpb, Hf, Hocc |- *. rewrite Hf.
    assert (Hk : (if sk then bit else pre_bit (io_stdin x)) = b).
    { destruct ph, sk; destruct Hpb as [Hpc Hb]; subst pc; try discriminate Hocc; exact Hb. }
    rewrite Hk. split.
    + intros [H1 H2]. apply files_lo_inj in H1. subst. rewrite !Bool.eqb_reflx. reflexivity.
    + intros H. apply andb_prop in H. destruct H as [H1 H2].
      apply Bool.eqb_prop in H1. apply Bool.eqb_prop in H2. subst. split; reflexivity.
  - intros B [[ph b] h] c [Hpc _] _. cbn. split; [reflexivity|].
    destruct ph; [exact (proj1 Hpc)|exact (proj1 Hpc)].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_rc d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [split; reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0rc_design : DesignRequirements13 Wtoy Lsplit (Rh out_rc) K0rc.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0rc_pinned : Pinned Wtoy Lsplit (Rh out_rc) K0rc.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_rc d cfg B fs c Hp H). Qed.

Lemma k0rc_decides : decide_doc Lsplit (Rh out_rc) K0rc d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The twins at d0's page builder entry grade alike on the pass they are on, and the
   protocol's own outcome on d0 is VCompiles with no cause. *)
Theorem rc_twins_grade_alike :
  GradedIn (Eh out_rc) Oh Wtoy (Rh out_rc) d0 (RLoop 0) q0 VCompiles None /\
  GradedIn (Eh out_rc) Oh Wtoy (Rh out_rc) d0 (RLoop 0) q0' VCompiles None /\
  Protocol (Eh out_rc) Oh Wtoy d0 VCompiles None.
Proof.
  assert (Hc : LoopAfter (Pass (Eh out_rc) Oh Wtoy d0) 0
                 (PO 0 true None [aux1]) VCompiles None).
  { change VCompiles with (verdict_of 0 true).
    eapply la_confirm with (s'' := [aux1]). exact (h_pass out_rc d0 [aux1]). }
  split; [|split].
  - exists 0, (hst 0 true [aux1] x0). split; [apply hb_now; [exact I|reflexivity]|].
    exact Hc.
  - exists 1, (hst 1 false [aux1] x0). split; [apply hb_now; [exact I|reflexivity]|].
    apply la_retry; [discriminate|unfold max_passes; lia|].
    change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := [aux1]) (s'' := [aux1]) (pdf := true) (err := None);
      exact (h_pass out_rc d0 [aux1]).
  - unfold Protocol. change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := [aux1]) (s'' := [aux1]) (pdf := true) (err := None);
      [exact (h_pass out_rc d0 [])|exact (h_pass out_rc d0 [aux1])].
Qed.

(* VERSION 13 (c): Rc.v's shape under pdfTeX_L, with the canonical pair. Krc (two exact
   alternatives at the first pass, the bit never read) is a treatment that decides d0, outside
   version 12's class (rc_treatment); PASS holds on [d0] (rc_pass); d0 has no DecisionSplit13 and
   is a KILL under no pair (rc_no_kill). THE WEAKENINGS: under version 12's class (no set of
   alternatives, as a premise) every treatment is Outside on d0, since two pdfTeX_L runs of the
   first pass differ in whether rc is 0 (rc_v12_outside; Proofs.v, outside_if_first_rc_differs13),
   so the PASS is lost; with version 12's KILL form too (no split conjunct), the KILL holds with
   K0rc (rc_kill12). rc_summary collects it. *)
Lemma krc_after_body : DecAfterBody13 Wtoy Lsplit (Rh out_rc) Krc.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (h_after_gen out_rc _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Theorem rc_treatment : forall lg,
  Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) Krc /\
  is_outside (decide_doc Lsplit (Rh out_rc) Krc d0) = false /\
  ~ (forall cfg B f alts, kpass Lsplit (Rh out_rc) Krc cfg B f <> PEndedAlt alts).
Proof.
  intros lg. pose proof (h_admissible out_rc lg) as Ha.
  split; [|split; [rewrite krc_decides; reflexivity|]].
  - split; [exact krc_obligations|]. split; [exact krc_design|]. split; [exact krc_pinned|].
    split; [|split; [|split]].
    + intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_rc) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_rc lg c c') Ht) as [(H1 & _ & _ & H4 & _) _].
      cbn. rewrite H1, H4. apply iff_refl.
    + intros B u. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_rc) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_rc lg c c') Ht) as [(H1 & _) _]. cbn. rewrite H1. apply iff_refl.
    + intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
    + exact krc_after_body.
  - intros H. apply (H d0 tt false (alts_of (kpass Lsplit (Rh out_rc) Krc d0 tt false))).
    vm_compute. reflexivity.
Qed.

Theorem rc_pass : forall lg, ai0c_pass13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) [] [d0].
Proof.
  intros lg. split; [exact (h_admissible out_rc lg)|]. exists Krc.
  split; [exact (proj1 (rc_treatment lg))|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (h_reaches_body out_rc Krc)|].
  split; [intros fs _ c _; exact (h_all_halt out_rc c)|rewrite krc_decides; reflexivity].
Qed.

Theorem rc_no_kill : forall lg,
  ~ DecisionSplit13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg Inv' same_obs' d0).
Proof.
  intros lg. exact (pass_excludes_kill13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg _ _ [] [d0] d0
                      (rc_pass lg) (or_introl eq_refl)).
Qed.

Theorem rc_v12_outside : forall lg (K : Kernel Lsplit (Rh out_rc)),
  Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) K ->
  (forall cfg B f alts, kpass Lsplit (Rh out_rc) K cfg B f <> PEndedAlt alts) ->
  is_outside (decide_doc Lsplit (Rh out_rc) K d0) = true.
Proof.
  intros lg K HT Hx.
  apply (outside_if_first_rc_differs13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg _ _ K d0
           (h_admissible out_rc lg) HT Hx _ _ _ _ _ _ _ _
           (h_lpass_bit out_rc lg _ true) (h_lpass_bit out_rc lg _ false)).
  cbn. discriminate.
Qed.

Theorem rc_kill12 : forall lg,
  ObsAdmissible13 Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) /\
  (exists K0 : Kernel Lsplit (Rh out_rc),
     Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) K0 /\
     DesignRequirements13 Wtoy Lsplit (Rh out_rc) K0 /\ Pinned Wtoy Lsplit (Rh out_rc) K0 /\
     is_outside (decide_doc Lsplit (Rh out_rc) K0 d0) = false) /\
  (forall K : Kernel Lsplit (Rh out_rc),
     Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) K ->
     (forall cfg B f alts, kpass Lsplit (Rh out_rc) K cfg B f <> PEndedAlt alts) ->
     is_outside (decide_doc Lsplit (Rh out_rc) K d0) = true).
Proof.
  intros lg. split; [exact (h_admissible out_rc lg)|]. split; [|exact (rc_v12_outside lg)].
  exists K0rc. split; [exact k0rc_obligations|]. split; [exact k0rc_design|].
  split; [exact k0rc_pinned|]. rewrite k0rc_decides. reflexivity.
Qed.

(* All of it, at either legality: the KILL under both weakenings; no DecisionSplit13; no KILL
   under any pair; PASS on [d0]. *)
Theorem rc_summary : forall lg,
  (ObsAdmissible13 Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) /\
   (exists K0 : Kernel Lsplit (Rh out_rc),
      Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) K0 /\
      DesignRequirements13 Wtoy Lsplit (Rh out_rc) K0 /\ Pinned Wtoy Lsplit (Rh out_rc) K0 /\
      is_outside (decide_doc Lsplit (Rh out_rc) K0 d0) = false) /\
   (forall K : Kernel Lsplit (Rh out_rc),
      Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) K ->
      (forall cfg B f alts, kpass Lsplit (Rh out_rc) K cfg B f <> PEndedAlt alts) ->
      is_outside (decide_doc Lsplit (Rh out_rc) K d0) = true)) /\
  ~ DecisionSplit13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg Inv' same_obs' d0) /\
  ai0c_pass13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) [] [d0].
Proof.
  intros lg. split; [exact (rc_kill12 lg)|]. split; [exact (proj1 (rc_no_kill lg))|].
  split; [exact (proj2 (rc_no_kill lg))|exact (rc_pass lg)].
Qed.

(* ======================================================================= I. a kept item layout changes *)

(* Version 12 (review 11, R11F-2, R11X-1): twin never separates what same_obs must keep, in Coq.
   ObsAdmissible13 ranges over every reached configuration of EVERY document, and adm13_keeps
   forces same_obs, and with it every twin pair adm13_obs_lower relates, to agree on the kept
   items (\catcode, \endlinechar, the shapes, hist_ok, pb). Under version 11's bounds, over
   every twin, one reached configuration with a twin of another \catcode therefore refutes
   ObsAdmissible13 for every (Inv, same_obs), and with it PASS and KILL for every battery and
   document (cat_conflict11, cat_conflict11_no_pass_no_kill: review 11's CatConflict.v,
   ported, with one configuration reached where review 11 asked two: adm13_inv_lower puts the
   twin in Inv). Review 11's cq0/cq1 (\ifdim\pagetotal>40pt \catcode64=11 \fi in an output
   routine) and an output routine setting a \catcode by page parity are such documents, so
   it is not a question of measurement (R11X-1). Since version 12 the bounds use twinK, and
   the premise is unsatisfiable (Proofs.v, cat_conflict_unsat; keeps_admissible: wherever
   Inv meets its own bounds, an admissible same_obs exists).
   The toy of cq0's shape (the meaning check, NOTE.md §6): §G's run and twin (pstep,
   pg_twin), with a store that holds, after the page builder's run (pc 4), the \catcode64 the
   output routine assigned from the layout (11 on one layout, 12 on the other), which Lq's
   l_cat reads.
   - Under version 11's bounds no pair is admissible: the reached pc-4 configuration has a pg_twin
     with the other \catcode (cq_no_admissible11), so neither PASS nor KILL holds on any
     document (cq_no_pass_no_kill11).
   - Under version 12's, configurations after the change have no twin the bounds use that
     differs in it (cq_no_twin_after), and the build_page entry before it still has one
     (cq_twin_before): ObsAdmissible13 holds (cq_admissible), PageSplit holds at that entry
     (cq_page_split) and the KILL follows (cq_kill), with K0q, §G's K0p over this toy. Version
     12 said abstraction was forced at the last aligned point before the change; review 12
     refuted that where no page builder entry comes first (R12C-1 = R12W-1, §J). Since version
     13 the decision return is a forced fold, and the change is downstream of it. *)

(* Version 11's bounds, over every twin, written out: the weakening. *)
Definition ObsAdmissible11 (W : World) (L : Layout) (R : Resumable) (Inv : conf R -> Prop)
    (same_obs : conf R -> conf R -> Prop) : Prop :=
  (forall d fs, Inv (start R (pass_io W d fs))) /\
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) /\
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) /\
  (forall c c', Reached W R c -> twin13 R LegalAll c c' -> Inv c') /\
  (forall c, Inv c -> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twin13 R LegalAll c0 c1) /\ Reach R c1 c) /\
  (forall c, same_obs c c) /\ (forall c c', same_obs c c' -> same_obs c' c) /\
  (forall c1 c2 c3, same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3) /\
  (forall c c', Inv c -> Inv c' -> twin13 R LegalAll c c' -> same_obs c c') /\
  (forall c c', Inv c -> Inv c' -> same_obs c c' -> clos_refl_sym_trans (conf R) (twin13 R LegalAll) c c') /\
  (forall c c', same_obs c c' -> Keeps L R c c').

(* PASS and KILL with version 11's bounds; the rest of each is version 12's. *)
Definition ai0c_pass_stmt11 (E : Engine) (O : Observation) (W : World) (L : Layout)
    (R : Resumable) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop)
    (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible11 W L R Inv same_obs /\
  exists K : Kernel L R,
    Treatment12 E O W L R Inv same_obs K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody W L R K d /\ TwinsHalt W L R Inv same_obs K d /\
                     is_outside (decide_doc L R K d) = false) members.

Definition ai0c_kill_stmt11 (E : Engine) (O : Observation) (W : World) (L : Layout)
    (R : Resumable) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (d : Doc)
    : Prop :=
  ObsAdmissible11 W L R Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (forall K : Kernel L R, Treatment12 E O W L R Inv same_obs K -> is_outside (decide_doc L R K d) = true).

Section Conflict.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable).

Lemma inv11_reached : forall Inv same_obs, ObsAdmissible11 W L R Inv same_obs ->
  forall c, Reached W R c -> Inv c.
Proof.
  intros Inv so (H1 & H2 & _) c [d [fs Hr]]. pose proof (H1 d fs) as Hi. revert Hi.
  induction Hr as [c|c c1 c' Hs _ IH]; intros Hi; [exact Hi|]. exact (IH (H2 c c1 Hi Hs)).
Qed.

(* Review 11's CatConflict.v, under version 11's bounds. *)
Theorem cat_conflict11 : forall c c' b, Reached W R c -> twin13 R LegalAll c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b ->
  forall Inv same_obs, ~ ObsAdmissible11 W L R Inv same_obs.
Proof.
  intros c c' b Hr Ht Hne Inv so Ha.
  pose proof (inv11_reached Inv so Ha c Hr) as Hi.
  destruct Ha as (_ & _ & _ & H4 & _ & _ & _ & _ & H9 & _ & H11).
  destruct (H11 c c' (H9 c c' Hi (H4 c c' Hr Ht) Ht)) as (_ & _ & _ & _ & _ & Hcat & _).
  exact (Hne (Hcat b)).
Qed.

Theorem cat_conflict11_no_pass_no_kill : forall c c' b, Reached W R c -> twin13 R LegalAll c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b ->
  forall Inv same_obs,
    (forall battery members, ~ ai0c_pass_stmt11 E O W L R Inv same_obs battery members) /\
    (forall d, ~ ai0c_kill_stmt11 E O W L R Inv same_obs d).
Proof.
  intros c c' b Hr Ht Hne Inv so. split.
  - intros battery members [Ha _]. exact (cat_conflict11 c c' b Hr Ht Hne Inv so Ha).
  - intros d [Ha _]. exact (cat_conflict11 c c' b Hr Ht Hne Inv so Ha).
Qed.

(* Version 13: on twinD13 the same premise is unsatisfiable (Proofs.v, catD_conflict_unsat13). *)
Theorem cat_conflictD_unsat : forall lg c c' b, twinD13 L R lg c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b -> False.
Proof. intros lg c c' b Ht Hne. exact (catD_conflict_unsat13 L R lg c c' b Ht Hne). Qed.
End Conflict.

(* The cq0-shaped toy. The store holds the bit at pc 4 (the page builder has returned and
   the output routine has assigned \catcode64 from the layout): fsp is 14 there on one
   layout and 4 on the other, and everywhere else the program point, as in §G. *)
Definition cq_store (c : SC) : state :=
  mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
       (Z.of_nat (sc_pc c) + (if Nat.eqb (sc_pc c) 4 && sc_bit c then 10 else 0)) (sc_io c).

Definition Rq : Resumable :=
  mkRes SC cq_store (fun x => mkSC 0 false 0 0 x) pstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun c => match sc_pc c with
                  | 2%nat => Some (EvPush (LvToks tt_parameter 0 []) 2)
                  | 4%nat => Some (EvPop (LvToks tt_parameter 0 []) 2)
                  | _ => None
                  end)
        (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun _ c o => match o with DRet c' => pg_twin c c' | DHalt _ _ => False end).

(* \catcode64 is 11 where the output routine set it (fsp 14), 12 elsewhere; every other
   reader is Lp's. *)
Definition Lq : Layout :=
  mkLayout (fun st => if (fsp st =? 2) || (fsp st =? 3)
                      then Some [LvToks tt_parameter 0 []; LvFile 0 (hp st) (fp st) 0; LvTerminal]
                      else Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => Some [])
           (fun st b => if (b =? 64) && (fsp st =? 14) then Some 11 else Some 12)
           (fun _ => None) (fun _ => Some 0) [].

Lemma q_halts_from_start : forall x, HaltsBefore Rq (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x.
  do 4 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma q_ai7 : ai7_agrees_stmt Esplit Rq.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply q_halts_from_start.
    + intros H.
      destruct (halts_functional Rq _ _ _ _ _ _ _ _ _ H (q_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (q_halts_from_start x) _ _ H).
Qed.

Lemma q_height : forall c c1, step Rq c = SNext c1 -> HeightStep Lq Rq c c1.
Proof.
  intros [[|[|[|[|pc]]]] [|] l co x] c1 Hs; cbn in Hs; try discriminate; injection Hs as <-;
    (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; auto).
Qed.

Lemma q_lev : lev_coherent_stmt Lq Rq.
Proof. intros x c c1 _ Hs. exact (q_height c c1 Hs). Qed.

Lemma q_start_not_body : forall d x, ~ BodyStart Lq Rq d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* The first step reaches the body start, a dispatch point at the literal's end. *)
Lemma q_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rq (start Rq (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lq Rq d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma q_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rq (BodyStart Lq Rq d) (fun _ => True) (start Rq (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (q_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma q_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lq Rq d c') ->
  Until Rq P (fun _ => True) (start Rq (pass_io Wtoy d fs)) c ->
  Until Rq P (fun y => ~ BodyStart Lq Rq d y) (start Rq (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (q_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply q_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* The kernel of the KILL: it reads the bit at the page builder's entry. *)
Definition K0q : Kernel Lq Rq :=
  mkKernel Lq Rq (bool * bool) unit bool bool bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (false, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None true); (false, Ends 1 true None true)])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => if fst a then 2%nat else 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => if fst a then sc_pc c = 3%nat /\ sc_bit c = snd a
                else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => if sg_kind u then sc_bit c = g else pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 3%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart Rq c /\ PageEnd Rq c')
    (fun d _ c => BodyStart Lq Rq d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma q_hist : forall c, hist_ok Lq Rq c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma k0q_obligations : Obligations Esplit Osplit Wtoy Lq Rq K0q.
Proof.
  constructor.
  - exact split_fuel.
  - exact q_ai7.
  - exact q_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: the run reaches the entry, where the bit is the preamble's *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [discriminate|].
      assert (Hr : r = Post true (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply q_hist|split]].
      * eapply until_more; [split; [apply q_hist|intros g' pk en []]|reflexivity| |].
        -- intros [[Hp _]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate.
        -- apply until_one; [split; [apply q_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hb].
    + (* the entry's segment: the run halts with the bit's code *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk, Hgm. rewrite <- Hsk in Hocc, Hgm.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg, Hgm. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [|discriminate]. subst b.
      assert (Hend : ~ SegEnd Lq Rq K0q [] B u (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn.
        exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] u bb B Hge [pc bit l co x] Hg _ [_ Hocc]. injection Hge as <-. cbn in *.
    destruct (sg_kind u); subst pc; destruct ph; destruct Hg as [Hpc Hb]; try discriminate;
      (destruct g, b; cbn; split; intros H; congruence).
  - intros B [ph b] c Hg _. cbn. split; [reflexivity|]. destruct ph; exact (proj1 Hg).
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c Hg. destruct c as [pc bit l co x]. cbn in Hg.
    destruct ph; destruct Hg as [Hpc _]; subst pc; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (q_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply q_hist|]. cbn. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0q_design : DesignRequirements13 Wtoy Lq Rq K0q.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0q_pinned : Pinned Wtoy Lq Rq K0q.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (q_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0q_decides : decide_doc Lq Rq K0q d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* d0's page builder entry, its twin with the other layout, and the configurations after the
   output routine's \catcode assignment. *)
Definition q3 : SC := mkSC 3 true 1 17 x0.
Definition q3b : SC := mkSC 3 false 1 17 x0.
Definition q4 : SC := mkSC 4 true 1 17 x0.
Definition q4b : SC := mkSC 4 false 1 17 x0.

Lemma q_reach_q4 : Reach Rq (start Rq x0) q4.
Proof. do 4 (eapply reach_step; [reflexivity|]). constructor. Qed.

Lemma q4_reached : Reached Wtoy Rq q4.
Proof. exists d0, (io_fs (w_doc_io Wtoy d0)). exact q_reach_q4. Qed.

(* Under version 11's bounds: q4 is reached, q4b is its pg_twin, and their \catcode64
   differ, so no (Inv, same_obs) is admissible, and neither PASS nor KILL holds on any
   document. *)
Theorem cq_no_admissible11 : twin13 Rq LegalAll q4 q4b /\
  l_cat Lq (store Rq q4) 64 <> l_cat Lq (store Rq q4b) 64 /\
  forall Inv same_obs, ~ ObsAdmissible11 Wtoy Lq Rq Inv same_obs.
Proof.
  assert (Ht : twin13 Rq LegalAll q4 q4b) by (repeat split; cbn; lia).
  assert (Hne : l_cat Lq (store Rq q4) 64 <> l_cat Lq (store Rq q4b) 64) by discriminate.
  split; [exact Ht|]. split; [exact Hne|].
  exact (cat_conflict11 Wtoy Lq Rq q4 q4b 64 q4_reached Ht Hne).
Qed.

Theorem cq_no_pass_no_kill11 : forall Inv same_obs,
  (forall battery members, ~ ai0c_pass_stmt11 Esplit Osplit Wtoy Lq Rq Inv same_obs battery members) /\
  (forall d, ~ ai0c_kill_stmt11 Esplit Osplit Wtoy Lq Rq Inv same_obs d).
Proof.
  destruct cq_no_admissible11 as [Ht [Hne _]].
  exact (cat_conflict11_no_pass_no_kill Esplit Osplit Wtoy Lq Rq q4 q4b 64 q4_reached Ht Hne).
Qed.

(* VERSION 13: cq0's shape under pdfTeX_L. The decision return (dret DPage) is the page builder
   entry at pc 3, where layout sets the bit; the \catcode64 the output routine assigns from it is
   in the store from pc 4 on. twinD13 is pg_twin at pc 3 and nowhere else, so after the change no
   configuration has a twinD13 at all (cq_no_twin_after; under twin itself q4b is q4's twin, with
   the other \catcode, which is what version 11's bounds tripped on), before it the entry has
   one (cq_twin_before), the canonical pair is admissible (cq_admissible; version 12 needed the
   keeps clause for it, and Keeps is now part of twinD13: Proofs.v, catD_conflict_unsat13), and the
   graded outcome depends on the decision there (cq_page_split), so the KILL fires with K0q and
   no PASS lists d0 (cq_kill). No abstraction point "before the change" is needed: the decision
   return is a forced fold (SegEnd's DecRet), and the change is downstream of it. *)
Lemma q_twinD : forall lg c c', twinD13 Lq Rq lg c c' <-> pg_twin c c' /\ sc_pc c = 3%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|[|pc]]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DPage. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply q_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem cq_admissible : forall lg, ObsAdmissible13 Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (q_height c c1 Hs). Qed.

Theorem cq_no_twin_after : forall lg c', ~ twinD13 Lq Rq lg q4 c'.
Proof. intros lg c' Ht. destruct (proj1 (q_twinD lg _ _) Ht) as [_ H]. discriminate. Qed.

Theorem cq_twin_before : forall lg, twinD13 Lq Rq lg q3 q3b /\ q3b <> q3 /\ LReached13 Wtoy Lq Rq lg q3b.
Proof.
  intros lg. assert (Ht : twinD13 Lq Rq lg q3 q3b) by (apply q_twinD; split; [repeat split; cbn; lia|reflexivity]).
  split; [exact Ht|]. split; [discriminate|].
  exists d0, (io_fs (w_doc_io Wtoy d0)). eapply rt_trans; [|apply rt_step; right; exact Ht].
  apply reach_lreach13. do 3 (eapply reach_step; [reflexivity|]). constructor.
Qed.

Theorem cq_page_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lq Rq lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Lq Rq lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lq Rq lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lq Rq lg q_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lq Rq lg (start Rq (pass_io Wtoy d0 [])) q3)
    by (apply reach_lreach13; do 3 (eapply reach_step; [reflexivity|]); constructor).
  destruct (cq_twin_before lg) as [Ht _].
  assert (G1 : GradedIn Esplit Osplit Wtoy Rq d0 RConfirm q3 VCompiles None).
  { exists 0, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  assert (G2 : GradedIn Esplit Osplit Wtoy Rq d0 RConfirm q3b (VFails 1 true) None).
  { exists 1, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  split.
  - exists RConfirm, [], q3, q3b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], q3, q3b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

Theorem cq_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)) d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)) d0 /\
  (forall battery members, In d0 members ->
     ~ ai0c_pass13_stmt Esplit Osplit Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)) battery members).
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Lq Rq, Obligations Esplit Osplit Wtoy Lq Rq K0 /\
             DesignRequirements13 Wtoy Lq Rq K0 /\ Pinned Wtoy Lq Rq K0 /\
             is_outside (decide_doc Lq Rq K0 d0) = false).
  { exists K0q. split; [exact k0q_obligations|]. split; [exact k0q_design|].
    split; [exact k0q_pinned|]. rewrite k0q_decides. reflexivity. }
  split; [|split].
  - apply kill_iff_decision_split13. split; [exact (cq_admissible lg)|].
    split; [exact HK|exact (proj1 (cq_page_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (cq_admissible lg)|].
    split; [exact HK|exact (proj2 (cq_page_split lg))].
  - intros battery members Hin.
    exact (no_pass_of_split13 Esplit Osplit Wtoy Lq Rq lg _ _ battery members d0 Hin
             (proj1 (cq_page_split lg))).
Qed.

(* ======================================================================= J. a decision before the next entry *)

(* Version 13, part 2b (review 12, R12C-1 = R12W-1; brief §2): a LAYOUT DECISION made in internal
   vertical mode and copied, or turned into a kept item, before the next page builder entry.
   Version 12 forced a fold only at page builder entries, so there was no fold between the
   decision and the copy, and a treatment could read the layout exactly. Review 12 measured the
   shape twice in pdfTeX [M: review 12; re-run with this pdflatex, -interaction=nonstopmode
   -halt-on-error, the same results, ~/.cache/lp-ai0c/v13/p2b/tex/]: closure's cp0/cp1
   (~/.cache/lp-ai0c/review12/closure/tex/cp0, cp1: \looseness=0 against 1 inside
   \setbox0\vbox{..\par \global\count9=\prevgraf}, then \ifnum\count9>4 \errmessage: prevgraf 4,
   rc 0, against prevgraf 5, rc 1) and twinmeaning's ka0/ka1 (twinmeaning/tex/: the paragraph runs
   into $$\halign{..}\global\catcode64=\ifnum\prevgraf>3 11 \else 12 \fi$$, a kept item, with no
   build_page in between); review 12's EscapeK.v proved version 12's PASS on the toy below
   (twinmeaning/coq/EscapeK.v, ported here). The toy: the start (pc 0), the body start (pc 1), the
   push of a parameter level where LAYOUT sets the bit (pc 2, the decision's return: a line_break
   in a \vbox), build_page's entry (pc 3), the pop (pc 4), and a halt with the bit's code. From
   pc 3 on the store COPIES the bit (fsp + 10, cp0's \count9) and the kept \catcode64 shows it
   (ka0's assignment), both before any fold version 12 forced. Twins (e_twin): the same program
   point, position and io, the bit free from pc 2 on; twinD13 is e_twin AT the decision return,
   pc 2, where nothing kept differs yet (e_twinD).
   - VERSION 13: the canonical pair is admissible (e_admissible); d0's graded outcome depends on
     the decision (e_split: e2 grades VCompiles, its twinD13 e2b VFails 1 true, on the confirming
     pass), so the KILL fires at both strengths with K0e, a pinned kernel that folds at pc 2
     (e_kill), and no PASS lists d0 (e_no_pass). Review 12's treatment Ke, which reads the bit at
     the entry, no longer meets the Obligations: its first summary's Post must stop at the first
     SegEnd, the decision return pc 2, where its γ does not hold (ke_not_sound).
   - THE WEAKENING, version 12's fold points (DecRet out of SegEnd, and no dr13_dec; SegEndW to
     ai0c_killW_stmt below, everything else version 13's): Ke meets the weakened Treatment13 and
     decides d0, so PASS holds on [d0] (e_pass_W) and the KILL is refuted (e_no_kill_W), while
     pass_meaning13 is FALSE for it: a pdfTeX_L run of d0's protocol fails where Ke says KReady
     (e_meaning_fails_W). So SegEnd's DecRet is what makes the meaning theorem true here.
   - THE OTHER WEAKENING, γ's closure dropped: K0e meets everything in the Treatment13 but
     ObsClosed13 (Obligations, DesignRequirements13 with dr13_dec, Pinned, DecAfterBody13) and decides d0
     by reading the decided bit at pc 2, and pass_meaning13 is false for it too
     (e_meaning_needs_closed). With §D's reloc_meaning, where every alternative agrees and the
     theorem applies, this is the pass meaning sentinel and its two weakenings.
   - Under version 11's bounds nothing is admissible (e_v11): the reached entry and its e_twin
     with the other bit differ in the kept \catcode. *)
Definition estep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | 3%nat => SNext (mkSC 4 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

Definition e_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c' /\
  ((sc_pc c < 2)%nat -> sc_bit c = sc_bit c').

(* fsp: the program point, plus 10 at pc 3 and 4 where the bit is set (the copy). *)
Definition e_store (c : SC) : state :=
  mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
       (Z.of_nat (sc_pc c) +
        (if (Nat.eqb (sc_pc c) 3 || Nat.eqb (sc_pc c) 4) && sc_bit c then 10 else 0)) (sc_io c).

Definition Re : Resumable :=
  mkRes SC e_store (fun x => mkSC 0 false 0 0 x) estep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun c => match sc_pc c with
                  | 2%nat => Some (EvPush (LvToks tt_parameter 0 []) 2)
                  | 4%nat => Some (EvPop (LvToks tt_parameter 0 []) 2)
                  | _ => None
                  end)
        (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => e_twin c c' | DHalt _ _ => False end).

(* the parameter level is on the stack at pc 2 and 3; \catcode64 is 11 where the bit is set
   from the entry on (fsp 13, 14) *)
Definition Le : Layout :=
  mkLayout (fun st => if (fsp st =? 2) || (fsp st =? 3) || (fsp st =? 13)
                      then Some [LvToks tt_parameter 0 []; LvFile 0 (hp st) (fp st) 0; LvTerminal]
                      else Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => Some [])
           (fun st b => if (b =? 64) && ((fsp st =? 13) || (fsp st =? 14)) then Some 11 else Some 12)
           (fun _ => None) (fun _ => Some 0) [].

Lemma e_halts_from_start : forall x, HaltsBefore Re (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x.
  do 4 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma e_ai7 : ai7_agrees_stmt Esplit Re.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply e_halts_from_start.
    + intros H.
      destruct (halts_functional Re _ _ _ _ _ _ _ _ _ H (e_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (e_halts_from_start x) _ _ H).
Qed.

Lemma e_height : forall c c1, step Re c = SNext c1 -> HeightStep Le Re c c1.
Proof.
  intros [[|[|[|[|pc]]]] [|] l co x] c1 Hs; cbn in Hs; try discriminate; injection Hs as <-;
    (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; auto).
Qed.

Lemma e_lev : lev_coherent_stmt Le Re.
Proof. intros x c c1 _ Hs. exact (e_height c c1 Hs). Qed.

Lemma e_hist : forall c, hist_ok Le Re c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma e_start_not_body : forall d x, ~ BodyStart Le Re d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma e_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Re (start Re (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Le Re d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma e_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Re (BodyStart Le Re d) (fun _ => True) (start Re (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (e_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma e_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Le Re d c') ->
  Until Re P (fun _ => True) (start Re (pass_io Wtoy d fs)) c ->
  Until Re P (fun y => ~ BodyStart Le Re d y) (start Re (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (e_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply e_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Lemma e_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Le Re d c') ->
  Until Re P (fun _ => True) (start Re (pass_io Wtoy d fs)) c ->
  Until Re P (fun y => ~ DecRet Re y) (start Re (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (e_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Lemma e_all_halt : forall c, Halts Re c.
Proof.
  intros [[|[|[|[|pc]]]] b l co x]; eexists; eexists.
  - do 4 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - do 3 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - do 1 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - apply hb_now; [exact I|reflexivity].
Qed.

(* twinD13: e_twin at the decision return pc 2, where nothing kept differs. *)
Lemma e_twinD : forall lg c c', twinD13 Le Re lg c c' <-> e_twin c c' /\ sc_pc c = 2%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|pc]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply e_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem e_admissible : forall lg,
  ObsAdmissible13 Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (e_height c c1 Hs). Qed.

(* d0's decision return on its confirming pass and its twinD13, the other layout. *)
Definition e2 : SC := mkSC 2 true 1 17 x0.
Definition e2b : SC := mkSC 2 false 1 17 x0.

Lemma e2_graded : GradedIn Esplit Osplit Wtoy Re d0 RConfirm e2 VCompiles None /\
                  GradedIn Esplit Osplit Wtoy Re d0 RConfirm e2b (VFails 1 true) None.
Proof.
  split.
  - exists 0, (halt_st x0). split; [|split; reflexivity].
    do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - exists 1, (halt_st x0). split; [|split; reflexivity].
    do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
Qed.

Theorem e_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Le Re lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Le Re lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Le Re lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Le Re lg e_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Le Re lg (start Re (pass_io Wtoy d0 [])) e2)
    by (apply reach_lreach13; do 2 (eapply reach_step; [reflexivity|]); constructor).
  assert (Ht : twinD13 Le Re lg e2 e2b) by (apply e_twinD; split; [repeat split; cbn; lia|reflexivity]).
  destruct e2_graded as [G1 G2]. split.
  - exists RConfirm, [], e2, e2b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], e2, e2b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

(* ---- K0e: a pinned kernel for the KILL. It folds at the decision return (pc 2) and at the
   entry (pc 3), reading the bit there, and ends at pc 3 with the bit's code; phase n is at
   pc n+1. *)
Definition K0e : Kernel Le Re :=
  mkKernel Le Re (nat * bool) unit nat nat bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (0%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 0%nat [], [(true, Post 1%nat (fun _ => [])); (false, Post 1%nat (fun _ => []))]);
     (mkKey 1%nat [], [(true, Post 2%nat (fun _ => [])); (false, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(true, Ends 0 true None 2%nat); (false, Ends 1 true None 2%nat)])]
    (fun _ _ => true) Nat.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => match fst a with O => 1%nat | _ => 2%nat end) (fun _ => []) (fun _ => None)
    (fun _ => []) 10%nat
    (fun a c => sc_pc c = S (fst a) /\ (fst a <= 2)%nat /\
                match fst a with O => pre_bit (io_stdin (sc_io c)) = snd a | _ => sc_bit c = snd a end)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => match sg_kind u with O => pre_bit (io_stdin (sc_io c)) = g | _ => sc_bit c = g end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = S (sg_kind u) /\ (sg_kind u <= 2)%nat)
    (fun _ _ c c' => PageStart Re c /\ PageEnd Re c')
    (fun d _ c => BodyStart Le Re d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma k0e_obligations : Obligations Esplit Osplit Wtoy Le Re K0e.
Proof.
  constructor.
  - exact split_fuel.
  - exact e_ai7.
  - exact e_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B [k args] [pc bit l co x] [ph b] r Hsk _ (Hpc & Hle & Hb) _ (Hargs & Hpc' & Hk)
             [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hle, Hb, Hargs, Hpc', Hk, Hgm; subst k;
      rewrite Hpc in Hpc'; injection Hpc' as ->; subst pc.
    + (* phase 0, at pc 1: to the decision return *)
      assert (Hr : r = Post 1%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _. exists (mkSC 2 (pre_bit (io_stdin x)) l co x).
      split; [|split; [apply e_hist|split]].
      * apply until_one; [split; [apply e_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
    + (* phase 1, at pc 2: to the entry *)
      assert (Hr : r = Post 2%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _. exists (mkSC 3 bit l co x).
      split; [|split; [apply e_hist|split]].
      * apply until_one; [split; [apply e_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
    + (* phase 2, at the entry: the halt, through the pop *)
      assert (Hend : ~ SegEnd Le Re K0e [] B (mkSeg 2%nat args) (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[[d [[] _]]|[[k Hk']|[k Hk']]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] [k args] bb B Hge [pc bit l co x] (Hpc & Hle & Hb) _ (_ & Hpc' & Hk).
    injection Hge as <-. cbn in *. rewrite Hpc in Hpc'. injection Hpc' as <-.
    destruct ph as [|ph]; (destruct g, b; cbn; split; intros H; congruence).
  - intros B [ph b] c (Hpc & Hle & _) _. cbn. split; [reflexivity|]. split; [exact Hpc|exact Hle].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c (Hpc & Hle & _). destruct c as [pc bit l co x]. cbn in Hpc, Hle. subst pc.
    destruct ph as [|[|[|ph]]]; [| | |lia]; destruct bit; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (e_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply e_hist|]. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0e_design : DesignRequirements13 Wtoy Le Re K0e.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ (Hargs & _) i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0e_pinned : Pinned Wtoy Le Re K0e.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (e_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0e_after_body : DecAfterBody13 Wtoy Le Re K0e.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (e_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0e_decides : decide_doc Le Re K0e d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* VERSION 13: the KILL at both strengths, and no PASS lists d0. *)
Theorem e_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) d0.
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Le Re, Obligations Esplit Osplit Wtoy Le Re K0 /\
             DesignRequirements13 Wtoy Le Re K0 /\ Pinned Wtoy Le Re K0 /\
             is_outside (decide_doc Le Re K0 d0) = false).
  { exists K0e. split; [exact k0e_obligations|]. split; [exact k0e_design|].
    split; [exact k0e_pinned|]. rewrite k0e_decides. reflexivity. }
  split.
  - apply kill_iff_decision_split13. split; [exact (e_admissible lg)|].
    split; [exact HK|exact (proj1 (e_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (e_admissible lg)|].
    split; [exact HK|exact (proj2 (e_split lg))].
Qed.

Theorem e_no_pass : forall lg Inv same_obs battery members, In d0 members ->
  ~ ai0c_pass13_stmt Esplit Osplit Wtoy Le Re lg Inv same_obs battery members.
Proof.
  intros lg Inv so battery members Hin.
  exact (no_pass_of_split13 Esplit Osplit Wtoy Le Re lg Inv so battery members d0 Hin (proj1 (e_split lg))).
Qed.

(* ---- Ke: review 12's treatment, which reads the bit at the page builder entry (K0q's term). *)
Definition Ke : Kernel Le Re :=
  mkKernel Le Re (bool * bool) unit bool bool bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (false, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None true); (false, Ends 1 true None true)])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => if fst a then 2%nat else 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => if fst a then sc_pc c = 3%nat /\ sc_bit c = snd a
                else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => if sg_kind u then sc_bit c = g else pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 3%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart Re c /\ PageEnd Re c')
    (fun d _ c => BodyStart Le Re d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma ke_decides : decide_doc Le Re Ke d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* Version 13 refuses Ke: its first summary's Post must stop at the first SegEnd after the
   body start, the decision return pc 2, where its γ (pc 3) cannot hold. *)
Theorem ke_not_sound : ~ cache_sound_stmt Osplit Le Re Ke.
Proof.
  intros H.
  assert (Hin : In (mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))])
                   (k_cache Ke)) by (left; reflexivity).
  specialize (H _ _ Hin tt (mkSeg false []) (mkSC 1 false 1 17 x0) (false, true)
                (Post true (fun _ => [])) eq_refl).
  assert (Hkh : KeyHolds Le Re Ke (mkKey false []) (mkSC 1 false 1 17 x0)) by constructor.
  assert (Hg : k_gamma Ke (false, true) (mkSC 1 false 1 17 x0)) by (cbn; split; reflexivity).
  assert (Hb : AtBoundary Le Re (mkSC 1 false 1 17 x0))
    by (left; exists 0, 1, 17, 0, [], None; split; reflexivity).
  assert (Ho : k_occurs Ke tt (mkSeg false []) (mkSC 1 false 1 17 x0)) by (cbn; split; reflexivity).
  assert (Hf : FirstCase Le Re Ke (mkSC 1 false 1 17 x0) (mkSeg false [])
                 [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]
                 (Post true (fun _ => []))).
  { exists [], true, [(false, Post true (fun _ => []))]. split; [reflexivity|].
    split; [reflexivity|constructor]. }
  destruct (H Hkh Hg Hb Ho Hf (fun g lim H0 => match H0 with end) (fun g pk en H0 => match H0 with end))
    as (c' & Hu & _ & _ & Hg').
  inversion Hu as [c0 c1 _ Hs Hp | c0 c1 c2 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
  - cbn in Hg'. destruct Hg' as [Hpc _]. discriminate.
  - apply Hnp. right; right; right; left. exists DLine. reflexivity.
Qed.

(* ---- THE WEAKENING: version 12's fold points. SegEndW is SegEnd without DecRet; what reads it
   (the cache's soundness, the argument scans) and the Treatment13, PASS and KILL over it are
   written out; dr13_dec, which is about decision returns, is dropped with it. *)
Definition SegEndW (L : Layout) (R : Resumable) (K : Kernel L R) (opens : list nat) (B : kBody K)
    (u : Seg (kSK K)) (c c' : conf R) : Prop :=
  k_segend K B u c c' \/ PageStart R c' \/ (exists d, In d opens /\ HoleEnd R d c').

Definition cache_soundW_stmt (O : Observation) (L : Layout) (R : Resumable) (K : Kernel L R) : Prop :=
  forall key cs, In (key, cs) (k_cache K) ->
    forall B u c a r,
      k_sk_eqb K (key_kind key) (sg_kind u) = true ->
      KeyHolds L R K key c -> k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
      FirstCase L R K c u cs r -> SoundRes O L R K (SegEndW L R K (k_open K a) B u c) u a c r.

Definition ObligationsW (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (K : Kernel L R) : Prop :=
  fuel_monotone_stmt E /\ ai7_agrees_stmt E R /\ lev_coherent_stmt L R /\
  cache_soundW_stmt O L R K /\ key_agrees_sound_stmt L R K /\ guard_sound_stmt L R K /\
  cut_sound_stmt L R K /\ popped_exact_stmt L R K /\ segend_boundary_stmt L R K /\
  depth_sound_stmt L R K /\ cap_ok_sound_stmt L R K /\ a0_sound_stmt W L R K /\
  init_files_sound_stmt W L R K /\ parse_installed_stmt E W L R K.

Definition args_scannedW_stmt (L : Layout) (R : Resumable) (K : Kernel L R) : Prop :=
  forall B u c a, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    forall i arg, nth_error (sg_args u) i = Some arg ->
      match arg_scan arg with
      | Some n => (exists c_s, ArgScanned L R (SegEndW L R K (k_open K a) B u c) n arg c c_s) /\
                  TokScansHold L R (SegEndW L R K (k_open K a) B u c) arg c
      | None => NoTokScan L R (SegEndW L R K (k_open K a) B u c) arg c
      end.

Definition DesignRequirementsW (W : World) (L : Layout) (R : Resumable) (K : Kernel L R) : Prop :=
  av_local_stmt L R K /\ args_scannedW_stmt L R K /\ gamma_copies_stmt L R K /\
  page_segments_stmt L R K /\ world_clears_stmt W.

Definition TreatmentW (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (K : Kernel L R)
    : Prop :=
  ObligationsW E O W L R K /\ DesignRequirementsW W L R K /\ Pinned W L R K /\
  (forall a, ObsClosed13 L R lg Inv same_obs (k_gamma K a)) /\
  (forall B u, ObsClosed13 L R lg Inv same_obs (k_occurs K B u)) /\
  (forall key cs, In (key, cs) (k_cache K) -> ObsClosed13 L R lg Inv same_obs (KeyHolds L R K key)) /\
  DecAfterBody13 W L R K.

Definition ai0c_passW_stmt (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop)
    (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible13 W L R lg Inv same_obs /\
  exists K : Kernel L R,
    TreatmentW E O W L R lg Inv same_obs K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody W L R K d /\ LTwinsHalt13 W L R lg K d /\
                     is_outside (decide_doc L R K d) = false) members.

Definition ai0c_killW_stmt (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (d : Doc) : Prop :=
  ObsAdmissible13 W L R lg Inv same_obs /\
  (exists K0 : Kernel L R, ObligationsW E O W L R K0 /\ DesignRequirementsW W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplit13 E O W L R lg d /\
  (forall K : Kernel L R, TreatmentW E O W L R lg Inv same_obs K -> is_outside (decide_doc L R K d) = true).

Lemma ke_obligations_W : ObligationsW Esplit Osplit Wtoy Le Re Ke.
Proof.
  split; [exact split_fuel|]. split; [exact e_ai7|]. split; [exact e_lev|].
  split.
  { intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [discriminate|].
      assert (Hr : r = Post true (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply e_hist|split]].
      * eapply until_more; [split; [apply e_hist|intros g' pk en []]|reflexivity| |].
        -- intros [[Hp _]|[Hp|[d [[] _]]]]; discriminate.
        -- apply until_one; [split; [apply e_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hb].
    + intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk, Hgm. rewrite <- Hsk in Hocc, Hgm.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg, Hgm. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [|discriminate]. subst b.
      assert (Hend : ~ SegEndW Le Re Ke [] B u (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[d [[] _]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn.
        exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate. }
  split; [intros a key c _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split.
  { intros g [ph b] u bb B Hge [pc bit l co x] Hg _ [_ Hocc]. injection Hge as <-. cbn in *.
    destruct (sg_kind u); subst pc; destruct ph; destruct Hg as [Hpc Hb]; try discriminate;
      (destruct g, b; cbn; split; intros H; congruence). }
  split; [intros B [ph b] c Hg _; cbn; split; [reflexivity|]; destruct ph; exact (proj1 Hg)|].
  split; [intros a c _; split; [intros d H; discriminate|intros d []]|].
  split; [intros B u c c' [_ Hpe]; right; right; right; left; exists false; exact Hpe|].
  split.
  { intros [ph b] c Hg. destruct c as [pc bit l co x]. cbn in Hg.
    destruct ph; destruct Hg as [Hpc _]; subst pc; destruct bit; eexists; split; reflexivity. }
  split; [intros a dl c Hcap _; destruct dl; [|discriminate]; split; [intros g lim []|intros g pk en []]|].
  split.
  { intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (e_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply e_hist|]. cbn. split; reflexivity. }
  split; [intros d cfg B _; exact I|].
  intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma ke_design_W : DesignRequirementsW Wtoy Le Re Ke.
Proof.
  split; [intros av l s1 s2 _; split; intros _; exact I|].
  split; [intros B [k args] c a _ _ [Hargs _] i arg Hn; cbn in Hargs, Hn; subst args; destruct i; discriminate|].
  split; [intros a c _ cid cv []|].
  split; [split; [intros B u c c' Hp; split; [intros [_ H]; exact H|intros H; split; assumption]|intros a c _ _; split; reflexivity]|].
  intros d fs. reflexivity.
Qed.

Lemma ke_pinned : Pinned Wtoy Le Re Ke.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (e_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma ke_after_body : DecAfterBody13 Wtoy Le Re Ke.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (e_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* Under the weakening Ke is a treatment: its γ holds at pc 1 and 3 only, and twinD13 relates
   configurations at pc 2 only, so every closure holds. *)
Theorem ke_treatment_W : forall lg,
  TreatmentW Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) Ke.
Proof.
  intros lg. pose proof (e_admissible lg) as Ha.
  split; [exact ke_obligations_W|]. split; [exact ke_design_W|]. split; [exact ke_pinned|].
  split; [|split; [|split]].
  - intros [ph b]. apply (obs_closed_of_twinD13 Wtoy Le Re lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (e_twinD lg c c') Ht) as [(H1 & _) Hpc]. rewrite H1 in Hpc.
    destruct ph; cbn; split; intros [Hp _]; congruence.
  - intros B u. apply (obs_closed_of_twinD13 Wtoy Le Re lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (e_twinD lg c c') Ht) as [(H1 & _) Hpc]. cbn. rewrite H1. apply iff_refl.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - exact ke_after_body.
Qed.

(* Under the weakening, PASS on [d0] and no KILL... *)
Theorem e_pass_W : forall lg,
  ai0c_passW_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) [] [d0].
Proof.
  intros lg. split; [exact (e_admissible lg)|]. exists Ke. split; [exact (ke_treatment_W lg)|].
  split; [intros w []|]. constructor; [|constructor]. split.
  - split.
    + exists (mkSC 1 false 1 17 (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
      * eapply reach_step; [exact (proj1 (e_c1_body_start d0 _ 1 17 pos_d0))|constructor].
      * exact (proj2 (e_c1_body_start d0 _ 1 17 pos_d0)).
    + intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d0 fs)). split.
      * eapply reach_step; [exact (proj1 (e_c1_body_start d0 fs 1 17 pos_d0))|constructor].
      * exact (proj2 (e_c1_body_start d0 fs 1 17 pos_d0)).
  - split; [intros fs _ c _; exact (e_all_halt c)|rewrite ke_decides; reflexivity].
Qed.

Theorem e_no_kill_W : forall lg,
  ~ ai0c_killW_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) d0.
Proof.
  intros lg (_ & _ & _ & Hall). pose proof (Hall Ke (ke_treatment_W lg)) as H.
  rewrite ke_decides in H. discriminate.
Qed.

(* ...and the PASS is WRONG: pass_meaning13 fails for Ke, since a pdfTeX_L run of d0's protocol
   (the other decision at e2) fails where Ke says KReady. *)
Theorem e_meaning_fails_W : forall lg,
  TreatmentW Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) Ke /\
  is_outside (decide_doc Le Re Ke d0) = false /\
  ~ pass_meaning13_stmt Osplit Wtoy Le Re lg Ke d0.
Proof.
  intros lg. split; [exact (ke_treatment_W lg)|]. split; [rewrite ke_decides; reflexivity|].
  intros Hm. destruct (Hm ltac:(rewrite ke_decides; reflexivity)) as [_ [_ Hu]].
  destruct (split_runs13 Esplit Osplit Wtoy Le Re lg e_ai7 d0 (proj1 (e_split lg)))
    as (v & e & v' & e' & Hl1 & Hl2 & Hne).
  exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* ---- THE OTHER WEAKENING, γ's closure dropped: K0e meets everything else in the Treatment13 and
   decides d0, its γ is not closed along twinD13, and pass_meaning13 fails for it. *)
Theorem e_meaning_needs_closed : forall lg,
  Obligations Esplit Osplit Wtoy Le Re K0e /\ DesignRequirements13 Wtoy Le Re K0e /\
  Pinned Wtoy Le Re K0e /\ DecAfterBody13 Wtoy Le Re K0e /\
  is_outside (decide_doc Le Re K0e d0) = false /\
  ~ (forall a, ObsClosed13 Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) (k_gamma K0e a)) /\
  ~ pass_meaning13_stmt Osplit Wtoy Le Re lg K0e d0.
Proof.
  intros lg. split; [exact k0e_obligations|]. split; [exact k0e_design|].
  split; [exact k0e_pinned|]. split; [exact k0e_after_body|].
  split; [rewrite k0e_decides; reflexivity|]. split.
  - intros Hc.
    assert (Ht : twinD13 Le Re lg e2 e2b) by (apply e_twinD; split; [repeat split; cbn; lia|reflexivity]).
    assert (He2 : LReached13 Wtoy Le Re lg e2).
    { exists d0, (io_fs (w_doc_io Wtoy d0)). apply reach_lreach13.
      do 2 (eapply reach_step; [reflexivity|]). constructor. }
    assert (Hg : k_gamma K0e (1%nat, true) e2) by (cbn; split; [reflexivity|split; [lia|reflexivity]]).
    assert (Hh : LHalts13 Le Re lg e2b).
    { exists (mkSC 4 false 1 17 x0), 1, (halt_st x0). split; [|reflexivity].
      apply reach_lreach13. do 2 (eapply reach_step; [reflexivity|]). constructor. }
    pose proof (Hc (1%nat, true) e2 e2b He2 (lreached_jump13 _ _ _ _ _ _ He2 Ht) (rst_step _ _ _ _ Ht)
                  Hh Hg) as Hg'.
    destruct Hg' as (_ & _ & Hb). discriminate Hb.
  - intros Hm. destruct (Hm ltac:(rewrite k0e_decides; reflexivity)) as [_ [_ Hu]].
    destruct (split_runs13 Esplit Osplit Wtoy Le Re lg e_ai7 d0 (proj1 (e_split lg)))
      as (v & e & v' & e' & Hl1 & Hl2 & Hne).
    exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* Under version 11's bounds nothing is admissible: the reached entry and its e_twin with the
   other bit differ in the kept \catcode. *)
Definition e3 : SC := mkSC 3 true 1 17 x0.
Definition e3b : SC := mkSC 3 false 1 17 x0.
Theorem e_v11 : forall Inv same_obs, ~ ObsAdmissible11 Wtoy Le Re Inv same_obs.
Proof.
  apply (cat_conflict11 Wtoy Le Re e3 e3b 64).
  - exists d0, (io_fs (w_doc_io Wtoy d0)). do 3 (eapply reach_step; [reflexivity|]). constructor.
  - repeat split; cbn; lia.
  - discriminate.
Qed.

(* ======================================================================= K. a decision before the body *)

(* Version 13, part 2b (brief §2: "decisions before a kernel's body start must not escape"):
   DecAfterBody13 discriminates. A layout decision in the PREAMBLE (an \sbox of a \parbox, a
   \settowidth): the start (pc 0), the decision's return in the preamble (pc 1, where layout sets
   the bit; the main file is still before the literal \begin{document}), the body start at the
   literal's end (pc 2), and a halt with the bit's code. Kk starts its body at pc 2, after the
   decision, reads the bit there through γ and ends at once; twinD13 is at pc 1 only, so its γ is
   closed along it, and it meets every conjunct of the Treatment13 BUT DecAfterBody13, which it
   breaks (k_weak_rest), and decides d0. Yet d0's graded outcome depends on the decision at pc 1
   (k_split), so the KILL fires with Kk as the pinned kernel (k_kill) and pass_meaning13 is false
   for Kk (k_meaning_fails): without DecAfterBody13 a kernel could compute a preamble decision in
   its start state and decide by it. *)
Definition kstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) 0 0 (sc_io c))
  | 1%nat => SNext (mkSC 2 (sc_bit c) (fst (pos_of (io_stdin (sc_io c))))
                         (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

Definition Rk : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) kstep
        (fun c => match sc_pc c with 2%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end).

Lemma k_halts_from_start : forall x, HaltsBefore Rk (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
Qed.

Lemma k_ai7 : ai7_agrees_stmt Esplit Rk.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply k_halts_from_start.
    + intros H.
      destruct (halts_functional Rk _ _ _ _ _ _ _ _ _ H (k_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (k_halts_from_start x) _ _ H).
Qed.

Lemma k_height : forall c c1, step Rk c = SNext c1 -> HeightStep Lsplit Rk c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma k_lev : lev_coherent_stmt Lsplit Rk.
Proof. intros x c c1 _ Hs. exact (k_height c c1 Hs). Qed.

Lemma k_hist : forall c, hist_ok Lsplit Rk c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

(* No configuration at line 0 is a body start. *)
Lemma k_line0_not_body : forall d pc b co x, ~ BodyStart Lsplit Rk d (mkSC pc b 0 co x).
Proof.
  intros d pc b co x (bl & bc & Hbp & above & m & l & co' & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma k_step0 : forall x, step Rk (start Rk x) = SNext (mkSC 1 (pre_bit (io_stdin x)) 0 0 x).
Proof. reflexivity. Qed.

Lemma k_body_at : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rk (mkSC 1 (pre_bit (io_stdin (pass_io Wtoy d fs))) 0 0 (pass_io Wtoy d fs)) =
    SNext (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit Rk d (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E. reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma k_until : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit Rk d c') ->
  Until Rk P (fun _ => True) (start Rk (pass_io Wtoy d fs)) c ->
  c = mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs).
Proof.
  intros P d fs c bl bc E HP H. destruct (k_body_at d fs bl bc E) as [Hs2 Hb2].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb Hu]; subst; rewrite k_step0 in Hs; injection Hs as <-.
  - exfalso. apply HP in Hb. exact (k_line0_not_body _ _ _ _ _ Hb).
  - inversion Hu as [c2 c3 _ Hs' Hb' | c2 c3 c4 _ Hs' Hnb' _]; subst.
    + assert (E3 : SNext c = SNext (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)))
        by (rewrite <- Hs'; exact Hs2).
      injection E3 as ->. reflexivity.
    + assert (E3 : SNext c3 = SNext (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)))
        by (rewrite <- Hs'; exact Hs2).
      injection E3 as ->. exfalso. apply Hnb'. apply HP. exact Hb2.
Qed.

Definition Kk : Kernel Lsplit Rk :=
  mkKernel Lsplit Rk bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (pre_bit (d_main d))) (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt); (false, Ends 1 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 2%nat /\ sc_bit c = a)                  (* γ reads the decided bit *)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => sc_bit c = g)
    (fun _ u c => u = mkSeg tt [] /\ sc_pc c = 2%nat)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rk d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kk_obligations : Obligations Esplit Osplit Wtoy Lsplit Rk Kk.
Proof.
  constructor.
  - exact split_fuel.
  - exact k_ai7.
  - exact k_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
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
  - intros B a c [Hpc _] _. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. destruct (k_body_at d fs bl bc E) as [Hs2 Hb2].
    exists (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)). split.
    + eapply until_more; [exact I|reflexivity|apply k_line0_not_body|].
      apply until_one; [exact I|exact Hs2|exact Hb2].
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply k_hist|]. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kk_design : DesignRequirements13 Wtoy Lsplit Rk Kk.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ [Hocc _] i arg Hn. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma kk_pinned : Pinned Wtoy Lsplit Rk Kk.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. rewrite (k_until _ d fs c bl bc E (fun _ => iff_refl _) H).
  destruct (k_body_at d fs bl bc E) as [Hs2 Hb2].
  eapply until_more; [apply k_line0_not_body|reflexivity|apply k_line0_not_body|].
  apply until_one; [apply k_line0_not_body|exact Hs2|exact Hb2].
Qed.

Lemma kk_decides : decide_doc Lsplit Rk Kk d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma k_twinD : forall lg c c', twinD13 Lsplit Rk lg c c' <-> bit_twin c c' /\ sc_pc c = 1%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|pc]]; [discriminate|reflexivity|discriminate].
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply k_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem k_admissible : forall lg,
  ObsAdmissible13 Wtoy Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (k_height c c1 Hs). Qed.

(* d0's preamble decision return on its confirming pass, and its twinD13 *)
Definition k1 : SC := mkSC 1 true 0 0 x0.
Definition k1b : SC := mkSC 1 false 0 0 x0.

Theorem k_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lsplit Rk lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Lsplit Rk lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lsplit Rk lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lsplit Rk lg k_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lsplit Rk lg (start Rk (pass_io Wtoy d0 [])) k1)
    by (apply rt_step; left; reflexivity).
  assert (Ht : twinD13 Lsplit Rk lg k1 k1b) by (apply k_twinD; split; [repeat split|reflexivity]).
  assert (G1 : GradedIn Esplit Osplit Wtoy Rk d0 RConfirm k1 VCompiles None).
  { exists 0, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  assert (G2 : GradedIn Esplit Osplit Wtoy Rk d0 RConfirm k1b (VFails 1 true) None).
  { exists 1, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  split.
  - exists RConfirm, [], k1, k1b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], k1, k1b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

Theorem k_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) d0.
Proof.
  intros lg. apply kill_iff_decision_split13. split; [exact (k_admissible lg)|].
  split; [|exact (proj1 (k_split lg))].
  exists Kk. split; [exact kk_obligations|]. split; [exact kk_design|].
  split; [exact kk_pinned|]. rewrite kk_decides. reflexivity.
Qed.

(* THE WEAKENING: Kk meets every conjunct of the Treatment13 but DecAfterBody13, which it breaks, and
   decides d0. *)
Theorem k_weak_rest : forall lg,
  Obligations Esplit Osplit Wtoy Lsplit Rk Kk /\ DesignRequirements13 Wtoy Lsplit Rk Kk /\
  Pinned Wtoy Lsplit Rk Kk /\
  (forall a, ObsClosed13 Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) (k_gamma Kk a)) /\
  (forall B u, ObsClosed13 Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) (k_occurs Kk B u)) /\
  (forall key cs, In (key, cs) (k_cache Kk) ->
     ObsClosed13 Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) (KeyHolds Lsplit Rk Kk key)) /\
  is_outside (decide_doc Lsplit Rk Kk d0) = false /\
  ~ DecAfterBody13 Wtoy Lsplit Rk Kk.
Proof.
  intros lg. pose proof (k_admissible lg) as Ha.
  split; [exact kk_obligations|]. split; [exact kk_design|]. split; [exact kk_pinned|].
  split.
  { intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit Rk lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (k_twinD lg c c') Ht) as [(H1 & _) Hpc]. rewrite H1 in Hpc.
    cbn. split; intros [Hp _]; congruence. }
  split.
  { intros B u. apply (obs_closed_of_twinD13 Wtoy Lsplit Rk lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (k_twinD lg c c') Ht) as [(H1 & _) Hpc]. rewrite H1 in Hpc.
    cbn. split; intros [_ Hp]; congruence. }
  split; [intros key cs _ c c' _ _ _ _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [rewrite kk_decides; reflexivity|].
  intros Hd. destruct (k_body_at d0 (io_fs (w_doc_io Wtoy d0)) 1 17 pos_d0) as [Hs2 Hb2].
  assert (Hu : Until Rk (k_body_start Kk d0 tt) (fun _ => True)
                 (start Rk (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))
                 (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))) 1 17
                       (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))).
  { eapply until_more; [exact I|reflexivity|apply k_line0_not_body|].
    apply until_one; [exact I|exact Hs2|exact Hb2]. }
  pose proof (Hd d0 d0 tt tt _ true _ eq_refl I eq_refl Hu) as Hu'.
  inversion Hu' as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb Hu2]; subst; rewrite k_step0 in Hs.
  - congruence.
  - injection Hs as <-.
    inversion Hu2 as [c2 c3 Hq _ _ | c2 c3 c4 Hq _ _ _]; subst; apply Hq; exists DLine; reflexivity.
Qed.

(* So without DecAfterBody13 pass_meaning13 is false for Kk: a pdfTeX_L run of d0's protocol (the
   other preamble decision) fails where Kk says KReady. *)
Theorem k_meaning_fails : forall lg, ~ pass_meaning13_stmt Osplit Wtoy Lsplit Rk lg Kk d0.
Proof.
  intros lg Hm. destruct (Hm ltac:(rewrite kk_decides; reflexivity)) as [_ [_ Hu]].
  destruct (split_runs13 Esplit Osplit Wtoy Lsplit Rk lg k_ai7 d0 (proj1 (k_split lg)))
    as (v & e & v' & e' & Hl1 & Hl2 & Hne).
  exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.
