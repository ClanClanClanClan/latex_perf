(* AI-0c part 1, version 25 (version 24's but for this header; version 24 was version 23's but for its header; version 23 was version 22's but for its header and two comments, the PASS meaning's, which say
   "every legal layout that has an outcome", review 22's R22P-2; version 22 was version 21's, version 21 version
   20's, version 20 version 19's, and version 19 version 18's, but for their headers). Version 18, part 2 (review 17, R17C-1 = R17K-1 =
   R17P-5): a treatment that decides d runs every pass of every pdfTeX_L protocol run of d (lkernel_loop,
   lkpass_of_lruns, kpass_of_lruns), so no_pass_of_dstuck is stated over every such pass (LRunsAs) and every
   pdfTeX_L-reached call, not d's first pass alone (version 17's form, through decided_kpass, is its case RLoop
   0). Version 17 (review 16, R16K-1, R16P-1): NoCapOut reads the split pass alone, so version 16's
   laterpass_pass, looprel_laterpass and loopafter_laterpass are dropped with LaterPass and nocap_graded is
   restated for the confirming role (nocap_graded_confirm); the PASS's dstuck member condition: no_pass_of_dstuck
   (through decided_kpass), and ltwins_halt_mono carries LTwinsHalt's dstuck conjunct under ChosenSub's second
   half. Version 16 (review 15, R15K-1; review 16, R16S-1): the capacity conjunct's lemmas, before split_runs
   (caperro_none, nl_subst_length, caperr_length, caperro_short, nocap_of_obs); split_runs, decision_split_of_v
   and kill_needs_two_outcomes carry the new conjunct. Version 15, part 2: THE MONOTONICITY under
   ChosenSub (§Mono, at the end): LegalChosen's pdfTeX_L runs, passes and protocol runs are LegalAll's,
   so the PASS meaning, a Treatment, LTwinsHalt and the nine ObsAdmissible fields that bound nothing
   from above carry down, the splits and KILLs up. Nothing admitted, no Obligation added.
   Version 14, part 2a (review 13, R13P-1, R13T-2; NOTE.md §1.7; brief §2): DECISION
   CALLS. The version 14 block at the end: call_trace (the fold's first item at every decision
   call, SegEnd listing DecCall), call_no_frames, fold_select and res_branch_cover (what the fold
   does with a case's branches), call_case (the case at a call covers every doutD outcome:
   CallsCovered), THE L-RUN LEMMA lmain by induction on the jumps from calls (LPath over doutD,
   lpath_reroot with DecAfterBody at calls, a run ending at R's halt or at a DHalt), lpass_exact,
   lloop_sound, dec_fold_state at calls, graded_out_lprotocol (an outcome of a reached call grades
   a pdfTeX_L protocol run, a DHalt through the pass ending there), split_runs,
   graded_out_functional, THE PASS MEANING THEOREM pass_meaning and kill_of_decision_split at
   both strengths and both legalities (with ai0c_pass_meaning, kill_iff_decision_split,
   kill_v_iff_decision_split, kill_v_killL, pass_kill_exclusiveL, kill_needs_two_outcomes,
   no_split_of_decided, no_pass_of_split, pass_excludes_kill), admissibility under the jump
   (inv_lreach, inv_determinedL, lreached_admissible, keepsD_admissible), the CatConflict
   premise unsatisfiable for twins and for a call and its return (catD_conflict_unsat,
   catCall_conflict_unsat and their \endlinechar forms), call_segend (the segment from a call
   ends at a decision return, call or page builder entry), and the nocall_* lemmas for toys
   with no decision. No Obligation added; pass_meaning uses neither ObsClosed nor same_obs's
   bounds (measured, NOTE.md §6). Version 13's block is kept above under *13 names (the version
   13 records, AI0c.v §10d); kill_never_under_eqL has no version 14 form (a split between a
   return and a halt needs no twin). Nothing admitted.
   Version 14, part 1 (review 13, R13K-1; NOTE.md §1.7; brief §1): the BRANCHING
   class. main over the fold's worklist (every item, at every configuration it describes, ends
   as the fold's result says; a branching case's run follows one branch, a continuing branch's
   item is in the next worklist and an end branch's alternative stays among the leaves:
   br_items_in, br_leaves_in, acc_incl), main_trace_at, main_trace and dec_trace (at c_s the
   fold's first item), fold_no_frames, kpass_exact_gen, and lmain, lpass_exact and
   dec_fold_state on the worklist, so pass_meaning, kill_of_decision_split and the rest, with
   no Obligation added; decider_exact, retry_sound, kernel_loop, kernel_role and
   decided_kpass_next unchanged. Version 13's ends are the one-branch cases (sound_one_branch,
   res_one_branch, res_one_alt, res_one_alt_gen through fold_leaves_one_alt), and on a kernel
   whose cases hold no Branches the fold from one item is version 13's fold (fold_one_path,
   kpass_one_path, decide_one_path, over fold13 and res13). Nothing admitted.
   Version 13 (review 12; NOTE.md §1.7, §2). Part 2a (R12C-1 = R12W-1, R12W-2..6):
   THE PASS MEANING THEOREM pass_meaning (every treatment, every admissible (Inv, same_obs),
   every legality: every pdfTeX_L run of a decided document's protocol has the treatment's
   graded outcome, and all have one; ai0c_pass_meaning, pass_meaning_all, _chosen), proved by
   induction on the jumps (LPath, lpath_reroot, lmain, lpass_exact, lloop_sound) from the forced
   folds at decision returns (main_trace_at, dec_trace, dec_no_frames, dec_fold_state); the KILL
   route kill_of_decision_split with no Obligation added (split_runs, kill_iff_decision_split,
   kill_v_iff_decision_split, kill_v_killL, both legalities' instances); ObsAdmissible under
   pdfTeX_L satisfiable (lreached_admissible, keepsD_admissible), Inv determined
   (inv_determinedL), review 11's premise unsatisfiable (catD_conflict_unsat,
   endlineD_conflict_unsat), and BodySplit and PageSplit retired (same_obs_off_dec,
   page_split_needs_dec, body_split_needs_dec). Part 1 (R12K-1, R12K-2): the ALTERNATIVE-OUTCOME
   class. main and main_trace for every pass the fold ends, a set of alternatives included
   (EndsAs: one of its ends holds); kpass_exact's third conjunct; the loop's decision is agree
   over every end's continuation (loop_dec_S, over_alts_iff: decided iff every alternative
   decides the same (verdict, cause)); cont_uniform, retry_uniform, retry_sound, decider_exact,
   kernel_loop, kernel_role and decided_kpass_next re-proved on the decision, with no Obligation
   added; version 12's ends are the one-alternative cases (loop_one_alt, sound_one_alt,
   res_one_alt); part 1's KILL (now ai0c_kill12_stmt) has its last conjunct as a theorem of
   the others (kill_of_splits, kill_iff_split; kill_v12), with its verdict-only strength
   (body_split_of_v, page_split_of_v, kill_v_of_splits, kill_v_iff_split, kill_v_kill).
   Part 2b (the sentinels): obs_closed_of_twinD (under the bounds ObsClosed asks only closure
   along twinD), no_split_of_decided and no_pass_of_split, pass_excludes_kill (a PASS member
   under one pair is a KILL under NO pair: the KILL's split names no observer equivalence, and
   pass_meaning uses no upper bound), outside_if_first_rc_differs and
   outside_if_first_triple_differs (version 12's and 11's kernel classes as premises: a
   treatment whose first pass ends with one end is Outside where two pdfTeX_L runs of it end
   differently), and the helpers looppass_l, runsas_l, first_lpass_exact,
   dec_segments_of_closed, lreach_invariant, lreached_step, lreached_jump. Nothing admitted.
   Version 12 (review 11, R11F-1, R11F-2, R11X-1): main and main_trace for PEnded and PEndedRc
   passes; cont_uniform, retry_uniform, kernel_loop and kernel_role; looprel_after; the graded
   outcome unique and the protocol's (graded_functional, graded_from_start, graded_protocol);
   the splits graded (treatment_outside_if_split, kill_of_split,
   treatment_outside_if_page_split, kill_of_page_split, now about the *12 statements); the
   bounds over twinK (inv_determined, eq_not_admissible, reached_not_admissible,
   kill_needs_twin), keeps_chain, keeps_admissible, cat_conflict_unsat and
   endline_conflict_unsat, and admissible_of_keeps and admissible_of_so for the toys.
   The whole file (version 11's list, its splits GRADED since version 12): the PROOF that
   §10's theorems follow from the Obligations, for EVERY Engine, Observation, World, Layout,
   Resumable and Kernel; that the world premises give the per-document ones; what closure
   under the observer equivalence does to a treatment's verdict, and that the KILL fires
   where the body-start class is split over twins of part (3)'s invariant whose graded
   outcomes differ (review 5, R5M-1, R5M-5; review 6, R6C-2, R6M-2, R6M-3, F6-3, A6-1); that
   PASS and KILL, graded under one (Inv, same_obs), exclude each other, and that under
   equality the KILL never fires (review 6, R6C-3, R6M-4); that on a PASS member, whose
   twins halt, the closure is unrestricted (closed_on_member, pass_closed_on_members), and
   that the restriction to halting twins only adds treatments (obs_closed_weaker) (review
   7, R7C-1); that equality, and Inv := Reached, are not admissible wherever AI-7's twin
   relation relates a reached configuration to another, resp. an unreached, one
   (eq_not_admissible, reached_not_admissible; review 7, R7F-2); that with ObsAdmissible's
   two upper bounds (version 9; review 8, R8F-2) Inv is determined by AI-7's twin relation
   (inv_determined) and no KILL holds where that relation is contained in equality,
   whatever Inv and same_obs (kill_needs_twin; review 8's kill_never_under_upper); that a
   kernel that decides a document runs its second pass from the files its first pass
   writes, so the every-pass clauses of ReachesBody and TwinsHalt bind there
   (decided_kpass_next; review 8, R8F-4); that every PASS member reaches its body start
   on its first pass and on every pass KPass describes, written out
   (pass_members_reach_body; review 8, R8C-2); that the fold passes every page builder entry
   after its start at one of its own boundaries, with γ there and its own value from there
   (main_trace, version 11), so that a treatment is Outside, and the KILL fires, wherever ONE
   page builder entry after the body start is split (treatment_outside_if_page_split,
   kill_of_page_split; review 10, R10F-3), which needs page_segments_stmt's second conjunct
   (no hole open at an entry); that PASS and KILL speak only of documents
   the model decides; and that the relational protocol loop agrees with the functional
   one for every deterministic pass.

   Provenance: review 3's composition lens proved version 3's theorems
   (~/.cache/lp-ai0c/review3/composition/r2/Compose.v, 594 lines, audited against the
   byte-identical version 3); review 3's F4 refuter proved the loop agreement
   (refute-f4-x/agree/Agree.v). This file ports both: the stack invariant counts heights
   (lev_coherent_stmt), on reachable configurations, and a hole is the j-th push of its
   argument's tokens (SoundRes Hole). Review 5's meaning lens proved the first form of
   treatment_outside_if_split (review5/meaning/att5/LateBody.v); it is restated here for
   the pinned body start and, since version 7, for twins in part (3)'s invariant: the run
   lemmas of parts B and C hold on any set G closed under step with coherent heights
   (Section Compose's G), instantiated with one job's reached configurations for
   kpass_exact and with Inv for the treatment theorems. Review 6's meaning lens proved
   kill_never_under_eq first (review6/meaning/S/.../R6MEq.v).

   Part A: run lemmas.  Part B: the stack's height.  Part C: the fold invariant and
   kpass_exact_stmt.  Part D: the protocol layer, the corollaries, and treatments.
   Part E: the loop agreement and the toys' unique verdicts.

   What the proof uses, and so what an Obligation must say, is visible below; what it
   discards ([_] patterns) is what NOTE.md §1 calls admission. *)
From Coq Require Import ZArith List Bool Lia Relation_Operators.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c.
Import ListNotations.

Section Compose.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (K : Kernel L R).

(* ------------------------------------------------------------------ A. runs *)

(* Clear P a b: b is reached from a in >= 0 steps, and P holds at every configuration
   after a up to and including b. *)
Inductive Clear (P : conf R -> Prop) : conf R -> conf R -> Prop :=
| cl_refl : forall c, Clear P c c
| cl_step : forall c c1 c', step R c = SNext c1 -> P c1 -> Clear P c1 c' -> Clear P c c'.

Lemma clear_mono (P P' : conf R -> Prop) : (forall x, P x -> P' x) ->
  forall a b, Clear P a b -> Clear P' a b.
Proof. intros H a b Hc; induction Hc; [constructor|econstructor; eauto]. Qed.

Lemma clear_trans (P : conf R -> Prop) : forall a b c, Clear P a b -> Clear P b c -> Clear P a c.
Proof. intros a b c H1; induction H1; intros H2; [assumption|econstructor; eauto]. Qed.

Lemma clear_snoc (P : conf R -> Prop) : forall a x y,
  Clear P a x -> step R x = SNext y -> P y -> Clear P a y.
Proof. intros a x y H Hs Hp. eapply clear_trans; [exact H|]. econstructor; eauto. constructor. Qed.

Lemma clear_until (P : conf R -> Prop) : forall a x y, Clear (fun z => ~ P z) a x ->
  step R x = SNext y -> P y -> Until R P (fun _ => True) a y.
Proof.
  intros a x y H; induction H as [c|c c1 c' Hs Hp Hc IH]; intros Hsy Hpy.
  - eapply until_one; eauto.
  - eapply until_more; eauto.
Qed.

Lemma until_inv (P Q : conf R -> Prop) : forall a b, Until R P Q a b ->
  Q a /\ exists x, Clear (fun z => ~ P z /\ Q z) a x /\ step R x = SNext b /\ P b.
Proof.
  intros a b H; induction H as [c c1 Hq Hs Hp | c c1 c' Hq Hs Hnp Hu IH].
  - split; [assumption|]. exists c. split; [constructor|auto].
  - split; [assumption|]. destruct IH as [Hq1 [x [Hx [Hsx Hpb]]]].
    exists x. split; [econstructor; eauto|auto].
Qed.

(* Version 4's NthAfter: Q holds strictly between the two configurations. *)
Lemma nth_inv (P Q : conf R -> Prop) : forall n a b, NthAfter R P Q n a b ->
  exists x, Clear Q a x /\ step R x = SNext b.
Proof.
  intros n a b H;
    induction H as [c c1 Hs Hp | n c c1 c' Hs Hnp Hq Hn IH | n c c1 c' Hs Hp Hq Hn IH].
  - exists c. split; [constructor|assumption].
  - destruct IH as [x [Hx Hsx]]. exists x. split; [econstructor; eauto|assumption].
  - destruct IH as [x [Hx Hsx]]. exists x. split; [econstructor; eauto|assumption].
Qed.

Lemma hb_weaken (P Q : conf R -> Prop) : forall c code st, HaltsBefore R P Q c code st ->
  HaltsBefore R (fun _ => False) (fun _ => True) c code st.
Proof.
  intros c code st H; induction H.
  - eapply hb_now; [exact I|eassumption].
  - eapply hb_more; [exact I|eassumption|intros []|assumption].
Qed.

Lemma clear_halts (P : conf R -> Prop) : forall a b code st, Clear P a b ->
  HaltsBefore R (fun _ => False) (fun _ => True) b code st ->
  HaltsBefore R (fun _ => False) (fun _ => True) a code st.
Proof.
  intros a b code st H; induction H; intros Hb; [assumption|].
  eapply hb_more; [exact I|eassumption|intros []|auto].
Qed.

Lemma step_halts (P : conf R -> Prop) : forall a x b code st, Clear P a x -> step R x = SNext b ->
  HaltsBefore R (fun _ => False) (fun _ => True) b code st ->
  HaltsBefore R (fun _ => False) (fun _ => True) a code st.
Proof.
  intros a x b code st Hc Hs Hb. eapply clear_halts; [exact Hc|].
  eapply hb_more; [exact I|exact Hs|intros []|exact Hb].
Qed.

Lemma reach_trans : forall a b c, Reach R a b -> Reach R b c -> Reach R a c.
Proof. intros a b c H1; induction H1; intros H2; [assumption|econstructor; eauto]. Qed.

Lemma reach_snoc : forall a x y, Reach R a x -> step R x = SNext y -> Reach R a y.
Proof. intros a x y H Hs. eapply reach_trans; [exact H|]. econstructor; [exact Hs|constructor]. Qed.

Lemma clear_reach (P : conf R -> Prop) : forall a b, Clear P a b -> Reach R a b.
Proof. intros a b H; induction H; [constructor|econstructor; eauto]. Qed.

Lemma until_reach (P Q : conf R -> Prop) : forall a b, Until R P Q a b -> Reach R a b.
Proof.
  intros a b H. destruct (until_inv _ _ _ _ H) as [_ [x [Hx [Hs _]]]].
  eapply reach_snoc; [eapply clear_reach; exact Hx|exact Hs].
Qed.

(* Version 11 (review 10, R10F-3), for main_trace: step is a function, so a configuration
   reached from a, one step past a's start, either lies on a known stretch from a to b (and
   so meets that stretch's condition) or is reached from b. *)
Lemma reach_last : forall a b, Reach R a b -> a = b \/ exists x, Reach R a x /\ step R x = SNext b.
Proof.
  intros a b H. induction H as [c|c c1 c' Hs Hr IH]; [left; reflexivity|right].
  destruct IH as [<-|[x [Hx Hsx]]].
  - exists c. split; [constructor|exact Hs].
  - exists x. split; [econstructor; eassumption|exact Hsx].
Qed.

Lemma strict_split (P : conf R -> Prop) : forall a x b, Clear P a x -> step R x = SNext b ->
  forall y z, Reach R a y -> step R y = SNext z -> P z \/ Reach R b z.
Proof.
  intros a x b H. induction H as [c|c c1 c' Hs Hp Hc IH]; intros Hsb y z Hy Hsz.
  - right. destruct Hy as [c0|c0 c2 c3 Hs0 Hr].
    + rewrite Hsb in Hsz. injection Hsz as <-. constructor.
    + rewrite Hsb in Hs0. injection Hs0 as <-. eapply reach_snoc; eassumption.
  - destruct Hy as [c0|c0 c2 c3 Hs0 Hr].
    + left. rewrite Hs in Hsz. injection Hsz as <-. exact Hp.
    + rewrite Hs in Hs0. injection Hs0 as <-. exact (IH Hsb _ _ Hr Hsz).
Qed.

(* A run that halts before P meets no P after its start. *)
Lemma hb_strict (P Q : conf R -> Prop) : forall c code st, HaltsBefore R P Q c code st ->
  forall x y, Reach R c x -> step R x = SNext y -> ~ P y.
Proof.
  intros c code st H. induction H as [c code st _ Hs | c c1 code st _ Hs Hnp _ IH];
    intros x y Hx Hsy.
  - destruct Hx as [c0|c0 c2 c3 Hs0 _]; congruence.
  - destruct Hx as [c0|c0 c2 c3 Hs0 Hr].
    + rewrite Hs in Hsy. injection Hsy as <-. exact Hnp.
    + rewrite Hs in Hs0. injection Hs0 as <-. exact (IH _ _ Hr Hsy).
Qed.

(* ------------------------------------------------------- B. the stack's height *)

(* The run lemmas below hold on any set G of configurations that step keeps and on whose
   steps the stack's height is coherent (HeightStep): the configurations one job reaches
   (kpass_exact: G := Reach R (start R x0), closed by reach_snoc, coherent by ob_lev), or
   part (3)'s invariant (the treatment theorems: G := Inv, by ObsAdmissible). Version 6
   fixed G to one job's reached configurations, so a twin no run reaches had no run
   lemmas (review 6, R6C-2, A6-1). Every theorem exported from this section has its full
   type in Check.v, which is what catches a section hypothesis that is too strong. *)
Variable G : conf R -> Prop.
Hypothesis G_step : forall c c1, G c -> step R c = SNext c1 -> G c1.
Hypothesis G_height : forall c c1, G c -> step R c = SNext c1 -> HeightStep L R c c1.

Lemma g_clear (P : conf R -> Prop) : forall a b, G a -> Clear P a b -> G b.
Proof.
  intros a b Ha H. revert Ha.
  induction H as [c|c c1 c' Hs Hp Hc IH]; intros Ha; [exact Ha|]. exact (IH (G_step _ _ Ha Hs)).
Qed.

Lemma g_until (P Q : conf R -> Prop) : forall a b, G a -> Until R P Q a b -> G b.
Proof.
  intros a b Ha H. destruct (until_inv _ _ _ _ H) as [_ [x [Hx [Hs _]]]].
  exact (G_step _ _ (g_clear _ _ _ Ha Hx) Hs).
Qed.

(* At x the stack has a level at depth d (more than d levels). *)
Definition HAt (d : nat) (x : conf R) : Prop :=
  exists lvs, l_stack L (store R x) = Some lvs /\ (d < length lvs)%nat.

Lemma hat_step : forall d x y,
  G x -> HAt d x -> step R x = SNext y -> ~ HoleEnd R d y -> HAt d y.
Proof.
  intros d x y Hr [lvs [Hl Hlt]] Hstep Hnh.
  destruct (G_height x y Hr Hstep) as [lvs0 [lvs1 [Hl0 [Hl1 Hm]]]].
  rewrite Hl in Hl0; inversion Hl0; subst lvs0; clear Hl0.
  exists lvs1. split; [exact Hl1|].
  destruct (lev R y) as [[lv dp|lv dp]|] eqn:Hev.
  - destruct Hm as [Ha Hb]. lia.
  - destruct Hm as [Ha Hb].
    destruct (Nat.eq_dec d dp) as [->|Hne].
    + exfalso. apply Hnh. exists lv. exact Hev.
    + lia.
  - lia.
Qed.

Lemma hat_push : forall x y lv d,
  G x -> step R x = SNext y -> lev R y = Some (EvPush lv d) ->
  HAt d y /\ exists lvs, l_stack L (store R x) = Some lvs /\ length lvs = d.
Proof.
  intros x y lv d Hr Hs Hev.
  destruct (G_height x y Hr Hs) as [lvs [lvs1 [Hl0 [Hl1 Hm]]]]. rewrite Hev in Hm.
  destruct Hm as [Hlen Hlen1]. split.
  - exists lvs1. split; [exact Hl1|lia].
  - exists lvs. split; assumption.
Qed.

Lemma hat_clear : forall d a b,
  G a -> HAt d a -> Clear (fun z => ~ HoleEnd R d z) a b -> HAt d b.
Proof.
  intros d a b Hr Ha H. revert Hr Ha.
  induction H as [c|c c1 c' Hs Hp Hc IH]; intros Hr Ha; [assumption|].
  apply IH; [exact (G_step _ _ Hr Hs)|]. eapply hat_step; eauto.
Qed.

Lemma hat_len : forall d x lvs, HAt d x -> l_stack L (store R x) = Some lvs ->
  (d < length lvs)%nat.
Proof. intros d x lvs [lvs' [Hl Hlt]] Hl'. rewrite Hl in Hl'. inversion Hl'; subst. exact Hlt. Qed.

Lemma holeend_uniq : forall d1 d2 c, HoleEnd R d1 c -> HoleEnd R d2 c -> d1 = d2.
Proof. intros d1 d2 c [l1 H1] [l2 H2]. rewrite H1 in H2. inversion H2. reflexivity. Qed.

Lemma push_not_holeend : forall c lv d d', lev R c = Some (EvPush lv d) -> ~ HoleEnd R d' c.
Proof. intros c lv d d' H [l H']. rewrite H in H'. discriminate. Qed.

(* ------------------------------------------------------- C. the fold invariant *)

Definition FrameAt (d : nat) (k : kA K -> Res (kWr K) (kA K)) (below : list nat)
    (c_h : conf R) : Prop :=
  exists lv B0 u c0,
    lev R c_h = Some (EvPush lv d) /\
    HAt d c_h /\ G c_h /\
    Forall (fun d' => (d' < d)%nat) below /\
    (forall c_after, Until R (HoleEnd R d) (fun _ => True) c_h c_after ->
       forall a_after, k_gamma K a_after c_after ->
         SoundRes O L R K (SegEnd L R K below B0 u c0) u a_after c_after (k a_after)).

Fixpoint FramesIncl (fr : list (Frame L R K)) (c : conf R) : Prop :=
  match fr with
  | [] => True
  | (d, k) :: fr' =>
      (exists c_h, FrameAt d k (map fst fr') c_h /\ Clear (fun z => ~ HoleEnd R d z) c_h c) /\
      FramesIncl fr' c
  end.

Fixpoint FramesExcl (fr : list (Frame L R K)) (c : conf R) : Prop :=
  match fr with
  | [] => True
  | (d, k) :: fr' =>
      (exists c_h, FrameAt d k (map fst fr') c_h /\
         (c_h = c \/ exists x, Clear (fun z => ~ HoleEnd R d z) c_h x /\ step R x = SNext c)) /\
      FramesExcl fr' c
  end.

Lemma excl_to_incl : forall fr c, FramesExcl fr c ->
  (forall d, In d (map fst fr) -> ~ HoleEnd R d c) -> FramesIncl fr c.
Proof.
  induction fr as [|[d k] fr IH]; intros c Hx Hn; [exact I|].
  destruct Hx as [[c_h [Hat Hcl]] Hx']. split.
  - exists c_h. split; [exact Hat|]. destruct Hcl as [<-|[x [Hx Hs]]]; [constructor|].
    eapply clear_snoc; [exact Hx|exact Hs|]. apply Hn. left; reflexivity.
  - apply IH; [exact Hx'|]. intros d0 Hin. apply Hn. right; exact Hin.
Qed.

Lemma incl_extend : forall fr c x, FramesIncl fr c ->
  Clear (fun z => forall d, In d (map fst fr) -> ~ HoleEnd R d z) c x -> FramesIncl fr x.
Proof.
  induction fr as [|[d k] fr IH]; intros c x Hi Hc; [exact I|].
  destruct Hi as [[c_h [Hat Hcl]] Hi']. split.
  - exists c_h. split; [exact Hat|]. eapply clear_trans; [exact Hcl|].
    eapply clear_mono; [|exact Hc]. intros z Hz. apply Hz. left; reflexivity.
  - eapply IH; [exact Hi'|]. eapply clear_mono; [|exact Hc].
    intros z Hz d0 Hin. apply Hz. right; exact Hin.
Qed.

Lemma incl_snoc_excl : forall fr x c, FramesIncl fr x -> step R x = SNext c -> FramesExcl fr c.
Proof.
  induction fr as [|[d k] fr IH]; intros x c Hi Hs; [exact I|].
  destruct Hi as [[c_h [Hat Hcl]] Hi']. split.
  - exists c_h. split; [exact Hat|]. right. exists x. split; assumption.
  - eapply IH; eassumption.
Qed.

Lemma incl_depths : forall fr x lvs, FramesIncl fr x ->
  l_stack L (store R x) = Some lvs -> Forall (fun d => (d < length lvs)%nat) (map fst fr).
Proof.
  induction fr as [|[d k] fr IH]; intros x lvs Hi Hl; [constructor|].
  destruct Hi as [[c_h [Hat Hcl]] Hi']. constructor.
  - destruct Hat as [lv [B0 [u [c0 [_ [Hh [Hr _]]]]]]].
    eapply hat_len; [|exact Hl]. eapply hat_clear; eassumption.
  - eapply IH; eassumption.
Qed.

Lemma segend_open : forall opens B0 u c0 z d,
  ~ SegEnd L R K opens B0 u c0 z -> In d opens -> ~ HoleEnd R d z.
Proof. intros opens B0 u c0 z d Hn Hin Hh. apply Hn. right; right; left. exists d. split; assumption. Qed.

Lemma segend_atb : segend_boundary_stmt L R K -> forall opens B0 u c0 z,
  SegEnd L R K opens B0 u c0 z -> AtBoundary L R z.
Proof.
  intros Hsb opens B0 u c0 z [Hs|[Hp|[[d [_ [lv Hh]]]|Hd]]].
  - eapply Hsb; eassumption.
  - right; right; right; left. exists true. exact Hp.
  - right; right; left. eexists; exact Hh.
  - right; right; right; right. exact Hd.
Qed.

Lemma lev_atb : forall c e, lev R c = Some e -> AtBoundary L R c.
Proof. intros c e H. right; right; left. exists e; exact H. Qed.

Lemma nat_list_eqb_eq : forall xs ys, nat_list_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H. destruct H as [H1 H2]. apply Nat.eqb_eq in H1. subst.
  f_equal. apply IH; exact H2.
Qed.

Lemma lookup_some : forall sk a cs, lookup L R K sk a = Some cs ->
  exists key, In (key, cs) (k_cache K) /\ k_sk_eqb K (key_kind key) sk = true /\
              k_key_agrees K a key = true.
Proof.
  intros sk a cs H. unfold lookup in H.
  destruct (find _ (k_cache K)) as [[key cs']|] eqn:Hf; [|discriminate].
  inversion H; subst cs'. apply find_some in Hf. destruct Hf as [Hin Hb].
  apply andb_true_iff in Hb. destruct Hb as [H1 H2]. exists key. auto.
Qed.

Lemma select_firstcase : guard_sound_stmt L R K -> forall a u cs r B c,
  select L R K a u cs = SelOk _ r -> k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
  FirstCase L R K c u cs r.
Proof.
  intros Hgs a u cs r B c. induction cs as [|[g r0] cs IH]; intros Hs Hg Hb Ho; simpl in Hs;
    [discriminate|].
  destruct (k_geval K g a u) as [[|]|] eqn:Hge; try discriminate.
  - inversion Hs; subst r0. exists [], g, cs. split; [reflexivity|]. split; [|constructor].
    apply (Hgs g a u true B Hge c Hg Hb Ho). reflexivity.
  - destruct (IH Hs Hg Hb Ho) as [pre [g' [post [-> [Hm Hf]]]]].
    exists ((g, r0) :: pre), g', post. split; [reflexivity|]. split; [exact Hm|].
    constructor; [|exact Hf]. simpl. intros Hm'.
    pose proof (proj1 (Hgs g a u false B Hge c Hg Hb Ho) Hm'). discriminate.
Qed.

Variable Hob : Obligations E O W L R K.

(* Version 12 (review 11, R11F-1): what a pass the fold ends says of the halt that ends the
   run: the exact (rc, pdf, err) where it is PEnded, whether rc is 0 where it is PEndedRc,
   and the files in γ either way. Version 13 (review 12, R12K-1): ONE OF its ends holds
   (AltHolds), the one end of a PEnded or PEndedRc pass, one alternative of a PEndedAlt
   pass; an Outside pass has none. *)
Definition EndsAs (r : PassRes (kF K)) (rc : Z) (pdf : bool) (err : option ErrInfo)
    (fs : fsnap) : Prop :=
  exists al, In al (alts_of r) /\ AltHolds L R K al rc pdf err fs.

Definition Goal (r : PassRes (kF K)) (c : conf R) : Prop :=
  exists rc st, HaltsBefore R (fun _ => False) (fun _ => True) c rc st /\
    EndsAs r rc (ob_pdf O st) (ob_err O st) (ob_files O st).

Ltac outside Hno := match goal with H : POutside ?w = _ |- _ => exfalso; exact (Hno w (eq_sym H)) end.

(* Version 14 (review 13, R13K-1; brief §1): the worklist fold. Its leaves' ends are its
   result's (alts_of_leaves); with no item left it ends with them, whatever its fuel
   (fold_nil); its first step reaches res on its first item or is Outside (fold_head); a leaf
   once collected stays among the result's ends (acc_incl); and a branching case's capacity
   check, items and leaves mean what Branches says (br_caps_sound, br_items_in, br_ends_in,
   br_leaves_in). *)
Lemma alts_of_leaves : forall (Fx : Type) (ls : list (PassRes Fx)),
  alts_of (pass_of_leaves ls) = concat (map alts_of ls).
Proof.
  intros Fx [|l [|l' ls]]; simpl; [reflexivity| |reflexivity]. rewrite app_nil_r. reflexivity.
Qed.

Lemma fold_nil : forall n B acc, fold L R K n B [] acc = pass_of_leaves acc.
Proof. intros [|n] B acc; reflexivity. Qed.

(* res on a branching case, unfolded one step (simpl would also unfold the branch helpers). *)
Lemma res_branches_S : forall n B wl acc fr a b bs,
  res L R K (S n) B wl acc fr a (Branches b bs) =
  if br_caps_ok L R K a (b :: bs)
  then fold L R K n B (br_items L R K fr a (b :: bs) ++ wl) (acc ++ br_leaves L R K a (b :: bs))
  else POutside WCapacity.
Proof. reflexivity. Qed.

Lemma fold_head : forall n B fr a wl acc r, (forall w, r <> POutside w) ->
  fold L R K (S n) B ((fr, a) :: wl) acc = r -> exists fr1 r1, res L R K n B wl acc fr1 a r1 = r.
Proof.
  intros n B fr a wl acc r Hno Hf. simpl in Hf.
  destruct (k_popped K a) as [d|].
  - destruct fr as [|[d' k] fr']; [outside Hno|].
    destruct (Nat.eqb d d'); [eauto|outside Hno].
  - destruct (negb (nat_list_eqb (k_open K a) (map fst fr))); [outside Hno|].
    destruct (k_cut K B a) as [u| |]; try outside Hno.
    destruct (lookup L R K (sg_kind u) a) as [cs|]; [|outside Hno].
    destruct (Nat.ltb K_cases (length cs)); [outside Hno|].
    destruct (select L R K a u cs) as [r0| |]; try outside Hno. eauto.
Qed.

Lemma acc_incl : forall B r n, (forall w, r <> POutside w) ->
  (forall wl acc, fold L R K n B wl acc = r ->
     forall l al, In l acc -> In al (alts_of l) -> In al (alts_of r)) /\
  (forall wl acc fr a r0, res L R K n B wl acc fr a r0 = r ->
     forall l al, In l acc -> In al (alts_of l) -> In al (alts_of r)).
Proof.
  intros B r n Hno. induction n as [|n IH].
  - split.
    + intros [|[fr a] wl] acc Hf l al Hl Hal.
      * rewrite fold_nil in Hf. subst r. rewrite alts_of_leaves. apply in_concat.
        exists (alts_of l). split; [apply in_map; exact Hl|exact Hal].
      * simpl in Hf. outside Hno.
    + intros wl acc fr a r0 Hres. simpl in Hres. outside Hno.
  - destruct IH as [IHf IHr]. split.
    + intros [|[fr a] wl] acc Hf l al Hl Hal.
      * rewrite fold_nil in Hf. subst r. rewrite alts_of_leaves. apply in_concat.
        exists (alts_of l). split; [apply in_map; exact Hl|exact Hal].
      * destruct (fold_head _ _ _ _ _ _ _ Hno Hf) as (fr1 & r1 & Hres).
        exact (IHr _ _ _ _ _ Hres l al Hl Hal).
    + intros wl acc fr a r0 Hres l al Hl Hal.
      assert (Hl' : forall ls, In l (acc ++ ls)) by (intros ls; apply in_or_app; left; exact Hl).
      destruct r0 as [w dd|rc pdf err w|rc0 w|alts|b bs|i j w_h k];
        [simpl in Hres|simpl in Hres|simpl in Hres|simpl in Hres|rewrite res_branches_S in Hres
        |simpl in Hres].
      * destruct (k_cap_ok K a (dd a)); [|outside Hno]. exact (IHf _ _ Hres l al Hl Hal).
      * exact (IHf _ _ Hres l al (Hl' _) Hal).
      * exact (IHf _ _ Hres l al (Hl' _) Hal).
      * exact (IHf _ _ Hres l al (Hl' _) Hal).
      * destruct (br_caps_ok L R K a (b :: bs)); [|outside Hno]. exact (IHf _ _ Hres l al (Hl' _) Hal).
      * exact (IHf _ _ Hres l al Hl Hal).
Qed.

Lemma br_caps_sound : forall a c bs, br_caps_ok L R K a bs = true -> k_gamma K a c ->
  Forall (BrCaps L R K a c) bs.
Proof.
  intros a c bs H Hg. induction bs as [|b bs IH]; [constructor|].
  unfold br_caps_ok in H. simpl in H. apply andb_true_iff in H. destruct H as [Hb Hbs].
  constructor; [|exact (IH Hbs)].
  destruct b as [w d|al]; simpl; [exact (ob_caps _ _ _ _ _ _ Hob a (d a) c Hb Hg)|exact I].
Qed.

Lemma br_items_in : forall fr a bs w d, In (BPost w d) bs ->
  In (fr, k_apply K a w) (br_items L R K fr a bs).
Proof.
  intros fr a bs w d. induction bs as [|b bs IH]; [intros []|].
  intros [->|Hin]; [simpl; left; reflexivity|].
  destruct b as [w' d'|al]; simpl; [right|]; exact (IH Hin).
Qed.

Lemma br_ends_in : forall (Wr A : Type) (bs : list (Branch Wr A)) al, In (BEnd al) bs ->
  In al (br_ends bs).
Proof.
  intros Wr A bs al. induction bs as [|b bs IH]; [intros []|].
  intros [->|Hin]; [simpl; left; reflexivity|].
  destruct b as [w d|al']; simpl; [|right]; exact (IH Hin).
Qed.

Lemma br_leaves_in : forall a bs al, In (BEnd al) bs ->
  exists l, In l (br_leaves L R K a bs) /\
            In (alt_map (fun w => k_files K (k_apply K a w)) al) (alts_of l).
Proof.
  intros a bs al Hin. pose proof (br_ends_in _ _ bs al Hin) as He.
  unfold br_leaves. destruct (br_ends bs) as [|al0 als] eqn:Hbe; [destruct He|].
  exists (PEndedAlt (map (alt_map (fun w => k_files K (k_apply K a w))) (al0 :: als))).
  split; [left; reflexivity|]. exact (in_map _ _ _ He).
Qed.

(* Version 14 (review 13, R13K-1; brief §1): MAIN over the worklist. Every item of the fold's
   worklist, at every configuration its frames, γ and the boundary describe, has its run end
   as the fold's result says (Goal: one of the result's ends holds); and from a res on the
   first item, so does that item at every configuration its case is sound at, and every other
   item. A branching case's run follows ONE branch (SoundRes): a continuing branch's item is
   among the next worklist's, an end branch's alternative among the leaves (acc_incl). *)
Lemma main : forall B r n, (forall w, r <> POutside w) ->
  (forall wl acc fr a c, In (fr, a) wl -> G c -> k_gamma K a c -> AtBoundary L R c ->
     FramesExcl fr c -> fold L R K n B wl acc = r -> Goal r c) /\
  (forall wl acc fr a r0, res L R K n B wl acc fr a r0 = r ->
     (forall fr1 a1 c1, In (fr1, a1) wl -> G c1 -> k_gamma K a1 c1 -> AtBoundary L R c1 ->
        FramesExcl fr1 c1 -> Goal r c1) /\
     (forall B0 u c0 c, G c -> k_gamma K a c -> FramesIncl fr c ->
        SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r0 -> Goal r c)).
Proof.
  intros B r n Hno. induction n as [|n IH].
  { split.
    - intros [|[fr0 a0] wl] acc fr a c Hin; [destruct Hin|]. intros; simpl in *; outside Hno.
    - intros wl acc fr a r0 Hres. simpl in Hres. outside Hno. }
  destruct IH as [IHf IHr]. split.
  - (* fold (S n) *)
    intros wl acc fr a c Hin Hr Hg Hb Hfr Hf.
    destruct wl as [|[fr0 a0] wl']; [destruct Hin|].
    destruct Hin as [Heq|Hin'].
    2:{ destruct (fold_head _ _ _ _ _ _ _ Hno Hf) as (fr1 & r1 & Hres).
        exact (proj1 (IHr _ _ _ _ _ Hres) fr a c Hin' Hr Hg Hb Hfr). }
    injection Heq as -> ->. simpl in Hf.
    destruct (k_popped K a) as [d|] eqn:Hp.
    + destruct fr as [|[d' k] fr']; [outside Hno|].
      destruct (Nat.eqb d d') eqn:Hdd; [|outside Hno].
      apply Nat.eqb_eq in Hdd. subst d'.
      assert (Hhe : HoleEnd R d c)
        by (apply (proj1 (ob_popped _ _ _ _ _ _ Hob a c Hg) d); exact Hp).
      simpl in Hfr. destruct Hfr as [[c_h [Hat Hcl]] Hfr'].
      destruct Hat as [lv [B0 [u [c0 [Hev [Hh [Hrh [Hlt Hcont]]]]]]]].
      destruct Hcl as [<-|[x [Hx Hsx]]].
      * exfalso. eapply push_not_holeend; eauto.
      * pose proof (clear_until _ _ _ _ Hx Hsx Hhe) as Hu.
        specialize (Hcont c Hu a Hg).
        eapply (proj2 (IHr _ _ _ _ _ Hf)); [exact Hr|exact Hg| |exact Hcont].
        apply excl_to_incl; [exact Hfr'|].
        intros d0 Hin Hhe0. pose proof (holeend_uniq _ _ _ Hhe Hhe0) as Heq. subst d0.
        rewrite Forall_forall in Hlt. specialize (Hlt d Hin). lia.
    + destruct (negb (nat_list_eqb (k_open K a) (map fst fr))) eqn:Hopen; [outside Hno|].
      apply negb_false_iff, nat_list_eqb_eq in Hopen.
      destruct (k_cut K B a) as [u| |] eqn:Hcut; try outside Hno.
      destruct (lookup L R K (sg_kind u) a) as [cs|] eqn:Hlk; [|outside Hno].
      destruct (Nat.ltb K_cases (length cs)); [outside Hno|].
      destruct (select L R K a u cs) as [r0| |] eqn:Hsel; try outside Hno.
      destruct (lookup_some _ _ _ Hlk) as [key [Hin [Hsk Hka]]].
      assert (Hocc : k_occurs K B u c).
      { pose proof (ob_cut _ _ _ _ _ _ Hob B a c Hg Hb) as Hc. rewrite Hcut in Hc. exact Hc. }
      assert (Hfc : FirstCase L R K c u cs r0)
        by (eapply select_firstcase; [exact (ob_guard _ _ _ _ _ _ Hob)|exact Hsel|exact Hg
                                      |exact Hb|exact Hocc]).
      pose proof (ob_cache _ _ _ _ _ _ Hob key cs Hin B u c a r0 Hsk
                    (ob_keys _ _ _ _ _ _ Hob a key c Hka Hg) Hg Hb Hocc Hfc) as Hsr.
      rewrite Hopen in Hsr.
      eapply (proj2 (IHr _ _ _ _ _ Hf)); [exact Hr|exact Hg| |exact Hsr].
      apply excl_to_incl; [exact Hfr|]. intros d0 Hin0 Hhe0.
      rewrite <- Hopen in Hin0.
      pose proof (proj2 (ob_popped _ _ _ _ _ _ Hob a c Hg) d0 Hin0 Hhe0) as Hp'. congruence.
  - (* res (S n) *)
    intros wl acc fr a r0 Hres. split.
    { (* every other item: the next worklist holds it *)
      intros fr1 a1 c1 Hin Hr Hg Hb Hfr.
      destruct r0 as [w dd|rc' pdf' err' w|rc0 w|alts|b bs|i j w_h k];
        [simpl in Hres|simpl in Hres|simpl in Hres|simpl in Hres|rewrite res_branches_S in Hres
        |simpl in Hres].
      - destruct (k_cap_ok K a (dd a)); [|outside Hno].
        exact (IHf _ _ fr1 a1 c1 (in_cons _ _ _ Hin) Hr Hg Hb Hfr Hres).
      - exact (IHf _ _ fr1 a1 c1 Hin Hr Hg Hb Hfr Hres).
      - exact (IHf _ _ fr1 a1 c1 Hin Hr Hg Hb Hfr Hres).
      - exact (IHf _ _ fr1 a1 c1 Hin Hr Hg Hb Hfr Hres).
      - destruct (br_caps_ok L R K a (b :: bs)); [|outside Hno].
        exact (IHf _ _ fr1 a1 c1 (in_or_app _ _ _ (or_intror Hin)) Hr Hg Hb Hfr Hres).
      - exact (IHf _ _ fr1 a1 c1 (in_cons _ _ _ Hin) Hr Hg Hb Hfr Hres). }
    intros B0 u c0 c Hr Hg Hfr Hsr.
    assert (Hleaf : forall wl1 ls l al, fold L R K n B wl1 (acc ++ ls) = r -> In l ls ->
              In al (alts_of l) -> In al (alts_of r)).
    { intros wl1 ls l al Hf Hl Hal. exact (proj1 (acc_incl B r n Hno) _ _ Hf l al
                                            (in_or_app _ _ _ (or_intror Hl)) Hal). }
    (* a continuing run: from c to the segment's end c', where the item (fr, a') is at a
       boundary in γ, its frames excluded; Post's and a continuing branch's case *)
    assert (Hcont : forall (dd : kA K -> Delta) (a' : kA K) (c' : conf R) (wl' : list (Item L R K))
                (acc' : list (PassRes (kF K))),
              Until R (SegEnd L R K (map fst fr) B0 u c0)
                (fun x => hist_ok L R x /\ caps_within R (dd a) c x) c c' ->
              k_gamma K a' c' -> In (fr, a') wl' -> fold L R K n B wl' acc' = r -> Goal r c).
    { intros dd a' c' wl' acc' Hu Hg' Hin' Hf.
      destruct (until_inv _ _ _ _ Hu) as [_ [x [Hx [Hsx Hend]]]].
      assert (Hfx : FramesIncl fr x).
      { eapply incl_extend; [exact Hfr|]. eapply clear_mono; [|exact Hx].
        intros z [Hz _] d0 Hin. eapply segend_open; eassumption. }
      destruct (IHf _ _ fr _ c' Hin' (g_until _ _ _ _ Hr Hu) Hg'
                  (segend_atb (ob_segend _ _ _ _ _ _ Hob) _ _ _ _ _ Hend)
                  (incl_snoc_excl _ _ _ Hfx Hsx) Hf) as [rc [st [Hh Hrest]]].
      exists rc, st. split; [|exact Hrest]. eapply step_halts; [exact Hx|exact Hsx|exact Hh]. }
    destruct r0 as [w dd|rc' pdf' err' w|rc0 w|alts|b bs|i j w_h k];
        [simpl in Hres|simpl in Hres|simpl in Hres|simpl in Hres|rewrite res_branches_S in Hres
        |simpl in Hres].
    + (* Post *)
      destruct (k_cap_ok K a (dd a)) eqn:Hcap; [|outside Hno].
      destruct (ob_caps _ _ _ _ _ _ Hob a (dd a) c Hcap Hg) as [Hcc Hcf].
      simpl in Hsr. destruct (Hsr Hcc Hcf) as [c' [Hu [_ [_ Hg']]]].
      exact (Hcont dd _ c' _ _ Hu Hg' (in_eq _ _) Hres).
    + (* Ends: the exact triple *)
      simpl in Hsr. destruct Hsr as [st [Hh [Hpdf [Herr Hfiles]]]].
      exists rc', st. split; [eapply hb_weaken; exact Hh|].
      exists (AExact rc' pdf' err' (k_files K (k_apply K a w))).
      split; [exact (Hleaf _ _ _ _ Hres (or_introl eq_refl) (or_introl eq_refl))|]. simpl. auto.
    + (* EndsRc: whether rc is 0, and the files *)
      simpl in Hsr. destruct Hsr as [rc [st [Hh [Hz Hfiles]]]].
      exists rc, st. split; [eapply hb_weaken; exact Hh|].
      exists (ARc rc0 (k_files K (k_apply K a w))).
      split; [exact (Hleaf _ _ _ _ Hres (or_introl eq_refl) (or_introl eq_refl))|]. simpl. auto.
    + (* EndsAlt (version 13): one alternative, with its files *)
      simpl in Hsr. destruct Hsr as [rc [st [Hh [al [Hin Hal]]]]].
      exists rc, st. split; [eapply hb_weaken; exact Hh|].
      exists (alt_map (fun w => k_files K (k_apply K a w)) al). split; [|exact Hal].
      exact (Hleaf _ _ _ _ Hres (or_introl eq_refl) (in_map _ _ _ Hin)).
    + (* Branches (version 14): the run follows one branch *)
      destruct (br_caps_ok L R K a (b :: bs)) eqn:Hcap; [|outside Hno].
      simpl in Hsr. destruct (Hsr (br_caps_sound _ _ _ Hcap Hg)) as [br [Hin Hbr]].
      destruct br as [w dd|al].
      * (* a continuing branch: its item is in the next worklist *)
        destruct Hbr as [c' [Hu [_ [_ Hg']]]].
        exact (Hcont dd _ c' _ _ Hu Hg' (in_or_app _ _ _ (or_introl (br_items_in fr a (b :: bs) w dd Hin)))
                 Hres).
      * (* an end branch: its alternative is among the leaves *)
        destruct Hbr as [rc [st [Hh Hal]]].
        exists rc, st. split; [eapply hb_weaken; exact Hh|].
        destruct (br_leaves_in a (b :: bs) al Hin) as [l [Hl Hla]].
        exists (alt_map (fun w => k_files K (k_apply K a w)) al).
        split; [exact (Hleaf _ _ _ _ Hres Hl Hla)|exact Hal].
    + (* Hole: only the push, its depth, γ there and the continuation are used *)
      simpl in Hsr.
      destruct Hsr as [arg [c_h [lv [d [_ [Hnth [Hev [Hgh Hcnt]]]]]]]].
      destruct (nth_inv _ _ _ _ _ Hnth) as [x2 [Hx2 Hs2]].
      assert (Hcx2 : Clear (fun z => ~ SegEnd L R K (map fst fr) B0 u c0 z) c x2).
      { eapply clear_mono; [|exact Hx2]. intros z [_ Hz]; exact Hz. }
      assert (Hfx2 : FramesIncl fr x2).
      { eapply incl_extend; [exact Hfr|]. eapply clear_mono; [|exact Hcx2].
        intros z Hz d0 Hin. exact (segend_open _ _ _ _ _ _ Hz Hin). }
      assert (Hr2 : G x2) by exact (g_clear _ _ _ Hr Hcx2).
      assert (Hrh : G c_h) by exact (G_step _ _ Hr2 Hs2).
      destruct (hat_push _ _ _ _ Hr2 Hs2 Hev) as [Hhh [lvs [Hlx2 Hlen]]].
      assert (Hdep : k_depth K (k_apply K a w_h) = d).
      { destruct (ob_depth _ _ _ _ _ _ Hob _ _ Hgh) as [lvs1 [Hl1 Hlen1]].
        destruct (G_height x2 c_h Hr2 Hs2) as [lvs' [lvs1' [Hl' [Hl1' Hm]]]].
        rewrite Hev in Hm. destruct Hm as [_ Hlen'].
        assert (Hsame : lvs1 = lvs1') by congruence. subst lvs1. lia. }
      assert (Hfrh : FramesExcl ((k_depth K (k_apply K a w_h), k) :: fr) c_h).
      { split.
        - exists c_h. split; [|left; reflexivity]. rewrite Hdep.
          exists lv, B0, u, c0. split; [exact Hev|]. split; [exact Hhh|]. split; [exact Hrh|].
          split; [|exact Hcnt].
          pose proof (incl_depths _ _ _ Hfx2 Hlx2) as Hds.
          rewrite Hlen in Hds. exact Hds.
        - eapply incl_snoc_excl; [exact Hfx2|exact Hs2]. }
      destruct (IHf _ _ _ _ c_h (in_eq _ _) Hrh Hgh (lev_atb _ _ Hev) Hfrh Hres)
        as [rc [st [Hh Hrest]]].
      exists rc, st. split; [|exact Hrest]. eapply step_halts; [exact Hcx2|exact Hs2|exact Hh].
Qed.

(* Version 11 (review 10, R10F-3): main's TRACE. Under main's own premises, the fold that
   ends a pass with r from c passes every page builder entry c_s the run reaches from c at
   one of its own boundaries: at c_s it is in a state (n', fr', a') with γ a' c_s, and its
   value from there is its value from c. It never passes an entry inside a segment: SegEnd
   lists PageStart, so each Post's Until, each Hole's push and each Ends's or EndsRc's
   HaltsBefore stops at the first one (strict_split, hb_strict); the fold then resumes
   there. The frames fr' may be open: page_segments_stmt's second conjunct is what empties
   them (treatment_outside_if_page_split). Version 12: r is any ended pass. Version 14
   (review 13, R13K-1): for every item of the worklist; at c_s the fold's FIRST item is
   (fr', a'), with the rest of a worklist wl' and leaves acc' behind it, and the run of a
   branching case follows its one branch. *)
Lemma main_trace_at : forall (P : conf R -> Prop),
  (forall opens B0 u c0 c, P c -> SegEnd L R K opens B0 u c0 c) ->
  forall B r n, (forall w, r <> POutside w) ->
  (forall wl acc fr a c, In (fr, a) wl -> G c -> k_gamma K a c -> AtBoundary L R c ->
     FramesExcl fr c -> fold L R K n B wl acc = r ->
     forall c_s, Reach R c c_s -> P c_s ->
       exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
  (forall wl acc fr a r0, res L R K n B wl acc fr a r0 = r ->
     (forall fr1 a1 c1, In (fr1, a1) wl -> G c1 -> k_gamma K a1 c1 -> AtBoundary L R c1 ->
        FramesExcl fr1 c1 -> forall c_s, Reach R c1 c_s -> P c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
     (forall B0 u c0 c, G c -> k_gamma K a c -> FramesIncl fr c ->
        SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r0 ->
        forall x c_s, Reach R c x -> step R x = SNext c_s -> P c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r)).
Proof.
  intros P HP B r n Hno. induction n as [|n IH].
  { split.
    - intros [|[fr0 a0] wl] acc fr a c Hin; [destruct Hin|]. intros; simpl in *; outside Hno.
    - intros wl acc fr a r0 Hres. simpl in Hres. outside Hno. }
  destruct IH as [IHf IHr]. split.
  - (* fold (S n) *)
    intros wl acc fr a c Hin Hr Hg Hb Hfr Hf c_s Hcs Hps.
    destruct wl as [|[fr0 a0] wl']; [destruct Hin|].
    destruct Hin as [Heq|Hin'].
    2:{ destruct (fold_head _ _ _ _ _ _ _ Hno Hf) as (fr1 & r1 & Hres).
        exact (proj1 (IHr _ _ _ _ _ Hres) fr a c Hin' Hr Hg Hb Hfr c_s Hcs Hps). }
    injection Heq as -> ->.
    destruct (reach_last _ _ Hcs) as [<-|[xs [Hxs Hsxs]]].
    { exists (S n), wl', acc, fr, a. split; [exact Hg|exact Hf]. }
    simpl in Hf.
    destruct (k_popped K a) as [d|] eqn:Hp.
    + destruct fr as [|[d' k] fr']; [outside Hno|].
      destruct (Nat.eqb d d') eqn:Hdd; [|outside Hno].
      apply Nat.eqb_eq in Hdd. subst d'.
      assert (Hhe : HoleEnd R d c)
        by (apply (proj1 (ob_popped _ _ _ _ _ _ Hob a c Hg) d); exact Hp).
      simpl in Hfr. destruct Hfr as [[c_h [Hat Hcl]] Hfr'].
      destruct Hat as [lv [B0 [u [c0 [Hev [Hh [Hrh [Hlt Hcont]]]]]]]].
      destruct Hcl as [<-|[x [Hx Hsx]]].
      * exfalso. eapply push_not_holeend; eauto.
      * pose proof (clear_until _ _ _ _ Hx Hsx Hhe) as Hu.
        specialize (Hcont c Hu a Hg).
        eapply (proj2 (IHr _ _ _ _ _ Hf));
          [exact Hr|exact Hg| |exact Hcont|exact Hxs|exact Hsxs|exact Hps].
        apply excl_to_incl; [exact Hfr'|].
        intros d0 Hin Hhe0. pose proof (holeend_uniq _ _ _ Hhe Hhe0) as Heq. subst d0.
        rewrite Forall_forall in Hlt. specialize (Hlt d Hin). lia.
    + destruct (negb (nat_list_eqb (k_open K a) (map fst fr))) eqn:Hopen; [outside Hno|].
      apply negb_false_iff, nat_list_eqb_eq in Hopen.
      destruct (k_cut K B a) as [u| |] eqn:Hcut; try outside Hno.
      destruct (lookup L R K (sg_kind u) a) as [cs|] eqn:Hlk; [|outside Hno].
      destruct (Nat.ltb K_cases (length cs)); [outside Hno|].
      destruct (select L R K a u cs) as [r0| |] eqn:Hsel; try outside Hno.
      destruct (lookup_some _ _ _ Hlk) as [key [Hin [Hsk Hka]]].
      assert (Hocc : k_occurs K B u c).
      { pose proof (ob_cut _ _ _ _ _ _ Hob B a c Hg Hb) as Hc. rewrite Hcut in Hc. exact Hc. }
      assert (Hfc : FirstCase L R K c u cs r0)
        by (eapply select_firstcase; [exact (ob_guard _ _ _ _ _ _ Hob)|exact Hsel|exact Hg
                                      |exact Hb|exact Hocc]).
      pose proof (ob_cache _ _ _ _ _ _ Hob key cs Hin B u c a r0 Hsk
                    (ob_keys _ _ _ _ _ _ Hob a key c Hka Hg) Hg Hb Hocc Hfc) as Hsr.
      rewrite Hopen in Hsr.
      eapply (proj2 (IHr _ _ _ _ _ Hf));
        [exact Hr|exact Hg| |exact Hsr|exact Hxs|exact Hsxs|exact Hps].
      apply excl_to_incl; [exact Hfr|]. intros d0 Hin0 Hhe0.
      rewrite <- Hopen in Hin0.
      pose proof (proj2 (ob_popped _ _ _ _ _ _ Hob a c Hg) d0 Hin0 Hhe0) as Hp'. congruence.
  - (* res (S n) *)
    intros wl acc fr a r0 Hres. split.
    { intros fr1 a1 c1 Hin Hr Hg Hb Hfr c_s Hcs Hps.
      destruct r0 as [w dd|rc' pdf' err' w|rc0 w|alts|b bs|i j w_h k];
        [simpl in Hres|simpl in Hres|simpl in Hres|simpl in Hres|rewrite res_branches_S in Hres
        |simpl in Hres].
      - destruct (k_cap_ok K a (dd a)); [|outside Hno].
        exact (IHf _ _ fr1 a1 c1 (in_cons _ _ _ Hin) Hr Hg Hb Hfr Hres c_s Hcs Hps).
      - exact (IHf _ _ fr1 a1 c1 Hin Hr Hg Hb Hfr Hres c_s Hcs Hps).
      - exact (IHf _ _ fr1 a1 c1 Hin Hr Hg Hb Hfr Hres c_s Hcs Hps).
      - exact (IHf _ _ fr1 a1 c1 Hin Hr Hg Hb Hfr Hres c_s Hcs Hps).
      - destruct (br_caps_ok L R K a (b :: bs)); [|outside Hno].
        exact (IHf _ _ fr1 a1 c1 (in_or_app _ _ _ (or_intror Hin)) Hr Hg Hb Hfr Hres c_s Hcs Hps).
      - exact (IHf _ _ fr1 a1 c1 (in_cons _ _ _ Hin) Hr Hg Hb Hfr Hres c_s Hcs Hps). }
    intros B0 u c0 c Hr Hg Hfr Hsr xs c_s Hxs Hsxs Hps.
    (* a continuing run: c_s is not strictly inside the segment, which ends at the first entry *)
    assert (Hcont : forall (dd : kA K -> Delta) (a' : kA K) (c' : conf R) (wl' : list (Item L R K))
                (acc' : list (PassRes (kF K))),
              Until R (SegEnd L R K (map fst fr) B0 u c0)
                (fun x => hist_ok L R x /\ caps_within R (dd a) c x) c c' ->
              k_gamma K a' c' -> In (fr, a') wl' -> fold L R K n B wl' acc' = r ->
              exists n' wl'' acc' fr' a'', k_gamma K a'' c_s /\
                fold L R K n' B ((fr', a'') :: wl'') acc' = r).
    { intros dd a' c' wl' acc' Hu Hg' Hin' Hf.
      destruct (until_inv _ _ _ _ Hu) as [_ [x [Hx [Hsx Hend]]]].
      assert (Hfx : FramesIncl fr x).
      { eapply incl_extend; [exact Hfr|]. eapply clear_mono; [|exact Hx].
        intros z [Hz _] d0 Hin. eapply segend_open; eassumption. }
      destruct (strict_split _ _ _ _ Hx Hsx _ _ Hxs Hsxs) as [[Hn _]|Hr'].
      - exfalso. apply Hn. exact (HP _ _ _ _ _ Hps).
      - exact (IHf _ _ fr _ c' Hin' (g_until _ _ _ _ Hr Hu) Hg'
                 (segend_atb (ob_segend _ _ _ _ _ _ Hob) _ _ _ _ _ Hend)
                 (incl_snoc_excl _ _ _ Hfx Hsx) Hf c_s Hr' Hps). }
    destruct r0 as [w dd|rc' pdf' err' w|rc0 w|alts|b bs|i j w_h k];
        [simpl in Hres|simpl in Hres|simpl in Hres|simpl in Hres|rewrite res_branches_S in Hres
        |simpl in Hres].
    + (* Post *)
      destruct (k_cap_ok K a (dd a)) eqn:Hcap; [|outside Hno].
      destruct (ob_caps _ _ _ _ _ _ Hob a (dd a) c Hcap Hg) as [Hcc Hcf].
      simpl in Hsr. destruct (Hsr Hcc Hcf) as [c' [Hu [_ [_ Hg']]]].
      exact (Hcont dd _ c' _ _ Hu Hg' (in_eq _ _) Hres).
    + (* Ends: the run halts before any entry *)
      simpl in Hsr. destruct Hsr as [st [Hh _]]. exfalso.
      apply (hb_strict _ _ _ _ _ Hh _ _ Hxs Hsxs). exact (HP _ _ _ _ _ Hps).
    + (* EndsRc: likewise *)
      simpl in Hsr. destruct Hsr as [rc [st [Hh _]]]. exfalso.
      apply (hb_strict _ _ _ _ _ Hh _ _ Hxs Hsxs). exact (HP _ _ _ _ _ Hps).
    + (* EndsAlt (version 13): likewise *)
      simpl in Hsr. destruct Hsr as [rc [st [Hh _]]]. exfalso.
      apply (hb_strict _ _ _ _ _ Hh _ _ Hxs Hsxs). exact (HP _ _ _ _ _ Hps).
    + (* Branches (version 14): the run follows one branch *)
      destruct (br_caps_ok L R K a (b :: bs)) eqn:Hcap; [|outside Hno].
      simpl in Hsr. destruct (Hsr (br_caps_sound _ _ _ Hcap Hg)) as [br [Hin Hbr]].
      destruct br as [w dd|al].
      * destruct Hbr as [c' [Hu [_ [_ Hg']]]].
        exact (Hcont dd _ c' _ _ Hu Hg' (in_or_app _ _ _ (or_introl (br_items_in fr a (b :: bs) w dd Hin)))
                 Hres).
      * destruct Hbr as [rc [st [Hh _]]]. exfalso.
        apply (hb_strict _ _ _ _ _ Hh _ _ Hxs Hsxs). exact (HP _ _ _ _ _ Hps).
    + (* Hole: c_s is at or after the push, where the fold resumes *)
      simpl in Hsr.
      destruct Hsr as [arg [c_h [lv [d [_ [Hnth [Hev [Hgh Hcnt]]]]]]]].
      destruct (nth_inv _ _ _ _ _ Hnth) as [x2 [Hx2 Hs2]].
      assert (Hcx2 : Clear (fun z => ~ SegEnd L R K (map fst fr) B0 u c0 z) c x2).
      { eapply clear_mono; [|exact Hx2]. intros z [_ Hz]; exact Hz. }
      assert (Hfx2 : FramesIncl fr x2).
      { eapply incl_extend; [exact Hfr|]. eapply clear_mono; [|exact Hcx2].
        intros z Hz d0 Hin. exact (segend_open _ _ _ _ _ _ Hz Hin). }
      assert (Hr2 : G x2) by exact (g_clear _ _ _ Hr Hcx2).
      assert (Hrh : G c_h) by exact (G_step _ _ Hr2 Hs2).
      destruct (hat_push _ _ _ _ Hr2 Hs2 Hev) as [Hhh [lvs [Hlx2 Hlen]]].
      assert (Hdep : k_depth K (k_apply K a w_h) = d).
      { destruct (ob_depth _ _ _ _ _ _ Hob _ _ Hgh) as [lvs1 [Hl1 Hlen1]].
        destruct (G_height x2 c_h Hr2 Hs2) as [lvs' [lvs1' [Hl' [Hl1' Hm]]]].
        rewrite Hev in Hm. destruct Hm as [_ Hlen'].
        assert (Hsame : lvs1 = lvs1') by congruence. subst lvs1. lia. }
      assert (Hfrh : FramesExcl ((k_depth K (k_apply K a w_h), k) :: fr) c_h).
      { split.
        - exists c_h. split; [|left; reflexivity]. rewrite Hdep.
          exists lv, B0, u, c0. split; [exact Hev|]. split; [exact Hhh|]. split; [exact Hrh|].
          split; [|exact Hcnt].
          pose proof (incl_depths _ _ _ Hfx2 Hlx2) as Hds.
          rewrite Hlen in Hds. exact Hds.
        - eapply incl_snoc_excl; [exact Hfx2|exact Hs2]. }
      destruct (strict_split _ _ _ _ Hx2 Hs2 _ _ Hxs Hsxs) as [[_ Hn]|Hr'].
      * exfalso. apply Hn. exact (HP _ _ _ _ _ Hps).
      * exact (IHf _ _ _ _ c_h (in_eq _ _) Hrh Hgh (lev_atb _ _ Hev) Hfrh Hres c_s Hr' Hps).
Qed.

Lemma main_trace : forall B r n, (forall w, r <> POutside w) ->
  (forall wl acc fr a c, In (fr, a) wl -> G c -> k_gamma K a c -> AtBoundary L R c ->
     FramesExcl fr c -> fold L R K n B wl acc = r ->
     forall c_s, Reach R c c_s -> PageStart R c_s ->
       exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
  (forall wl acc fr a r0, res L R K n B wl acc fr a r0 = r ->
     (forall fr1 a1 c1, In (fr1, a1) wl -> G c1 -> k_gamma K a1 c1 -> AtBoundary L R c1 ->
        FramesExcl fr1 c1 -> forall c_s, Reach R c1 c_s -> PageStart R c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
     (forall B0 u c0 c, G c -> k_gamma K a c -> FramesIncl fr c ->
        SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r0 ->
        forall x c_s, Reach R c x -> step R x = SNext c_s -> PageStart R c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r)).
Proof.
  exact (main_trace_at (PageStart R) (fun _ _ _ _ _ H => or_intror (or_introl H))).
Qed.

(* Version 13 (review 12, R12C-1 = R12W-1; brief §2): main_trace at DECISION RETURNS. Under main's
   own premises the fold that ends a pass with r from c passes every decision return the run
   reaches from c at one of its own boundaries, in a state (n', fr', a') with γ a' there and
   its value from there its value from c: SegEnd lists DecRet, so no Post, Hole push or end
   runs past one (main_trace_at). dec_segments_stmt then empties the frames there
   (dec_no_frames). So every decision return a pass reaches after the kernel's body start is
   a fold state of every kernel run. Version 14: of every item of the worklist, the fold's
   first item there. *)
Lemma dec_trace : forall B r n, (forall w, r <> POutside w) ->
  (forall wl acc fr a c, In (fr, a) wl -> G c -> k_gamma K a c -> AtBoundary L R c ->
     FramesExcl fr c -> fold L R K n B wl acc = r ->
     forall c_s, Reach R c c_s -> DecRet R c_s ->
       exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
  (forall wl acc fr a r0, res L R K n B wl acc fr a r0 = r ->
     (forall fr1 a1 c1, In (fr1, a1) wl -> G c1 -> k_gamma K a1 c1 -> AtBoundary L R c1 ->
        FramesExcl fr1 c1 -> forall c_s, Reach R c1 c_s -> DecRet R c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
     (forall B0 u c0 c, G c -> k_gamma K a c -> FramesIncl fr c ->
        SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r0 ->
        forall x c_s, Reach R c x -> step R x = SNext c_s -> DecRet R c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r)).
Proof.
  exact (main_trace_at (DecRet R) (fun _ _ _ _ _ H => or_intror (or_intror (or_intror (or_introl H))))).
Qed.

(* Version 14 (review 13, R13P-1; brief §2): main_trace at DECISION CALLS. SegEnd lists DecCall, so
   the fold that ends a pass with r from c passes every decision call the run reaches from c at
   one of its own boundaries, the fold's first item there; dec_segments_stmt empties its frames
   (call_no_frames, below). So every call a pass reaches after the kernel's body start is a fold
   state of every kernel run, where the jump of pdfTeX_L starts. *)
Lemma call_trace : forall B r n, (forall w, r <> POutside w) ->
  (forall wl acc fr a c, In (fr, a) wl -> G c -> k_gamma K a c -> AtBoundary L R c ->
     FramesExcl fr c -> fold L R K n B wl acc = r ->
     forall c_s, Reach R c c_s -> DecCall R c_s ->
       exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
  (forall wl acc fr a r0, res L R K n B wl acc fr a r0 = r ->
     (forall fr1 a1 c1, In (fr1, a1) wl -> G c1 -> k_gamma K a1 c1 -> AtBoundary L R c1 ->
        FramesExcl fr1 c1 -> forall c_s, Reach R c1 c_s -> DecCall R c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r) /\
     (forall B0 u c0 c, G c -> k_gamma K a c -> FramesIncl fr c ->
        SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r0 ->
        forall x c_s, Reach R c x -> step R x = SNext c_s -> DecCall R c_s ->
          exists n' wl' acc' fr' a', k_gamma K a' c_s /\ fold L R K n' B ((fr', a') :: wl') acc' = r)).
Proof.
  exact (main_trace_at (DecCall R) (fun _ _ _ _ _ H => or_intror (or_intror (or_intror (or_intror H))))).
Qed.

(* Version 14: where the fold's first item's abstract state has no open hole and no pop, that
   item has no frame (the open-hole check), as at a page builder entry (page_segments_stmt's
   second conjunct) and at a decision return (dec_segments_stmt). *)
Lemma fold_no_frames : forall B r n wl acc fr a, (forall w, r <> POutside w) ->
  fold L R K n B ((fr, a) :: wl) acc = r -> k_open K a = [] -> k_popped K a = None -> fr = [].
Proof.
  intros B r n wl acc fr a Hno Hf Hop Hpop.
  destruct n as [|n'']; [simpl in Hf; outside Hno|].
  simpl in Hf. rewrite Hpop in Hf.
  destruct (negb (nat_list_eqb (k_open K a) (map fst fr))) eqn:Hn; [outside Hno|].
  apply negb_false_iff, nat_list_eqb_eq in Hn. rewrite Hop in Hn.
  destruct fr; [reflexivity|discriminate].
Qed.

End Compose.

(* Version 12 (review 11, R11F-1): one pass is exact where the kernel ends it, PEnded or
   PEndedRc, from every file system its abstract files allow, in EndsAs's form. Version 14: from
   the fold's one first item at the kernel's body start. *)
Theorem kpass_exact_gen : forall E O W L R K, Obligations E O W L R K ->
  forall d cfg B f r fs, k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = r ->
    (forall w, r <> POutside w) -> k_gamma_files K f fs ->
    exists rc pdf err fs', Pass E O W d fs (PO rc pdf err fs') /\ EndsAs L R K r rc pdf err fs'.
Proof.
  intros E O W L R K Hob d cfg B f r fs Hparse Hk Hno Hgf.
  unfold kpass in Hk. destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|subst r; exfalso; exact (Hno _ eq_refl)].
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hparse Hgf Ha0)
    as [c [Hu [Hb [_ Hg]]]].
  set (x0 := pass_io W d fs).
  destruct (proj1 (main E O W L R K (Reach R (start R x0)) (reach_snoc R (start R x0))
                     (fun c c1 => ob_lev _ _ _ _ _ _ Hob x0 c c1) Hob
                     B r (k_fuel K) Hno) [([], a)] [] [] a c (or_introl eq_refl)
                     (until_reach _ _ _ _ _ Hu) Hg Hb I Hk)
    as [rc [st [Hh Hends]]].
  destruct (until_inv _ _ _ _ _ Hu) as [_ [x [Hx [Hsx _]]]].
  pose proof (step_halts _ _ _ _ _ _ _ Hx Hsx Hh) as Hh0.
  destruct (ob_ai7 _ _ _ _ _ _ Hob x0) as [_ [Hhalt _]].
  destruct (proj2 (Hhalt rc st) Hh0) as [fuel Hjob].
  exists rc, (ob_pdf O st), (ob_err O st), (ob_files O st). split; [|exact Hends].
  exists fuel, rc, st. split; [exact Hjob|reflexivity].
Qed.

Theorem kpass_exact : forall E O W L R K, kpass_exact_stmt E O W L R K.
Proof.
  intros E O W L R K Hob. split; [|split].
  - intros d cfg B f rc pdf err f' Hparse Hk fs Hgf.
    destruct (kpass_exact_gen E O W L R K Hob d cfg B f _ fs Hparse Hk
                ltac:(intros ? ?; discriminate) Hgf)
      as (rc1 & pdf1 & err1 & fs' & Hp & al & [<-|[]] & -> & -> & -> & Hg').
    exists fs'. split; assumption.
  - intros d cfg B f rc0 f' Hparse Hk fs Hgf.
    destruct (kpass_exact_gen E O W L R K Hob d cfg B f _ fs Hparse Hk
                ltac:(intros ? ?; discriminate) Hgf)
      as (rc & pdf & err & fs' & Hp & al & [<-|[]] & Hz & Hg').
    exists rc, pdf, err, fs'. auto.
  - intros d cfg B f alts Hparse Hk fs Hgf.
    destruct (kpass_exact_gen E O W L R K Hob d cfg B f _ fs Hparse Hk
                ltac:(intros ? ?; discriminate) Hgf)
      as (rc & pdf & err & fs' & Hp & Hends).
    exists rc, pdf, err, fs'. split; [exact Hp|exact Hends].
Qed.

(* Version 12 (review 11, R11F-1): LoopAfter is LoopRel from a pass's outcome on. *)
Theorem looprel_after : forall (St : Type) (P : St -> PassOut St -> Prop) k s v e,
  LoopRel P k s v e <-> exists po, P s po /\ LoopAfter P k po v e.
Proof.
  intros St P k s v e. split.
  - intros H. destruct H as [k s rc pdf err s' Hp Hrc Hk | k s rc pdf err s' v e Hp Hrc Hk Hr
                            | k s pdf err s' rc2 pdf2 err2 s'' Hp Hp2].
    + exists (PO rc pdf err s'). split; [exact Hp|]. apply la_fail_last; assumption.
    + exists (PO rc pdf err s'). split; [exact Hp|]. apply la_retry; assumption.
    + exists (PO 0 pdf err s'). split; [exact Hp|]. eapply la_confirm; exact Hp2.
  - intros [po [Hp Ha]].
    destruct Ha as [rc pdf err s' Hrc Hk | rc pdf err s' v e Hrc Hk Hr
                   | pdf err s' rc2 pdf2 err2 s'' Hp2].
    + eapply lr_fail_last; eassumption.
    + eapply lr_retry; eassumption.
    + eapply lr_confirm; eassumption.
Qed.

(* ------------------------------------------- D. protocol layer and corollaries *)

(* What a kernel verdict says of the protocol's (verdict, cause). *)
Definition matches (kv : KVerdict) (v : Verdict) (e : option ErrInfo) : Prop :=
  match kv with
  | KReady => v = VCompiles
  | KNotReady rc pdf err => v = VFails rc pdf /\ e = err
  | KOutside _ => False
  end.

(* ------------------------------------------- version 13: the alternatives' agreement *)

Lemma zs_eqb_true : forall x y, zs_eqb x y = true -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_prop in H. destruct H as [H1 H2]. apply Z.eqb_eq in H1. subst b.
  rewrite (IH y H2). reflexivity.
Qed.

Lemma zss_eqb_true : forall x y, zss_eqb x y = true -> x = y.
Proof.
  induction x as [|a x IH]; intros [|b y] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_prop in H. destruct H as [H1 H2].
  rewrite (zs_eqb_true _ _ H1), (IH y H2). reflexivity.
Qed.

Lemma err_eqb_true : forall x y, err_eqb x y = true -> x = y.
Proof.
  intros [[m1 c1 l1]|] [[m2 c2 l2]|] H; simpl in H; try discriminate; [|reflexivity].
  apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2].
  rewrite (zs_eqb_true _ _ H1), (zss_eqb_true _ _ H2).
  destruct l1 as [l1|], l2 as [l2|]; try discriminate H3; [|reflexivity].
  apply Z.eqb_eq in H3. subst. reflexivity.
Qed.

Lemma dec_eqb_true : forall d1 d2, dec_eqb d1 d2 = true -> d1 = d2.
Proof.
  intros [v1 e1|w1] [v2 e2|w2] H; simpl in H; try discriminate.
  apply andb_prop in H. destruct H as [Hv He]. rewrite (err_eqb_true _ _ He).
  destruct v1 as [|rc1 pdf1], v2 as [|rc2 pdf2]; simpl in Hv; try discriminate Hv; [reflexivity|].
  apply andb_prop in Hv. destruct Hv as [H1 H2]. apply Z.eqb_eq in H1. apply Bool.eqb_prop in H2.
  subst. reflexivity.
Qed.

Lemma agree_cons2 : forall d d1 ds, agree (d :: d1 :: ds) =
  match d with
  | DOutside w => DOutside w
  | DDecided _ _ =>
      match agree (d1 :: ds) with
      | DOutside w => DOutside w
      | DDecided v e => if dec_eqb d (DDecided v e) then d else DOutside WAlternatives
      end
  end.
Proof. reflexivity. Qed.

(* agree decides (v, e) only where every alternative's decision is (v, e). *)
Lemma agree_decided : forall ds v e, agree ds = DDecided v e ->
  forall d, In d ds -> d = DDecided v e.
Proof.
  induction ds as [|d0 ds IH]; intros v e H d Hin; [destruct Hin|].
  destruct ds as [|d1 ds'].
  - destruct Hin as [<-|[]]. exact H.
  - rewrite agree_cons2 in H.
    destruct d0 as [v0 e0|w0]; cbv beta iota in H; [|discriminate].
    revert H. case_eq (agree (d1 :: ds')); [intros v1 e1 Ha|intros w1 Ha H; discriminate].
    cbv beta iota.
    case_eq (dec_eqb (DDecided v0 e0) (DDecided v1 e1)); intros Heq H; [|discriminate].
    apply dec_eqb_true in Heq. injection Heq as -> ->. injection H as -> ->.
    destruct Hin as [<-|Hin]; [reflexivity|]. exact (IH _ _ Ha d Hin).
Qed.

(* A pass result decides (v, e) only where it is not Outside and every one of its ends
   decides (v, e). *)
Lemma over_alts_decided : forall (Fx : Type) (r : PassRes Fx) (k : Alt Fx -> Decision) v e,
  over_alts r k = DDecided v e ->
  (forall w, r <> POutside w) /\ forall al, In al (alts_of r) -> k al = DDecided v e.
Proof.
  intros Fx r k v e H. destruct r as [w|rc pdf err f|rc0 f|alts]; simpl in H.
  - discriminate.
  - split; [intros w' Hw; discriminate|]. intros al [<-|[]]. exact H.
  - split; [intros w' Hw; discriminate|]. intros al [<-|[]]. exact H.
  - split; [intros w' Hw; discriminate|]. intros al Hin.
    exact (agree_decided _ _ _ H _ (in_map k _ _ Hin)).
Qed.

(* The confirming pass's grading of one end, and the loop's continuation after one end of the
   loop's pass with left' passes left: loop_dec's own, named. *)
Definition graded_k {Fx : Type} (al : Alt Fx) : Decision :=
  match al with
  | AExact rc2 pdf2 err2 _ => DDecided (verdict_of rc2 pdf2) err2
  | ARc _ _ => DOutside WUngraded
  end.

Definition cont {Fx : Type} (pass : Fx -> PassRes Fx) (left' : nat) (al : Alt Fx) : Decision :=
  match al with
  | AExact rc pdf err f' =>
      if (rc =? 0)%Z then over_alts (pass f') graded_k
      else match left' with O => DDecided (VFails rc pdf) err | S _ => loop_dec pass left' f' end
  | ARc rc0 f' =>
      if rc0 then over_alts (pass f') graded_k
      else match left' with O => DOutside WUngraded | S _ => loop_dec pass left' f' end
  end.

(* The loop's pass, with passes left: its decision is over_alts of the continuation after each
   of the pass's ends (cont), which over_alts_iff reads for a set of alternatives. *)
Theorem loop_dec_S : forall (Fx : Type) (pass : Fx -> PassRes Fx) n f,
  loop_dec pass (S n) f = over_alts (pass f) (cont pass n).
Proof. reflexivity. Qed.

Lemma zs_eqb_refl : forall x, zs_eqb x x = true.
Proof. induction x as [|a x IH]; simpl; [reflexivity|]. rewrite Z.eqb_refl, IH. reflexivity. Qed.

Lemma zss_eqb_refl : forall x, zss_eqb x x = true.
Proof. induction x as [|a x IH]; simpl; [reflexivity|]. rewrite zs_eqb_refl, IH. reflexivity. Qed.

Lemma err_eqb_refl : forall x, err_eqb x x = true.
Proof.
  intros [[m c [l|]]|]; simpl; rewrite ?zs_eqb_refl, ?zss_eqb_refl, ?Z.eqb_refl; reflexivity.
Qed.

Lemma dec_eqb_refl_decided : forall v e, dec_eqb (DDecided v e) (DDecided v e) = true.
Proof.
  intros [|rc pdf] e; simpl; rewrite err_eqb_refl, ?Z.eqb_refl, ?Bool.eqb_reflx; reflexivity.
Qed.

Lemma agree_all : forall ds v e, ds <> [] -> (forall d, In d ds -> d = DDecided v e) ->
  agree ds = DDecided v e.
Proof.
  induction ds as [|d0 ds IH]; intros v e Hne H; [contradiction|].
  destruct ds as [|d1 ds'].
  - exact (H d0 (or_introl eq_refl)).
  - rewrite agree_cons2, (H d0 (or_introl eq_refl)). cbv beta iota.
    rewrite (IH v e ltac:(discriminate) (fun d Hd => H d (or_intror Hd))). cbv beta iota.
    rewrite dec_eqb_refl_decided. reflexivity.
Qed.

(* Version 13 (review 12, R12K-1): a pass that ended in a set of alternatives decides (v, e)
   IFF the set is nonempty and EVERY alternative's continuation decides the same (v, e);
   otherwise it is Outside. With loop_dec_S, that is what the loop does at every pass. *)
Theorem over_alts_iff : forall (Fx : Type) (alts : list (Alt Fx)) (k : Alt Fx -> Decision) v e,
  over_alts (PEndedAlt alts) k = DDecided v e <->
  alts <> [] /\ forall al, In al alts -> k al = DDecided v e.
Proof.
  intros Fx alts k v e. simpl. split.
  - intros H. split.
    + intros ->. simpl in H. discriminate.
    + intros al Hin. exact (agree_decided _ _ _ H _ (in_map k _ _ Hin)).
  - intros [Hne H]. apply agree_all.
    + destruct alts; [contradiction|discriminate].
    + intros d Hd. apply in_map_iff in Hd. destruct Hd as (al & <- & Hin). exact (H al Hin).
Qed.

Lemma decide_decided : forall (L : Layout) (R : Resumable) (K : Kernel L R) cfg B,
  is_outside (decide L R K cfg B) = false ->
  exists v e, loop_dec (kpass L R K cfg B) max_passes (k_init_files K cfg) = DDecided v e.
Proof.
  intros L R K cfg B Hout. unfold decide, protocol_loop, retry in Hout.
  destruct (loop_dec (kpass L R K cfg B) max_passes (k_init_files K cfg)) as [v e|w];
    [eauto|discriminate].
Qed.

Section ProtoLayer.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (K : Kernel L R).

Lemma pass_functional :
  fuel_monotone_stmt E -> forall d fs r1 r2, Pass E O W d fs r1 -> Pass E O W d fs r2 -> r1 = r2.
Proof.
  intros Hm d fs r1 r2 [f1 [c1 [s1 [H1 ->]]]] [f2 [c2 [s2 [H2 ->]]]].
  destruct (Nat.le_ge_cases f1 f2) as [Hle|Hle].
  - assert (Hn : out_of_fuel (job E f1 (pass_io W d fs)) = false) by (rewrite H1; reflexivity).
    pose proof (Hm _ _ _ Hle Hn) as Heq. rewrite H1, H2 in Heq. inversion Heq; subst. reflexivity.
  - assert (Hn : out_of_fuel (job E f2 (pass_io W d fs)) = false) by (rewrite H2; reflexivity).
    pose proof (Hm _ _ _ Hle Hn) as Heq. rewrite H1, H2 in Heq. inversion Heq; subst. reflexivity.
Qed.

Lemma looprel_functional {St : Type} (P : St -> PassOut St -> Prop) :
  (forall s r1 r2, P s r1 -> P s r2 -> r1 = r2) ->
  forall k s v1 e1, LoopRel P k s v1 e1 -> forall v2 e2, LoopRel P k s v2 e2 -> v1 = v2 /\ e1 = e2.
Proof.
  intros Hf k s v1 e1 H1. induction H1 as
    [k s rc pdf err s' Hp Hrc Hk | k s rc pdf err s' v e Hp Hrc Hk Hrest IH
    | k s pdf err s' rc2 pdf2 err2 s'' Hp Hp2];
    intros v2 e2 H2; inversion H2 as
    [k0 s0 rc0 pdf0 err0 s0' Hp0 Hrc0 Hk0 | k0 s0 rc0 pdf0 err0 s0' v0 e0 Hp0 Hrc0 Hk0 Hrest0
    | k0 s0 pdf0 err0 s0' rc20 pdf20 err20 s0'' Hp0 Hp20]; subst.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst. auto.
  - lia.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst. contradiction.
  - lia.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst. apply IH; assumption.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst. contradiction.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst. contradiction.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst. contradiction.
  - pose proof (Hf _ _ _ Hp Hp0) as Hq. inversion Hq; subst.
    pose proof (Hf _ _ _ Hp2 Hp20) as Hq2. inversion Hq2; subst. auto.
Qed.

(* Version 12: the continuation after a pass's outcome has one outcome too. *)
Lemma loopafter_functional {St : Type} (P : St -> PassOut St -> Prop) :
  (forall s r1 r2, P s r1 -> P s r2 -> r1 = r2) ->
  forall k po v1 e1 v2 e2, LoopAfter P k po v1 e1 -> LoopAfter P k po v2 e2 ->
    v1 = v2 /\ e1 = e2.
Proof.
  intros Hf k po v1 e1 v2 e2 H1 H2.
  destruct H1 as [rc pdf err s' Hrc Hk | rc pdf err s' v e Hrc Hk Hr
                 | pdf err s' rc2 pdf2 err2 s'' Hp2];
    inversion H2 as [rc0 pdf0 err0 s0' Hrc0 Hk0 | rc0 pdf0 err0 s0' v0 e0 Hrc0 Hk0 Hr0
                    | pdf0 err0 s0' rc20 pdf20 err20 s0'' Hp20]; subst.
  - auto.
  - lia.
  - exfalso. exact (Hrc eq_refl).
  - lia.
  - exact (looprel_functional P Hf _ _ _ _ Hr _ _ Hr0).
  - exfalso. exact (Hrc eq_refl).
  - exfalso. exact (Hrc0 eq_refl).
  - exfalso. exact (Hrc0 eq_refl).
  - pose proof (Hf _ _ _ Hp2 Hp20) as Hq. inversion Hq; subst. auto.
Qed.

Lemma protocol_functional_from_fuel :
  fuel_monotone_stmt E -> protocol_functional_stmt E O W.
Proof.
  intros Hm d v1 e1 v2 e2 H1 H2. eapply looprel_functional; [|exact H1|exact H2].
  intros; eapply pass_functional; eauto.
Qed.

Variable Hob : Obligations E O W L R K.
Let kgen := kpass_exact_gen E O W L R K Hob.

(* Version 13 (review 12, R12K-1): where the loop's pass ended with rc 0 and left files fs'
   that the abstract files f1 describe, the confirming pass's decision from f1 is the
   protocol's continuation: every end of that pass is graded, and they agree. *)
Lemma confirm_after : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall k f1 fs' v e pdf err,
    over_alts (kpass L R K cfg B f1) graded_k = DDecided v e -> k_gamma_files K f1 fs' ->
    LoopAfter (Pass E O W d) k (PO 0 pdf err fs') v e.
Proof.
  intros d cfg B Hparse k f1 fs' v e pdf err Hc Hg1.
  destruct (over_alts_decided _ _ _ _ _ Hc) as [Hno Hall].
  destruct (kgen d cfg B f1 _ fs' Hparse eq_refl Hno Hg1)
    as (rc2 & pdf2 & err2 & fs'' & Hpass & al2 & Hin & Hal).
  specialize (Hall al2 Hin).
  destruct al2 as [rc3 pdf3 err3 f3|rc0 f3]; simpl in Hall; [|discriminate Hall].
  simpl in Hal. destruct Hal as (-> & -> & -> & _). injection Hall as <- <-.
  eapply la_confirm. exact Hpass.
Qed.

(* Version 12 (review 11, R11F-1): the kernel's loop from its pass with abstract files f, at
   the protocol's pass k, is sound UNIFORMLY: one (v, e), the verdict's and the cause the
   kernel's graded pass states, is the protocol's continuation after EVERY outcome of that
   pass that the kernel's pass result allows (EndsAs: the exact triple, or only whether rc
   is 0, with the files in γ). Its pass is then not Outside. Version 13 (review 12, R12K-1):
   stated on the loop's DECISION, the (verdict, cause) itself (KReady drops the cause), and
   for every END the pass result allows, of a set of alternatives too: each alternative's
   continuation decides (v, e), since agree decides only where all do. *)
Lemma cont_uniform : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall j k f v e, (j + k = max_passes)%nat -> (1 <= j)%nat ->
    loop_dec (kpass L R K cfg B) j f = DDecided v e ->
    (forall w, kpass L R K cfg B f <> POutside w) /\
    forall rc pdf err fs', EndsAs L R K (kpass L R K cfg B f) rc pdf err fs' ->
      LoopAfter (Pass E O W d) k (PO rc pdf err fs') v e.
Proof.
  intros d cfg B Hparse j. induction j as [|j IH]; intros k f v e Hjk Hj Hd; [lia|].
  rewrite loop_dec_S in Hd.
  destruct (over_alts_decided _ _ _ _ _ Hd) as [Hno Hall].
  split; [exact Hno|].
  intros rc pdf err fs' (al & Hin & Hal). specialize (Hall al Hin).
  (* the loop's next pass, from the files an end describes, when rc is not 0 *)
  assert (Hnext : forall f1 j', j = S j' -> (rc =? 0)%Z = false -> k_gamma_files K f1 fs' ->
            loop_dec (kpass L R K cfg B) j f1 = DDecided v e ->
            LoopAfter (Pass E O W d) k (PO rc pdf err fs') v e).
  { intros f1 j' -> Hz Hg1 Hl. apply Z.eqb_neq in Hz.
    destruct (IH (S k) f1 v e ltac:(lia) ltac:(lia) Hl) as [Hno1 Hc].
    apply la_retry; [exact Hz|unfold max_passes in *; lia|].
    destruct (kgen d cfg B f1 _ fs' Hparse eq_refl Hno1 Hg1)
      as (rc3 & pdf3 & err3 & fs'' & Hpass & Hends).
    apply (proj2 (looprel_after _ _ _ _ _ _)). exists (PO rc3 pdf3 err3 fs'').
    split; [exact Hpass|exact (Hc _ _ _ _ Hends)]. }
  destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal; unfold cont in Hall.
  - destruct Hal as (<- & <- & <- & Hg1).
    revert Hall. destruct (rc =? 0)%Z eqn:Hz; intros Hall; cbv beta iota in Hall.
    + apply Z.eqb_eq in Hz. subst rc.
      exact (confirm_after d cfg B Hparse k f1 fs' v e pdf err Hall Hg1).
    + destruct j as [|j']; cbv beta iota in Hall.
      * injection Hall as <- <-.
        apply la_fail_last; [apply Z.eqb_neq; exact Hz|unfold max_passes in *; lia].
      * exact (Hnext f1 j' eq_refl eq_refl Hg1 Hall).
  - destruct Hal as (Hz0 & Hg1). subst rc0.
    revert Hall. destruct (rc =? 0)%Z eqn:Hz; intros Hall; cbv beta iota in Hall.
    + apply Z.eqb_eq in Hz. subst rc.
      exact (confirm_after d cfg B Hparse k f1 fs' v e pdf err Hall Hg1).
    + destruct j as [|j']; cbv beta iota in Hall; [discriminate Hall|].
      exact (Hnext f1 j' eq_refl eq_refl Hg1 Hall).
Qed.

(* The kernel's loop is sound from every file system its abstract files allow, with ONE
   (v, e) for all of them. *)
Lemma retry_uniform : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall j k f v e, (j + k = max_passes)%nat -> (1 <= j)%nat ->
    loop_dec (kpass L R K cfg B) j f = DDecided v e ->
    forall fs, k_gamma_files K f fs -> LoopRel (Pass E O W d) k fs v e.
Proof.
  intros d cfg B Hparse j k f v e Hjk Hj Hd fs Hgf.
  destruct (cont_uniform d cfg B Hparse j k f v e Hjk Hj Hd) as [Hno Hc].
  destruct (kgen d cfg B f _ fs Hparse eq_refl Hno Hgf) as (rc & pdf & err & fs' & Hpass & Hends).
  apply (proj2 (looprel_after _ _ _ _ _ _)). exists (PO rc pdf err fs').
  split; [exact Hpass|exact (Hc _ _ _ _ Hends)].
Qed.

Lemma retry_sound : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall j k f fs, (j + k = max_passes)%nat -> (1 <= j)%nat -> k_gamma_files K f fs ->
    (retry (kpass L R K cfg B) j f = KReady -> exists e, LoopRel (Pass E O W d) k fs VCompiles e) /\
    (forall rc pdf err, retry (kpass L R K cfg B) j f = KNotReady rc pdf err ->
       LoopRel (Pass E O W d) k fs (VFails rc pdf) err).
Proof.
  intros d cfg B Hparse j k f fs Hjk Hj Hgf. unfold retry. split.
  - intros Hr. destruct (loop_dec (kpass L R K cfg B) j f) as [v e|w] eqn:Hd; [|discriminate].
    destruct v as [|rc pdf]; [|discriminate]. exists e.
    exact (retry_uniform d cfg B Hparse j k f _ _ Hjk Hj Hd fs Hgf).
  - intros rc pdf err Hr. destruct (loop_dec (kpass L R K cfg B) j f) as [v e|w] eqn:Hd;
      [|discriminate].
    destruct v as [|rc' pdf']; [discriminate|]. injection Hr as -> -> ->.
    exact (retry_uniform d cfg B Hparse j k f _ _ Hjk Hj Hd fs Hgf).
Qed.
Lemma decider_exact_from : static_decider_exact_stmt E O W L R K.
Proof.
  intros _ d Hout. unfold decide_doc in *.
  destruct (k_parse K d) as [[cfg B]|] eqn:Hparse; [|discriminate].
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hparse) as Hinit.
  pose proof (protocol_functional_from_fuel (ob_fuel _ _ _ _ _ _ Hob) d) as Hpf.
  destruct (retry_sound d cfg B Hparse 3 0 (k_init_files K cfg) (io_fs (w_doc_io W d))
              eq_refl ltac:(lia) Hinit) as [HR HN].
  unfold decide, protocol_loop, Protocol in *.
  destruct (retry (kpass L R K cfg B) max_passes (k_init_files K cfg)) as [|rc pdf err|w] eqn:Hd;
    [| |discriminate].
  - destruct (HR Hd) as [e He]. split.
    + split; [intros _; exists e; exact He|reflexivity].
    + intros rc pdf err. split; [discriminate|]. intros Hf.
      destruct (Hpf _ _ _ _ He Hf) as [Hv _]. discriminate.
  - pose proof (HN rc pdf err Hd) as Hn. split.
    + split; [discriminate|]. intros [e He]. destruct (Hpf _ _ _ _ He Hn) as [Hv _]. discriminate.
    + intros rc' pdf' err'. split.
      * intros Heq. inversion Heq; subst. exact Hn.
      * intros Hf. destruct (Hpf _ _ _ _ Hn Hf) as [Hv He]. inversion Hv; subst. reflexivity.
Qed.


(* Version 12 (review 11, R11F-1): a kernel that decides d follows the protocol's loop: at
   the loop's pass k from files fs it is in an abstract file state that describes fs, with
   its loop from there equal to its loop from the start. Version 13 (review 12, R12K-1): the
   loop's DECISION, and from the end of the pass before that the real run's outcome lies in:
   since the set's decision is every alternative's, it is that end's too. *)
Lemma kernel_loop : forall d cfg B, k_parse K d = Some (cfg, B) ->
  is_outside (decide L R K cfg B) = false ->
  forall k fs, LoopPass E O W d k fs ->
    exists f, k_gamma_files K f fs /\ (k < max_passes)%nat /\
              loop_dec (kpass L R K cfg B) (max_passes - k) f =
              loop_dec (kpass L R K cfg B) max_passes (k_init_files K cfg).
Proof.
  intros d cfg B Hparse Hout k fs H.
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hd0).
  induction H as [|k fs rc pdf err fs' H IH Hpass Hrc Hk].
  - exists (k_init_files K cfg). split; [exact (ob_init _ _ _ _ _ _ Hob d cfg B Hparse)|].
    split; [unfold max_passes; lia|reflexivity].
  - destruct IH as [f [Hgf [Hlt Hret]]].
    rewrite Hd0 in Hret |- *. unfold max_passes in *.
    replace (3 - k)%nat with (S (2 - k)) in Hret by lia.
    rewrite loop_dec_S in Hret.
    destruct (over_alts_decided _ _ _ _ _ Hret) as [Hno Hall].
    destruct (kgen d cfg B f _ fs Hparse eq_refl Hno Hgf)
      as (rc1 & pdf1 & err1 & fs1 & Hpass1 & al & Hin & Hal).
    pose proof (pass_functional (ob_fuel _ _ _ _ _ _ Hob) d fs _ _ Hpass Hpass1) as Heq.
    injection Heq as <- <- <- <-.
    specialize (Hall al Hin).
    assert (Hz : (rc =? 0)%Z = false) by (apply Z.eqb_neq; exact Hrc).
    replace (2 - k)%nat with (S (1 - k)) in Hall by lia.
    replace (3 - S k)%nat with (S (1 - k)) by lia.
    destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal; unfold cont in Hall.
    + destruct Hal as (<- & _ & _ & Hg1). rewrite Hz in Hall. cbv beta iota in Hall.
      exists f1. split; [exact Hg1|]. split; [lia|exact Hall].
    + destruct Hal as (Hz' & Hg1). rewrite Hz in Hz'. subst rc0. cbv beta iota in Hall.
      exists f1. split; [exact Hg1|]. split; [lia|exact Hall].
Qed.

(* ... and on every pass the protocol runs, in its role, the kernel's pass is not Outside and
   ONE (v, e) is the graded outcome after every outcome of that pass its result allows. *)
Lemma kernel_role : forall d cfg B, k_parse K d = Some (cfg, B) ->
  is_outside (decide L R K cfg B) = false ->
  forall ro fs, RunsAs E O W d ro fs ->
    exists f, k_gamma_files K f fs /\ (forall w, kpass L R K cfg B f <> POutside w) /\
      exists v e, forall rc pdf err fs', EndsAs L R K (kpass L R K cfg B f) rc pdf err fs' ->
        match ro with
        | RLoop k => LoopAfter (Pass E O W d) k (PO rc pdf err fs') v e
        | RConfirm => v = verdict_of rc pdf /\ e = err
        end.
Proof.
  intros d cfg B Hparse Hout [k|] fs Hruns; simpl in Hruns;
    destruct (decide_decided L R K cfg B Hout) as (v & e & Hd0).
  - destruct (kernel_loop d cfg B Hparse Hout k fs Hruns) as [f [Hgf [Hlt Hret]]].
    rewrite Hd0 in Hret.
    destruct (cont_uniform d cfg B Hparse (max_passes - k) k f v e
                ltac:(unfold max_passes in *; lia) ltac:(unfold max_passes in *; lia) Hret)
      as [Hno Hc].
    exists f. split; [exact Hgf|]. split; [exact Hno|]. exists v, e. exact Hc.
  - destruct Hruns as (k & fs0 & pdf & err & Hlp & Hpass).
    destruct (kernel_loop d cfg B Hparse Hout k fs0 Hlp) as [f0 [Hgf0 [Hlt Hret]]].
    rewrite Hd0 in Hret. unfold max_passes in *.
    replace (3 - k)%nat with (S (2 - k)) in Hret by lia.
    rewrite loop_dec_S in Hret.
    destruct (over_alts_decided _ _ _ _ _ Hret) as [Hno0 Hall].
    destruct (kgen d cfg B f0 _ fs0 Hparse eq_refl Hno0 Hgf0)
      as (rc1 & pdf1 & err1 & fs1 & Hpass1 & al & Hin & Hal).
    pose proof (pass_functional (ob_fuel _ _ _ _ _ _ Hob) d fs0 _ _ Hpass Hpass1) as Heq.
    injection Heq as <- <- <- <-.
    specialize (Hall al Hin).
    (* the confirming pass, from the files of the end the real run's outcome lies in *)
    assert (Hconf : exists f1, k_gamma_files K f1 fs /\
              over_alts (kpass L R K cfg B f1) graded_k = DDecided v e).
    { destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal; unfold cont in Hall.
      - destruct Hal as (<- & _ & _ & Hg1). exists f1. split; [exact Hg1|exact Hall].
      - destruct Hal as (Hz & Hg1). subst rc0. exists f1. split; [exact Hg1|exact Hall]. }
    destruct Hconf as [f1 [Hg1 Hc1]].
    destruct (over_alts_decided _ _ _ _ _ Hc1) as [Hno1 Hall1].
    exists f1. split; [exact Hg1|]. split; [exact Hno1|].
    exists v, e. intros rc pdf' err' fs' (al2 & Hin2 & Hal2).
    specialize (Hall1 al2 Hin2).
    destruct al2 as [rc2 pdf2 err2 f2|rc0 f2]; simpl in Hall1; [|discriminate Hall1].
    injection Hall1 as <- <-. simpl in Hal2. destruct Hal2 as (-> & -> & -> & _). auto.
Qed.

End ProtoLayer.

Theorem decider_exact : forall E O W L R K, static_decider_exact_stmt E O W L R K.
Proof. intros E O W L R K Hob. exact (decider_exact_from E O W L R K Hob Hob). Qed.

Theorem protocol_functional : forall E O W, fuel_monotone_stmt E -> protocol_functional_stmt E O W.
Proof. exact protocol_functional_from_fuel. Qed.

Theorem ready_iff_at : forall E O W L R K, static_ready_iff_at_stmt E O W L R K.
Proof.
  intros E O W L R K oracle Hob d cfg B Hparse Hfe.
  pose proof (ob_inst _ _ _ _ _ _ Hob d cfg B Hparse) as Hin.
  pose proof (decider_exact E O W L R K Hob d) as Hd. unfold decide_doc in Hd. rewrite Hparse in Hd.
  split.
  - intros Hr v Ho. destruct (Hd ltac:(rewrite Hr; reflexivity)) as [[HR _] _].
    destruct (HR Hr) as [e He]. exact (Hfe Hin _ _ He v Ho).
  - intros Ho Hout. destruct (Hd Hout) as [_ HN].
    destruct (decide L R K cfg B) as [|rc pdf err|w] eqn:Hdec; [reflexivity| |discriminate].
    pose proof (proj1 (HN rc pdf err) eq_refl) as He.
    pose proof (Hfe Hin _ _ He _ Ho). discriminate.
Qed.

Theorem not_ready_at : forall E O W L R K, static_not_ready_at_stmt E O W L R K.
Proof.
  intros E O W L R K oracle Hob d cfg B rc pdf err Hparse Hfe Hdec v Ho.
  pose proof (ob_inst _ _ _ _ _ _ Hob d cfg B Hparse) as Hin.
  pose proof (decider_exact E O W L R K Hob d) as Hd. unfold decide_doc in Hd. rewrite Hparse in Hd.
  destruct (Hd ltac:(rewrite Hdec; reflexivity)) as [_ HN].
  pose proof (proj1 (HN rc pdf err) Hdec) as He.
  exact (Hfe Hin _ _ He v Ho).
Qed.

Theorem cause_at : forall E O W L R K, static_cause_at_stmt E O W L R K.
Proof.
  intros E O W L R K oracle_cause Hob d cfg B rc pdf err Hparse Hfc Hdec e' Ho.
  pose proof (ob_inst _ _ _ _ _ _ Hob d cfg B Hparse) as Hin.
  pose proof (decider_exact E O W L R K Hob d) as Hd. unfold decide_doc in Hd. rewrite Hparse in Hd.
  destruct (Hd ltac:(rewrite Hdec; reflexivity)) as [_ HN].
  pose proof (proj1 (HN rc pdf err) Hdec) as He.
  exact (Hfc Hin _ _ He e' Ho).
Qed.

(* The world premises give the per-document ones the *_at corollaries take. *)
Theorem faithful_agrees_at : forall E O W inst oracle,
  FaithfulEngine E O W inst oracle -> forall d, OracleAgreesAt E O W inst oracle d.
Proof. intros E O W inst oracle H d. exact (H d). Qed.

Theorem faithful_cause_at : forall E O W inst oracle_cause,
  FaithfulCause E O W inst oracle_cause -> forall d, CauseAgreesAt E O W inst oracle_cause d.
Proof. intros E O W inst oc H d Hin v e Hp e' Ho. exact (H d Hin v e Hp e' Ho). Qed.

(* The headline corollaries, over ADR-015's world premise (review 5, R5M-6). *)
Theorem ready_iff : forall E O W L R K, static_ready_iff_pdflatex_stmt E O W L R K.
Proof.
  intros E O W L R K oracle Hob d cfg B Hparse Hfe.
  exact (ready_iff_at E O W L R K oracle Hob d cfg B Hparse (faithful_agrees_at _ _ _ _ _ Hfe d)).
Qed.

Theorem not_ready : forall E O W L R K, static_not_ready_pdflatex_stmt E O W L R K.
Proof.
  intros E O W L R K oracle Hob d cfg B rc pdf err Hparse Hfe.
  exact (not_ready_at E O W L R K oracle Hob d cfg B rc pdf err Hparse
                      (faithful_agrees_at _ _ _ _ _ Hfe d)).
Qed.

Theorem cause : forall E O W L R K, static_cause_pdflatex_stmt E O W L R K.
Proof.
  intros E O W L R K oc Hob d cfg B rc pdf err Hparse Hfc.
  exact (cause_at E O W L R K oc Hob d cfg B rc pdf err Hparse (faithful_cause_at _ _ _ _ _ Hfc d)).
Qed.

(* ------------------------------------------------------------- treatments *)

(* A relation contained in equality has equality as its reflexive, symmetric and
   transitive closure (review 8's Upper.v, rst_eq). *)
Theorem rst_eq : forall (A : Type) (r : A -> A -> Prop), (forall x y, r x y -> x = y) ->
  forall x y, clos_refl_sym_trans A r x y -> x = y.
Proof.
  intros A r Hr x y H. induction H as [x y H|x|x y _ IH|x y z _ IH1 _ IH2];
    [exact (Hr _ _ H)|reflexivity|symmetry; exact IH|congruence].
Qed.

Section TreatmentFacts.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

(* Inv is an invariant: it holds wherever a run from one of its configurations goes, and
   so on every configuration some pass reaches (review 6: `Reached c -> Inv c` was
   version 6's first conjunct; it is now a consequence). *)
Lemma inv_reach : ObsAdmissible12 W L R Inv same_obs ->
  forall a b, Inv a -> Reach R a b -> Inv b.
Proof.
  intros Ha a b Hi H. revert Hi.
  induction H as [c|c c1 c' Hs _ IH]; intros Hi; [exact Hi|].
  exact (IH (adm12_step _ _ _ _ _ Ha c c1 Hi Hs)).
Qed.

Theorem reached_inv : ObsAdmissible12 W L R Inv same_obs -> forall c, Reached W R c -> Inv c.
Proof.
  intros Ha c [d [fs Hr]]. exact (inv_reach Ha _ _ (adm12_start _ _ _ _ _ Ha d fs) Hr).
Qed.

(* Inv is NOT a free parameter (version 9; review 8, R8F-2): an admissible Inv is exactly
   the configurations some run reaches from a reached configuration or from one of its
   twins. adm_start, adm_step and adm_inv_lower give one inclusion, adm_inv_upper the
   other. So part (3) chooses only same_obs, and [twin] fixes Inv (through twinK, the twins
   that keep what same_obs must keep, since version 12). *)
Theorem inv_determined : ObsAdmissible12 W L R Inv same_obs ->
  forall c, Inv c <-> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twinK L R c0 c1) /\ Reach R c1 c.
Proof.
  intros Ha c. split; [exact (adm12_inv_upper _ _ _ _ _ Ha c)|].
  intros (c0 & c1 & Hr & Ht & Hc). apply (inv_reach Ha c1 c); [|exact Hc].
  destruct Ht as [->|Ht]; [exact (reached_inv Ha c0 Hr)|exact (adm12_inv_lower _ _ _ _ _ Ha c0 c1 Hr Ht)].
Qed.

(* step is a function, so a run ends in at most one way. *)
Lemma halts_functional : forall (P Q P' Q' : conf R -> Prop) c code st code' st',
  HaltsBefore R P Q c code st -> HaltsBefore R P' Q' c code' st' -> code = code' /\ st = st'.
Proof.
  intros P Q P' Q' c code st code' st' H. revert code' st'.
  induction H as [c code st _ Hs | c c1 code st _ Hs _ _ IH]; intros code' st' H';
    inversion H' as [c0 code0 st0 _ Hs0 | c0 c10 code0 st0 _ Hs0 _ H1]; subst;
    rewrite Hs in Hs0; try discriminate.
  - injection Hs0 as -> ->. auto.
  - injection Hs0 as <-. exact (IH _ _ H1).
Qed.

Theorem runends_functional : forall c rc pdf err rc' pdf' err',
  RunEnds O R c rc pdf err -> RunEnds O R c rc' pdf' err' ->
  rc = rc' /\ pdf = pdf' /\ err = err'.
Proof.
  intros c rc pdf err rc' pdf' err' [st [Hh [Hp He]]] [st' [Hh' [Hp' He']]].
  destruct (halts_functional _ _ _ _ _ _ _ _ _ Hh Hh') as [-> ->]. subst. auto.
Qed.

(* Version 12 (review 11, R11F-1): a configuration's graded outcome, in a role, is unique. *)
Theorem graded_functional : fuel_monotone_stmt E ->
  forall d ro c v e v' e', GradedIn E O W R d ro c v e -> GradedIn E O W R d ro c v' e' ->
    v = v' /\ e = e'.
Proof.
  intros Hm d ro c v e v' e' (rc & st & Hh & H1) (rc' & st' & Hh' & H2).
  destruct (halts_functional _ _ _ _ _ _ _ _ _ Hh Hh') as [<- <-].
  destruct ro as [k|].
  - exact (loopafter_functional _ (pass_functional E O W Hm d) _ _ _ _ _ _ H1 H2).
  - destruct H1 as [-> ->]. destruct H2 as [-> ->]. auto.
Qed.

(* On a pass's own run, from its start, the graded outcome is the protocol's: the loop's
   pass k from files fs grades as LoopRel from fs, and d's first pass as Protocol. *)
Theorem graded_from_start : ai7_agrees_stmt E R ->
  forall d k fs v e,
    GradedIn E O W R d (RLoop k) (start R (pass_io W d fs)) v e <->
    LoopRel (Pass E O W d) k fs v e.
Proof.
  intros Hai d k fs v e.
  destruct (Hai (pass_io W d fs)) as [_ [Hhalt _]]. split.
  - intros (rc & st & Hh & Ha). apply (proj2 (looprel_after _ _ _ _ _ _)).
    exists (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)). split; [|exact Ha].
    destruct (proj2 (Hhalt rc st) Hh) as [fuel Hj].
    exists fuel, rc, st. split; [exact Hj|reflexivity].
  - intros H. destruct (proj1 (looprel_after _ _ _ _ _ _) H)
      as (po & (fuel & code & st & Hj & ->) & Ha).
    exists code, st. split; [|exact Ha]. apply (proj1 (Hhalt code st)). exists fuel; exact Hj.
Qed.

Theorem graded_protocol : ai7_agrees_stmt E R ->
  forall d v e,
    GradedIn E O W R d (RLoop 0) (start R (pass_io W d (io_fs (w_doc_io W d)))) v e <->
    Protocol E O W d v e.
Proof. intros Hai d v e. exact (graded_from_start Hai d 0 _ v e). Qed.

(* A stack of the shape Bnd reads has a twin of the same shape. *)
Lemma shape_bnd : forall tau m l co s lvs',
  map lv_shape lvs' =
    map lv_shape (map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau ++
                  [LvFile m l co s; LvTerminal]) ->
  exists tau' m' l' co' s',
    lvs' = map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau' ++
           [LvFile m' l' co' s'; LvTerminal].
Proof.
  induction tau as [|[p r] tau IH]; intros m l co s lvs' H; simpl in H.
  - destruct lvs' as [|x [|y [|z lvs']]]; simpl in H; try discriminate.
    destruct x as [|m' l' co' s'|ty sp rs]; simpl in H; try discriminate.
    destruct y as [| | ty sp rs]; simpl in H; try discriminate.
    exists [], m', l', co', s'. reflexivity.
  - destruct lvs' as [|x lvs']; simpl in H; [discriminate|].
    destruct x as [|m' l' co' s'|ty sp rs]; simpl in H; try discriminate.
    injection H as Hty Ht. subst ty.
    destruct (IH m l co s lvs' Ht) as [tau' [m' [l' [co' [s' ->]]]]].
    exists ((sp, rs) :: tau'), m', l', co', s'. reflexivity.
Qed.

Lemma disp_present : forall o o' : option (option (Z * Z * Z)),
  disp_shape o = disp_shape o' -> forall p, o = Some p -> exists p', o' = Some p'.
Proof. intros [o|] [o'|] H p Hp; try discriminate; eauto. Qed.

(* Keeps keeps the boundaries (version 13: factored out of admissible_boundary, for the version 12
   and version 13 bounds alike; a decision return's twin is one, by Keeps' dret conjunct). *)
Lemma keeps_boundary : forall c c', Keeps L R c c' -> AtBoundary L R c -> AtBoundary L R c'.
Proof.
  intros c c' Hk Hb.
  destruct Hk as [Hd [Hl [Hp [Hst [_ [_ [_ [Hdr Hdc]]]]]]]].
  destruct Hb as [[m [l [co [s [t [p [Hd0 Hst0]]]]]]] |
                 [[ty [sp [r [dep [p [Hd0 [below [Hst0 Hlen]]]]]]]] |
                 [[e He] | [[b Hb] | [[k Hk] | [k Hk]]]]]].
  - left. destruct (disp_present _ _ Hd _ Hd0) as [p' Hd'].
    rewrite Hst0 in Hst. destruct (l_stack L (store R c')) as [lvs'|] eqn:Hl'; [|discriminate].
    injection Hst as Hst. symmetry in Hst.
    destruct (shape_bnd _ _ _ _ _ _ Hst) as [tau' [m' [l' [co' [s' Heq]]]]].
    exists m', l', co', s', tau', p'. split; [exact Hd'|]. rewrite Hl', Heq. reflexivity.
  - right; left. destruct (disp_present _ _ Hd _ Hd0) as [p' Hd'].
    rewrite Hst0 in Hst. destruct (l_stack L (store R c')) as [lvs'|] eqn:Hl'; [|discriminate].
    injection Hst as Hst. destruct lvs' as [|x below']; simpl in Hst; [discriminate|].
    destruct x as [|m' l' co' s'|ty' sp' r']; simpl in Hst; try discriminate.
    injection Hst as Hty Hbelow. subst ty'.
    exists ty, sp', r', dep, p'. split; [exact Hd'|]. exists below'. split; [exact Hl'|].
    rewrite <- Hlen. rewrite <- (map_length lv_shape below), <- (map_length lv_shape below').
    rewrite Hbelow. reflexivity.
  - right; right; left. rewrite He in Hl. destruct (lev R c') as [e'|]; [exists e'; reflexivity|].
    destruct e; discriminate.
  - right; right; right; left. exists b. rewrite <- Hp. exact Hb.
  - right; right; right; right; left. exists k. rewrite <- Hdr. exact Hk.
  - right; right; right; right; right. exists k. rewrite <- Hdc. exact Hk.
Qed.

(* An admissible observer equivalence keeps the boundaries. *)
Lemma admissible_boundary : ObsAdmissible12 W L R Inv same_obs ->
  forall c c', same_obs c c' -> AtBoundary L R c -> AtBoundary L R c'.
Proof.
  intros Ha c c' Hs Hb. exact (keeps_boundary c c' (adm12_keeps _ _ _ _ _ Ha c c' Hs) Hb).
Qed.

(* The per-case fact: the case the fold selects for abstract state a, at a boundary where u
   occurs, is sound at every configuration of Inv that same_obs relates to it and from
   which the model halts. It is cache_sound moved along the closure, and says nothing
   about verdicts (review 5, R5M-5); treatment_outside_if_split below is what closure
   does to a verdict. *)
Theorem treatment_case_blind : forall K : Kernel L R,
  ObsAdmissible12 W L R Inv same_obs -> Treatment12 E O W L R Inv same_obs K ->
  forall key cs B u a c c' r,
    In (key, cs) (k_cache K) -> k_sk_eqb K (key_kind key) (sg_kind u) = true ->
    k_key_agrees K a key = true ->
    select L R K a u cs = SelOk _ r ->
    k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    Inv c -> Inv c' -> same_obs c c' -> Halts R c' ->
    SoundRes O L R K (SegEnd L R K (k_open K a) B u c') u a c' r.
Proof.
  intros K Ha [Hob [_ [_ [Hg [Ho Hk]]]]] key cs B u a c c' r Hin Hsk Hka Hsel Hgc Hbc Hoc
         Hi Hi' Hs Hh.
  assert (Hg' : k_gamma K a c') by exact (Hg a c c' Hi Hi' Hs Hh Hgc).
  assert (Hb' : AtBoundary L R c') by exact (admissible_boundary Ha c c' Hs Hbc).
  assert (Ho' : k_occurs K B u c') by exact (Ho B u c c' Hi Hi' Hs Hh Hoc).
  eapply (ob_cache _ _ _ _ _ _ Hob key cs Hin B u c' a r Hsk); try eassumption.
  - exact (ob_keys _ _ _ _ _ _ Hob a key c' Hka Hg').
  - exact (select_firstcase L R K (ob_guard _ _ _ _ _ _ Hob) a u cs r B c' Hsel Hg' Hb' Ho').
Qed.

Lemma until_eq_end : forall (P Q : conf R -> Prop) a b,
  Until R P Q a b -> Until R (fun x => x = b) Q a b.
Proof.
  intros P Q a b H.
  assert (Hpb : P b) by (destruct (until_inv _ _ _ _ _ H) as [_ [x [_ [_ Hp]]]]; exact Hp).
  revert Hpb. induction H as [c c1 Hq Hs Hp | c c1 c' Hq Hs Hnp Hu IH]; intros Hpb.
  - eapply until_one; [exact Hq|exact Hs|reflexivity].
  - eapply until_more; [exact Hq|exact Hs| |exact (IH Hpb)].
    intros Heq. subst. exact (Hnp Hpb).
Qed.

Lemma retry_first_outside : forall {Fx : Type} (pass : Fx -> PassRes Fx) n f w,
  pass f = POutside w -> retry pass (S n) f = KOutside w.
Proof. intros Fx pass n f w H. unfold retry. rewrite loop_dec_S, H. reflexivity. Qed.

(* What closure does to a verdict: a treatment is Outside on every document whose
   body-start classes are split, on a pass the protocol runs, over twins of Inv whose graded
   outcomes differ. Used: the kernel following the protocol to that pass (kernel_role, from
   kpass_exact and the protocol's functionality), the closure of γ toward halting twins,
   the pinned body start (never late), the admissible boundary, the run lemmas on Inv
   (Section Compose with G := Inv), and that a graded outcome is unique. The twin need not
   be reached by any run (review 6, R6C-2, A6-1). Version 12 (review 11, R11F-1): the
   twin's later passes are pdfTeX's own from the files its run leaves, which the kernel's
   abstract files describe (kpass_exact quantifies over every file system they allow), so
   no Obligation was added. *)
Theorem treatment_outside_if_split : forall d,
  ObsAdmissible12 W L R Inv same_obs -> BodySplit E O W L R Inv same_obs d ->
  forall K : Kernel L R, Treatment12 E O W L R Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha (ro & fs & Hruns & Hsplit) K [Hob [_ [Hpin [Hg _]]]].
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  destruct (is_outside (decide L R K cfg B)) eqn:Hout; [reflexivity|exfalso].
  destruct (kernel_role E O W L R K Hob d cfg B Hp Hout ro fs Hruns)
    as (f & Hgf & Hno & v0 & e0 & Hc).
  destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|apply (Hno WPreamble); unfold kpass; rewrite Ha0; reflexivity].
  assert (Hk : kpass L R K cfg B f = fold L R K (k_fuel K) B [([], a)] [])
    by (unfold kpass; rewrite Ha0; reflexivity).
  rewrite Hk in Hno, Hc.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hp Hgf Ha0) as [c [Hu [Hb0 [_ Hg0]]]].
  destruct (Hpin d cfg B f fs a c Hp Hgf Ha0 Hu) as [_ Hu'].
  destruct (Hsplit c (until_eq_end _ _ _ _ Hu') Hb0)
    as (c' & Hi' & Hs & v & e & v' & e' & G1 & G2 & Hne).
  assert (Hic : Inv c)
    by exact (inv_reach Ha _ _ (adm12_start _ _ _ _ _ Ha d fs) (until_reach _ _ _ _ _ Hu)).
  assert (Hh' : Halts R c') by (destruct G2 as (rc & st & Hh & _); exists rc, st; exact Hh).
  assert (Hgc' : k_gamma K a c') by exact (Hg a c c' Hic Hi' Hs Hh' Hg0).
  assert (Hbc' : AtBoundary L R c') by exact (admissible_boundary Ha c c' Hs Hb0).
  pose proof (main E O W L R K Inv (adm12_step _ _ _ _ _ Ha) (adm12_height _ _ _ _ _ Ha) Hob
                   B _ (k_fuel K) Hno) as [Hm _].
  destruct (Hm [([], a)] [] [] a c (in_eq _ _) Hic Hg0 Hb0 I eq_refl) as (rc1 & st1 & Hh1 & He1).
  destruct (Hm [([], a)] [] [] a c' (in_eq _ _) Hi' Hgc' Hbc' I eq_refl) as (rc2 & st2 & Hh2 & He2).
  assert (G1' : GradedIn E O W R d ro c v0 e0)
    by (exists rc1, st1; split; [exact Hh1|exact (Hc _ _ _ _ He1)]).
  assert (G2' : GradedIn E O W R d ro c' v0 e0)
    by (exists rc2, st2; split; [exact Hh2|exact (Hc _ _ _ _ He2)]).
  destruct (graded_functional (ob_fuel _ _ _ _ _ _ Hob) _ _ _ _ _ _ _ G1 G1') as [-> ->].
  destruct (graded_functional (ob_fuel _ _ _ _ _ _ Hob) _ _ _ _ _ _ _ G2 G2') as [-> ->].
  apply Hne. auto.
Qed.

(* So the KILL fires on a document the model decides wherever its body-start class is
   split (Split.v builds one, over a twin no run reaches, on the confirming pass). *)
Theorem kill_of_split : forall d,
  ObsAdmissible12 W L R Inv same_obs -> BodySplit E O W L R Inv same_obs d ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  ai0c_kill12_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha Hsplit HK0. split; [exact Ha|]. split; [exact HK0|]. split; [left; exact Hsplit|].
  intros K HK. exact (treatment_outside_if_split d Ha Hsplit K HK).
Qed.

(* Version 11 (review 10, R10F-3): a treatment is Outside on every document split at ONE page
   builder entry after a statement body start (PageSplit). Used: kernel_role (the kernel's
   pass in that role, and one graded outcome after every outcome its result allows), the
   pinned body start (so the kernel's body start is at or before c_b), main_trace (the fold
   resumes c_s in a state a' with γ a' c_s, with the pass's own value from there),
   page_segments_stmt's second conjunct (no frame is open there), the closure of γ toward
   the halting twin, the admissible boundary, main at both configurations, and that a
   graded outcome is unique. Version 12 (review 11, R11F-1): the split is in the GRADED
   outcome, on any pass the protocol runs. *)
Theorem treatment_outside_if_page_split : forall d,
  ObsAdmissible12 W L R Inv same_obs -> PageSplit E O W L R Inv same_obs d ->
  forall K : Kernel L R, Treatment12 E O W L R Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha Hsplit K [Hob [Hdr [Hpin [Hg _]]]].
  destruct Hsplit as (ro & fs & c_b & c_s & Hruns & Hrb & Hbs & Hbcs & Hps & c' & Hi' & Hs &
                      v & e & v' & e' & G1 & G2 & Hne).
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  destruct (is_outside (decide L R K cfg B)) eqn:Hout; [reflexivity|exfalso].
  destruct (kernel_role E O W L R K Hob d cfg B Hp Hout ro fs Hruns)
    as (f & Hgf & Hno & v0 & e0 & Hc).
  destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|apply (Hno WPreamble); unfold kpass; rewrite Ha0; reflexivity].
  assert (Hk : kpass L R K cfg B f = fold L R K (k_fuel K) B [([], a)] [])
    by (unfold kpass; rewrite Ha0; reflexivity).
  rewrite Hk in Hno, Hc.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hp Hgf Ha0) as [c [Hu [Hb0 [_ Hg0]]]].
  destruct (Hpin d cfg B f fs a c Hp Hgf Ha0 Hu) as [_ Hu'].
  (* the kernel's body start c is at or before the statement body start c_b *)
  assert (Hcb : Reach R c c_b).
  { destruct (until_inv _ _ _ _ _ Hu') as [Hq0 [x [Hx [Hsx _]]]].
    destruct (reach_last _ _ _ Hrb) as [Heq|[y [Hy Hsy]]].
    - exfalso. rewrite <- Heq in Hbs. exact (Hq0 Hbs).
    - destruct (strict_split _ _ _ _ _ Hx Hsx _ _ Hy Hsy) as [[_ Hn]|Hr];
        [exfalso; exact (Hn Hbs)|exact Hr]. }
  assert (Hcs : Reach R c c_s) by exact (reach_trans _ _ _ _ Hcb Hbcs).
  assert (Hic : Inv c)
    by exact (inv_reach Ha _ _ (adm12_start _ _ _ _ _ Ha d fs) (until_reach _ _ _ _ _ Hu)).
  destruct (main_trace E O W L R K Inv (adm12_step _ _ _ _ _ Ha) (adm12_height _ _ _ _ _ Ha) Hob
              B _ (k_fuel K) Hno) as [Ht _].
  destruct (Ht [([], a)] [] [] a c (in_eq _ _) Hic Hg0 Hb0 I eq_refl c_s Hcs Hps)
    as (n' & wl' & acc' & fr' & a' & Hga' & Hf').
  destruct (proj2 (dr13_page _ _ _ _ Hdr) a' c_s Hga' Hps) as [Hop Hpop].
  pose proof (fold_no_frames L R K B _ n' wl' acc' fr' a' Hno Hf' Hop Hpop) as Hfr.
  subst fr'.
  assert (Hics : Inv c_s) by exact (inv_reach Ha _ _ Hic Hcs).
  assert (Hh' : Halts R c') by (destruct G2 as (rc & st & Hh & _); exists rc, st; exact Hh).
  assert (Hgc' : k_gamma K a' c') by exact (Hg a' c_s c' Hics Hi' Hs Hh' Hga').
  assert (Hbs' : AtBoundary L R c_s) by (right; right; right; left; exists true; exact Hps).
  assert (Hbc' : AtBoundary L R c') by exact (admissible_boundary Ha c_s c' Hs Hbs').
  pose proof (main E O W L R K Inv (adm12_step _ _ _ _ _ Ha) (adm12_height _ _ _ _ _ Ha) Hob
                   B _ n' Hno) as [Hm _].
  destruct (Hm _ _ [] a' c_s (in_eq _ _) Hics Hga' Hbs' I Hf') as (rc1 & st1 & Hh1 & He1).
  destruct (Hm _ _ [] a' c' (in_eq _ _) Hi' Hgc' Hbc' I Hf') as (rc2 & st2 & Hh2 & He2).
  assert (G1' : GradedIn E O W R d ro c_s v0 e0)
    by (exists rc1, st1; split; [exact Hh1|exact (Hc _ _ _ _ He1)]).
  assert (G2' : GradedIn E O W R d ro c' v0 e0)
    by (exists rc2, st2; split; [exact Hh2|exact (Hc _ _ _ _ He2)]).
  destruct (graded_functional (ob_fuel _ _ _ _ _ _ Hob) _ _ _ _ _ _ _ G1 G1') as [-> ->].
  destruct (graded_functional (ob_fuel _ _ _ _ _ _ Hob) _ _ _ _ _ _ _ G2 G2') as [-> ->].
  apply Hne. auto.
Qed.

(* So the KILL fires on a document the model decides wherever one page builder entry after
   its body start is split (Sentinels.v §G builds one where BodySplit fails at the first
   boundary, §H (b) one that shows only through a later pass's files). *)
Theorem kill_of_page_split : forall d,
  ObsAdmissible12 W L R Inv same_obs -> PageSplit E O W L R Inv same_obs d ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  ai0c_kill12_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha Hsplit HK0. split; [exact Ha|]. split; [exact HK0|]. split; [right; exact Hsplit|].
  intros K HK. exact (treatment_outside_if_page_split d Ha Hsplit K HK).
Qed.

(* Version 13 (review 12, R12K-1): the KILL's last conjunct is a THEOREM of the others: where
   a pinned kernel decides d and d is split (BodySplit or PageSplit), every treatment is
   Outside, by the two theorems above. So the KILL is exactly its first three conjuncts
   (kill_iff_split), and it implies version 12's reading (kill_v12), whose three conjuncts
   it keeps. The next part replaces the split by DecisionSplit. *)
Theorem kill_of_splits : forall d,
  ObsAdmissible12 W L R Inv same_obs ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  (BodySplit E O W L R Inv same_obs d \/ PageSplit E O W L R Inv same_obs d) ->
  ai0c_kill12_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha HK0 [Hs|Hs]; [exact (kill_of_split d Ha Hs HK0)|exact (kill_of_page_split d Ha Hs HK0)].
Qed.

Theorem kill_iff_split : forall d,
  ai0c_kill12_stmt E O W L R Inv same_obs d <->
  ObsAdmissible12 W L R Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (BodySplit E O W L R Inv same_obs d \/ PageSplit E O W L R Inv same_obs d).
Proof.
  intros d. split.
  - intros (Ha & HK0 & Hs & _). auto.
  - intros (Ha & HK0 & Hs). exact (kill_of_splits d Ha HK0 Hs).
Qed.

Theorem kill_v12 : forall d,
  ai0c_kill12_stmt E O W L R Inv same_obs d ->
  ObsAdmissible12 W L R Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (forall K : Kernel L R, Treatment12 E O W L R Inv same_obs K ->
     is_outside (decide_doc L R K d) = true).
Proof. intros d (Ha & HK0 & _ & Hall). auto. Qed.

(* Version 13 (review 12, R12K-2): a verdict-only split is a split, so the verdict-only KILL
   is a KILL (kill_v_kill), and its last conjunct too is a theorem of the others
   (kill_v_of_splits, kill_v_iff_split). *)
Theorem body_split_of_v : forall d,
  BodySplitV E O W L R Inv same_obs d -> BodySplit E O W L R Inv same_obs d.
Proof.
  intros d (ro & fs & Hruns & H). exists ro, fs. split; [exact Hruns|].
  intros c Hnl Hb. destruct (H c Hnl Hb) as (c' & Hi & Hs & v & e & v' & e' & G1 & G2 & Hne).
  exists c'. split; [exact Hi|]. split; [exact Hs|].
  exists v, e, v', e'. split; [exact G1|]. split; [exact G2|]. intros [Hv _]. exact (Hne Hv).
Qed.

Theorem page_split_of_v : forall d,
  PageSplitV E O W L R Inv same_obs d -> PageSplit E O W L R Inv same_obs d.
Proof.
  intros d (ro & fs & c_b & c_s & Hruns & Hrb & Hbs & Hbcs & Hps & c' & Hi & Hs &
            v & e & v' & e' & G1 & G2 & Hne).
  exists ro, fs, c_b, c_s. split; [exact Hruns|]. split; [exact Hrb|]. split; [exact Hbs|].
  split; [exact Hbcs|]. split; [exact Hps|]. exists c'. split; [exact Hi|]. split; [exact Hs|].
  exists v, e, v', e'. split; [exact G1|]. split; [exact G2|]. intros [Hv _]. exact (Hne Hv).
Qed.

Theorem kill_v_of_splits : forall d,
  ObsAdmissible12 W L R Inv same_obs ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  (BodySplitV E O W L R Inv same_obs d \/ PageSplitV E O W L R Inv same_obs d) ->
  ai0c_kill12_v_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha HK0 Hs. split; [exact Ha|]. split; [exact HK0|]. split; [exact Hs|].
  intros K HK. destruct Hs as [Hs|Hs].
  - exact (treatment_outside_if_split d Ha (body_split_of_v d Hs) K HK).
  - exact (treatment_outside_if_page_split d Ha (page_split_of_v d Hs) K HK).
Qed.

Theorem kill_v_iff_split : forall d,
  ai0c_kill12_v_stmt E O W L R Inv same_obs d <->
  ObsAdmissible12 W L R Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (BodySplitV E O W L R Inv same_obs d \/ PageSplitV E O W L R Inv same_obs d).
Proof.
  intros d. split.
  - intros (Ha & HK0 & Hs & _). auto.
  - intros (Ha & HK0 & Hs). exact (kill_v_of_splits d Ha HK0 Hs).
Qed.

Theorem kill_v_kill : forall d,
  ai0c_kill12_v_stmt E O W L R Inv same_obs d -> ai0c_kill12_stmt E O W L R Inv same_obs d.
Proof.
  intros d (Ha & HK0 & [Hs|Hs] & Hall); (split; [exact Ha|]); (split; [exact HK0|]);
    (split; [|exact Hall]); [left; exact (body_split_of_v d Hs)|right; exact (page_split_of_v d Hs)].
Qed.

(* PASS and KILL are graded under ONE (Inv, same_obs): a member PASS lists is never a
   KILL witness (review 6, R6C-3, R6M-4). Re-proved for version 8's member conditions. *)
Theorem pass_kill_exclusive : forall battery members d,
  ai0c_pass12_stmt E O W L R Inv same_obs battery members -> In d members ->
  ~ ai0c_kill12_stmt E O W L R Inv same_obs d.
Proof.
  intros battery members d [_ [K [HT [_ Hm]]]] Hin [_ [_ [_ Hall]]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [_ H1]]. rewrite (Hall K HT) in H1.
  discriminate.
Qed.

(* Under equality the KILL never fires, whatever Inv: the KILL's own K0 is then a
   treatment. So the KILL is entirely about what same_obs forgets (review 6, R6M-4;
   first proved by review 6's meaning lens, R6MEq.v). Since version 8 equality is also
   not admissible wherever a reached configuration has a twin other than itself
   (eq_not_admissible below). *)
Theorem kill_never_under_eq : forall d, ~ ai0c_kill12_stmt E O W L R Inv (@eq (conf R)) d.
Proof.
  intros d [_ [[K0 [Hob [Hdr [Hpin Ho]]]] [_ Hall]]].
  assert (HT : Treatment12 E O W L R Inv (@eq (conf R)) K0).
  { split; [exact Hob|]. split; [exact Hdr|]. split; [exact Hpin|].
    split; [intros a c c' _ _ Heq _ H; subst c'; exact H|].
    split; [intros B u c c' _ _ Heq _ H; subst c'; exact H|].
    intros key cs _ c c' _ _ Heq _ H; subst c'; exact H. }
  rewrite (Hall K0 HT) in Ho. discriminate.
Qed.

(* Where AI-7's twin relation is contained in equality (no node lists can differ), no
   KILL holds, whatever Inv and same_obs: ObsAdmissible's upper bound (adm_obs_upper)
   makes same_obs equality on Inv, so every closure holds and the KILL's own K0 is a
   treatment (version 9; review 8, R8F-2: fresh's kill_never_under_upper, Upper.v). So a
   KILL needs a [twin] other than equality: the KILL's meaning rests on [twin]. Since
   version 12 the premise is on twinK, which [twin] contains, so the theorem is stronger:
   a KILL needs a twin other than itself THAT KEEPS what same_obs keeps. *)
Theorem kill_needs_twin : forall d, (forall c c', twinK L R c c' -> c = c') ->
  ~ ai0c_kill12_stmt E O W L R Inv same_obs d.
Proof.
  intros d Htw [Ha [[K0 [Hob [Hdr [Hpin Ho]]]] [_ Hall]]].
  assert (Hcl : forall P : conf R -> Prop, ObsClosed12 R Inv same_obs P).
  { intros P c c' Hi Hi' Hs _ Hp.
    rewrite <- (rst_eq _ _ Htw _ _ (adm12_obs_upper _ _ _ _ _ Ha c c' Hi Hi' Hs)). exact Hp. }
  assert (HT : Treatment12 E O W L R Inv same_obs K0).
  { split; [exact Hob|]. split; [exact Hdr|]. split; [exact Hpin|].
    split; [intros a; apply Hcl|]. split; [intros B u; apply Hcl|]. intros key cs _; apply Hcl. }
  rewrite (Hall K0 HT) in Ho. discriminate.
Qed.

(* A document whose main file has no unique literal \begin{document} has no body start,
   so no pinned kernel decides it: it is neither a PASS member nor a KILL witness. This
   restates Pinned's first conjunct (review 6, R6M-6). *)
Theorem pinned_needs_body_start : forall (K : Kernel L R) d,
  Pinned W L R K -> Obligations E O W L R K -> body_pos (d_main d) = None ->
  is_outside (decide_doc L R K d) = true.
Proof.
  intros K d Hpin Hob Hnone.
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0.
  - exfalso. pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
    destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B _ _ a Hp Hinit Ha0) as [c [Hu _]].
    destruct (Hpin d cfg B _ _ a c Hp Hinit Ha0 Hu) as [Hb _]. contradiction.
  - rewrite (retry_first_outside _ 2 _ WPreamble); [reflexivity|].
    unfold kpass. rewrite Ha0. reflexivity.
Qed.

(* A KILL is about a document the model gives a verdict (so not a Stuck site, F21). It
   covers d only: on the KILL side a Stuck twin is excluded by ObsClosed and BodySplit
   (review 6, R6M-3); on the PASS side by TwinsHalt (review 7, R7C-1). *)
Theorem kill_has_verdict : forall d,
  ai0c_kill12_stmt E O W L R Inv same_obs d -> exists v e, Protocol E O W d v e.
Proof.
  intros d [_ [[K0 [Hob [_ [_ Ho]]]] _]].
  destruct (decider_exact E O W L R K0 Hob d Ho) as [HR HN].
  destruct (decide_doc L R K0 d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

(* So is every member PASS (3) lists: a document the model is Stuck on is GRAY (review 5,
   R5C-6). *)
Theorem pass_member_has_verdict : forall battery members,
  ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
  Forall (fun d => exists v e, Protocol E O W d v e) members.
Proof.
  intros battery members [_ [K [[Hob _] [_ Hm]]]].
  apply Forall_forall. intros d Hin. rewrite Forall_forall in Hm.
  destruct (Hm d Hin) as [_ [_ Ho]].
  destruct (decider_exact E O W L R K Hob d Ho) as [HR HN].
  destruct (decide_doc L R K d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

(* A kernel that decides d runs d's first pass: KPass holds from the document's own files
   (ob_init gives the abstract files' meaning there; without a start state the protocol
   is Outside at once). *)
Theorem decided_kpass : forall K : Kernel L R, Obligations E O W L R K ->
  forall d, is_outside (decide_doc L R K d) = false -> KPass L R K d (io_fs (w_doc_io W d)).
Proof.
  intros K Hob d Ho. unfold decide_doc in Ho.
  destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0.
  - exists cfg, B, (k_init_files K cfg), a. split; [exact Hp|].
    split; [exact (ob_init _ _ _ _ _ _ Hob d cfg B Hp)|exact Ha0].
  - exfalso. unfold decide, protocol_loop, max_passes in Ho.
    rewrite (retry_first_outside _ 2 _ WPreamble) in Ho; [discriminate|].
    unfold kpass. rewrite Ha0. reflexivity.
Qed.

(* A kernel that decides d also runs d's SECOND pass, from the files its first pass
   writes: whatever the first pass's rc, the loop runs kpass again from the abstract files
   it ends with (a confirming pass after rc 0, a retry otherwise; version 12: whether the
   kernel ended the first pass exactly or with PEndedRc), and a pass without a
   start state is Outside; kpass_exact gives that those abstract files describe the files
   the engine's first pass writes. So KPass holds there, and ReachesBody's and TwinsHalt's
   every-pass clauses bind on a file system that only a non-initial abstract file state
   may describe (version 9; review 8, R8F-4; Sentinels.v's two-pass toy). *)
Theorem decided_kpass_next : forall K : Kernel L R, Obligations E O W L R K ->
  forall d, is_outside (decide_doc L R K d) = false ->
  exists rc pdf err fs1, Pass E O W d (io_fs (w_doc_io W d)) (PO rc pdf err fs1) /\
                         KPass L R K d fs1.
Proof.
  intros K Hob d Ho. unfold decide_doc in Ho.
  destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (decide_decided L R K cfg B Ho) as (v & e & Hd).
  unfold max_passes in Hd. rewrite loop_dec_S in Hd.
  destruct (over_alts_decided _ _ _ _ _ Hd) as [Hno Hall].
  destruct (kpass_exact_gen E O W L R K Hob d cfg B (k_init_files K cfg) _ (io_fs (w_doc_io W d))
              Hp eq_refl Hno (ob_init _ _ _ _ _ _ Hob d cfg B Hp))
    as (rc & pdf & err & fs1 & Hpass & al & Hin & Hal).
  exists rc, pdf, err, fs1. split; [exact Hpass|].
  specialize (Hall al Hin).
  (* the end the real run's outcome lies in describes fs1 by its files f1 (version 13: of a
     set of alternatives too, since the set decides only where each of its ends does); a
     pass from f1 without a start state is Outside, which that end's continuation is not *)
  destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal;
    [destruct Hal as (_ & _ & _ & Hg1)|destruct Hal as (_ & Hg1)];
    (destruct (k_a0 K cfg f1) as [a|] eqn:Ha;
     [exists cfg, B, f1, a; split; [exact Hp|]; split; [exact Hg1|exact Ha]|exfalso]);
    (assert (Hk2 : kpass L R K cfg B f1 = POutside WPreamble)
       by (unfold kpass; rewrite Ha; reflexivity));
    unfold cont in Hall; revert Hall.
  - destruct (rc' =? 0)%Z; intros Hall; cbv beta iota in Hall;
      [|rewrite loop_dec_S in Hall]; rewrite Hk2 in Hall; simpl in Hall; discriminate Hall.
  - destruct rc0; intros Hall; cbv beta iota in Hall;
      [|rewrite loop_dec_S in Hall]; rewrite Hk2 in Hall; simpl in Hall; discriminate Hall.
Qed.

(* On a member whose twins halt (TwinsHalt), the closure toward halting twins is the
   UNRESTRICTED closure at every configuration its passes reach from which the model
   halts (review 7, R7C-1). *)
Theorem closed_on_member : forall (K : Kernel L R) d (P : conf R -> Prop),
  ObsAdmissible12 W L R Inv same_obs -> TwinsHalt W L R Inv same_obs K d ->
  ObsClosed12 R Inv same_obs P ->
  forall fs, KPass L R K d fs ->
  forall c, Reach R (start R (pass_io W d fs)) c -> Halts R c ->
  forall c', Inv c' -> same_obs c c' -> P c -> P c'.
Proof.
  intros K d P Ha Ht Hc fs Hk c Hr Hh c' Hi' Hs Hp.
  apply (Hc c c'); [|exact Hi'|exact Hs|exact (Ht fs Hk c Hr Hh c' Hi' Hs)|exact Hp].
  exact (inv_reach Ha _ _ (adm12_start _ _ _ _ _ Ha d fs) Hr).
Qed.

(* The unrestricted closure implies the closure toward halting twins: restricting it only
   ADDS treatments, so on the KILL side the restriction is conservative toward Stuck
   twins (review 7, R7C-1). *)
Theorem obs_closed_weaker : forall P : conf R -> Prop,
  (forall c c', Inv c -> Inv c' -> same_obs c c' -> P c -> P c') ->
  ObsClosed12 R Inv same_obs P.
Proof. intros P H c c' Hi Hi' Hs _ Hp. exact (H c c' Hi Hi' Hs Hp). Qed.

(* So a PASS's treatment cannot tell apart, by γ, occurrence or a cached key, any member's
   halting configuration from any of its Inv twins related by same_obs, Stuck twins
   included: PASS (3) no longer rests on the model being Stuck on a twin (review 7,
   R7C-1, R7StuckPass). *)
Theorem pass_closed_on_members : forall battery members,
  ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
  exists K : Kernel L R, Treatment12 E O W L R Inv same_obs K /\
    Forall (fun d => is_outside (decide_doc L R K d) = false /\
      forall fs, KPass L R K d fs ->
      forall c, Reach R (start R (pass_io W d fs)) c -> Halts R c ->
      forall c', Inv c' -> same_obs c c' ->
        (forall a, k_gamma K a c -> k_gamma K a c') /\
        (forall B u, k_occurs K B u c -> k_occurs K B u c') /\
        (forall key cs, In (key, cs) (k_cache K) -> KeyHolds L R K key c -> KeyHolds L R K key c'))
      members.
Proof.
  intros battery members [Ha [K [HT [_ Hm]]]]. exists K. split; [exact HT|].
  destruct HT as [_ [_ [_ [Hg [Ho Hk]]]]].
  eapply Forall_impl; [|exact Hm]. intros d [_ [Ht Hd]]. split; [exact Hd|].
  intros fs Hkp c Hr Hh c' Hi' Hs. split; [|split].
  - intros a. exact (closed_on_member K d _ Ha Ht (Hg a) fs Hkp c Hr Hh c' Hi' Hs).
  - intros B u. exact (closed_on_member K d _ Ha Ht (Ho B u) fs Hkp c Hr Hh c' Hi' Hs).
  - intros key cs Hin.
    exact (closed_on_member K d _ Ha Ht (Hk key cs Hin) fs Hkp c Hr Hh c' Hi' Hs).
Qed.

(* Every PASS member reaches its statement body start on its first pass and on every pass
   KPass describes, with the clause written out, so that weakening ReachesBody breaks
   Check.v's binding of this theorem (review 8, R8C-2's pass_members_reach_body). *)
Theorem pass_members_reach_body : forall battery members,
  ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
  exists K : Kernel L R, Treatment12 E O W L R Inv same_obs K /\
    Forall (fun d => is_outside (decide_doc L R K d) = false /\
      (exists c, Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c /\ BodyStart L R d c) /\
      forall fs, KPass L R K d fs ->
        exists c, Reach R (start R (pass_io W d fs)) c /\ BodyStart L R d c) members.
Proof.
  intros battery members [_ [K [HT [_ Hm]]]]. exists K. split; [exact HT|].
  eapply Forall_impl; [|exact Hm]. intros d [[H1 H2] [_ Hd]]. split; [exact Hd|]. split; assumption.
Qed.

End TreatmentFacts.

(* The LOWER bounds of ObsAdmissible, in Coq (review 7, R7F-2): equality and the reached
   configurations are no longer admissible choices wherever AI-7's twin relation relates
   a reached configuration to another one, resp. to an unreached one. *)
Section LowerBounds.
Variables (W : World) (L : Layout) (R : Resumable).

Theorem eq_not_admissible : forall c c', Reached W R c -> twinK L R c c' -> c' <> c ->
  forall Inv, ~ ObsAdmissible12 W L R Inv (@eq (conf R)).
Proof.
  intros c c' Hr Ht Hne Inv Ha.
  pose proof (reached_inv W L R Inv (@eq (conf R)) Ha c Hr) as Hi.
  pose proof (adm12_inv_lower _ _ _ _ _ Ha c c' Hr Ht) as Hi'.
  apply Hne. symmetry. exact (adm12_obs_lower _ _ _ _ _ Ha c c' Hi Hi' Ht).
Qed.

Theorem reached_not_admissible : forall c c', Reached W R c -> twinK L R c c' -> ~ Reached W R c' ->
  forall same_obs, ~ ObsAdmissible12 W L R (Reached W R) same_obs.
Proof.
  intros c c' Hr Ht Hn same_obs Ha. exact (Hn (adm12_inv_lower _ _ _ _ _ Ha c c' Hr Ht)).
Qed.

End LowerBounds.

(* Version 12 (review 11, R11F-2, R11X-1): the twins the bounds use keep what same_obs must
   keep, so the bounds cannot conflict with adm_keeps. Keeps is an equivalence, so it holds
   along every chain of twinK (keeps_chain): the upper bound adm_obs_upper's chains keep it.
   And wherever Inv meets its own five fields, the closure of twinK is an admissible
   same_obs (keeps_admissible): ObsAdmissible is then satisfiable, whatever the document.
   Under version 11's bounds, over every twin, one reached configuration with a twin of
   another \catcode refuted it for every (Inv, same_obs) (Sentinels.v §I, cat_conflict11). *)
Section Keeping.
Variables (W : World) (L : Layout) (R : Resumable).

Lemma keeps_refl : forall c, Keeps L R c c.
Proof. intros c. repeat split; auto. Qed.

Lemma keeps_sym : forall c c', Keeps L R c c' -> Keeps L R c' c.
Proof.
  intros c c' (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  repeat split; try (symmetry; assumption); try apply H5; try (intros b; symmetry; apply H6);
    assumption.
Qed.

Lemma keeps_trans : forall c1 c2 c3, Keeps L R c1 c2 -> Keeps L R c2 c3 -> Keeps L R c1 c3.
Proof.
  intros c1 c2 c3 (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9)
    (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  repeat split; try congruence; try (intros; apply G5, H5; assumption);
    try (intros; apply H5, G5; assumption); try (intros b; rewrite H6; apply G6).
Qed.

(* adm_keeps holds on every chain of the twins the bounds use. *)
Theorem keeps_chain : forall c c',
  clos_refl_sym_trans (conf R) (twinK L R) c c' -> Keeps L R c c'.
Proof.
  intros c c' H. induction H as [x y [_ Hk]|x|x y _ IH|x y z _ IH1 _ IH2].
  - exact Hk.
  - apply keeps_refl.
  - exact (keeps_sym _ _ IH).
  - exact (keeps_trans _ _ _ IH1 IH2).
Qed.

(* So the lower bounds cannot conflict with adm_keeps: for every Inv that meets its own
   bounds, the closure of twinK meets all eleven fields. *)
Theorem keeps_admissible : forall Inv : conf R -> Prop,
  (forall d fs, Inv (start R (pass_io W d fs))) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  (forall c c', Reached W R c -> twinK L R c c' -> Inv c') ->
  (forall c, Inv c -> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twinK L R c0 c1) /\ Reach R c1 c) ->
  ObsAdmissible12 W L R Inv (clos_refl_sym_trans (conf R) (twinK L R)).
Proof.
  intros Inv H1 H2 H3 H4 H5. constructor; try assumption.
  - intros c. apply rst_refl.
  - intros c c' H. apply rst_sym. exact H.
  - intros c1 c2 c3 Ha Hb. exact (rst_trans _ _ _ _ _ Ha Hb).
  - intros c c' _ _ H. apply rst_step. exact H.
  - intros c c' _ _ H. exact H.
  - exact keeps_chain.
Qed.

(* With the clause, review 11's conflicting premise is unsatisfiable: no twin the bounds use
   differs in a \catcode or in \endlinechar. *)
Theorem cat_conflict_unsat : forall c c' b, twinK L R c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b -> False.
Proof. intros c c' b [_ (_ & _ & _ & _ & _ & H & _)] Hne. exact (Hne (H b)). Qed.

Theorem endline_conflict_unsat : forall c c', twinK L R c c' ->
  l_endlinechar L (store R c) <> l_endlinechar L (store R c') -> False.
Proof. intros c c' [_ (_ & _ & _ & _ & _ & _ & H & _)] Hne. exact (Hne H). Qed.

(* For a Resumable whose twins all keep (every toy here), twinK is twin. *)
Lemma twinK_of_keeps : (forall c c', twin13 R LegalAll c c' -> Keeps L R c c') ->
  forall c c', twin13 R LegalAll c c' -> twinK L R c c'.
Proof. intros Hk c c' H. split; [exact H|exact (Hk c c' H)]. Qed.

Lemma rst_twinK_of_keeps : (forall c c', twin13 R LegalAll c c' -> Keeps L R c c') ->
  forall c c', clos_refl_sym_trans (conf R) (twin13 R LegalAll) c c' ->
    clos_refl_sym_trans (conf R) (twinK L R) c c'.
Proof.
  intros Hk c c' H. induction H as [x y H|x|x y _ IH|x y z _ IH1 _ IH2].
  - apply rst_step. exact (twinK_of_keeps Hk x y H).
  - apply rst_refl.
  - apply rst_sym. exact IH.
  - exact (rst_trans _ _ _ _ _ IH1 IH2).
Qed.

(* So for such a Resumable, version 11's eleven fields over [twin] give ObsAdmissible; twinK is
   then twin, so a toy's Inv written over [twin] (Sentinels.v's Ist, Ir, Il, Ip, Ih) is
   inv_determined's set. *)
Lemma admissible_of_keeps : forall (Inv : conf R -> Prop) (so : conf R -> conf R -> Prop),
  (forall c c', twin13 R LegalAll c c' -> Keeps L R c c') ->
  (forall d fs, Inv (start R (pass_io W d fs))) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  (forall c c', Reached W R c -> twin13 R LegalAll c c' -> Inv c') ->
  (forall c, Inv c -> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twin13 R LegalAll c0 c1) /\ Reach R c1 c) ->
  (forall c, so c c) -> (forall c c', so c c' -> so c' c) ->
  (forall c1 c2 c3, so c1 c2 -> so c2 c3 -> so c1 c3) ->
  (forall c c', Inv c -> Inv c' -> twin13 R LegalAll c c' -> so c c') ->
  (forall c c', Inv c -> Inv c' -> so c c' -> clos_refl_sym_trans (conf R) (twin13 R LegalAll) c c') ->
  (forall c c', so c c' -> Keeps L R c c') ->
  ObsAdmissible12 W L R Inv so.
Proof.
  intros Inv so Hk H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11. constructor; try assumption.
  - intros c c' Hr [Ht _]. exact (H4 c c' Hr Ht).
  - intros c Hi. destruct (H5 c Hi) as (c0 & c1 & Hr & Ht & Hc). exists c0, c1.
    split; [exact Hr|]. split; [|exact Hc].
    destruct Ht as [->|Ht]; [left; reflexivity|right; exact (twinK_of_keeps Hk _ _ Ht)].
  - intros c c' Hi Hi' [Ht _]. exact (H9 c c' Hi Hi' Ht).
  - intros c c' Hi Hi' Hs. exact (rst_twinK_of_keeps Hk _ _ (H10 c c' Hi Hi' Hs)).
Qed.

(* The toys' case: same_obs contains every twin, so its adm_keeps gives Keeps on twins. *)
Lemma admissible_of_so : forall (Inv : conf R -> Prop) (so : conf R -> conf R -> Prop),
  (forall c c', twin13 R LegalAll c c' -> so c c') ->
  (forall d fs, Inv (start R (pass_io W d fs))) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  (forall c c', Reached W R c -> twin13 R LegalAll c c' -> Inv c') ->
  (forall c, Inv c -> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twin13 R LegalAll c0 c1) /\ Reach R c1 c) ->
  (forall c, so c c) -> (forall c c', so c c' -> so c' c) ->
  (forall c1 c2 c3, so c1 c2 -> so c2 c3 -> so c1 c3) ->
  (forall c c', Inv c -> Inv c' -> twin13 R LegalAll c c' -> so c c') ->
  (forall c c', Inv c -> Inv c' -> so c c' -> clos_refl_sym_trans (conf R) (twin13 R LegalAll) c c') ->
  (forall c c', so c c' -> Keeps L R c c') ->
  ObsAdmissible12 W L R Inv so.
Proof.
  intros Inv so Hts H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11.
  apply admissible_of_keeps; try assumption.
  intros c c' Ht. exact (H11 c c' (Hts c c' Ht)).
Qed.

Lemma rst_twinK_twin : forall c c', clos_refl_sym_trans (conf R) (twinK L R) c c' ->
  clos_refl_sym_trans (conf R) (twin13 R LegalAll) c c'.
Proof.
  intros c c' H. induction H as [x y [H _]|x|x y _ IH|x y z _ IH1 _ IH2].
  - apply rst_step. exact H.
  - apply rst_refl.
  - apply rst_sym. exact IH.
  - exact (rst_trans _ _ _ _ _ IH1 IH2).
Qed.

End Keeping.

(* body_pos's line is TeX's, counted from 1: so a level at line 0 (the toys' state before
   the main file is read) is never at or past it. *)
Lemma locate_line : forall p n t, (length t <= n)%nat -> forall l c pre l' c' pre' r,
  locate p t l c pre = Some (l', c', pre', r) -> (l <= l')%Z.
Proof.
  intros p n. induction n as [|n IH]; intros t Hlen l c pre l' c' pre' r H.
  - destruct t as [|b t']; [|simpl in Hlen; lia].
    simpl in H. destruct (is_prefix p []); [injection H as <- _ _ _; lia|discriminate].
  - destruct t as [|b t'].
    + simpl in H. destruct (is_prefix p []); [injection H as <- _ _ _; lia|discriminate].
    + simpl in H. destruct (is_prefix p (b :: t')); [injection H as <- _ _ _; lia|].
      simpl in Hlen.
      destruct (b =? 13)%Z.
      * destruct t' as [|b2 t'']; [discriminate|]. simpl in Hlen.
        destruct (b2 =? 10)%Z.
        -- pose proof (IH t'' ltac:(lia) _ _ _ _ _ _ _ H). lia.
        -- pose proof (IH (b2 :: t'') ltac:(simpl; lia) _ _ _ _ _ _ _ H). lia.
      * destruct (b =? 10)%Z.
        -- pose proof (IH t' ltac:(lia) _ _ _ _ _ _ _ H). lia.
        -- pose proof (IH t' ltac:(lia) _ _ _ _ _ _ _ H). lia.
Qed.

Theorem body_pos_line : forall t bl bc, body_pos t = Some (bl, bc) -> (1 <= bl)%Z.
Proof.
  intros t bl bc H. unfold body_pos in H.
  destruct (pct_amp_line t || other_begin t); [discriminate|].
  destruct (locate begin_document t 1 0 []) as [[[[l c] pre] rest]|] eqn:E; [|discriminate].
  destruct (has_pair (92%Z :: pre) || existsb (Z.eqb 37) pre); [discriminate|].
  destruct (locate begin_document rest l (c + 16)%Z []); [discriminate|].
  injection H as <- _. exact (locate_line _ _ t (le_n _) _ _ _ _ _ _ _ E).
Qed.

(* A stack of two levels is the main file's level over the terminal with nothing above. *)
Lemma stack_two : forall (above : list LevelView) a b x y,
  above ++ [a; b] = [x; y] -> above = [] /\ a = x /\ b = y.
Proof.
  intros [|z [|z' above]] a b x y H; simpl in H.
  - injection H as -> ->. auto.
  - injection H as _ _ H. discriminate H.
  - injection H as _ _ H. destruct above; discriminate H.
Qed.

(* ------------------------------------- E. the loop agreement and the toys' verdicts *)

Local Open Scope Z_scope.

Ltac open_rel H :=
  unfold rel_of in H;
  match type of H with
  | match ?ps with _ => _ end =>
      destruct ps eqn:?; [contradiction | destruct H as [? [? [? ?]]]; subst | contradiction | contradiction]
  end.

(* Every derivation of LoopRel is the loop's decision: no extra verdicts. Version 13: stated on
   the decision (loop_dec), whose KVerdict retry is. *)
Lemma loop_sound {Fx : Type} (p : Fx -> PassRes Fx) :
  forall k f v e, LoopRel (rel_of p) k f v e ->
    forall n, (k < max_passes)%nat -> (k + n = max_passes)%nat -> loop_dec p n f = DDecided v e.
Proof.
  intros k f v e H. induction H as [k s rc pdf err s' Hp Hrc Hk
                                   | k s rc pdf err s' v e Hp Hrc Hk HL IH
                                   | k s pdf err s' rc2 pdf2 err2 s'' Hp1 Hp2];
    intros n Hlt Hn; unfold max_passes in *.
  - open_rel Hp. assert (n = 1%nat) by lia. subst n.
    rewrite loop_dec_S. match goal with E : p s = _ |- _ => rewrite E end. simpl.
    rewrite (proj2 (Z.eqb_neq _ _) Hrc). reflexivity.
  - open_rel Hp. destruct n as [|[|n]]; try lia.
    rewrite loop_dec_S. match goal with E : p s = _ |- _ => rewrite E end. simpl.
    rewrite (proj2 (Z.eqb_neq _ _) Hrc).
    exact (IH (S n) ltac:(lia) ltac:(lia)).
  - open_rel Hp1. open_rel Hp2. destruct n as [|n]; try lia.
    rewrite loop_dec_S. match goal with E : p s = PEnded 0 _ _ _ |- _ => rewrite E end. simpl.
    match goal with E : p s' = _ |- _ => rewrite E end. reflexivity.
Qed.

(* Every decision of the loop is derivable, for a pass function that states every pass's
   triple (version 12: rel_of relates a PEndedRc pass to no outcome; version 13: nor a set of
   alternatives, StatesTriple). *)
Lemma loop_complete {Fx : Type} (p : Fx -> PassRes Fx) :
  (forall f, StatesTriple (p f)) ->
  forall n k f v e, (S k + n = S max_passes)%nat -> (1 <= n)%nat ->
    loop_dec p n f = DDecided v e -> LoopRel (rel_of p) k f v e.
Proof.
  intros Hx. induction n as [|n IH]; intros k f v e Hn H1 Hd; [lia|]. unfold max_passes in *.
  rewrite loop_dec_S in Hd. pose proof (Hx f) as Hs.
  destruct (p f) as [w|rc pdf err f'|rc0 f'|alts] eqn:Ep; simpl in Hs; try contradiction;
    simpl in Hd; [discriminate|].
  revert Hd. destruct (rc =? 0) eqn:Ez; intros Hd; cbv beta iota in Hd.
  - apply Z.eqb_eq in Ez; subst rc. pose proof (Hx f') as Hs'.
    destruct (p f') as [w|rc2 pdf2 err2 f''|rc0 f''|alts] eqn:Ep2; simpl in Hs'; try contradiction;
      simpl in Hd; [discriminate|].
    injection Hd as <- <-.
    eapply lr_confirm with (s' := f') (s'' := f'').
    + unfold rel_of; rewrite Ep; repeat split.
    + unfold rel_of; rewrite Ep2; repeat split.
  - apply Z.eqb_neq in Ez. destruct n as [|n]; cbv beta iota in Hd.
    + injection Hd as <- <-.
      eapply lr_fail_last with (s' := f'); [unfold rel_of; rewrite Ep; repeat split | assumption | unfold max_passes; lia].
    + eapply lr_retry with (s' := f');
        [unfold rel_of; rewrite Ep; repeat split | assumption | unfold max_passes; lia|].
      exact (IH (S k) f' v e ltac:(unfold max_passes; lia) ltac:(lia) Hd).
Qed.

Theorem loop_rel_agrees : loop_rel_agrees_stmt.
Proof.
  intros Fx p f0 Hx. unfold protocol_loop, retry. split.
  - split.
    + intros H. destruct (loop_dec p max_passes f0) as [v e|w] eqn:Hd; [|discriminate].
      destruct v as [|rc pdf]; [|discriminate]. exists e.
      exact (loop_complete p Hx max_passes 0 f0 _ _ ltac:(reflexivity) ltac:(unfold max_passes; lia) Hd).
    + intros [e H].
      rewrite (loop_sound p 0 f0 VCompiles e H max_passes ltac:(unfold max_passes; lia) ltac:(reflexivity)).
      reflexivity.
  - intros rc pdf err. split.
    + intros H. destruct (loop_dec p max_passes f0) as [v e|w] eqn:Hd; [|discriminate].
      destruct v as [|rc' pdf']; [discriminate|]. injection H as -> -> ->.
      exact (loop_complete p Hx max_passes 0 f0 _ _ ltac:(reflexivity) ltac:(unfold max_passes; lia) Hd).
    + intros H.
      rewrite (loop_sound p 0 f0 _ _ H max_passes ltac:(unfold max_passes; lia) ltac:(reflexivity)).
      reflexivity.
Qed.

(* Version 13 (review 12, R12K-1): version 12's ends are the ONE-ALTERNATIVE cases of the new
   class. Rewriting every PEnded and PEndedRc pass as its set of one end (one_alt) changes no
   decision of the loop (loop_one_alt); a summary's Ends or EndsRc is sound exactly where its
   one-alternative EndsAlt is (sound_one_alt); and the fold ends a pass with the one-alternative
   form of version 12's result (res_one_alt). So every version 12 kernel, toy and mutant keeps
   its meaning. *)
Lemma over_alts_ext : forall (Fx : Type) (r : PassRes Fx) (k1 k2 : Alt Fx -> Decision),
  (forall al, k1 al = k2 al) -> over_alts r k1 = over_alts r k2.
Proof.
  intros Fx r k1 k2 H. destruct r as [w|rc pdf err f|rc0 f|alts]; simpl; try apply H; [reflexivity|].
  f_equal. apply map_ext. exact H.
Qed.

Lemma over_alts_one_alt : forall (Fx : Type) (r : PassRes Fx) (k : Alt Fx -> Decision),
  over_alts (one_alt r) k = over_alts r k.
Proof. intros Fx [w|rc pdf err f|rc0 f|alts] k; reflexivity. Qed.

Theorem loop_one_alt : forall (Fx : Type) (p : Fx -> PassRes Fx) n f,
  loop_dec (fun x => one_alt (p x)) n f = loop_dec p n f /\
  retry (fun x => one_alt (p x)) n f = retry p n f.
Proof.
  intros Fx p n. induction n as [|n IH]; intros f; [split; reflexivity|].
  assert (H : loop_dec (fun x => one_alt (p x)) (S n) f = loop_dec p (S n) f).
  { rewrite !loop_dec_S, over_alts_one_alt. apply over_alts_ext.
    intros [rc pdf err f'|rc0 f']; unfold cont.
    - destruct (rc =? 0)%Z; [rewrite over_alts_one_alt; reflexivity|].
      destruct n; [reflexivity|]. exact (proj1 (IH f')).
    - destruct rc0; [rewrite over_alts_one_alt; reflexivity|].
      destruct n; [reflexivity|]. exact (proj1 (IH f')). }
  split; [exact H|]. unfold retry. rewrite H. reflexivity.
Qed.

Theorem sound_one_alt : forall O L R (K : Kernel L R) endP u a c rc pdf err w rc0 w',
  (SoundRes O L R K endP u a c (Ends rc pdf err w) <->
   SoundRes O L R K endP u a c (EndsAlt [AExact rc pdf err w])) /\
  (SoundRes O L R K endP u a c (EndsRc rc0 w') <->
   SoundRes O L R K endP u a c (EndsAlt [ARc rc0 w'])).
Proof.
  intros O L R K endP u a c rc pdf err w rc0 w'. simpl. split; split.
  - intros (st & Hh & Hp & He & Hf). exists rc, st. split; [exact Hh|].
    exists (AExact rc pdf err w). split; [left; reflexivity|]. simpl. auto.
  - intros (rc' & st & Hh & al & [<-|[]] & Hal). simpl in Hal. destruct Hal as (-> & Hp & He & Hf).
    exists st. auto.
  - intros (rc' & st & Hh & Hz & Hf). exists rc', st. split; [exact Hh|].
    exists (ARc rc0 w'). split; [left; reflexivity|]. simpl. auto.
  - intros (rc' & st & Hh & al & [<-|[]] & Hal). simpl in Hal. destruct Hal as (Hz & Hf).
    exists rc', st. auto.
Qed.

Theorem res_one_alt : forall L R (K : Kernel L R) n B fr a rc pdf err w rc0 w',
  res L R K n B [] [] fr a (EndsAlt [AExact rc pdf err w]) =
    one_alt (res L R K n B [] [] fr a (Ends rc pdf err w)) /\
  res L R K n B [] [] fr a (EndsAlt [ARc rc0 w']) =
    one_alt (res L R K n B [] [] fr a (EndsRc rc0 w')).
Proof. intros L R K [|[|n]] B fr a rc pdf err w rc0 w'; split; reflexivity. Qed.

(* Version 14 (review 13, R13K-1; brief §1): THE ONE-BRANCH AND ONE-PATH CASES of the branching
   class. (a) The fold's result depends on its leaves only through their one-alternative form
   (fold_leaves_one_alt), so an Ends or EndsRc case and its one-alternative EndsAlt end a pass
   with the same one-alternative result wherever they stand in the worklist (res_one_alt_gen),
   and the loop decides the same on both (loop_one_alt, over_alts_one_alt). (b) Post is sound
   exactly where its one-branch Branches is, and EndsAlt (al :: als) exactly where Branches (BEnd
   al) (map BEnd als) is (sound_one_branch), and the fold computes the same on each pair
   (res_one_branch). (c) On a kernel whose cached cases hold no Branches (version 13's class,
   NoBranches), the fold from one item is version 13's fold, step for step and fuel for fuel
   (fold_one_path, with version 13's fold written out as fold13 and res13), so every version 13
   kernel's kpass and verdict are version 13's (kpass_one_path, decide_one_path). *)
Lemma alts_of_one_alt : forall (Fx : Type) (r : PassRes Fx), alts_of (one_alt r) = alts_of r.
Proof. intros Fx [w|rc pdf err f|rc0 f|alts]; reflexivity. Qed.

Lemma one_alt_leaves : forall (Fx : Type) (ls1 ls2 : list (PassRes Fx)),
  map one_alt ls1 = map one_alt ls2 -> one_alt (pass_of_leaves ls1) = one_alt (pass_of_leaves ls2).
Proof.
  intros Fx ls1 ls2 H.
  assert (Hc : concat (map alts_of ls1) = concat (map alts_of ls2)).
  { assert (E : forall ls : list (PassRes Fx), map alts_of ls = map alts_of (map one_alt ls)).
    { intros ls. rewrite map_map. apply map_ext. intros r. symmetry. apply alts_of_one_alt. }
    rewrite (E ls1), (E ls2), H. reflexivity. }
  destruct ls1 as [|l1 [|l1' ls1]]; destruct ls2 as [|l2 [|l2' ls2]]; simpl in H; try discriminate.
  - reflexivity.
  - injection H as H. exact H.
  - change (PEndedAlt (concat (map alts_of (l1 :: l1' :: ls1))) =
            PEndedAlt (concat (map alts_of (l2 :: l2' :: ls2)))).
    rewrite Hc. reflexivity.
Qed.

Theorem fold_leaves_one_alt : forall L R (K : Kernel L R) B n,
  (forall wl acc1 acc2, map one_alt acc1 = map one_alt acc2 ->
     one_alt (fold L R K n B wl acc1) = one_alt (fold L R K n B wl acc2)) /\
  (forall wl acc1 acc2 fr a r0, map one_alt acc1 = map one_alt acc2 ->
     one_alt (res L R K n B wl acc1 fr a r0) = one_alt (res L R K n B wl acc2 fr a r0)).
Proof.
  intros L R K B n. induction n as [|n [IHf IHr]].
  - split.
    + intros [|[fr a] wl] acc1 acc2 H;
        [rewrite !fold_nil; exact (one_alt_leaves _ _ _ H)|reflexivity].
    + intros; reflexivity.
  - split.
    + intros [|[fr a] wl] acc1 acc2 H; [rewrite !fold_nil; exact (one_alt_leaves _ _ _ H)|].
      simpl. destruct (k_popped K a) as [d|].
      * destruct fr as [|[d' k] fr']; [reflexivity|].
        destruct (Nat.eqb d d'); [exact (IHr _ _ _ _ _ _ H)|reflexivity].
      * destruct (negb (nat_list_eqb (k_open K a) (map fst fr))); [reflexivity|].
        destruct (k_cut K B a) as [u| |]; try reflexivity.
        destruct (lookup L R K (sg_kind u) a) as [cs|]; [|reflexivity].
        destruct (Nat.ltb K_cases (length cs)); [reflexivity|].
        destruct (select L R K a u cs) as [r0| |]; try reflexivity. exact (IHr _ _ _ _ _ _ H).
    + intros wl acc1 acc2 fr a r0 H.
      assert (Ha : forall ls, map one_alt (acc1 ++ ls) = map one_alt (acc2 ++ ls))
        by (intros ls; rewrite !map_app, H; reflexivity).
      destruct r0 as [w dd|rc pdf err w|rc0 w|alts|b bs|i j w_h k];
        [simpl|simpl|simpl|simpl|rewrite !res_branches_S|simpl].
      * destruct (k_cap_ok K a (dd a)); [exact (IHf _ _ _ H)|reflexivity].
      * exact (IHf _ _ _ (Ha _)).
      * exact (IHf _ _ _ (Ha _)).
      * exact (IHf _ _ _ (Ha _)).
      * destruct (br_caps_ok L R K a (b :: bs)); [exact (IHf _ _ _ (Ha _))|reflexivity].
      * exact (IHf _ _ _ H).
Qed.

Theorem res_one_alt_gen : forall L R (K : Kernel L R) n B wl acc fr a rc pdf err w rc0 w',
  one_alt (res L R K n B wl acc fr a (EndsAlt [AExact rc pdf err w])) =
    one_alt (res L R K n B wl acc fr a (Ends rc pdf err w)) /\
  one_alt (res L R K n B wl acc fr a (EndsAlt [ARc rc0 w'])) =
    one_alt (res L R K n B wl acc fr a (EndsRc rc0 w')).
Proof.
  intros L R K n B wl acc fr a rc pdf err w rc0 w'.
  destruct n as [|n]; [split; reflexivity|]. simpl.
  split; apply (proj1 (fold_leaves_one_alt L R K B n)); rewrite !map_app; reflexivity.
Qed.

Theorem sound_one_branch : forall O L R (K : Kernel L R) endP u a c w d al als,
  (SoundRes O L R K endP u a c (Post w d) <->
   SoundRes O L R K endP u a c (Branches (BPost w d) [])) /\
  (SoundRes O L R K endP u a c (EndsAlt (al :: als)) <->
   SoundRes O L R K endP u a c (Branches (BEnd al) (map BEnd als))).
Proof.
  intros O L R K endP u a c w d al als. simpl. split; split.
  - intros H Hf. pose proof (Forall_inv Hf) as Hb. simpl in Hb. destruct Hb as [Hcc Hcf].
    exists (BPost w d). split; [left; reflexivity|]. exact (H Hcc Hcf).
  - intros H Hcc Hcf.
    assert (Hf : Forall (BrCaps L R K a c) [BPost w d]) by (constructor; [split; assumption|constructor]).
    destruct (H Hf) as (br & [<-|[]] & Hbr). exact Hbr.
  - intros (rc & st & Hh & al' & Hin & Hal) _. exists (BEnd al'). split.
    + destruct Hin as [<-|Hin]; [left; reflexivity|right; apply in_map; exact Hin].
    + simpl. exists rc, st. auto.
  - intros H.
    assert (Hf : Forall (BrCaps L R K a c) (BEnd al :: map BEnd als)).
    { apply Forall_forall. intros br Hin. destruct Hin as [<-|Hin]; [exact I|].
      apply in_map_iff in Hin. destruct Hin as (x & <- & _). exact I. }
    destruct (H Hf) as (br & Hin & Hbr). destruct Hin as [<-|Hin].
    + destruct Hbr as (rc & st & Hh & Hal). exists rc, st. split; [exact Hh|].
      exists al. split; [left; reflexivity|exact Hal].
    + apply in_map_iff in Hin. destruct Hin as (al' & <- & Hin').
      destruct Hbr as (rc & st & Hh & Hal). exists rc, st. split; [exact Hh|].
      exists al'. split; [right; exact Hin'|exact Hal].
Qed.

Lemma br_ends_map : forall (Wr A : Type) (als : list (Alt Wr)) (bs : list (Branch Wr A)),
  bs = map BEnd als -> br_ends bs = als.
Proof.
  intros Wr A als bs ->. induction als as [|al als IH]; simpl; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma br_caps_ends : forall L R (K : Kernel L R) a als, br_caps_ok L R K a (map BEnd als) = true.
Proof. intros L R K a als. induction als as [|al als IH]; [reflexivity|exact IH]. Qed.

Lemma br_items_ends : forall L R (K : Kernel L R) fr a als, br_items L R K fr a (map BEnd als) = [].
Proof. intros L R K fr a als. induction als as [|al als IH]; [reflexivity|exact IH]. Qed.

Theorem res_one_branch : forall L R (K : Kernel L R) n B wl acc fr a w d al als,
  res L R K n B wl acc fr a (Branches (BPost w d) []) = res L R K n B wl acc fr a (Post w d) /\
  res L R K n B wl acc fr a (Branches (BEnd al) (map BEnd als)) =
    res L R K n B wl acc fr a (EndsAlt (al :: als)).
Proof.
  intros L R K n B wl acc fr a w d al als. destruct n as [|n]; [split; reflexivity|].
  rewrite !res_branches_S. split.
  - unfold br_caps_ok. simpl. rewrite andb_true_r. unfold br_leaves. simpl. rewrite app_nil_r.
    reflexivity.
  - assert (H1 : br_caps_ok L R K a (BEnd al :: map BEnd als) = true)
      by exact (br_caps_ends L R K a (al :: als)).
    assert (H2 : br_items L R K fr a (BEnd al :: map BEnd als) = [])
      by exact (br_items_ends L R K fr a (al :: als)).
    assert (H3 : br_leaves L R K a (BEnd al :: map BEnd als) =
                 [PEndedAlt (map (alt_map (fun w => k_files K (k_apply K a w))) (al :: als))]).
    { unfold br_leaves. simpl. rewrite (br_ends_map _ _ als _ eq_refl). reflexivity. }
    rewrite H1, H2, H3. reflexivity.
Qed.

(* Version 13's class: no summary case, and no hole's continuation, is a Branches case. *)
Fixpoint NoBranches {Wr A : Type} (r : Res Wr A) : Prop :=
  match r with
  | Branches _ _ => False
  | Hole _ _ _ k => forall a, NoBranches (k a)
  | _ => True
  end.

Section OnePath.
Variables (L : Layout) (R : Resumable) (K : Kernel L R).

(* Version 13's fold (AI0c.v §8 at 032e05d6), written out for the comparison. *)
Fixpoint fold13 (n : nat) (B : kBody K) (fr : list (Frame L R K)) (a : kA K) {struct n}
  : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match k_popped K a with
    | Some d =>
      match fr with
      | (d', k) :: fr' => if Nat.eqb d d' then res13 n' B fr' a (k a) else POutside WHole
      | [] => POutside WHole
      end
    | None =>
      if negb (nat_list_eqb (k_open K a) (map fst fr)) then POutside WHole else
      match k_cut K B a with
      | CutStuck => POutside WCut
      | CutBodyEnd => POutside WNoEnd
      | CutSeg u =>
        match lookup L R K (sg_kind u) a with
        | None => POutside WNoSummary
        | Some cs =>
          if Nat.ltb K_cases (List.length cs) then POutside WTooManyCases else
          match select L R K a u cs with
          | SelOk _ r => res13 n' B fr a r
          | SelNone _ => POutside WNoCase
          | SelUndecided _ => POutside WUndecided
          end
        end
      end
    end
  end
with res13 (n : nat) (B : kBody K) (fr : list (Frame L R K)) (a : kA K) (r : Res (kWr K) (kA K))
  {struct n} : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match r with
    | Post w d =>
        if k_cap_ok K a (d a) then fold13 n' B fr (k_apply K a w) else POutside WCapacity
    | Ends rc pdf err w => PEnded rc pdf err (k_files K (k_apply K a w))
    | EndsRc rc0 w => PEndedRc rc0 (k_files K (k_apply K a w))
    | EndsAlt alts => PEndedAlt (map (alt_map (fun w => k_files K (k_apply K a w))) alts)
    | Branches _ _ => POutside WCapacity  (* no such case in version 13; NoBranches excludes it *)
    | Hole _ _ w_h k =>
      let a_h := k_apply K a w_h in fold13 n' B ((k_depth K a_h, k) :: fr) a_h
    end
  end.

Definition kpass13 (cfg : kCfg K) (B : kBody K) (f : kF K) : PassRes (kF K) :=
  match k_a0 K cfg f with
  | None => POutside WPreamble
  | Some a => fold13 (k_fuel K) B [] a
  end.

Definition CacheNoBranches : Prop :=
  forall key cs g r, In (key, cs) (k_cache K) -> In (g, r) cs -> NoBranches r.

Lemma select_in : forall a u cs r, select L R K a u cs = SelOk _ r -> exists g, In (g, r) cs.
Proof.
  intros a u cs r. induction cs as [|[g r0] cs IH]; simpl; [discriminate|].
  destruct (k_geval K g a u) as [[|]|]; try discriminate.
  - intros H. injection H as <-. exists g. left. reflexivity.
  - intros H. destruct (IH H) as [g' Hg']. exists g'. right. exact Hg'.
Qed.

Theorem fold_one_path : CacheNoBranches -> forall B n,
  (forall fr a, Forall (fun f => forall a', NoBranches (snd f a')) fr ->
     fold L R K n B [(fr, a)] [] = fold13 n B fr a) /\
  (forall fr a r, Forall (fun f => forall a', NoBranches (snd f a')) fr -> NoBranches r ->
     res L R K n B [] [] fr a r = res13 n B fr a r).
Proof.
  intros Hc B n. induction n as [|n [IHf IHr]].
  - split; intros; reflexivity.
  - split.
    + intros fr a Hfr. simpl. destruct (k_popped K a) as [d|].
      * destruct fr as [|[d' k] fr']; [reflexivity|].
        inversion Hfr as [|? ? Hk Hfr']; subst.
        destruct (Nat.eqb d d'); [|reflexivity]. exact (IHr _ _ _ Hfr' (Hk a)).
      * destruct (negb (nat_list_eqb (k_open K a) (map fst fr))); [reflexivity|].
        destruct (k_cut K B a) as [u| |]; try reflexivity.
        destruct (lookup L R K (sg_kind u) a) as [cs|] eqn:Hlk; [|reflexivity].
        destruct (Nat.ltb K_cases (length cs)); [reflexivity|].
        destruct (select L R K a u cs) as [r0| |] eqn:Hsel; try reflexivity.
        destruct (lookup_some L R K _ _ _ Hlk) as [key [Hin _]].
        destruct (select_in _ _ _ _ Hsel) as [g Hg].
        exact (IHr _ _ _ Hfr (Hc _ _ _ _ Hin Hg)).
    + intros fr a r Hfr Hr.
      destruct r as [w dd|rc pdf err w|rc0 w|alts|b bs|i j w_h k]; simpl; try contradiction.
      * destruct (k_cap_ok K a (dd a)); [exact (IHf _ _ Hfr)|reflexivity].
      * apply fold_nil.
      * apply fold_nil.
      * apply fold_nil.
      * apply IHf. constructor; [exact Hr|exact Hfr].
Qed.

Theorem kpass_one_path : CacheNoBranches -> forall cfg B f,
  kpass L R K cfg B f = kpass13 cfg B f.
Proof.
  intros Hc cfg B f. unfold kpass, kpass13. destruct (k_a0 K cfg f) as [a|]; [|reflexivity].
  exact (proj1 (fold_one_path Hc B (k_fuel K)) [] a (Forall_nil _)).
Qed.

Theorem decide_one_path : CacheNoBranches -> forall cfg B,
  decide L R K cfg B = protocol_loop (kpass13 cfg B) (k_init_files K cfg).
Proof.
  intros Hc cfg B. unfold decide, protocol_loop, retry. f_equal.
  assert (E : forall m f, loop_dec (kpass L R K cfg B) m f = loop_dec (kpass13 cfg B) m f).
  { intros m. induction m as [|m IH]; intros f; [reflexivity|].
    rewrite !loop_dec_S, (kpass_one_path Hc cfg B f). apply over_alts_ext.
    intros [rc pdf err f'|rc0 f']; unfold cont.
    - destruct (rc =? 0)%Z; [rewrite (kpass_one_path Hc cfg B f'); reflexivity|].
      destruct m; [reflexivity|]. apply IH.
    - destruct rc0; [rewrite (kpass_one_path Hc cfg B f'); reflexivity|].
      destruct m; [reflexivity|]. apply IH. }
  apply E.
Qed.

End OnePath.

(* Each toy has exactly the verdict its functional test states, and toy_out has none. *)
Lemma rel_of_functional {Fx : Type} (p : Fx -> PassRes Fx) :
  forall s r1 r2, rel_of p s r1 -> rel_of p s r2 -> r1 = r2.
Proof.
  intros s [rc1 pdf1 e1 n1] [rc2 pdf2 e2 n2] H1 H2. unfold rel_of in *.
  destruct (p s); [contradiction| |contradiction|contradiction].
  destruct H1 as [<- [<- [<- <-]]]. destruct H2 as [<- [<- [<- <-]]]. reflexivity.
Qed.

Ltac only_verdict known :=
  intros v e H; exact (looprel_functional _ (rel_of_functional _) _ _ _ _ H _ _ known).

Lemma h1_only : forall v e, LoopRel (rel_of toy_h1) 0 0%nat v e -> v = VCompiles /\ e = None.
Proof. only_verdict h1_rel. Qed.
Lemma nopages_only : forall v e, LoopRel (rel_of toy_nopages) 0 0%nat v e ->
  v = VFails 0 false /\ e = None.
Proof. only_verdict nopages_rel. Qed.
Lemma third_pass_only : forall v e, LoopRel (rel_of toy_fail) 0 0%nat v e ->
  v = VFails 3 false /\ e = Some (mkErr [2] [] None).
Proof. only_verdict third_pass_rel. Qed.
Lemma oscillating_only : forall v e, LoopRel (rel_of toy_osc) 0 0%nat v e ->
  v = VFails 1 false /\ e = None.
Proof. only_verdict oscillating_rel. Qed.
Lemma four_passes_only : forall v e, LoopRel (rel_of toy_four) 0 0%nat v e ->
  v = VCompiles /\ e = None.
Proof. only_verdict four_passes_rel. Qed.
Lemma fail_with_pdf_only : forall v e, LoopRel (rel_of toy_fail_pdf) 0 0%nat v e ->
  v = VFails 1 true /\ e = None.
Proof. only_verdict fail_with_pdf_rel. Qed.
Lemma outside_none : forall v e, ~ LoopRel (rel_of toy_out) 0 0%nat v e.
Proof.
  intros v e H. pose proof (loop_sound toy_out 0 0%nat v e H max_passes
                              ltac:(unfold max_passes; lia) ltac:(reflexivity)) as M.
  vm_compute in M. discriminate M.
Qed.

(* ============================================================ version 13: pdfTeX_L *)

(* Version 13 (review 12; brief §0, §2): the run lemmas of pdfTeX_L, the PASS meaning, the
   KILL through a decision split, admissibility under pdfTeX_L, and the retirement of
   BodySplit and PageSplit. Every theorem below holds for ANY legality lg: no proof inspects
   it, so each holds for whatever relation twin gives at lg (the instances: *_all, *_chosen
   at the end). *)

Section LRuns13.
Variables (L : Layout) (R : Resumable) (lg : Legality).

(* A pdfTeX_L path from c to x with n jumps: pdfTeX's own steps to a decision return y, the
   jump to a twinD13 y' of y, and the rest. *)
Inductive LPath13 : nat -> conf R -> conf R -> Prop :=
| lpath_plain13 : forall c x, Reach R c x -> LPath13 0 c x
| lpath_jump13 : forall n c y y' x, Reach R c y -> twinD13 L R lg y y' -> LPath13 n y' x ->
    LPath13 (S n) c x.

Lemma lpath_pre13 : forall n c1 x, LPath13 n c1 x -> forall c, Reach R c c1 -> LPath13 n c x.
Proof.
  intros n c1 x H. destruct H as [c1 x H2|n c1 y y' x H2 Ht Hp]; intros c H1.
  - apply lpath_plain13. exact (reach_trans R _ _ _ H1 H2).
  - eapply lpath_jump13; [exact (reach_trans R _ _ _ H1 H2)|exact Ht|exact Hp].
Qed.

Lemma lpath_app13 : forall n c y, LPath13 n c y -> forall m x, LPath13 m y x -> LPath13 (n + m) c x.
Proof.
  intros n c y H. induction H as [c y Hr|n c z z' y Hr Ht Hp IH]; intros m x H2.
  - simpl. exact (lpath_pre13 m y x H2 c Hr).
  - simpl. eapply lpath_jump13; [exact Hr|exact Ht|exact (IH m x H2)].
Qed.

Lemma lreach_lpath13 : forall c x, LReach13 L R lg c x -> exists n, LPath13 n c x.
Proof.
  intros c x H. induction H as [c x [Hs|Ht]|c|c y x _ [n1 H1] _ [n2 H2]].
  - exists 0%nat. apply lpath_plain13. eapply reach_step; [exact Hs|apply reach_refl].
  - exists 1%nat. eapply lpath_jump13; [apply reach_refl|exact Ht|apply lpath_plain13; apply reach_refl].
  - exists 0%nat. apply lpath_plain13. apply reach_refl.
  - exists (n1 + n2)%nat. exact (lpath_app13 _ _ _ H1 _ _ H2).
Qed.

Lemma reach_lreach13 : forall c x, Reach R c x -> LReach13 L R lg c x.
Proof.
  intros c x H. induction H as [c|c c1 x Hs _ IH]; [apply rt_refl|].
  eapply rt_trans; [apply rt_step; left; exact Hs|exact IH].
Qed.

Lemma lpath_lreach13 : forall n c x, LPath13 n c x -> LReach13 L R lg c x.
Proof.
  intros n c x H. induction H as [c x Hr|n c y y' x Hr Ht _ IH].
  - exact (reach_lreach13 _ _ Hr).
  - eapply rt_trans; [exact (reach_lreach13 _ _ Hr)|].
    eapply rt_trans; [apply rt_step; right; exact Ht|exact IH].
Qed.

Lemma twinD_dec_l13 : forall c c', twinD13 L R lg c c' -> DecRet R c.
Proof. intros c c' [_ [[k [Hk _]] _]]. exists k. exact Hk. Qed.

Lemma twinD_dec_r13 : forall c c', twinD13 L R lg c c' -> DecRet R c'.
Proof. intros c c' [_ [[k [_ Hk]] _]]. exists k. exact Hk. Qed.

Lemma twinD_keeps13 : forall c c', twinD13 L R lg c c' -> Keeps L R c c'.
Proof. intros c c' [_ [_ Hk]]. exact Hk. Qed.

(* pdfTeX's own step is a function: a halt that a reaches is reached from every
   configuration a reaches. *)
Lemma reach_halt_after : forall a b, Reach R a b ->
  forall x code st, Reach R a x -> step R x = SHalted code st -> Reach R b x.
Proof.
  intros a b Hb. induction Hb as [a|a a1 b Hs _ IH]; intros x code st Hx Hh; [exact Hx|].
  inversion Hx as [a0 Heq|a0 a1' x0 Hs' Hx' Heq Heq']; subst.
  - rewrite Hh in Hs. discriminate.
  - rewrite Hs in Hs'. injection Hs' as <-. exact (IH x code st Hx' Hh).
Qed.

Lemma reach_hb : forall c x code st, Reach R c x -> step R x = SHalted code st ->
  HaltsBefore R (fun _ => False) (fun _ => True) c code st.
Proof.
  intros c x code st H. induction H as [c|c c1 x Hs _ IH]; intros Hh.
  - apply hb_now; [exact I|exact Hh].
  - eapply hb_more; [exact I|exact Hs|intros []|exact (IH Hh)].
Qed.

Lemma hb_reach : forall (P Q : conf R -> Prop) c code st, HaltsBefore R P Q c code st ->
  exists x, Reach R c x /\ step R x = SHalted code st.
Proof.
  intros P Q c code st H. induction H as [c code st _ Hs|c c1 code st _ Hs _ _ [x [Hx Hh]]].
  - exists c. split; [apply reach_refl|exact Hs].
  - exists x. split; [eapply reach_step; [exact Hs|exact Hx]|exact Hh].
Qed.

(* Every configuration a run from a passes before b (at a and strictly between) meets Q. *)
Lemma until_before : forall (P Q : conf R -> Prop) a b, Until R P Q a b ->
  forall y, Reach R a y -> Reach R b y \/ Q y.
Proof.
  intros P Q a b H. induction H as [a b Hq Hs Hp|a a1 b Hq Hs Hnp _ IH]; intros y Hy.
  - inversion Hy as [a0 Heq|a0 a1 y0 Hs' Hy' Heq Heq']; subst; [right; exact Hq|].
    rewrite Hs in Hs'. injection Hs' as <-. left; exact Hy'.
  - inversion Hy as [a0 Heq|a0 a1' y0 Hs' Hy' Heq Heq']; subst; [right; exact Hq|].
    rewrite Hs in Hs'. injection Hs' as <-. exact (IH y Hy').
Qed.

(* A halting pdfTeX_L path from a pass's start, where no decision return comes before c0 on
   pdfTeX's own run (DecAfterBody's Until), is a path from c0 with as many jumps: its first
   jump is at a decision return at or after c0. *)
Lemma lpath_reroot13 : forall (P : conf R -> Prop) n a x, LPath13 n a x ->
  forall c0 code st, step R x = SHalted code st ->
  Until R P (fun y => ~ DecRet R y) a c0 -> LPath13 n c0 x.
Proof.
  intros P n a x H. destruct H as [a x Hr|n a y y' x Hr Ht Hp]; intros c0 code st Hh Hu;
    pose proof (until_reach R _ _ _ _ Hu) as Hr0.
  - apply lpath_plain13. exact (reach_halt_after _ _ Hr0 _ _ _ Hr Hh).
  - destruct (until_before _ _ _ _ Hu y Hr) as [Hy|Hn].
    + eapply lpath_jump13; [exact Hy|exact Ht|exact Hp].
    + exfalso. exact (Hn (twinD_dec_l13 _ _ Ht)).
Qed.

(* Twins keep boundaries; a decision return is one. *)
Lemma twinD_boundary13 : forall c c', twinD13 L R lg c c' -> AtBoundary L R c'.
Proof.
  intros c c' Ht. apply (keeps_boundary L R c c' (twinD_keeps13 _ _ Ht)).
  right; right; right; right; left. exact (twinD_dec_l13 _ _ Ht).
Qed.

(* The relations with no decision return: twinD13 is empty, pdfTeX_L is pdfTeX (the toys). *)
Lemma nodec_twinD13 : (forall c, dret R c = None) -> forall c c', ~ twinD13 L R lg c c'.
Proof. intros Hn c c' [_ [[k [Hk _]] _]]. rewrite Hn in Hk. discriminate. Qed.

Lemma nodec_lreach13 : (forall c, dret R c = None) -> forall c x, LReach13 L R lg c x -> Reach R c x.
Proof.
  intros Hn c x H. induction H as [c x [Hs|Ht]|c|c y x _ IH1 _ IH2].
  - eapply reach_step; [exact Hs|apply reach_refl].
  - exfalso. exact (nodec_twinD13 Hn _ _ Ht).
  - apply reach_refl.
  - exact (reach_trans R _ _ _ IH1 IH2).
Qed.

Lemma until_q : forall (P Q Q' : conf R -> Prop), (forall y, Q' y) ->
  forall a b, Until R P Q a b -> Until R P Q' a b.
Proof.
  intros P Q Q' Hq a b H. induction H as [a b _ Hs Hp|a a1 b _ Hs Hnp _ IH].
  - eapply until_one; [exact (Hq a)|exact Hs|exact Hp].
  - eapply until_more; [exact (Hq a)|exact Hs|exact Hnp|exact IH].
Qed.

End LRuns13.

(* For a Resumable without decision returns, dec_segments_stmt (with no decision call either, since
   version 14) and DecAfterBody13 hold for every kernel, and every pdfTeX_L13 run is pdfTeX's own. *)
Lemma nodec_dec_segments13 : forall (L : Layout) (R : Resumable) (K : Kernel L R),
  (forall c, dret R c = None) -> (forall c, dcall R c = None) -> dec_segments_stmt L R K.
Proof.
  intros L R K Hn Hn' a c _ [[k Hk]|[k Hk]]; [rewrite Hn in Hk|rewrite Hn' in Hk]; discriminate.
Qed.

Lemma nodec_after_body13 : forall (W : World) (L : Layout) (R : Resumable) (K : Kernel L R),
  (forall c, dret R c = None) -> DecAfterBody13 W L R K.
Proof.
  intros W L R K Hn d cfg B f fs a c _ _ _ Hu. eapply until_q; [|exact Hu].
  intros y [k Hk]. rewrite Hn in Hk. discriminate.
Qed.

Lemma nodec_lhalts13 : forall (L : Layout) (R : Resumable) (lg : Legality),
  (forall c, dret R c = None) -> forall c, LHalts13 L R lg c -> Halts R c.
Proof.
  intros L R lg Hn c (c_e & code & st & Hl & Hh). exists code, st.
  exact (reach_hb R _ _ _ _ (nodec_lreach13 L R lg Hn _ _ Hl) Hh).
Qed.

(* ---------------------------------------------------------- admissibility under pdfTeX_L *)

Section AdmissibleL13.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

(* Inv contains everything pdfTeX_L reaches from an Inv configuration: pdfTeX's steps by
   adm13_step, the jumps by adm13_inv_upper and adm13_inv_lower. *)
Lemma inv_lreach13 : ObsAdmissible13 W L R lg Inv same_obs ->
  forall a b, LReach13 L R lg a b -> Inv a -> Inv b.
Proof.
  intros Ha a b H. induction H as [a b [Hs|Ht]|a|a y b _ IH1 _ IH2]; intros Hi.
  - exact (adm13_step _ _ _ _ _ _ Ha a b Hi Hs).
  - exact (adm13_inv_lower _ _ _ _ _ _ Ha a b (adm13_inv_upper _ _ _ _ _ _ Ha a Hi) Ht).
  - exact Hi.
  - exact (IH2 (IH1 Hi)).
Qed.

Theorem lreached_inv13 : ObsAdmissible13 W L R lg Inv same_obs -> forall c, LReached13 W L R lg c -> Inv c.
Proof.
  intros Ha c [d [fs Hl]]. exact (inv_lreach13 Ha _ _ Hl (adm13_start _ _ _ _ _ _ Ha d fs)).
Qed.

(* Inv is NOT a free parameter: an admissible Inv is exactly what pdfTeX_L reaches from the
   passes' starts (version 13; version 12's inv_determined, with one twin jump, is its
   pdfTeX analogue). *)
Theorem inv_determinedL13 : ObsAdmissible13 W L R lg Inv same_obs ->
  forall c, Inv c <-> LReached13 W L R lg c.
Proof.
  intros Ha c. split; [exact (adm13_inv_upper _ _ _ _ _ _ Ha c)|exact (lreached_inv13 Ha c)].
Qed.

(* Under the bounds every observer equivalence relates a configuration that is no decision
   return to itself alone: a chain of twinD13 has decision returns at both ends, or is trivial.
   So same_obs forgets only at decision returns. *)
Lemma rst_twinD_dec13 : forall c c', clos_refl_sym_trans (conf R) (twinD13 L R lg) c c' ->
  c = c' \/ (DecRet R c /\ DecRet R c').
Proof.
  intros c c' H. induction H as [x y Ht|x|x y _ [IH|[IH1 IH2]]|x y z _ IH1 _ IH2].
  - right. split; [exact (twinD_dec_l13 L R lg _ _ Ht)|exact (twinD_dec_r13 L R lg _ _ Ht)].
  - left; reflexivity.
  - left; symmetry; exact IH.
  - right; split; assumption.
  - destruct IH1 as [<-|[Hx Hy]]; destruct IH2 as [<-|[Hy' Hz]]; auto.
Qed.

Theorem same_obs_off_dec13 : ObsAdmissible13 W L R lg Inv same_obs ->
  forall c c', Inv c -> Inv c' -> same_obs c c' -> ~ DecRet R c -> c = c'.
Proof.
  intros Ha c c' Hi Hi' Hs Hn.
  destruct (rst_twinD_dec13 _ _ (adm13_obs_upper _ _ _ _ _ _ Ha c c' Hi Hi' Hs)) as [H|[H _]];
    [exact H|contradiction].
Qed.

(* RETIREMENT of version 12's splits (brief §2). Under version 13's bounds a PageSplit needs a
   page builder entry that is also a decision return, and a BodySplit needs every boundary of
   its pass where a body could start to be one. pdfTeX's dret marks neither: a page builder
   entry is build_page's entry, before any D2 test, and a pass's first boundary precedes every
   decision [R: dret's prose, AI0c.v §3]. So both splits lose their meaning under twinD13, and
   DecisionSplit13 replaces them in the KILL. *)
Theorem page_split_needs_dec13 : fuel_monotone_stmt E -> ObsAdmissible13 W L R lg Inv same_obs ->
  forall d, PageSplit E O W L R Inv same_obs d -> exists c_s, PageStart R c_s /\ DecRet R c_s.
Proof.
  intros Hm Ha d (ro & fs & c_b & c_s & _ & Hrb & _ & Hbcs & Hps & c' & Hi' & Hs &
                  v & e & v' & e' & G1 & G2 & Hne).
  exists c_s. split; [exact Hps|].
  destruct (dret R c_s) as [k|] eqn:Hk; [exists k; exact Hk|exfalso].
  assert (Hn : ~ DecRet R c_s) by (intros [k Hk']; rewrite Hk in Hk'; discriminate).
  assert (Hi : Inv c_s).
  { apply (inv_lreach13 Ha (start R (pass_io W d fs))); [|exact (adm13_start _ _ _ _ _ _ Ha d fs)].
    exact (reach_lreach13 L R lg _ _ (reach_trans R _ _ _ Hrb Hbcs)). }
  pose proof (same_obs_off_dec13 Ha _ _ Hi Hi' Hs Hn) as <-.
  destruct (graded_functional E O W R Hm d ro c_s v e v' e' G1 G2) as [-> ->].
  apply Hne. auto.
Qed.

Theorem body_split_needs_dec13 : fuel_monotone_stmt E -> ObsAdmissible13 W L R lg Inv same_obs ->
  forall d, BodySplit E O W L R Inv same_obs d ->
  exists ro fs, RunsAs E O W d ro fs /\
    forall c, NotLate L R d (pass_io W d fs) c -> AtBoundary L R c -> DecRet R c.
Proof.
  intros Hm Ha d (ro & fs & Hruns & Hsplit). exists ro, fs. split; [exact Hruns|].
  intros c Hnl Hb.
  destruct (Hsplit c Hnl Hb) as (c' & Hi' & Hs & v & e & v' & e' & G1 & G2 & Hne).
  destruct (dret R c) as [k|] eqn:Hk; [exists k; exact Hk|exfalso].
  assert (Hn : ~ DecRet R c) by (intros [k Hk']; rewrite Hk in Hk'; discriminate).
  assert (Hi : Inv c).
  { apply (inv_lreach13 Ha (start R (pass_io W d fs))); [|exact (adm13_start _ _ _ _ _ _ Ha d fs)].
    exact (reach_lreach13 L R lg _ _ (until_reach R _ _ _ _ Hnl)). }
  pose proof (same_obs_off_dec13 Ha _ _ Hi Hi' Hs Hn) as <-.
  destruct (graded_functional E O W R Hm d ro c v e v' e' G1 G2) as [-> ->].
  apply Hne. auto.
Qed.

(* version 13's ObsClosed13 binds toward at least the twins version 12's does *)
Theorem obs_closed_of_halts13 : forall P : conf R -> Prop,
  ObsClosed13 L R lg Inv same_obs P -> ObsClosed12 R Inv same_obs P.
Proof.
  intros P H c c' Hi Hi' Hs [code [st Hh]] Hp. apply (H c c' Hi Hi' Hs); [|exact Hp].
  destruct (hb_reach R _ _ _ _ _ Hh) as [x [Hx Hx']].
  exists x, code, st. split; [exact (reach_lreach13 L R lg _ _ Hx)|exact Hx'].
Qed.

End AdmissibleL13.

Section KeepingL13.
Variables (W : World) (L : Layout) (R : Resumable) (lg : Legality).

(* adm13_keeps holds on every chain of twinD13 (keeps_chain's analogue). *)
Theorem keepsD_chain13 : forall c c',
  clos_refl_sym_trans (conf R) (twinD13 L R lg) c c' -> Keeps L R c c'.
Proof.
  intros c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - exact (twinD_keeps13 L R lg _ _ Ht).
  - apply keeps_refl.
  - exact (keeps_sym L R _ _ IH).
  - exact (keeps_trans L R _ _ _ IH1 IH2).
Qed.

(* keeps_admissible's analogue: wherever Inv meets its own five fields, the closure of twinD13
   is an admissible same_obs. *)
Theorem keepsD_admissible13 : forall Inv : conf R -> Prop,
  (forall d fs, Inv (start R (pass_io W d fs))) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  (forall c c', LReached13 W L R lg c -> twinD13 L R lg c c' -> Inv c') ->
  (forall c, Inv c -> LReached13 W L R lg c) ->
  ObsAdmissible13 W L R lg Inv (clos_refl_sym_trans (conf R) (twinD13 L R lg)).
Proof.
  intros Inv H1 H2 H3 H4 H5. constructor; try assumption.
  - intros c. apply rst_refl.
  - intros c c' H. apply rst_sym. exact H.
  - intros c1 c2 c3 Ha Hb. exact (rst_trans _ _ _ _ _ Ha Hb).
  - intros c c' _ _ H. apply rst_step. exact H.
  - intros c c' _ _ H. exact H.
  - exact keepsD_chain13.
Qed.

(* And Inv := LReached13 meets its own four fields: ObsAdmissible13 is satisfiable for every World,
   Layout and Resumable whose stack height is coherent on pdfTeX_L's configurations, with
   (LReached13, the closure of twinD13), at every legality. *)
Theorem lreached_admissible13 :
  (forall c c1, LReached13 W L R lg c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  ObsAdmissible13 W L R lg (LReached13 W L R lg) (clos_refl_sym_trans (conf R) (twinD13 L R lg)).
Proof.
  intros Hh. apply keepsD_admissible13.
  - intros d fs. exists d, fs. apply rt_refl.
  - intros c c1 [d [fs Hl]] Hs. exists d, fs. eapply rt_trans; [exact Hl|apply rt_step; left; exact Hs].
  - exact Hh.
  - intros c c' [d [fs Hl]] Ht. exists d, fs. eapply rt_trans; [exact Hl|apply rt_step; right; exact Ht].
  - intros c H. exact H.
Qed.

(* Review 11's CatConflict premise stays unsatisfiable: no twinD13 pair differs in a \catcode or
   \endlinechar. *)
Theorem catD_conflict_unsat13 : forall c c' b, twinD13 L R lg c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b -> False.
Proof. intros c c' b [_ [_ (_ & _ & _ & _ & _ & H & _)]] Hne. exact (Hne (H b)). Qed.

Theorem endlineD_conflict_unsat13 : forall c c', twinD13 L R lg c c' ->
  l_endlinechar L (store R c) <> l_endlinechar L (store R c') -> False.
Proof. intros c c' [_ [_ (_ & _ & _ & _ & _ & _ & H & _)]] Hne. exact (Hne H). Qed.

(* The lower bounds under pdfTeX_L: equality is admissible nowhere a pdfTeX_L configuration has
   a twinD13 other than itself, and pdfTeX's own reached set nowhere one has a twinD13 pdfTeX does
   not reach. *)
Theorem eq_not_admissibleL13 : forall c c', LReached13 W L R lg c -> twinD13 L R lg c c' -> c' <> c ->
  forall Inv, ~ ObsAdmissible13 W L R lg Inv (@eq (conf R)).
Proof.
  intros c c' Hr Ht Hne Inv Ha.
  pose proof (lreached_inv13 W L R lg Inv (@eq (conf R)) Ha c Hr) as Hi.
  pose proof (adm13_inv_lower _ _ _ _ _ _ Ha c c' Hr Ht) as Hi'.
  apply Hne. symmetry. exact (adm13_obs_lower _ _ _ _ _ _ Ha c c' Hi Hi' Ht).
Qed.

Theorem reached_not_admissibleL13 : forall c c', LReached13 W L R lg c -> twinD13 L R lg c c' ->
  ~ Reached W R c' -> forall same_obs, ~ ObsAdmissible13 W L R lg (Reached W R) same_obs.
Proof.
  intros c c' Hr Ht Hn same_obs Ha. exact (Hn (adm13_inv_lower _ _ _ _ _ _ Ha c c' Hr Ht)).
Qed.

End KeepingL13.

(* ------------------------------------------------------------ the pass meaning *)

Section PassMeaning13.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop)
          (K : Kernel L R).
Hypothesis Hob : Obligations E O W L R K.
Hypothesis Hdec : dec_segments_stmt L R K.
Hypothesis Hdab : DecAfterBody13 W L R K.
Hypothesis Ha : ObsAdmissible13 W L R lg Inv same_obs.
Hypothesis Hcl : forall a, ObsClosed13 L R lg Inv same_obs (k_gamma K a).

Lemma inv_reachL13 : forall a b, Inv a -> Reach R a b -> Inv b.
Proof.
  intros a b Hi H. revert Hi. induction H as [c|c c1 c' Hs _ IH]; intros Hi; [exact Hi|].
  exact (IH (adm13_step _ _ _ _ _ _ Ha c c1 Hi Hs)).
Qed.

(* At a decision return the fold has no frame open (dec_segments_stmt), as at a page builder
   entry (page_segments_stmt's second conjunct). Version 14: the fold's first item there. *)
Lemma dec_no_frames13 : forall B r n wl acc fr a c, (forall w, r <> POutside w) ->
  fold L R K n B ((fr, a) :: wl) acc = r -> k_gamma K a c -> DecRet R c -> fr = [].
Proof.
  intros B r n wl acc fr a c Hno Hf Hg Hd.
  destruct (Hdec a c Hg (or_introl Hd)) as [Hop Hpop].
  exact (fold_no_frames L R K B r n wl acc fr a Hno Hf Hop Hpop).
Qed.

(* THE L-RUN LEMMA: from a fold state (n0, no frame, a) at c, with γ a c at a boundary of Inv,
   every pdfTeX_L run from c that halts ends as the fold's result says (EndsAs). By induction
   on the jumps: with none, main and pdfTeX's step being a function; at the first jump, at y,
   the fold has a state at y (dec_trace) with no frame (dec_no_frames13), the twin y' is in Inv
   and same_obs (adm13_inv_lower, adm13_obs_lower), the rest of the run halts from it, so γ holds y'
   (ObsClosed13), y' is a boundary (Keeps), and the same fold decides the rest. Version 14
   (review 13, R13K-1): the fold state is the first item (no frame, a) of a worklist wl with
   leaves acc behind it, and at y the trace gives the worklist's first item there. *)
Lemma lmain13 : forall B r, (forall w, r <> POutside w) ->
  forall n c x, LPath13 L R lg n c x -> forall code st, step R x = SHalted code st ->
  forall n0 wl acc a, Inv c -> k_gamma K a c -> AtBoundary L R c ->
    fold L R K n0 B (([], a) :: wl) acc = r ->
    EndsAs L R K r code (ob_pdf O st) (ob_err O st) (ob_files O st).
Proof.
  intros B r Hno n c x H.
  induction H as [c x Hr|n c y y' x Hr Ht Hp IH]; intros code st Hh n0 wl acc a Hi Hg Hb Hf.
  - destruct (proj1 (main E O W L R K Inv (adm13_step _ _ _ _ _ _ Ha) (adm13_height _ _ _ _ _ _ Ha)
                       Hob B r n0 Hno) _ _ [] a c (in_eq _ _) Hi Hg Hb I Hf)
      as (rc & st' & Hh' & He).
    pose proof (reach_hb R _ _ _ _ Hr Hh) as Hh0.
    destruct (halts_functional R _ _ _ _ _ _ _ _ _ Hh0 Hh') as [<- <-]. exact He.
  - destruct (proj1 (dec_trace E O W L R K Inv (adm13_step _ _ _ _ _ _ Ha) (adm13_height _ _ _ _ _ _ Ha)
                       Hob B r n0 Hno) _ _ [] a c (in_eq _ _) Hi Hg Hb I Hf y Hr
                       (twinD_dec_l13 L R lg _ _ Ht))
      as (n' & wl' & acc' & fr' & a' & Hga' & Hf').
    pose proof (dec_no_frames13 B r n' wl' acc' fr' a' y Hno Hf' Hga' (twinD_dec_l13 L R lg _ _ Ht))
      as Hfr.
    subst fr'.
    assert (Hiy : Inv y) by exact (inv_reachL13 c y Hi Hr).
    assert (Hiy' : Inv y')
      by exact (adm13_inv_lower _ _ _ _ _ _ Ha y y' (adm13_inv_upper _ _ _ _ _ _ Ha y Hiy) Ht).
    assert (Hs : same_obs y y') by exact (adm13_obs_lower _ _ _ _ _ _ Ha y y' Hiy Hiy' Ht).
    assert (Hlh : LHalts13 L R lg y').
    { exists x, code, st. split; [exact (lpath_lreach13 L R lg _ _ _ Hp)|exact Hh]. }
    assert (Hgy' : k_gamma K a' y') by exact (Hcl a' y y' Hiy Hiy' Hs Hlh Hga').
    exact (IH code st Hh n' wl' acc' a' Hiy' Hgy' (twinD_boundary13 L R lg _ _ Ht) Hf').
Qed.

(* ONE pdfTeX_L PASS is exact where the kernel ends it: from every file system its abstract
   files allow, every pdfTeX_L run of the pass that halts ends as the kernel's pass result
   says (kpass_exact_gen's analogue for pdfTeX_L). Used: a0_sound (the body start c0 and γ
   there), DecAfterBody13 (no decision return before c0 on pdfTeX's run, so every jump is at or
   after it: lpath_reroot13), and lmain13 from c0. *)
Lemma lpass_exact13 : forall d cfg B f fs po, k_parse K d = Some (cfg, B) ->
  (forall w, kpass L R K cfg B f <> POutside w) -> k_gamma_files K f fs ->
  LPass13 O W L R lg d fs po ->
  exists rc pdf err fs', po = PO rc pdf err fs' /\
    EndsAs L R K (kpass L R K cfg B f) rc pdf err fs'.
Proof.
  intros d cfg B f fs po Hp Hno Hgf (c_e & rc & st & Hl & Hh & ->).
  exists rc, (ob_pdf O st), (ob_err O st), (ob_files O st). split; [reflexivity|].
  destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|exfalso; apply (Hno WPreamble); unfold kpass; rewrite Ha0; reflexivity].
  assert (Hk : kpass L R K cfg B f = fold L R K (k_fuel K) B [([], a)] [])
    by (unfold kpass; rewrite Ha0; reflexivity).
  rewrite Hk in Hno |- *.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hp Hgf Ha0) as [c0 [Hu [Hb0 [_ Hg0]]]].
  pose proof (Hdab d cfg B f fs a c0 Hp Hgf Ha0 Hu) as Hu'.
  destruct (lreach_lpath13 L R lg _ _ Hl) as [n Hpath].
  pose proof (lpath_reroot13 L R lg _ _ _ _ Hpath c0 rc st Hh Hu') as Hpath0.
  assert (Hi0 : Inv c0)
    by exact (inv_reachL13 _ _ (adm13_start _ _ _ _ _ _ Ha d fs) (until_reach R _ _ _ _ Hu)).
  exact (lmain13 B _ Hno n c0 c_e Hpath0 rc st Hh (k_fuel K) [] [] a Hi0 Hg0 Hb0 eq_refl).
Qed.

(* THE L-LOOP: where the kernel's loop from abstract files f, at the protocol's pass k, decides
   (v, e), every pdfTeX_L protocol run from files f allows, from pass k on, has the outcome
   (v, e). By induction on LoopRel over pdfTeX_L passes: each pass's outcome lies in one of
   its result's ends (lpass_exact13), and every end's continuation decides (v, e)
   (over_alts_decided). *)
Lemma lloop_sound13 : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall k fs v' e', LoopRel (LPass13 O W L R lg d) k fs v' e' ->
  forall f v e, k_gamma_files K f fs -> (k < max_passes)%nat ->
    loop_dec (kpass L R K cfg B) (max_passes - k) f = DDecided v e -> v' = v /\ e' = e.
Proof.
  intros d cfg B Hparse k fs v' e' H.
  induction H as [k s rc pdf err s' Hp Hrc Hk | k s rc pdf err s' v1 e1 Hp Hrc Hk Hl IH
                 | k s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; intros f v e Hgf Hlt Hd;
    unfold max_passes in *; replace (3 - k)%nat with (S (2 - k)) in Hd by lia;
    rewrite loop_dec_S in Hd;
    destruct (over_alts_decided _ _ _ _ _ Hd) as [Hno Hall];
    destruct (lpass_exact13 d cfg B f s _ Hparse Hno Hgf Hp)
      as (rc1 & pdf1 & err1 & fs1 & Heq & al & Hin & Hal);
    injection Heq as <- <- <- <-; specialize (Hall al Hin); unfold cont in Hall.
  - (* the last pass fails: the end is exact, rc not 0 *)
    replace (2 - k)%nat with 0%nat in Hall by lia.
    destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal.
    + destruct Hal as (<- & <- & <- & _).
      apply Z.eqb_neq in Hrc. rewrite Hrc in Hall. cbv beta iota in Hall.
      injection Hall as <- <-. auto.
    + destruct Hal as (Hz & _). apply Z.eqb_neq in Hrc. rewrite Hrc in Hz. subst rc0.
      discriminate Hall.
  - (* a retry: the next pass from the files of the end the run's outcome lies in *)
    replace (2 - k)%nat with (S (1 - k)) in Hall by lia.
    replace (3 - S k)%nat with (S (1 - k)) in IH by lia.
    apply Z.eqb_neq in Hrc.
    destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal.
    + destruct Hal as (<- & _ & _ & Hg1). rewrite Hrc in Hall.
      exact (IH f1 v e Hg1 ltac:(lia) Hall).
    + destruct Hal as (Hz & Hg1). rewrite Hrc in Hz. subst rc0.
      exact (IH f1 v e Hg1 ltac:(lia) Hall).
  - (* the confirming pass: every end of it is graded, and they agree *)
    assert (Hc : exists f1, k_gamma_files K f1 s' /\
              over_alts (kpass L R K cfg B f1) graded_k = DDecided v e).
    { destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal.
      - destruct Hal as (<- & _ & _ & Hg1). exists f1. split; [exact Hg1|exact Hall].
      - destruct Hal as (Hz & Hg1). simpl in Hz. subst rc0. exists f1. split; [exact Hg1|exact Hall]. }
    destruct Hc as [f1 [Hg1 Hc]].
    destruct (over_alts_decided _ _ _ _ _ Hc) as [Hno1 Hall1].
    destruct (lpass_exact13 d cfg B f1 s' _ Hparse Hno1 Hg1 Hp2)
      as (rc3 & pdf3 & err3 & fs3 & Heq3 & al2 & Hin2 & Hal2).
    injection Heq3 as <- <- <- <-. specialize (Hall1 al2 Hin2).
    destruct al2 as [rc4 pdf4 err4 f4|rc0 f4]; simpl in Hall1; [|discriminate Hall1].
    simpl in Hal2. destruct Hal2 as (<- & <- & <- & _). injection Hall1 as <- <-. auto.
Qed.

End PassMeaning13.

(* EVERY DECISION RETURN A PASS REACHES IS A FOLD STATE OF EVERY KERNEL RUN (brief §2: the
   dec_segments_stmt analogue of page_segments_stmt). For a kernel that meets the Obligations,
   dec_segments_stmt and DecAfterBody13, whose pass from abstract files f ends with r, from every
   file system f allows: at every decision return c that pdfTeX's run of the pass reaches, the
   fold is in a state (n', no frame, a') with γ a' c, and its value from there is r. Used: a0_sound
   (the body start c0), DecAfterBody13 (c is at or after c0: until_before), dec_trace and
   dec_no_frames13. Version 14 (review 13, R13K-1): the state is the fold's first item (no frame,
   a'), with the rest of a worklist wl' and leaves acc' behind it. *)
Theorem dec_fold_state13 : forall E O W L R (K : Kernel L R), Obligations E O W L R K ->
  dec_segments_stmt L R K -> DecAfterBody13 W L R K ->
  forall d cfg B f fs r, k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = r ->
    (forall w, r <> POutside w) -> k_gamma_files K f fs ->
    forall c, Reach R (start R (pass_io W d fs)) c -> DecRet R c ->
      exists n' wl' acc' a', k_gamma K a' c /\ fold L R K n' B (([], a') :: wl') acc' = r.
Proof.
  intros E O W L R K Hob Hdec Hdab d cfg B f fs r Hp Hk Hno Hgf c Hc Hd.
  unfold kpass in Hk. destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|subst r; exfalso; exact (Hno _ eq_refl)].
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hp Hgf Ha0) as [c0 [Hu [Hb [_ Hg]]]].
  pose proof (Hdab d cfg B f fs a c0 Hp Hgf Ha0 Hu) as Hu'.
  destruct (until_before R _ _ _ _ Hu' c Hc) as [H0|Hn]; [|contradiction].
  set (x0 := pass_io W d fs).
  destruct (proj1 (dec_trace E O W L R K (Reach R (start R x0)) (reach_snoc R (start R x0))
                     (fun c c1 => ob_lev _ _ _ _ _ _ Hob x0 c c1) Hob B r (k_fuel K) Hno)
              [([], a)] [] [] a c0 (in_eq _ _) (until_reach R _ _ _ _ Hu) Hg Hb I Hk c H0 Hd)
    as (n' & wl' & acc' & fr' & a' & Hga' & Hf').
  pose proof (dec_no_frames13 L R K Hdec B r n' wl' acc' fr' a' c Hno Hf' Hga' Hd) as Hfr.
  subst fr'.
  exists n', wl', acc', a'. split; [exact Hga'|exact Hf'].
Qed.

(* pdfTeX's own pass is a pdfTeX_L pass, and the oracle's loop is monotone in its pass
   relation: so pdfTeX's own protocol is a pdfTeX_L protocol run. *)
Lemma pass_lpass13 : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d fs po, Pass E O W d fs po -> LPass13 O W L R lg d fs po.
Proof.
  intros E O W L R lg Hai d fs po (fuel & code & st & Hj & ->).
  destruct (Hai (pass_io W d fs)) as [_ [Hh _]].
  destruct (hb_reach R _ _ _ _ _ (proj1 (Hh code st) (ex_intro _ fuel Hj))) as [x [Hx Hx']].
  exists x, code, st. split; [exact (reach_lreach13 L R lg _ _ Hx)|]. split; [exact Hx'|reflexivity].
Qed.

Lemma looprel_mono : forall (St : Type) (P P' : St -> PassOut St -> Prop),
  (forall s po, P s po -> P' s po) -> forall k s v e, LoopRel P k s v e -> LoopRel P' k s v e.
Proof.
  intros St P P' Hm k s v e H.
  induction H as [k s rc pdf err s' Hp Hrc Hk|k s rc pdf err s' v e Hp Hrc Hk _ IH
                 |k s pdf err s' rc2 pdf2 err2 s'' Hp Hp2].
  - eapply lr_fail_last; [exact (Hm _ _ Hp)|exact Hrc|exact Hk].
  - eapply lr_retry; [exact (Hm _ _ Hp)|exact Hrc|exact Hk|exact IH].
  - eapply lr_confirm; [exact (Hm _ _ Hp)|exact (Hm _ _ Hp2)].
Qed.

Lemma loopafter_mono : forall (St : Type) (P P' : St -> PassOut St -> Prop),
  (forall s po, P s po -> P' s po) -> forall k po v e, LoopAfter P k po v e -> LoopAfter P' k po v e.
Proof.
  intros St P P' Hm k po v e H. destruct H as [rc pdf err s' Hrc Hk|rc pdf err s' v e Hrc Hk Hl
                                              |pdf err s' rc2 pdf2 err2 s'' Hp2].
  - apply la_fail_last; assumption.
  - apply la_retry; [exact Hrc|exact Hk|exact (looprel_mono _ _ _ Hm _ _ _ _ Hl)].
  - eapply la_confirm. exact (Hm _ _ Hp2).
Qed.

Theorem protocol_lprotocol13 : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d v e, Protocol E O W d v e -> LProtocol13 O W L R lg d v e.
Proof.
  intros E O W L R lg Hai d v e H. exact (looprel_mono _ _ _ (pass_lpass13 E O W L R lg Hai d) _ _ _ _ H).
Qed.

(* A pass the pdfTeX_L protocol runs, and the protocol from it: the protocol from the start. *)
Lemma llooppass_lift13 : forall O W L R lg d k fs v e, LLoopPass13 O W L R lg d k fs ->
  LoopRel (LPass13 O W L R lg d) k fs v e -> LProtocol13 O W L R lg d v e.
Proof.
  intros O W L R lg d k fs v e H. induction H as [|k fs rc pdf err fs' _ IH Hp Hrc Hk]; intros Hl.
  - exact Hl.
  - apply IH. eapply lr_retry; [exact Hp|exact Hrc|exact Hk|exact Hl].
Qed.

(* A configuration a pdfTeX_L run of a pass in role ro reaches, graded in that role, grades a
   pdfTeX_L protocol run: the run to c, pdfTeX's own continuation from c, and the protocol's
   pdfTeX passes after it (which are pdfTeX_L passes, pass_lpass13). *)
Theorem graded_lprotocol13 : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d ro fs c v e, LRunsAs13 O W L R lg d ro fs ->
    LReach13 L R lg (start R (pass_io W d fs)) c -> GradedIn E O W R d ro c v e ->
    LProtocol13 O W L R lg d v e.
Proof.
  intros E O W L R lg Hai d ro fs c v e Hruns Hl (rc & st & Hh & Hg).
  destruct (hb_reach R _ _ _ _ _ Hh) as [x [Hx Hx']].
  assert (Hp : LPass13 O W L R lg d fs (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st))).
  { exists x, rc, st. split; [eapply rt_trans; [exact Hl|exact (reach_lreach13 L R lg _ _ Hx)]|].
    split; [exact Hx'|reflexivity]. }
  destruct ro as [k|]; simpl in Hruns.
  - apply (llooppass_lift13 O W L R lg d k fs v e Hruns).
    apply (proj2 (looprel_after _ _ _ _ _ _)). exists (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)).
    split; [exact Hp|exact (loopafter_mono _ _ _ (pass_lpass13 E O W L R lg Hai d) _ _ _ _ Hg)].
  - destruct Hruns as (k & fs0 & pdf & err & Hlp & Hp0). destruct Hg as [-> ->].
    apply (llooppass_lift13 O W L R lg d k fs0 _ _ Hlp). eapply lr_confirm; [exact Hp0|exact Hp].
Qed.

(* A DecisionSplit13 is two pdfTeX_L protocol runs with different outcomes. *)
Theorem split_runs13 : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d, DecisionSplit13 E O W L R lg d ->
  exists v e v' e', LProtocol13 O W L R lg d v e /\ LProtocol13 O W L R lg d v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros E O W L R lg Hai d (ro & fs & c & c' & Hruns & Hl & Ht & v & e & v' & e' & G1 & G2 & Hne).
  exists v, e, v', e'. split; [exact (graded_lprotocol13 E O W L R lg Hai d ro fs c v e Hruns Hl G1)|].
  split; [|exact Hne].
  apply (graded_lprotocol13 E O W L R lg Hai d ro fs c' v' e' Hruns); [|exact G2].
  eapply rt_trans; [exact Hl|apply rt_step; right; exact Ht].
Qed.

Section Meaning13.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

(* THE PASS MEANING THEOREM (version 13; brief §0, §2). A treatment that decides d gives the
   graded outcome of EVERY pdfTeX_L run of d's protocol: any legal decision at every decision
   call, on every pass, with LoopRel's continuation; the protocol has such a run (pdfTeX's
   own), and all of them have ONE (verdict, cause). Used: the Obligations, dec_segments_stmt,
   DecAfterBody13 and γ's closure (the Treatment's), the admissible (Inv, same_obs), and nothing
   else; no Obligation was added. For any legality lg. *)
Theorem pass_meaning13 : forall (K : Kernel L R) d,
  ObsAdmissible13 W L R lg Inv same_obs -> Treatment13 E O W L R lg Inv same_obs K ->
  pass_meaning13_stmt O W L R lg K d.
Proof.
  intros K d Ha (Hob & Hdr & _ & Hcl & _ & _ & Hdab) Hout.
  unfold decide_doc in *. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hd).
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  assert (Hall : forall v' e', LProtocol13 O W L R lg d v' e' -> v' = v /\ e' = e).
  { intros v' e' Hl.
    exact (lloop_sound13 E O W L R lg Inv same_obs K Hob (dr13_dec _ _ _ _ Hdr) Hdab Ha Hcl
             d cfg B Hp 0 _ v' e' Hl _ v e Hinit ltac:(unfold max_passes; lia) Hd). }
  split; [|split].
  - exists v, e. apply (protocol_lprotocol13 E O W L R lg (ob_ai7 _ _ _ _ _ _ Hob)).
    exact (retry_uniform E O W L R K Hob d cfg B Hp 3 0 _ v e eq_refl ltac:(lia) Hd _ Hinit).
  - intros v' e' Hl. destruct (Hall v' e' Hl) as [-> ->].
    unfold decide, protocol_loop, retry. rewrite Hd. simpl.
    destruct v as [|rc pdf]; simpl; auto.
  - intros v1 e1 v2 e2 H1 H2. destruct (Hall _ _ H1) as [-> ->]. destruct (Hall _ _ H2) as [-> ->]. auto.
Qed.

(* So a PASS member's verdict is the graded outcome of every legal layout that has an outcome (dout (b)'s
   absurd layouts and (g)'s capacity-exceeding ones aside; version 23: review 22, R22P-2): what PASS (3) asks
   of each member is what pass_meaning13 needs, so ai0c_pass13_stmt means it. *)
Theorem ai0c_pass_meaning13 : forall battery members,
  ai0c_pass13_stmt E O W L R lg Inv same_obs battery members ->
  exists K : Kernel L R, Treatment13 E O W L R lg Inv same_obs K /\
    Forall (fun d => is_outside (decide_doc L R K d) = false /\ pass_meaning13_stmt O W L R lg K d)
      members.
Proof.
  intros battery members [Ha [K [HT [_ Hm]]]]. exists K. split; [exact HT|].
  eapply Forall_impl; [|exact Hm]. intros d [_ [_ Hd]]. split; [exact Hd|].
  exact (pass_meaning13 K d Ha HT).
Qed.

(* WHAT A DECISION SPLIT DOES TO A VERDICT: every treatment is Outside on a d whose graded
   outcome depends on a layout decision. Proof: the split is two pdfTeX_L protocol runs with
   different outcomes (split_runs13), which pass_meaning13 forbids for a d some treatment decides.
   No Obligation was added; the Treatment's ai7_agrees is what makes pdfTeX's later passes
   pdfTeX_L passes. *)
Theorem kill_of_decision_split13 : forall d,
  ObsAdmissible13 W L R lg Inv same_obs -> DecisionSplit13 E O W L R lg d ->
  forall K : Kernel L R, Treatment13 E O W L R lg Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha Hs K HT.
  destruct (is_outside (decide_doc L R K d)) eqn:Hout; [reflexivity|exfalso].
  destruct (split_runs13 E O W L R lg (ob_ai7 _ _ _ _ _ _ (proj1 HT)) d Hs)
    as (v & e & v' & e' & H1 & H2 & Hne).
  destruct (pass_meaning13 K d Ha HT Hout) as [_ [_ Hu]].
  exact (Hne (Hu _ _ _ _ H1 H2)).
Qed.

(* The KILL's last conjunct is a theorem of the others (version 13 over DecisionSplit13). *)
Theorem kill_iff_decision_split13 : forall d,
  ai0c_kill13_stmt E O W L R lg Inv same_obs d <->
  ObsAdmissible13 W L R lg Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplit13 E O W L R lg d.
Proof.
  intros d. split.
  - intros (Ha & HK0 & Hs & _). auto.
  - intros (Ha & HK0 & Hs). split; [exact Ha|]. split; [exact HK0|]. split; [exact Hs|].
    exact (kill_of_decision_split13 d Ha Hs).
Qed.

Theorem decision_split_of_v13 : forall d, DecisionSplitV13 E O W L R lg d -> DecisionSplit13 E O W L R lg d.
Proof.
  intros d (ro & fs & c & c' & Hruns & Hl & Ht & v & e & v' & e' & G1 & G2 & Hne).
  exists ro, fs, c, c'. split; [exact Hruns|]. split; [exact Hl|]. split; [exact Ht|].
  exists v, e, v', e'. split; [exact G1|]. split; [exact G2|]. intros [Hv _]. exact (Hne Hv).
Qed.

Theorem kill_v_iff_decision_split13 : forall d,
  ai0c_kill13_v_stmt E O W L R lg Inv same_obs d <->
  ObsAdmissible13 W L R lg Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplitV13 E O W L R lg d.
Proof.
  intros d. split.
  - intros (Ha & HK0 & Hs & _). auto.
  - intros (Ha & HK0 & Hs). split; [exact Ha|]. split; [exact HK0|]. split; [exact Hs|].
    exact (kill_of_decision_split13 d Ha (decision_split_of_v13 d Hs)).
Qed.

Theorem kill_v_killL13 : forall d,
  ai0c_kill13_v_stmt E O W L R lg Inv same_obs d -> ai0c_kill13_stmt E O W L R lg Inv same_obs d.
Proof.
  intros d (Ha & HK0 & Hs & Hall). split; [exact Ha|]. split; [exact HK0|].
  split; [exact (decision_split_of_v13 d Hs)|exact Hall].
Qed.

(* PASS and KILL under ONE (Inv, same_obs) are exclusive (version 13). *)
Theorem pass_kill_exclusiveL13 : forall battery members d,
  ai0c_pass13_stmt E O W L R lg Inv same_obs battery members -> In d members ->
  ~ ai0c_kill13_stmt E O W L R lg Inv same_obs d.
Proof.
  intros battery members d [_ [K [HT [_ Hm]]]] Hin [_ [_ [_ Hall]]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [_ H1]]. rewrite (Hall K HT) in H1.
  discriminate.
Qed.

(* A KILL needs a twinD13 other than equality: where every twinD13 pair is one configuration, no
   DecisionSplit13 holds (two graded outcomes of one configuration agree). So a KILL rests on
   twin. And under same_obs := eq no KILL holds: the bounds then make every twinD13 pair of Inv
   one configuration. *)
Theorem kill_needs_twinD13 : forall d, (forall c c', twinD13 L R lg c c' -> c = c') ->
  ~ ai0c_kill13_stmt E O W L R lg Inv same_obs d.
Proof.
  intros d Htw (_ & [K0 [Hob _]] & (ro & fs & c & c' & _ & _ & Ht & v & e & v' & e' & G1 & G2 & Hne) & _).
  pose proof (Htw c c' Ht) as <-.
  destruct (graded_functional E O W R (ob_fuel _ _ _ _ _ _ Hob) d ro c v e v' e' G1 G2) as [-> ->].
  apply Hne. auto.
Qed.

Theorem kill_never_under_eqL13 : forall d, ~ ai0c_kill13_stmt E O W L R lg Inv (@eq (conf R)) d.
Proof.
  intros d (Ha & [K0 [Hob _]] & (ro & fs & c & c' & _ & Hl & Ht & v & e & v' & e' & G1 & G2 & Hne) & _).
  assert (Hr : LReached13 W L R lg c) by (exists d, fs; exact Hl).
  pose proof (lreached_inv13 W L R lg Inv (@eq (conf R)) Ha c Hr) as Hi.
  pose proof (adm13_inv_lower _ _ _ _ _ _ Ha c c' Hr Ht) as Hi'.
  pose proof (adm13_obs_lower _ _ _ _ _ _ Ha c c' Hi Hi' Ht) as <-.
  destruct (graded_functional E O W R (ob_fuel _ _ _ _ _ _ Hob) d ro c v e v' e' G1 G2) as [-> ->].
  apply Hne. auto.
Qed.

(* A KILL and a PASS member are about documents the model gives a verdict (version 13). *)
Theorem kill_has_verdictL13 : forall d,
  ai0c_kill13_stmt E O W L R lg Inv same_obs d -> exists v e, Protocol E O W d v e.
Proof.
  intros d [_ [[K0 [Hob [_ [_ Ho]]]] _]].
  destruct (decider_exact E O W L R K0 Hob d Ho) as [HR HN].
  destruct (decide_doc L R K0 d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

Theorem pass_member_has_verdictL13 : forall battery members,
  ai0c_pass13_stmt E O W L R lg Inv same_obs battery members ->
  Forall (fun d => exists v e, Protocol E O W d v e) members.
Proof.
  intros battery members [_ [K [[Hob _] [_ Hm]]]].
  apply Forall_forall. intros d Hin. rewrite Forall_forall in Hm.
  destruct (Hm d Hin) as [_ [_ Ho]].
  destruct (decider_exact E O W L R K Hob d Ho) as [HR HN].
  destruct (decide_doc L R K d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

End Meaning13.

(* The two instances of the legality parameter (brief §2): the headline theorems at LegalAll and
   at LegalChosen. *)
Theorem pass_meaning_all13 : forall E O W L R Inv same_obs (K : Kernel L R) d,
  ObsAdmissible13 W L R LegalAll Inv same_obs -> Treatment13 E O W L R LegalAll Inv same_obs K ->
  pass_meaning13_stmt O W L R LegalAll K d.
Proof. intros E O W L R Inv same_obs K d. exact (pass_meaning13 E O W L R LegalAll Inv same_obs K d). Qed.

Theorem pass_meaning_chosen13 : forall E O W L R Inv same_obs (K : Kernel L R) d,
  ObsAdmissible13 W L R LegalChosen Inv same_obs -> Treatment13 E O W L R LegalChosen Inv same_obs K ->
  pass_meaning13_stmt O W L R LegalChosen K d.
Proof. intros E O W L R Inv same_obs K d. exact (pass_meaning13 E O W L R LegalChosen Inv same_obs K d). Qed.

Theorem kill_of_decision_split_all13 : forall E O W L R Inv same_obs d,
  ObsAdmissible13 W L R LegalAll Inv same_obs -> DecisionSplit13 E O W L R LegalAll d ->
  forall K : Kernel L R, Treatment13 E O W L R LegalAll Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof. intros E O W L R Inv same_obs d. exact (kill_of_decision_split13 E O W L R LegalAll Inv same_obs d). Qed.

Theorem kill_of_decision_split_chosen13 : forall E O W L R Inv same_obs d,
  ObsAdmissible13 W L R LegalChosen Inv same_obs -> DecisionSplit13 E O W L R LegalChosen d ->
  forall K : Kernel L R, Treatment13 E O W L R LegalChosen Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof. intros E O W L R Inv same_obs d. exact (kill_of_decision_split13 E O W L R LegalChosen Inv same_obs d). Qed.

(* ----------------------------------------- version 13, part 2b: what the sentinels use *)

Section SentinelTools13.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

Lemma rst_twinD_iff13 : forall P : conf R -> Prop,
  (forall c c', twinD13 L R lg c c' -> (P c <-> P c')) ->
  forall c c', clos_refl_sym_trans (conf R) (twinD13 L R lg) c c' -> (P c <-> P c').
Proof.
  intros P Hp c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - exact (Hp x y Ht).
  - apply iff_refl.
  - apply iff_sym. exact IH.
  - exact (iff_trans IH1 IH2).
Qed.

(* Under the bounds ObsClosed13 asks no more than closure along twinD13: adm13_obs_upper puts every
   same_obs pair of Inv on a chain of twinD13. *)
Theorem obs_closed_of_twinD13 : forall P : conf R -> Prop,
  ObsAdmissible13 W L R lg Inv same_obs ->
  (forall c c', twinD13 L R lg c c' -> (P c <-> P c')) -> ObsClosed13 L R lg Inv same_obs P.
Proof.
  intros P Ha Hp c c' Hi Hi' Hs _ Hc.
  exact (proj1 (rst_twinD_iff13 P Hp c c' (adm13_obs_upper _ _ _ _ _ _ Ha c c' Hi Hi' Hs)) Hc).
Qed.

(* A d some treatment decides has no DecisionSplit13 (kill_of_decision_split13, contraposed). *)
Theorem no_split_of_decided13 : forall (K : Kernel L R) d,
  ObsAdmissible13 W L R lg Inv same_obs -> Treatment13 E O W L R lg Inv same_obs K ->
  is_outside (decide_doc L R K d) = false -> ~ DecisionSplit13 E O W L R lg d.
Proof.
  intros K d Ha HT Hd Hs.
  rewrite (kill_of_decision_split13 E O W L R lg Inv same_obs d Ha Hs K HT) in Hd. discriminate.
Qed.

(* A DecisionSplit13 refutes every PASS that lists d, whatever the battery and the members. *)
Theorem no_pass_of_split13 : forall battery members d, In d members ->
  DecisionSplit13 E O W L R lg d -> ~ ai0c_pass13_stmt E O W L R lg Inv same_obs battery members.
Proof.
  intros battery members d Hin Hs [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [_ Hd]].
  exact (no_split_of_decided13 K d Ha HT Hd Hs).
Qed.

(* A PASS member under ONE pair has no DecisionSplit13, so it is a KILL under NO pair (Inv',
   same_obs'), admissible or not (version 13; version 12's pass_kill_exclusive is under one
   pair). The KILL's split is d's own and names no observer equivalence; pass_meaning13, which
   this rests on, does not use adm13_obs_upper (it uses adm13_inv_upper, in lmain13) [M: with that
   field made True this file still compiles but for same_obs_off_dec13, page_split_needs_dec13,
   body_split_needs_dec13, keepsD_admissible13, lreached_admissible13 and obs_closed_of_twinD13,
   ~/.cache/lp-ai0c/v13/p2b/plant_obsup/result.txt]. So no weakening of adm13_obs_upper turns a
   PASS member into a KILL (Sentinels.v §F). *)
Theorem pass_excludes_kill13 : forall battery members d,
  ai0c_pass13_stmt E O W L R lg Inv same_obs battery members -> In d members ->
  ~ DecisionSplit13 E O W L R lg d /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt E O W L R lg Inv' same_obs' d).
Proof.
  intros battery members d Hp Hin.
  assert (Hn : ~ DecisionSplit13 E O W L R lg d).
  { intros Hs. exact (no_pass_of_split13 battery members d Hin Hs Hp). }
  split; [exact Hn|]. intros Inv' so' (_ & _ & Hs & _). exact (Hn Hs).
Qed.

(* pdfTeX's own loop passes and roles are pdfTeX_L's (pass_lpass13). *)
Lemma looppass_l13 : ai7_agrees_stmt E R ->
  forall d k fs, LoopPass E O W d k fs -> LLoopPass13 O W L R lg d k fs.
Proof.
  intros Hai d k fs H. induction H as [|k fs rc pdf err fs' _ IH Hp Hrc Hk].
  - apply llp13_first.
  - exact (llp13_next O W L R lg d k fs rc pdf err fs' IH (pass_lpass13 E O W L R lg Hai d _ _ Hp) Hrc Hk).
Qed.

Lemma runsas_l13 : ai7_agrees_stmt E R ->
  forall d ro fs, RunsAs E O W d ro fs -> LRunsAs13 O W L R lg d ro fs.
Proof.
  intros Hai d [k|] fs H; simpl in *.
  - exact (looppass_l13 Hai d k fs H).
  - destruct H as (k & fs0 & pdf & err & Hl & Hp). exists k, fs0, pdf, err.
    split; [exact (looppass_l13 Hai d k fs0 Hl)|exact (pass_lpass13 E O W L R lg Hai d _ _ Hp)].
Qed.

(* The first pass of a treatment is exact on every pdfTeX_L run of it (lpass_exact13 from the
   document's own files). *)
Lemma first_lpass_exact13 : forall (K : Kernel L R) d cfg B po,
  ObsAdmissible13 W L R lg Inv same_obs -> Treatment13 E O W L R lg Inv same_obs K ->
  k_parse K d = Some (cfg, B) ->
  (forall w, kpass L R K cfg B (k_init_files K cfg) <> POutside w) ->
  LPass13 O W L R lg d (io_fs (w_doc_io W d)) po ->
  exists rc pdf err fs', po = PO rc pdf err fs' /\
    EndsAs L R K (kpass L R K cfg B (k_init_files K cfg)) rc pdf err fs'.
Proof.
  intros K d cfg B po Ha (Hob & Hdr & _ & Hcl & _ & _ & Hdab) Hp Hno Hl.
  exact (lpass_exact13 E O W L R lg Inv same_obs K Hob (dr13_dec _ _ _ _ Hdr) Hdab Ha Hcl
           d cfg B _ _ po Hp Hno (ob_init _ _ _ _ _ _ Hob d cfg B Hp) Hl).
Qed.

(* VERSION 12'S KERNEL CLASS, as a premise (no pass ends with a set of alternatives; Sentinels.v
   §H (c)'s weakening): such a treatment is Outside on d wherever two pdfTeX_L runs of d's first
   pass differ in whether rc is 0. *)
Theorem outside_if_first_rc_differs13 : forall (K : Kernel L R) d,
  ObsAdmissible13 W L R lg Inv same_obs -> Treatment13 E O W L R lg Inv same_obs K ->
  (forall cfg B f alts, kpass L R K cfg B f <> PEndedAlt alts) ->
  forall rc pdf err fs rc' pdf' err' fs',
    LPass13 O W L R lg d (io_fs (w_doc_io W d)) (PO rc pdf err fs) ->
    LPass13 O W L R lg d (io_fs (w_doc_io W d)) (PO rc' pdf' err' fs') ->
    (rc =? 0) <> (rc' =? 0) -> is_outside (decide_doc L R K d) = true.
Proof.
  intros K d Ha HT Hcls rc pdf err fs rc' pdf' err' fs' H1 H2 Hne.
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  destruct (kpass L R K cfg B (k_init_files K cfg)) as [w|rc0 pdf0 err0 f0|b f0|alts] eqn:Hk.
  - rewrite (retry_first_outside _ 2 _ _ Hk). reflexivity.
  - exfalso.
    assert (Hno : forall w, kpass L R K cfg B (k_init_files K cfg) <> POutside w)
      by (intros w; rewrite Hk; discriminate).
    destruct (first_lpass_exact13 K d cfg B _ Ha HT Hp Hno H1) as (r1 & p1 & e1 & f1 & Heq1 & al1 & Hin1 & Hal1).
    destruct (first_lpass_exact13 K d cfg B _ Ha HT Hp Hno H2) as (r2 & p2 & e2 & f2 & Heq2 & al2 & Hin2 & Hal2).
    injection Heq1 as <- <- <- <-. injection Heq2 as <- <- <- <-.
    rewrite Hk in Hin1, Hin2. destruct Hin1 as [<-|[]]. destruct Hin2 as [<-|[]].
    destruct Hal1 as (-> & _). destruct Hal2 as (-> & _). exact (Hne eq_refl).
  - exfalso.
    assert (Hno : forall w, kpass L R K cfg B (k_init_files K cfg) <> POutside w)
      by (intros w; rewrite Hk; discriminate).
    destruct (first_lpass_exact13 K d cfg B _ Ha HT Hp Hno H1) as (r1 & p1 & e1 & f1 & Heq1 & al1 & Hin1 & Hal1).
    destruct (first_lpass_exact13 K d cfg B _ Ha HT Hp Hno H2) as (r2 & p2 & e2 & f2 & Heq2 & al2 & Hin2 & Hal2).
    injection Heq1 as <- <- <- <-. injection Heq2 as <- <- <- <-.
    rewrite Hk in Hin1, Hin2. destruct Hin1 as [<-|[]]. destruct Hin2 as [<-|[]].
    destruct Hal1 as (Hb1 & _). destruct Hal2 as (Hb2 & _). apply Hne. congruence.
  - exfalso. exact (Hcls cfg B _ alts Hk).
Qed.

(* VERSION 11'S KERNEL CLASS, as a premise (every pass's triple exact, StatesTriple;
   Sentinels.v §H (a)'s weakening): such a treatment is Outside on d wherever two pdfTeX_L runs
   of d's first pass end with different (rc, pdf, err). *)
Theorem outside_if_first_triple_differs13 : forall (K : Kernel L R) d,
  ObsAdmissible13 W L R lg Inv same_obs -> Treatment13 E O W L R lg Inv same_obs K ->
  (forall cfg B f, StatesTriple (kpass L R K cfg B f)) ->
  forall rc pdf err fs rc' pdf' err' fs',
    LPass13 O W L R lg d (io_fs (w_doc_io W d)) (PO rc pdf err fs) ->
    LPass13 O W L R lg d (io_fs (w_doc_io W d)) (PO rc' pdf' err' fs') ->
    ~ (rc = rc' /\ pdf = pdf' /\ err = err') -> is_outside (decide_doc L R K d) = true.
Proof.
  intros K d Ha HT Hcls rc pdf err fs rc' pdf' err' fs' H1 H2 Hne.
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  pose proof (Hcls cfg B (k_init_files K cfg)) as Hst.
  destruct (kpass L R K cfg B (k_init_files K cfg)) as [w|rc0 pdf0 err0 f0|b f0|alts] eqn:Hk;
    simpl in Hst; try contradiction.
  - rewrite (retry_first_outside _ 2 _ _ Hk). reflexivity.
  - exfalso.
    assert (Hno : forall w, kpass L R K cfg B (k_init_files K cfg) <> POutside w)
      by (intros w; rewrite Hk; discriminate).
    destruct (first_lpass_exact13 K d cfg B _ Ha HT Hp Hno H1) as (r1 & p1 & e1 & f1 & Heq1 & al1 & Hin1 & Hal1).
    destruct (first_lpass_exact13 K d cfg B _ Ha HT Hp Hno H2) as (r2 & p2 & e2 & f2 & Heq2 & al2 & Hin2 & Hal2).
    injection Heq1 as <- <- <- <-. injection Heq2 as <- <- <- <-.
    rewrite Hk in Hin1, Hin2. destruct Hin1 as [<-|[]]. destruct Hin2 as [<-|[]].
    destruct Hal1 as (-> & -> & -> & _). destruct Hal2 as (-> & -> & -> & _). auto.
Qed.

End SentinelTools13.

(* A kernel that never holds a hole open meets dec_segments_stmt. *)
Lemma dec_segments_of_closed13 : forall (L : Layout) (R : Resumable) (K : Kernel L R),
  (forall a, k_open K a = [] /\ k_popped K a = None) -> dec_segments_stmt L R K.
Proof. intros L R K H a c _ _. exact (H a). Qed.

(* An invariant of pdfTeX_L's steps and jumps is one of its runs. *)
Lemma lreach_invariant13 : forall (L : Layout) (R : Resumable) (lg : Legality) (P : conf R -> Prop),
  (forall a b, step R a = SNext b -> P a -> P b) ->
  (forall a b, twinD13 L R lg a b -> P a -> P b) ->
  forall a b, LReach13 L R lg a b -> P a -> P b.
Proof.
  intros L R lg P Hs Ht a b H. induction H as [a b [H|H]|a|a y b _ IH1 _ IH2]; intros Ha.
  - exact (Hs a b H Ha).
  - exact (Ht a b H Ha).
  - exact Ha.
  - exact (IH2 (IH1 Ha)).
Qed.

(* Twins keep a boundary's every predicate that Keeps fixes; and LReached13 is closed under steps
   and jumps (the admissible Inv's lower bound). *)
Lemma lreached_step13 : forall W L R lg c c1, LReached13 W L R lg c -> step R c = SNext c1 ->
  LReached13 W L R lg c1.
Proof.
  intros W L R lg c c1 [d [fs Hl]] Hs. exists d, fs.
  eapply rt_trans; [exact Hl|apply rt_step; left; exact Hs].
Qed.

Lemma lreached_jump13 : forall W L R lg c c', LReached13 W L R lg c -> twinD13 L R lg c c' ->
  LReached13 W L R lg c'.
Proof.
  intros W L R lg c c' [d [fs Hl]] Ht. exists d, fs.
  eapply rt_trans; [exact Hl|apply rt_step; right; exact Ht].
Qed.

(* ============================================================ version 14: decision calls *)

(* Version 14 (review 13, R13P-1, R13T-2; brief §2): pdfTeX_L jumps at decision CALLS to doutD
   returns, and a pdfTeX_L run also ends at a call with a DHalt outcome (AI0c.v §10b's LStep,
   LEnds); the fold is forced at calls (SegEnd's DecCall, dec_segments_stmt), and a treatment's
   case at a call covers every outcome (CallsCovered). The run lemmas, the PASS meaning, the KILL
   through a decision split over call outcomes, and admissibility under pdfTeX_L. Every theorem
   holds for ANY legality lg: no proof inspects it (the instances: *_all, *_chosen at the end).
   The version 13 records are above, under *13 names. *)

Section LRuns.
Variables (L : Layout) (R : Resumable) (lg : Legality).

Lemma doutD_call : forall c o, doutD L R lg c o -> DecCall R c.
Proof. intros c o [_ [k [Hk _]]]. exists k. exact Hk. Qed.

Lemma doutD_ret : forall c c', doutD L R lg c (DRet c') -> DecRet R c'.
Proof. intros c c' [_ [k [_ [Hk _]]]]. exists k. exact Hk. Qed.

Lemma doutD_ncall : forall c o, doutD L R lg c o -> dcall R c <> None.
Proof. intros c o [_ [k [Hk _]]]. rewrite Hk. discriminate. Qed.

(* A pdfTeX_L path from c to x with n jumps: pdfTeX's own steps to a decision call y, the jump to
   a doutD return y' of it, and the rest. *)
Inductive LPath : nat -> conf R -> conf R -> Prop :=
| lpath_plain : forall c x, Reach R c x -> LPath 0 c x
| lpath_jump : forall n c y y' x, Reach R c y -> doutD L R lg y (DRet y') -> LPath n y' x ->
    LPath (S n) c x.

Lemma lpath_pre : forall n c1 x, LPath n c1 x -> forall c, Reach R c c1 -> LPath n c x.
Proof.
  intros n c1 x H. destruct H as [c1 x H2|n c1 y y' x H2 Ht Hp]; intros c H1.
  - apply lpath_plain. exact (reach_trans R _ _ _ H1 H2).
  - eapply lpath_jump; [exact (reach_trans R _ _ _ H1 H2)|exact Ht|exact Hp].
Qed.

Lemma lpath_app : forall n c y, LPath n c y -> forall m x, LPath m y x -> LPath (n + m) c x.
Proof.
  intros n c y H. induction H as [c y Hr|n c z z' y Hr Ht Hp IH]; intros m x H2.
  - simpl. exact (lpath_pre m y x H2 c Hr).
  - simpl. eapply lpath_jump; [exact Hr|exact Ht|exact (IH m x H2)].
Qed.

Lemma lreach_lpath : forall c x, LReach L R lg c x -> exists n, LPath n c x.
Proof.
  intros c x H. induction H as [c x [Hs|[_ Ht]]|c|c y x _ [n1 H1] _ [n2 H2]].
  - exists 0%nat. apply lpath_plain. eapply reach_step; [exact Hs|apply reach_refl].
  - exists 1%nat. eapply lpath_jump; [apply reach_refl|exact Ht|apply lpath_plain; apply reach_refl].
  - exists 0%nat. apply lpath_plain. apply reach_refl.
  - exists (n1 + n2)%nat. exact (lpath_app _ _ _ H1 _ _ H2).
Qed.

Lemma reach_lreach : forall c x, Reach R c x -> LReach L R lg c x.
Proof.
  intros c x H. induction H as [c|c c1 x Hs _ IH]; [apply rt_refl|].
  eapply rt_trans; [apply rt_step; left; exact Hs|exact IH].
Qed.

Lemma jump_lreach : forall c c', doutD L R lg c (DRet c') -> LReach L R lg c c'.
Proof. intros c c' Ht. apply rt_step. right. split; [exact (doutD_ncall _ _ Ht)|exact Ht]. Qed.

Lemma lpath_lreach : forall n c x, LPath n c x -> LReach L R lg c x.
Proof.
  intros n c x H. induction H as [c x Hr|n c y y' x Hr Ht _ IH].
  - exact (reach_lreach _ _ Hr).
  - eapply rt_trans; [exact (reach_lreach _ _ Hr)|].
    eapply rt_trans; [exact (jump_lreach _ _ Ht)|exact IH].
Qed.

Lemma twinD_dec_l : forall c c', twinD L R lg c c' -> DecRet R c.
Proof. intros c c' [_ [[k [Hk _]] _]]. exists k. exact Hk. Qed.

Lemma twinD_dec_r : forall c c', twinD L R lg c c' -> DecRet R c'.
Proof. intros c c' [_ [[k [_ Hk]] _]]. exists k. exact Hk. Qed.

Lemma twinD_keeps : forall c c', twinD L R lg c c' -> Keeps L R c c'.
Proof. intros c c' [_ [_ Hk]]. exact Hk. Qed.

(* A pdfTeX_L path from a pass's start that ends (R's halt, or a DHalt at a call), where no
   decision CALL comes before c0 on pdfTeX's own run (DecAfterBody's Until), is a path from c0
   with as many jumps: its first jump and its ending call are at or after c0. *)
Lemma lpath_reroot : forall (P : conf R -> Prop) n a x, LPath n a x ->
  forall c0 code st, LEnds L R lg x code st ->
  Until R P (fun y => ~ DecCall R y) a c0 -> LPath n c0 x.
Proof.
  intros P n a x H. destruct H as [a x Hr|n a y y' x Hr Ht Hp]; intros c0 code st He Hu;
    pose proof (until_reach R _ _ _ _ Hu) as Hr0.
  - apply lpath_plain. destruct He as [Hh|[_ Hd]].
    + exact (reach_halt_after R _ _ Hr0 _ _ _ Hr Hh).
    + destruct (until_before R _ _ _ _ Hu x Hr) as [Hx|Hn]; [exact Hx|].
      exfalso. exact (Hn (doutD_call _ _ Hd)).
  - destruct (until_before R _ _ _ _ Hu y Hr) as [Hy|Hn].
    + eapply lpath_jump; [exact Hy|exact Ht|exact Hp].
    + exfalso. exact (Hn (doutD_call _ _ Ht)).
Qed.

(* Twins keep boundaries; a decision return is one. *)
Lemma twinD_boundary : forall c c', twinD L R lg c c' -> AtBoundary L R c'.
Proof.
  intros c c' Ht. apply (keeps_boundary L R c c' (twinD_keeps _ _ Ht)).
  right; right; right; right; left. exact (twinD_dec_l _ _ Ht).
Qed.

(* A doutD return is a boundary: it is a decision return. *)
Lemma dret_boundary : forall c c', doutD L R lg c (DRet c') -> AtBoundary L R c'.
Proof. intros c c' Ht. right; right; right; right; left. exact (doutD_ret _ _ Ht). Qed.

(* The relations with no decision call: no outcome, no twin, pdfTeX_L is pdfTeX (the toys). *)
Lemma nocall_doutD : (forall c, dcall R c = None) -> forall c o, ~ doutD L R lg c o.
Proof. intros Hn c o [_ [k [Hk _]]]. rewrite Hn in Hk. discriminate. Qed.

Lemma nocall_cout : (forall c, dcall R c = None) -> forall c o, ~ COut L R lg c o.
Proof.
  intros Hn c o [[k [Hk _]]|Hd]; [rewrite Hn in Hk; discriminate|exact (nocall_doutD Hn _ _ Hd)].
Qed.

Lemma nocall_twinD : (forall c, dcall R c = None) -> forall c c', ~ twinD L R lg c c'.
Proof. intros Hn c c' [[c0 [Hc _]] _]. exact (nocall_cout Hn _ _ Hc). Qed.

Lemma nocall_lreach : (forall c, dcall R c = None) -> forall c x, LReach L R lg c x -> Reach R c x.
Proof.
  intros Hn c x H. induction H as [c x [Hs|[_ Ht]]|c|c y x _ IH1 _ IH2].
  - eapply reach_step; [exact Hs|apply reach_refl].
  - exfalso. exact (nocall_doutD Hn _ _ Ht).
  - apply reach_refl.
  - exact (reach_trans R _ _ _ IH1 IH2).
Qed.

Lemma nocall_lends : (forall c, dcall R c = None) -> forall c code st,
  LEnds L R lg c code st -> step R c = SHalted code st.
Proof. intros Hn c code st [Hh|[_ Hd]]; [exact Hh|exfalso; exact (nocall_doutD Hn _ _ Hd)]. Qed.

End LRuns.

(* For a Resumable without decision calls or returns, dec_segments_stmt, call_segments_stmt,
   DecAfterBody and CallsCovered hold for every kernel, and every pdfTeX_L run is pdfTeX's own. *)
Lemma nocall_dec_segments : forall (L : Layout) (R : Resumable) (K : Kernel L R),
  (forall c, dret R c = None) -> (forall c, dcall R c = None) -> dec_segments_stmt L R K.
Proof.
  intros L R K Hn Hn' a c _ [[k Hk]|[k Hk]]; [rewrite Hn in Hk|rewrite Hn' in Hk]; discriminate.
Qed.

Lemma nocall_call_segments : forall (L : Layout) (R : Resumable) (K : Kernel L R),
  (forall c, dcall R c = None) -> call_segments_stmt L R K.
Proof. intros L R K Hn B u c c' [k Hk]. rewrite Hn in Hk. discriminate. Qed.

Lemma nocall_after_body : forall (W : World) (L : Layout) (R : Resumable) (K : Kernel L R),
  (forall c, dcall R c = None) -> DecAfterBody W L R K.
Proof.
  intros W L R K Hn d cfg B f fs a c _ _ _ Hu. eapply until_q; [|exact Hu].
  intros y [k Hk]. rewrite Hn in Hk. discriminate.
Qed.

Lemma nocall_calls_covered : forall (O : Observation) (L : Layout) (R : Resumable) (lg : Legality)
  (Inv : conf R -> Prop) (K : Kernel L R),
  (forall c, dcall R c = None) -> CallsCovered O L R lg Inv K.
Proof. intros O L R lg Inv K Hn B a c u cs r o _ _ [k Hk]. rewrite Hn in Hk. discriminate. Qed.

Lemma nocall_lhalts : forall (L : Layout) (R : Resumable) (lg : Legality),
  (forall c, dcall R c = None) -> forall c, LHalts L R lg c -> Halts R c.
Proof.
  intros L R lg Hn c (c_e & code & st & Hl & He). exists code, st.
  exact (reach_hb R _ _ _ _ (nocall_lreach L R lg Hn _ _ Hl) (nocall_lends L R lg Hn _ _ _ He)).
Qed.

(* THE SEGMENT FROM A CALL ENDS AT ITS RETURN OR A HALT (brief §2), as far as Coq can see it: where
   no hole is open (dec_segments_stmt at a call) and no kernel segment end lies inside a span
   (call_segments_stmt), the first SegEnd after a call is a decision return, a decision call or a
   page builder entry; on pdfTeX's run that is the span's own return [R: dcall's prose, AI0c.v §3:
   spans do not nest and hold no page builder entry], and a halt before it is a halt inside the
   span. *)
Theorem call_segend : forall (L : Layout) (R : Resumable) (K : Kernel L R),
  call_segments_stmt L R K ->
  forall B u c c', DecCall R c -> SegEnd L R K [] B u c c' ->
    DecRet R c' \/ DecCall R c' \/ PageStart R c'.
Proof.
  intros L R K Hcs B u c c' Hc [Hs|[Hp|[[d [[] _]]|[Hd|Hd]]]]; auto.
  left. exact (Hcs B u c c' Hc Hs).
Qed.

(* ---------------------------------------------------------- admissibility under pdfTeX_L *)

Section AdmissibleL.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

(* Inv contains everything pdfTeX_L reaches from an Inv configuration: pdfTeX's steps by
   adm_step, the jumps by adm_inv_upper and adm_inv_lower. *)
Lemma inv_lreach : ObsAdmissible W L R lg Inv same_obs ->
  forall a b, LReach L R lg a b -> Inv a -> Inv b.
Proof.
  intros Ha a b H. induction H as [a b [Hs|[_ Ht]]|a|a y b _ IH1 _ IH2]; intros Hi.
  - exact (adm_step _ _ _ _ _ _ Ha a b Hi Hs).
  - exact (adm_inv_lower _ _ _ _ _ _ Ha a b (adm_inv_upper _ _ _ _ _ _ Ha a Hi) Ht).
  - exact Hi.
  - exact (IH2 (IH1 Hi)).
Qed.

Theorem lreached_inv : ObsAdmissible W L R lg Inv same_obs -> forall c, LReached W L R lg c -> Inv c.
Proof.
  intros Ha c [d [fs Hl]]. exact (inv_lreach Ha _ _ Hl (adm_start _ _ _ _ _ _ Ha d fs)).
Qed.

(* Inv is NOT a free parameter: an admissible Inv is exactly what pdfTeX_L reaches from the
   passes' starts (version 14, over the jumps from calls). *)
Theorem inv_determinedL : ObsAdmissible W L R lg Inv same_obs ->
  forall c, Inv c <-> LReached W L R lg c.
Proof.
  intros Ha c. split; [exact (adm_inv_upper _ _ _ _ _ _ Ha c)|exact (lreached_inv Ha c)].
Qed.

(* Under the bounds every observer equivalence relates a configuration that is no decision
   return to itself alone. *)
Lemma rst_twinD_dec : forall c c', clos_refl_sym_trans (conf R) (twinD L R lg) c c' ->
  c = c' \/ (DecRet R c /\ DecRet R c').
Proof.
  intros c c' H. induction H as [x y Ht|x|x y _ [IH|[IH1 IH2]]|x y z _ IH1 _ IH2].
  - right. split; [exact (twinD_dec_l L R lg _ _ Ht)|exact (twinD_dec_r L R lg _ _ Ht)].
  - left; reflexivity.
  - left; symmetry; exact IH.
  - right; split; assumption.
  - destruct IH1 as [<-|[Hx Hy]]; destruct IH2 as [<-|[Hy' Hz]]; auto.
Qed.

Theorem same_obs_off_dec : ObsAdmissible W L R lg Inv same_obs ->
  forall c c', Inv c -> Inv c' -> same_obs c c' -> ~ DecRet R c -> c = c'.
Proof.
  intros Ha c c' Hi Hi' Hs Hn.
  destruct (rst_twinD_dec _ _ (adm_obs_upper _ _ _ _ _ _ Ha c c' Hi Hi' Hs)) as [H|[H _]];
    [exact H|contradiction].
Qed.

(* version 14's ObsClosed binds toward at least the twins version 12's does *)
Theorem obs_closed_of_halts : forall P : conf R -> Prop,
  ObsClosed L R lg Inv same_obs P -> ObsClosed12 R Inv same_obs P.
Proof.
  intros P H c c' Hi Hi' Hs [code [st Hh]] Hp. apply (H c c' Hi Hi' Hs); [|exact Hp].
  destruct (hb_reach R _ _ _ _ _ Hh) as [x [Hx Hx']].
  exists x, code, st. split; [exact (reach_lreach L R lg _ _ Hx)|left; exact Hx'].
Qed.

End AdmissibleL.

Section KeepingL.
Variables (W : World) (L : Layout) (R : Resumable) (lg : Legality).

(* adm_keeps holds on every chain of twinD (keeps_chain's analogue). *)
Theorem keepsD_chain : forall c c',
  clos_refl_sym_trans (conf R) (twinD L R lg) c c' -> Keeps L R c c'.
Proof.
  intros c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - exact (twinD_keeps L R lg _ _ Ht).
  - apply keeps_refl.
  - exact (keeps_sym L R _ _ IH).
  - exact (keeps_trans L R _ _ _ IH1 IH2).
Qed.

(* keeps_admissible's analogue: wherever Inv meets its own five fields, the closure of twinD
   is an admissible same_obs. *)
Theorem keepsD_admissible : forall Inv : conf R -> Prop,
  (forall d fs, Inv (start R (pass_io W d fs))) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) ->
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  (forall c c', LReached W L R lg c -> doutD L R lg c (DRet c') -> Inv c') ->
  (forall c, Inv c -> LReached W L R lg c) ->
  ObsAdmissible W L R lg Inv (clos_refl_sym_trans (conf R) (twinD L R lg)).
Proof.
  intros Inv H1 H2 H3 H4 H5. constructor; try assumption.
  - intros c. apply rst_refl.
  - intros c c' H. apply rst_sym. exact H.
  - intros c1 c2 c3 Ha Hb. exact (rst_trans _ _ _ _ _ Ha Hb).
  - intros c c' _ _ H. apply rst_step. exact H.
  - intros c c' _ _ H. exact H.
  - exact keepsD_chain.
Qed.

(* And Inv := LReached meets its own four fields: ObsAdmissible is satisfiable for every World,
   Layout and Resumable whose stack height is coherent on pdfTeX_L's configurations, with
   (LReached, the closure of twinD), at every legality (version 14). *)
Theorem lreached_admissible :
  (forall c c1, LReached W L R lg c -> step R c = SNext c1 -> HeightStep L R c c1) ->
  ObsAdmissible W L R lg (LReached W L R lg) (clos_refl_sym_trans (conf R) (twinD L R lg)).
Proof.
  intros Hh. apply keepsD_admissible.
  - intros d fs. exists d, fs. apply rt_refl.
  - intros c c1 [d [fs Hl]] Hs. exists d, fs. eapply rt_trans; [exact Hl|apply rt_step; left; exact Hs].
  - exact Hh.
  - intros c c' [d [fs Hl]] Ht. exists d, fs. eapply rt_trans; [exact Hl|exact (jump_lreach L R lg _ _ Ht)].
  - intros c H. exact H.
Qed.

(* Review 11's CatConflict premise stays unsatisfiable: no twinD pair differs in a \catcode or
   \endlinechar; nor does a doutD return differ from its call (KeepsCall). *)
Theorem catD_conflict_unsat : forall c c' b, twinD L R lg c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b -> False.
Proof. intros c c' b [_ [_ (_ & _ & _ & _ & _ & H & _)]] Hne. exact (Hne (H b)). Qed.

Theorem endlineD_conflict_unsat : forall c c', twinD L R lg c c' ->
  l_endlinechar L (store R c) <> l_endlinechar L (store R c') -> False.
Proof. intros c c' [_ [_ (_ & _ & _ & _ & _ & _ & H & _)]] Hne. exact (Hne H). Qed.

Theorem catCall_conflict_unsat : forall c c' b, doutD L R lg c (DRet c') ->
  l_cat L (store R c) b <> l_cat L (store R c') b -> False.
Proof. intros c c' b [_ [k [_ [_ (_ & _ & _ & _ & _ & H & _)]]]] Hne. exact (Hne (H b)). Qed.

Theorem endlineCall_conflict_unsat : forall c c', doutD L R lg c (DRet c') ->
  l_endlinechar L (store R c) <> l_endlinechar L (store R c') -> False.
Proof. intros c c' [_ [k [_ [_ (_ & _ & _ & _ & _ & _ & H)]]]] Hne. exact (Hne H). Qed.

(* The lower bounds under pdfTeX_L (version 14): equality is admissible nowhere two pdfTeX_L
   configurations are twinD but not one, and pdfTeX's own reached set nowhere a reached call has
   a doutD return pdfTeX does not reach. Version 13's eq_not_admissibleL asked only the first
   configuration to be reached: with jumps from calls, a twin of a reached return is in Inv only
   where it is itself reached (the second premise). *)
Theorem eq_not_admissibleL : forall c c', LReached W L R lg c -> LReached W L R lg c' ->
  twinD L R lg c c' -> c' <> c -> forall Inv, ~ ObsAdmissible W L R lg Inv (@eq (conf R)).
Proof.
  intros c c' Hr Hr' Ht Hne Inv Ha.
  pose proof (lreached_inv W L R lg Inv (@eq (conf R)) Ha c Hr) as Hi.
  pose proof (lreached_inv W L R lg Inv (@eq (conf R)) Ha c' Hr') as Hi'.
  apply Hne. symmetry. exact (adm_obs_lower _ _ _ _ _ _ Ha c c' Hi Hi' Ht).
Qed.

Theorem reached_not_admissibleL : forall c c', LReached W L R lg c -> doutD L R lg c (DRet c') ->
  ~ Reached W R c' -> forall same_obs, ~ ObsAdmissible W L R lg (Reached W R) same_obs.
Proof.
  intros c c' Hr Ht Hn same_obs Ha. exact (Hn (adm_inv_lower _ _ _ _ _ _ Ha c c' Hr Ht)).
Qed.

End KeepingL.

(* ------------------------------------------------------------ the pass meaning *)

Section PassMeaning.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop)
          (K : Kernel L R).
Hypothesis Hob : Obligations E O W L R K.
Hypothesis Hdec : dec_segments_stmt L R K.
Hypothesis Hdab : DecAfterBody W L R K.
Hypothesis Ha : ObsAdmissible W L R lg Inv same_obs.
Hypothesis Hcc : CallsCovered O L R lg Inv K.

Lemma inv_reachL : forall a b, Inv a -> Reach R a b -> Inv b.
Proof.
  intros a b Hi H. revert Hi. induction H as [c|c c1 c' Hs _ IH]; intros Hi; [exact Hi|].
  exact (IH (adm_step _ _ _ _ _ _ Ha c c1 Hi Hs)).
Qed.

(* At a decision call the fold has no frame open (dec_segments_stmt's second disjunct). *)
Lemma call_no_frames : forall B r n wl acc fr a c, (forall w, r <> POutside w) ->
  fold L R K n B ((fr, a) :: wl) acc = r -> k_gamma K a c -> DecCall R c -> fr = [].
Proof.
  intros B r n wl acc fr a c Hno Hf Hg Hd.
  destruct (Hdec a c Hg (or_intror Hd)) as [Hop Hpop].
  exact (fold_no_frames L R K B r n wl acc fr a Hno Hf Hop Hpop).
Qed.

(* The fold's step on its first item where no pop is reported: it selects a case and applies it. *)
Lemma fold_select : forall n B fr a wl acc r, (forall w, r <> POutside w) ->
  k_popped K a = None -> fold L R K n B ((fr, a) :: wl) acc = r ->
  exists n' u cs rr, n = S n' /\ k_cut K B a = CutSeg u /\ lookup L R K (sg_kind u) a = Some cs /\
    select L R K a u cs = SelOk _ rr /\ res L R K n' B wl acc fr a rr = r.
Proof.
  intros n B fr a wl acc r Hno Hpop Hf.
  destruct n as [|n']; [simpl in Hf; subst r; exfalso; exact (Hno _ eq_refl)|].
  simpl in Hf. rewrite Hpop in Hf.
  destruct (negb (nat_list_eqb (k_open K a) (map fst fr))); [subst r; exfalso; exact (Hno _ eq_refl)|].
  destruct (k_cut K B a) as [u| |] eqn:Hcut; try (subst r; exfalso; exact (Hno _ eq_refl)).
  destruct (lookup L R K (sg_kind u) a) as [cs|] eqn:Hlk; [|subst r; exfalso; exact (Hno _ eq_refl)].
  destruct (Nat.ltb K_cases (length cs)); [subst r; exfalso; exact (Hno _ eq_refl)|].
  destruct (select L R K a u cs) as [rr| |] eqn:Hs; try (subst r; exfalso; exact (Hno _ eq_refl)).
  exists n', u, cs, rr. repeat split; assumption.
Qed.

(* WHAT THE FOLD DOES WITH A CASE'S BRANCHES (res_branches): each continuing branch's item is in a
   later worklist the fold reaches with the same result, each end branch's alternative among the
   result's ends. *)
Lemma res_branch_cover : forall n B wl acc fr a rr r, (forall w, r <> POutside w) ->
  res L R K n B wl acc fr a rr = r ->
  (forall w dd, In (BPost w dd) (res_branches rr) ->
     exists n1 wl1 acc1, In (fr, k_apply K a w) wl1 /\ fold L R K n1 B wl1 acc1 = r) /\
  (forall al, In (BEnd al) (res_branches rr) ->
     In (alt_map (fun w => k_files K (k_apply K a w)) al) (alts_of r)).
Proof.
  intros n B wl acc fr a rr r Hno Hres.
  destruct n as [|n]; [simpl in Hres; subst r; exfalso; exact (Hno _ eq_refl)|].
  assert (Hleaf : forall wl1 ls l al, fold L R K n B wl1 (acc ++ ls) = r -> In l ls ->
            In al (alts_of l) -> In al (alts_of r)).
  { intros wl1 ls l al Hf Hl Hal. exact (proj1 (acc_incl L R K B r n Hno) _ _ Hf l al
                                          (in_or_app _ _ _ (or_intror Hl)) Hal). }
  destruct rr as [w0 d0|rc pdf err w0|rc0 w0|alts|b bs|i j w_h k];
    [simpl in Hres|simpl in Hres|simpl in Hres|simpl in Hres|rewrite res_branches_S in Hres
    |simpl in Hres]; simpl res_branches.
  - destruct (k_cap_ok K a (d0 a)); [|subst r; exfalso; exact (Hno _ eq_refl)].
    split.
    + intros w dd [Heq|[]]. injection Heq as <- <-. exists n, ((fr, k_apply K a w0) :: wl), acc.
      split; [left; reflexivity|exact Hres].
    + intros al [Heq|[]]. discriminate.
  - split; [intros w dd [Heq|[]]; discriminate|].
    intros al [Heq|[]]. injection Heq as <-.
    exact (Hleaf _ _ _ _ Hres (or_introl eq_refl) (or_introl eq_refl)).
  - split; [intros w dd [Heq|[]]; discriminate|].
    intros al [Heq|[]]. injection Heq as <-.
    exact (Hleaf _ _ _ _ Hres (or_introl eq_refl) (or_introl eq_refl)).
  - split.
    + intros w dd Hin. apply in_map_iff in Hin. destruct Hin as [x [Hx _]]. discriminate.
    + intros al Hin. apply in_map_iff in Hin. destruct Hin as [x [Hx Hin]]. injection Hx as ->.
      exact (Hleaf _ _ _ _ Hres (or_introl eq_refl) (in_map _ _ _ Hin)).
  - destruct (br_caps_ok L R K a (b :: bs)); [|subst r; exfalso; exact (Hno _ eq_refl)].
    split.
    + intros w dd Hin. exists n, (br_items L R K fr a (b :: bs) ++ wl), (acc ++ br_leaves L R K a (b :: bs)).
      split; [exact (in_or_app _ _ _ (or_introl (br_items_in L R K fr a (b :: bs) w dd Hin)))|exact Hres].
    + intros al Hin. destruct (br_leaves_in L R K a (b :: bs) al Hin) as [l [Hl Hla]].
      exact (Hleaf _ _ _ _ Hres Hl Hla).
  - split; [intros w dd []|intros al []].
Qed.

(* THE CASE AT A CALL. From a fold state with no frame at c (Inv, γ, a boundary), for every
   decision call x that pdfTeX's run from c reaches and every doutD outcome o of x: the fold is at
   x in a state a' with γ a' x, no frame, a case rr it applies there, and one of rr's branches
   holds o (CallsCovered). *)
Lemma call_case : forall B r, (forall w, r <> POutside w) ->
  forall c x n0 wl acc a, Inv c -> k_gamma K a c -> AtBoundary L R c -> In ([], a) wl ->
    fold L R K n0 B wl acc = r -> Reach R c x -> forall o, doutD L R lg x o ->
    exists a' n' wl' acc' rr, k_gamma K a' x /\ res L R K n' B wl' acc' [] a' rr = r /\
      exists br, In br (res_branches rr) /\ OutHolds O L R K a' br o.
Proof.
  intros B r Hno c x n0 wl acc a Hi Hg Hb Hin Hf Hx o Ho.
  pose proof (doutD_call L R lg _ _ Ho) as Hdx.
  destruct (proj1 (call_trace E O W L R K Inv (adm_step _ _ _ _ _ _ Ha) (adm_height _ _ _ _ _ _ Ha)
                     Hob B r n0 Hno) wl acc [] a c Hin Hi Hg Hb I Hf x Hx Hdx)
    as (n' & wl' & acc' & fr' & a' & Hga' & Hf').
  pose proof (call_no_frames B r n' wl' acc' fr' a' x Hno Hf' Hga' Hdx) as Hfr. subst fr'.
  destruct (Hdec a' x Hga' (or_intror Hdx)) as [_ Hpop].
  destruct (fold_select n' B [] a' wl' acc' r Hno Hpop Hf') as (n'' & u & cs & rr & _ & Hcut & Hlk & Hsel & Hres).
  exists a', n'', wl', acc', rr. split; [exact Hga'|]. split; [exact Hres|].
  exact (Hcc B a' x u cs rr o (inv_reachL c x Hi Hx) Hga' Hdx Hcut Hlk Hsel Ho).
Qed.

(* THE L-RUN LEMMA (version 14): from a fold state with no frame at c, γ a c at a boundary of Inv,
   every pdfTeX_L run from c that ENDS ends as the fold's result says (EndsAs). By induction on the
   jumps: with none, the run ends where R halts (main, pdfTeX's step being a function) or at a call
   with a DHalt outcome, which one end branch of the case there holds (call_case), whose
   alternative is among the result's ends (res_branch_cover); at the first jump, at the call y to
   the return y', one continuing branch of the case at y holds y' in its γ (call_case), its item is
   in a later worklist with the same result (res_branch_cover), y' is in Inv (adm_inv_lower) and a
   boundary (a decision return), and the same fold decides the rest. Neither ObsClosed nor
   same_obs is used. *)
Lemma lmain : forall B r, (forall w, r <> POutside w) ->
  forall n c x, LPath L R lg n c x -> forall code st, LEnds L R lg x code st ->
  forall n0 wl acc a, Inv c -> k_gamma K a c -> AtBoundary L R c -> In ([], a) wl ->
    fold L R K n0 B wl acc = r ->
    EndsAs L R K r code (ob_pdf O st) (ob_err O st) (ob_files O st).
Proof.
  intros B r Hno n c x H.
  induction H as [c x Hr|n c y y' x Hr Ht Hp IH]; intros code st He n0 wl acc a Hi Hg Hb Hin Hf.
  - destruct He as [Hh|[_ Hd]].
    + destruct (proj1 (main E O W L R K Inv (adm_step _ _ _ _ _ _ Ha) (adm_height _ _ _ _ _ _ Ha)
                         Hob B r n0 Hno) _ _ [] a c Hin Hi Hg Hb I Hf)
        as (rc & st' & Hh' & He').
      pose proof (reach_hb R _ _ _ _ Hr Hh) as Hh0.
      destruct (halts_functional R _ _ _ _ _ _ _ _ _ Hh0 Hh') as [<- <-]. exact He'.
    + destruct (call_case B r Hno c x n0 wl acc a Hi Hg Hb Hin Hf Hr _ Hd)
        as (a' & n' & wl' & acc' & rr & _ & Hres & br & Hbr & Hout).
      destruct br as [w dd|al]; [destruct Hout|].
      exists (alt_map (fun w => k_files K (k_apply K a' w)) al). split; [|exact Hout].
      exact (proj2 (res_branch_cover n' B wl' acc' [] a' rr r Hno Hres) al Hbr).
  - destruct (call_case B r Hno c y n0 wl acc a Hi Hg Hb Hin Hf Hr _ Ht)
      as (a' & n' & wl' & acc' & rr & Hga' & Hres & br & Hbr & Hout).
    destruct br as [w dd|al]; [|destruct Hout].
    destruct (proj1 (res_branch_cover n' B wl' acc' [] a' rr r Hno Hres) w dd Hbr)
      as (n1 & wl1 & acc1 & Hin1 & Hf1).
    assert (Hiy : Inv y) by exact (inv_reachL c y Hi Hr).
    assert (Hiy' : Inv y')
      by exact (adm_inv_lower _ _ _ _ _ _ Ha y y' (adm_inv_upper _ _ _ _ _ _ Ha y Hiy) Ht).
    exact (IH code st He n1 wl1 acc1 (k_apply K a' w) Hiy' Hout (dret_boundary L R lg _ _ Ht)
              Hin1 Hf1).
Qed.

(* ONE pdfTeX_L PASS is exact where the kernel ends it: from every file system its abstract files
   allow, every pdfTeX_L run of the pass that ends ends as the kernel's pass result says. Used:
   a0_sound (the body start c0 and γ there), DecAfterBody (no decision call before c0 on pdfTeX's
   run, so every jump and every ending call is at or after it: lpath_reroot), and lmain from c0. *)
Lemma lpass_exact : forall d cfg B f fs po, k_parse K d = Some (cfg, B) ->
  (forall w, kpass L R K cfg B f <> POutside w) -> k_gamma_files K f fs ->
  LPass O W L R lg d fs po ->
  exists rc pdf err fs', po = PO rc pdf err fs' /\
    EndsAs L R K (kpass L R K cfg B f) rc pdf err fs'.
Proof.
  intros d cfg B f fs po Hp Hno Hgf (c_e & rc & st & Hl & He & ->).
  exists rc, (ob_pdf O st), (ob_err O st), (ob_files O st). split; [reflexivity|].
  destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|exfalso; apply (Hno WPreamble); unfold kpass; rewrite Ha0; reflexivity].
  assert (Hk : kpass L R K cfg B f = fold L R K (k_fuel K) B [([], a)] [])
    by (unfold kpass; rewrite Ha0; reflexivity).
  rewrite Hk in Hno |- *.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hp Hgf Ha0) as [c0 [Hu [Hb0 [_ Hg0]]]].
  pose proof (Hdab d cfg B f fs a c0 Hp Hgf Ha0 Hu) as Hu'.
  destruct (lreach_lpath L R lg _ _ Hl) as [n Hpath].
  pose proof (lpath_reroot L R lg _ _ _ _ Hpath c0 rc st He Hu') as Hpath0.
  assert (Hi0 : Inv c0)
    by exact (inv_reachL _ _ (adm_start _ _ _ _ _ _ Ha d fs) (until_reach R _ _ _ _ Hu)).
  exact (lmain B _ Hno n c0 c_e Hpath0 rc st He (k_fuel K) [([], a)] [] a Hi0 Hg0 Hb0
           (in_eq _ _) eq_refl).
Qed.

(* THE L-LOOP: where the kernel's loop from abstract files f, at the protocol's pass k, decides
   (v, e), every pdfTeX_L protocol run from files f allows, from pass k on, has the outcome
   (v, e) (version 13's proof over version 14's lpass_exact). *)
Lemma lloop_sound : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall k fs v' e', LoopRel (LPass O W L R lg d) k fs v' e' ->
  forall f v e, k_gamma_files K f fs -> (k < max_passes)%nat ->
    loop_dec (kpass L R K cfg B) (max_passes - k) f = DDecided v e -> v' = v /\ e' = e.
Proof.
  intros d cfg B Hparse k fs v' e' H.
  induction H as [k s rc pdf err s' Hp Hrc Hk | k s rc pdf err s' v1 e1 Hp Hrc Hk Hl IH
                 | k s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; intros f v e Hgf Hlt Hd;
    unfold max_passes in *; replace (3 - k)%nat with (S (2 - k)) in Hd by lia;
    rewrite loop_dec_S in Hd;
    destruct (over_alts_decided _ _ _ _ _ Hd) as [Hno Hall];
    destruct (lpass_exact d cfg B f s _ Hparse Hno Hgf Hp)
      as (rc1 & pdf1 & err1 & fs1 & Heq & al & Hin & Hal);
    injection Heq as <- <- <- <-; specialize (Hall al Hin); unfold cont in Hall.
  - replace (2 - k)%nat with 0%nat in Hall by lia.
    destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal.
    + destruct Hal as (<- & <- & <- & _).
      apply Z.eqb_neq in Hrc. rewrite Hrc in Hall. cbv beta iota in Hall.
      injection Hall as <- <-. auto.
    + destruct Hal as (Hz & _). apply Z.eqb_neq in Hrc. rewrite Hrc in Hz. subst rc0.
      discriminate Hall.
  - replace (2 - k)%nat with (S (1 - k)) in Hall by lia.
    replace (3 - S k)%nat with (S (1 - k)) in IH by lia.
    apply Z.eqb_neq in Hrc.
    destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal.
    + destruct Hal as (<- & _ & _ & Hg1). rewrite Hrc in Hall.
      exact (IH f1 v e Hg1 ltac:(lia) Hall).
    + destruct Hal as (Hz & Hg1). rewrite Hrc in Hz. subst rc0.
      exact (IH f1 v e Hg1 ltac:(lia) Hall).
  - assert (Hc : exists f1, k_gamma_files K f1 s' /\
              over_alts (kpass L R K cfg B f1) graded_k = DDecided v e).
    { destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal.
      - destruct Hal as (<- & _ & _ & Hg1). exists f1. split; [exact Hg1|exact Hall].
      - destruct Hal as (Hz & Hg1). simpl in Hz. subst rc0. exists f1. split; [exact Hg1|exact Hall]. }
    destruct Hc as [f1 [Hg1 Hc]].
    destruct (over_alts_decided _ _ _ _ _ Hc) as [Hno1 Hall1].
    destruct (lpass_exact d cfg B f1 s' _ Hparse Hno1 Hg1 Hp2)
      as (rc3 & pdf3 & err3 & fs3 & Heq3 & al2 & Hin2 & Hal2).
    injection Heq3 as <- <- <- <-. specialize (Hall1 al2 Hin2).
    destruct al2 as [rc4 pdf4 err4 f4|rc0 f4]; simpl in Hall1; [|discriminate Hall1].
    simpl in Hal2. destruct Hal2 as (<- & <- & <- & _). injection Hall1 as <- <-. auto.
Qed.

(* VERSION 18 (review 17, R17C-1 = R17K-1 = R17P-5 LOW; brief §3): A KERNEL THAT DECIDES d FOLLOWS
   EVERY pdfTeX_L PROTOCOL RUN of d, not pdfTeX's own alone: at the loop's pass k of such a run, from
   files fs, it is in an abstract file state f that describes fs, with its loop from there its loop
   from the start (kernel_loop's form over pdfTeX_L passes, through lpass_exact). *)
Lemma lkernel_loop : forall d cfg B, k_parse K d = Some (cfg, B) ->
  is_outside (decide L R K cfg B) = false ->
  forall k fs, LLoopPass O W L R lg d k fs ->
    exists f, k_gamma_files K f fs /\ (k < max_passes)%nat /\
              loop_dec (kpass L R K cfg B) (max_passes - k) f =
              loop_dec (kpass L R K cfg B) max_passes (k_init_files K cfg).
Proof.
  intros d cfg B Hparse Hout k fs H.
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hd0).
  induction H as [|k fs rc pdf err fs' H IH Hpass Hrc Hk].
  - exists (k_init_files K cfg). split; [exact (ob_init _ _ _ _ _ _ Hob d cfg B Hparse)|].
    split; [unfold max_passes; lia|reflexivity].
  - destruct IH as [f [Hgf [Hlt Hret]]].
    rewrite Hd0 in Hret |- *. unfold max_passes in *.
    replace (3 - k)%nat with (S (2 - k)) in Hret by lia.
    rewrite loop_dec_S in Hret.
    destruct (over_alts_decided _ _ _ _ _ Hret) as [Hno Hall].
    destruct (lpass_exact d cfg B f fs _ Hparse Hno Hgf Hpass)
      as (rc1 & pdf1 & err1 & fs1 & Heq & al & Hin & Hal).
    injection Heq as <- <- <- <-.
    specialize (Hall al Hin).
    assert (Hz : (rc =? 0)%Z = false) by (apply Z.eqb_neq; exact Hrc).
    replace (2 - k)%nat with (S (1 - k)) in Hall by lia.
    replace (3 - S k)%nat with (S (1 - k)) by lia.
    destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal; unfold cont in Hall.
    + destruct Hal as (<- & _ & _ & Hg1). rewrite Hz in Hall. cbv beta iota in Hall.
      exists f1. split; [exact Hg1|]. split; [lia|exact Hall].
    + destruct Hal as (Hz' & Hg1). rewrite Hz in Hz'. subst rc0. cbv beta iota in Hall.
      exists f1. split; [exact Hg1|]. split; [lia|exact Hall].
Qed.

(* ... so every pass of every pdfTeX_L protocol run of d, in its role (the loop's pass k, or the
   confirming pass after one with rc 0), is a pass of the kernel's (KPass): there it has an
   abstract file state that describes the pass's files and a start state, since its pass from
   there is not Outside. *)
Lemma lkpass_of_lruns : forall d, is_outside (decide_doc L R K d) = false ->
  forall ro fs, LRunsAs O W L R lg d ro fs -> KPass L R K d fs.
Proof.
  intros d Hout ro fs Hr. unfold decide_doc in Hout.
  destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  assert (Hk : forall f, k_gamma_files K f fs -> (forall w, kpass L R K cfg B f <> POutside w) ->
                 KPass L R K d fs).
  { intros f Hg Hno. destruct (k_a0 K cfg f) as [a|] eqn:Ha0.
    - exists cfg, B, f, a. split; [exact Hp|]. split; [exact Hg|exact Ha0].
    - exfalso. apply (Hno WPreamble). unfold kpass. rewrite Ha0. reflexivity. }
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hd0).
  destruct ro as [k|]; simpl in Hr.
  - destruct (lkernel_loop d cfg B Hp Hout k fs Hr) as [f [Hgf [Hlt Hret]]].
    rewrite Hd0 in Hret. unfold max_passes in *.
    replace (3 - k)%nat with (S (2 - k)) in Hret by lia.
    rewrite loop_dec_S in Hret. destruct (over_alts_decided _ _ _ _ _ Hret) as [Hno _].
    exact (Hk f Hgf Hno).
  - destruct Hr as (k & fs0 & pdf & err & Hlp & Hpass).
    destruct (lkernel_loop d cfg B Hp Hout k fs0 Hlp) as [f0 [Hgf0 [Hlt Hret]]].
    rewrite Hd0 in Hret. unfold max_passes in *.
    replace (3 - k)%nat with (S (2 - k)) in Hret by lia.
    rewrite loop_dec_S in Hret. destruct (over_alts_decided _ _ _ _ _ Hret) as [Hno0 Hall].
    destruct (lpass_exact d cfg B f0 fs0 _ Hp Hno0 Hgf0 Hpass)
      as (rc1 & pdf1 & err1 & fs1 & Heq & al & Hin & Hal).
    injection Heq as <- <- <- <-. specialize (Hall al Hin).
    (* the confirming pass, from the files of the end the run's outcome lies in *)
    assert (Hconf : exists f1, k_gamma_files K f1 fs /\
              over_alts (kpass L R K cfg B f1) graded_k = DDecided v e).
    { destruct al as [rc' pdf' err' f1|rc0 f1]; simpl in Hal; unfold cont in Hall.
      - destruct Hal as (<- & _ & _ & Hg1). exists f1. split; [exact Hg1|exact Hall].
      - destruct Hal as (Hz & Hg1). subst rc0. exists f1. split; [exact Hg1|exact Hall]. }
    destruct Hconf as [f1 [Hg1 Hc1]].
    destruct (over_alts_decided _ _ _ _ _ Hc1) as [Hno1 _].
    exact (Hk f1 Hg1 Hno1).
Qed.

End PassMeaning.

(* EVERY DECISION CALL A PASS REACHES IS A FOLD STATE OF EVERY KERNEL RUN (version 14; version 13's
   form at decision returns is dec_fold_state13). For a kernel that meets the Obligations,
   dec_segments_stmt and DecAfterBody, whose pass from abstract files f ends with r, from every file
   system f allows: at every decision call c that pdfTeX's run of the pass reaches, the fold's first
   item is (no frame, a') with γ a' c, and its value from there is r. *)
Theorem dec_fold_state : forall E O W L R (K : Kernel L R), Obligations E O W L R K ->
  dec_segments_stmt L R K -> DecAfterBody W L R K ->
  forall d cfg B f fs r, k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = r ->
    (forall w, r <> POutside w) -> k_gamma_files K f fs ->
    forall c, Reach R (start R (pass_io W d fs)) c -> DecCall R c ->
      exists n' wl' acc' a', k_gamma K a' c /\ fold L R K n' B (([], a') :: wl') acc' = r.
Proof.
  intros E O W L R K Hob Hdec Hdab d cfg B f fs r Hp Hk Hno Hgf c Hc Hd.
  unfold kpass in Hk. destruct (k_a0 K cfg f) as [a|] eqn:Ha0;
    [|subst r; exfalso; exact (Hno _ eq_refl)].
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hp Hgf Ha0) as [c0 [Hu [Hb [_ Hg]]]].
  pose proof (Hdab d cfg B f fs a c0 Hp Hgf Ha0 Hu) as Hu'.
  destruct (until_before R _ _ _ _ Hu' c Hc) as [H0|Hn]; [|contradiction].
  set (x0 := pass_io W d fs).
  destruct (proj1 (call_trace E O W L R K (Reach R (start R x0)) (reach_snoc R (start R x0))
                     (fun c c1 => ob_lev _ _ _ _ _ _ Hob x0 c c1) Hob B r (k_fuel K) Hno)
              [([], a)] [] [] a c0 (in_eq _ _) (until_reach R _ _ _ _ Hu) Hg Hb I Hk c H0 Hd)
    as (n' & wl' & acc' & fr' & a' & Hga' & Hf').
  pose proof (call_no_frames L R K Hdec B r n' wl' acc' fr' a' c Hno Hf' Hga' Hd) as Hfr.
  subst fr'.
  exists n', wl', acc', a'. split; [exact Hga'|exact Hf'].
Qed.

(* pdfTeX's own pass is a pdfTeX_L pass, and pdfTeX's own protocol a pdfTeX_L protocol run. *)
Lemma pass_lpass : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d fs po, Pass E O W d fs po -> LPass O W L R lg d fs po.
Proof.
  intros E O W L R lg Hai d fs po (fuel & code & st & Hj & ->).
  destruct (Hai (pass_io W d fs)) as [_ [Hh _]].
  destruct (hb_reach R _ _ _ _ _ (proj1 (Hh code st) (ex_intro _ fuel Hj))) as [x [Hx Hx']].
  exists x, code, st. split; [exact (reach_lreach L R lg _ _ Hx)|]. split; [left; exact Hx'|reflexivity].
Qed.

Theorem protocol_lprotocol : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d v e, Protocol E O W d v e -> LProtocol O W L R lg d v e.
Proof.
  intros E O W L R lg Hai d v e H. exact (looprel_mono _ _ _ (pass_lpass E O W L R lg Hai d) _ _ _ _ H).
Qed.

(* A pass the pdfTeX_L protocol runs, and the protocol from it: the protocol from the start. *)
Lemma llooppass_lift : forall O W L R lg d k fs v e, LLoopPass O W L R lg d k fs ->
  LoopRel (LPass O W L R lg d) k fs v e -> LProtocol O W L R lg d v e.
Proof.
  intros O W L R lg d k fs v e H. induction H as [|k fs rc pdf err fs' _ IH Hp Hrc Hk]; intros Hl.
  - exact Hl.
  - apply IH. eapply lr_retry; [exact Hp|exact Hrc|exact Hk|exact Hl].
Qed.

(* A pass in role ro the pdfTeX_L protocol runs, ending with po, graded on from po by LoopRel's
   continuation in that role: a pdfTeX_L protocol run. *)
Lemma lpass_graded : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d ro fs rc st v e, LRunsAs O W L R lg d ro fs ->
    LPass O W L R lg d fs (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)) ->
    match ro with
    | RLoop k => LoopAfter (Pass E O W d) k (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)) v e
    | RConfirm => v = verdict_of rc (ob_pdf O st) /\ e = ob_err O st
    end -> LProtocol O W L R lg d v e.
Proof.
  intros E O W L R lg Hai d ro fs rc st v e Hruns Hp Hg.
  destruct ro as [k|]; simpl in Hruns.
  - apply (llooppass_lift O W L R lg d k fs v e Hruns).
    apply (proj2 (looprel_after _ _ _ _ _ _)). exists (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)).
    split; [exact Hp|exact (loopafter_mono _ _ _ (pass_lpass E O W L R lg Hai d) _ _ _ _ Hg)].
  - destruct Hruns as (k & fs0 & pdf & err & Hlp & Hp0). destruct Hg as [-> ->].
    apply (llooppass_lift O W L R lg d k fs0 _ _ Hlp). eapply lr_confirm; [exact Hp0|exact Hp].
Qed.

(* A configuration a pdfTeX_L run of a pass in role ro reaches, graded in that role, grades a
   pdfTeX_L protocol run: the run to c, pdfTeX's own continuation from c, and the protocol's
   pdfTeX passes after it (which are pdfTeX_L passes, pass_lpass). *)
Theorem graded_lprotocol : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d ro fs c v e, LRunsAs O W L R lg d ro fs ->
    LReach L R lg (start R (pass_io W d fs)) c -> GradedIn E O W R d ro c v e ->
    LProtocol O W L R lg d v e.
Proof.
  intros E O W L R lg Hai d ro fs c v e Hruns Hl (rc & st & Hh & Hg).
  destruct (hb_reach R _ _ _ _ _ Hh) as [x [Hx Hx']].
  apply (lpass_graded E O W L R lg Hai d ro fs rc st v e Hruns); [|exact Hg].
  exists x, rc, st. split; [eapply rt_trans; [exact Hl|exact (reach_lreach L R lg _ _ Hx)]|].
  split; [left; exact Hx'|reflexivity].
Qed.

(* Version 14: AN OUTCOME OF A REACHED CALL, graded in role ro, grades a pdfTeX_L protocol run: a
   return (pdfTeX's own, reached by R's steps, or a doutD one, by the jump) through
   graded_lprotocol; a halt (pdfTeX's own, where R halts, or a doutD one, which ends the pass at
   the call: LEnds) through the pass ending there. *)
Theorem graded_out_lprotocol : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d ro fs c o v e, LRunsAs O W L R lg d ro fs ->
    LReach L R lg (start R (pass_io W d fs)) c -> COut L R lg c o ->
    GradedOut E O W R d ro o v e -> LProtocol O W L R lg d v e.
Proof.
  intros E O W L R lg Hai d ro fs c o v e Hruns Hl Hc Hg.
  destruct o as [c'|rc st].
  - apply (graded_lprotocol E O W L R lg Hai d ro fs c' v e Hruns); [|exact Hg].
    eapply rt_trans; [exact Hl|].
    destruct Hc as [(k & _ & Hu)|Hd].
    + exact (reach_lreach L R lg _ _ (until_reach R _ _ _ _ Hu)).
    + exact (jump_lreach L R lg _ _ Hd).
  - apply (lpass_graded E O W L R lg Hai d ro fs rc st v e Hruns); [|exact Hg].
    destruct Hc as [(k & _ & Hh)|Hd].
    + destruct (hb_reach R _ _ _ _ _ Hh) as [x [Hx Hx']].
      exists x, rc, st. split; [eapply rt_trans; [exact Hl|exact (reach_lreach L R lg _ _ Hx)]|].
      split; [left; exact Hx'|reflexivity].
    + exists c, rc, st. split; [exact Hl|].
      split; [right; split; [exact (doutD_ncall L R lg _ _ Hd)|exact Hd]|reflexivity].
Qed.

(* Version 16 (brief §1 (b)): CapErr (AI0c.v §1) decided on the toys by the message's length: no
   first error holds it, and a capacity's message line is at least 39 bytes long (cap_text's 30, a
   name's 9 or more and its "="; cap_room_text's 5 and cap_room_suffix's 34; nl_subst keeps the
   length), while every toy's message is one byte. Version 16, part 2 (review 16, R16S-2, R16S-4):
   the prefix is free and the fixed bytes are compared after nl_subst, so the bound is 39, not 41. *)
Lemma caperro_none : ~ CapErrO None.
Proof. intros []. Qed.

Lemma nl_subst_length : forall nl m, length (nl_subst nl m) = length m.
Proof. intros [c|] m; [apply map_length|reflexivity]. Qed.

Lemma caperr_length : forall e, CapErr e -> (39 <= length (er_msg e))%nat.
Proof.
  intros e (nl & pre & [(nm & rest & Hin & H)|(mid & H)]); rewrite H; rewrite !app_length.
  - rewrite nl_subst_length, !app_length. unfold cap_names in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; cbn; lia.
  - rewrite !nl_subst_length. cbn. lia.
Qed.

Lemma caperro_short : forall m ctx l, (length m < 39)%nat -> ~ CapErrO (Some (mkErr m ctx l)).
Proof. intros m ctx l Hl H. pose proof (caperr_length _ H) as H'. cbn in H'. lia. Qed.

(* Version 16, part 2 (review 16, R16S-1 HIGH); version 17 (review 16, R16K-1): NoCapOut (AI0c.v
   §10c) reads the split pass alone. In the CONFIRMING role the graded first error is the split
   pass's, so NoCapOut implies part 1's conjunct there (nocap_graded_confirm); in a loop role it does
   not, the graded first error being a later pass's, which NoCapOut no longer reads (version 16's
   nocap_graded, over every role, was that over-wide exclusion; Sentinels.v §O (e)). Under an
   Observation no halting state of which holds a CapErr first error, every outcome is NoCapOut. *)
Theorem nocap_graded_confirm : forall E O W R d o v e, NoCapOut O R o ->
  GradedOut E O W R d RConfirm o v e -> ~ CapErrO e.
Proof.
  intros E O W R d o v e Hn G. destruct o as [c'|rc st]; cbn in G.
  - destruct G as (rc & st & Hh & _ & ->).
    apply (Hn (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st))). exists rc, st. auto.
  - destruct G as [_ ->]. apply (Hn (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st))). reflexivity.
Qed.

Theorem nocap_of_obs : forall O R, (forall st, ~ CapErrO (ob_err O st)) ->
  forall o, NoCapOut O R o.
Proof.
  intros O R Hobs o po Hs. destruct o as [c'|rc st]; cbn in Hs.
  - destruct Hs as (rc & st & _ & ->). exact (Hobs st).
  - subst po. exact (Hobs st).
Qed.

(* A DecisionSplit is two pdfTeX_L protocol runs with different outcomes. *)
Theorem split_runs : forall E O W L R lg, ai7_agrees_stmt E R ->
  forall d, DecisionSplit E O W L R lg d ->
  exists v e v' e', LProtocol O W L R lg d v e /\ LProtocol O W L R lg d v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros E O W L R lg Hai d (ro & fs & c & o & o' & Hruns & Hl & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & _).
  exists v, e, v', e'.
  split; [exact (graded_out_lprotocol E O W L R lg Hai d ro fs c o v e Hruns Hl Hc G1)|].
  split; [exact (graded_out_lprotocol E O W L R lg Hai d ro fs c o' v' e' Hruns Hl Hc' G2)|exact Hne].
Qed.

(* The graded outcome of one outcome is one (verdict, cause). *)
Theorem graded_out_functional : forall E O W R, fuel_monotone_stmt E ->
  forall d ro o v e v' e', GradedOut E O W R d ro o v e -> GradedOut E O W R d ro o v' e' ->
    v = v' /\ e = e'.
Proof.
  intros E O W R Hm d ro [c|rc st] v e v' e' G1 G2; simpl in G1, G2.
  - exact (graded_functional E O W R Hm d ro c v e v' e' G1 G2).
  - destruct ro as [k|].
    + exact (loopafter_functional _ (pass_functional E O W Hm d) _ _ _ _ _ _ G1 G2).
    + destruct G1 as [-> ->]. destruct G2 as [-> ->]. auto.
Qed.

Section Meaning.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

(* THE PASS MEANING THEOREM (version 14; brief §0, §2). A treatment that decides d gives the
   graded outcome of EVERY pdfTeX_L run of d's protocol: any legal decision at every decision
   call, whether its span returns or halts, on every pass, with LoopRel's continuation; the
   protocol has such a run (pdfTeX's own), and all of them have ONE (verdict, cause). Used: the
   Obligations, dec_segments_stmt, DecAfterBody and CallsCovered (the Treatment's), the admissible
   (Inv, same_obs)'s fields for Inv, and nothing else; no Obligation was added. For any legality
   lg. *)
Theorem pass_meaning : forall (K : Kernel L R) d,
  ObsAdmissible W L R lg Inv same_obs -> Treatment E O W L R lg Inv same_obs K ->
  pass_meaning_stmt O W L R lg K d.
Proof.
  intros K d Ha (Hob & Hdr & _ & _ & _ & _ & Hdab & Hcc) Hout.
  unfold decide_doc in *. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hd).
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  assert (Hall : forall v' e', LProtocol O W L R lg d v' e' -> v' = v /\ e' = e).
  { intros v' e' Hl.
    exact (lloop_sound E O W L R lg Inv same_obs K Hob (dr_dec _ _ _ _ Hdr) Hdab Ha Hcc
             d cfg B Hp 0 _ v' e' Hl _ v e Hinit ltac:(unfold max_passes; lia) Hd). }
  split; [|split].
  - exists v, e. apply (protocol_lprotocol E O W L R lg (ob_ai7 _ _ _ _ _ _ Hob)).
    exact (retry_uniform E O W L R K Hob d cfg B Hp 3 0 _ v e eq_refl ltac:(lia) Hd _ Hinit).
  - intros v' e' Hl. destruct (Hall v' e' Hl) as [-> ->].
    unfold decide, protocol_loop, retry. rewrite Hd. simpl.
    destruct v as [|rc pdf]; simpl; auto.
  - intros v1 e1 v2 e2 H1 H2. destruct (Hall _ _ H1) as [-> ->]. destruct (Hall _ _ H2) as [-> ->]. auto.
Qed.

(* So a PASS member's verdict is the graded outcome of every legal layout that has an outcome (dout (b)'s
   absurd layouts and (g)'s capacity-exceeding ones aside; version 23: review 22, R22P-2). *)
Theorem ai0c_pass_meaning : forall battery members,
  ai0c_pass_stmt E O W L R lg Inv same_obs battery members ->
  exists K : Kernel L R, Treatment E O W L R lg Inv same_obs K /\
    Forall (fun d => is_outside (decide_doc L R K d) = false /\ pass_meaning_stmt O W L R lg K d)
      members.
Proof.
  intros battery members [Ha [K [HT [_ Hm]]]]. exists K. split; [exact HT|].
  eapply Forall_impl; [|exact Hm]. intros d [_ [_ Hd]]. split; [exact Hd|].
  exact (pass_meaning K d Ha HT).
Qed.

(* WHAT A DECISION SPLIT DOES TO A VERDICT: every treatment is Outside on a d whose graded outcome
   depends on a layout decision at a call, its span returning or halting. Proof: the split is two
   pdfTeX_L protocol runs with different outcomes (split_runs), which pass_meaning forbids for a d
   some treatment decides. No Obligation was added. *)
Theorem kill_of_decision_split : forall d,
  ObsAdmissible W L R lg Inv same_obs -> DecisionSplit E O W L R lg d ->
  forall K : Kernel L R, Treatment E O W L R lg Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha Hs K HT.
  destruct (is_outside (decide_doc L R K d)) eqn:Hout; [reflexivity|exfalso].
  destruct (split_runs E O W L R lg (ob_ai7 _ _ _ _ _ _ (proj1 HT)) d Hs)
    as (v & e & v' & e' & H1 & H2 & Hne).
  destruct (pass_meaning K d Ha HT Hout) as [_ [_ Hu]].
  exact (Hne (Hu _ _ _ _ H1 H2)).
Qed.

(* The KILL's last conjunct is a theorem of the others. *)
Theorem kill_iff_decision_split : forall d,
  ai0c_kill_stmt E O W L R lg Inv same_obs d <->
  ObsAdmissible W L R lg Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplit E O W L R lg d.
Proof.
  intros d. split.
  - intros (Ha & HK0 & Hs & _). auto.
  - intros (Ha & HK0 & Hs). split; [exact Ha|]. split; [exact HK0|]. split; [exact Hs|].
    exact (kill_of_decision_split d Ha Hs).
Qed.

Theorem decision_split_of_v : forall d, DecisionSplitV E O W L R lg d -> DecisionSplit E O W L R lg d.
Proof.
  intros d (ro & fs & c & o & o' & Hruns & Hl & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
  exists ro, fs, c, o, o'. split; [exact Hruns|]. split; [exact Hl|]. split; [exact Hc|].
  split; [exact Hc'|].
  exists v, e, v', e'. split; [exact G1|]. split; [exact G2|].
  split; [intros [Hv _]; exact (Hne Hv)|]. split; [exact Hk|exact Hk'].
Qed.

Theorem kill_v_iff_decision_split : forall d,
  ai0c_kill_v_stmt E O W L R lg Inv same_obs d <->
  ObsAdmissible W L R lg Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplitV E O W L R lg d.
Proof.
  intros d. split.
  - intros (Ha & HK0 & Hs & _). auto.
  - intros (Ha & HK0 & Hs). split; [exact Ha|]. split; [exact HK0|]. split; [exact Hs|].
    exact (kill_of_decision_split d Ha (decision_split_of_v d Hs)).
Qed.

Theorem kill_v_killL : forall d,
  ai0c_kill_v_stmt E O W L R lg Inv same_obs d -> ai0c_kill_stmt E O W L R lg Inv same_obs d.
Proof.
  intros d (Ha & HK0 & Hs & Hall). split; [exact Ha|]. split; [exact HK0|].
  split; [exact (decision_split_of_v d Hs)|exact Hall].
Qed.

(* PASS and KILL under ONE (Inv, same_obs) and one lg are exclusive. *)
Theorem pass_kill_exclusiveL : forall battery members d,
  ai0c_pass_stmt E O W L R lg Inv same_obs battery members -> In d members ->
  ~ ai0c_kill_stmt E O W L R lg Inv same_obs d.
Proof.
  intros battery members d [_ [K [HT [_ Hm]]]] Hin [_ [_ [_ Hall]]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [_ H1]]. rewrite (Hall K HT) in H1.
  discriminate.
Qed.

(* A KILL needs a decision call with two outcomes (version 14; version 13's kill_needs_twinD asked
   for a twinD other than equality): where every call has one outcome, no DecisionSplit holds, the
   two graded outcomes of one outcome agreeing. Version 13's kill_never_under_eqL is not restated:
   under version 14 same_obs := eq does not exclude a KILL, since a split between a return and a
   halt of one call needs no twin pair (NOTE.md §1.7). *)
Theorem kill_needs_two_outcomes : forall d,
  (forall c o o', COut L R lg c o -> COut L R lg c o' -> o = o') ->
  ~ ai0c_kill_stmt E O W L R lg Inv same_obs d.
Proof.
  intros d Hu (_ & [K0 [Hob _]] & (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & _) & _).
  pose proof (Hu c o o' Hc Hc') as <-.
  destruct (graded_out_functional E O W R (ob_fuel _ _ _ _ _ _ Hob) d ro o v e v' e' G1 G2) as [-> ->].
  apply Hne. auto.
Qed.

(* A KILL and a PASS member are about documents the model gives a verdict. *)
Theorem kill_has_verdictL : forall d,
  ai0c_kill_stmt E O W L R lg Inv same_obs d -> exists v e, Protocol E O W d v e.
Proof.
  intros d [_ [[K0 [Hob [_ [_ Ho]]]] _]].
  destruct (decider_exact E O W L R K0 Hob d Ho) as [HR HN].
  destruct (decide_doc L R K0 d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

Theorem pass_member_has_verdictL : forall battery members,
  ai0c_pass_stmt E O W L R lg Inv same_obs battery members ->
  Forall (fun d => exists v e, Protocol E O W d v e) members.
Proof.
  intros battery members [_ [K [[Hob _] [_ Hm]]]].
  apply Forall_forall. intros d Hin. rewrite Forall_forall in Hm.
  destruct (Hm d Hin) as [_ [_ Ho]].
  destruct (decider_exact E O W L R K Hob d Ho) as [HR HN].
  destruct (decide_doc L R K d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

(* What part (3)'s grading can still use (version 14, part 2a's sentinel tools): a decided d has no
   DecisionSplit, a split d is listed by no PASS, and a PASS member is a KILL under no (Inv,
   same_obs) of the same legality. *)
Theorem no_split_of_decided : forall (K : Kernel L R) d,
  ObsAdmissible W L R lg Inv same_obs -> Treatment E O W L R lg Inv same_obs K ->
  is_outside (decide_doc L R K d) = false -> ~ DecisionSplit E O W L R lg d.
Proof.
  intros K d Ha HT Hd Hs. rewrite (kill_of_decision_split d Ha Hs K HT) in Hd. discriminate.
Qed.

Theorem no_pass_of_split : forall battery members d, In d members ->
  DecisionSplit E O W L R lg d -> ~ ai0c_pass_stmt E O W L R lg Inv same_obs battery members.
Proof.
  intros battery members d Hin Hs [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [_ Hd]].
  exact (no_split_of_decided K d Ha HT Hd Hs).
Qed.

(* VERSION 18 (review 17, R17C-1 = R17K-1 = R17P-5 LOW; brief §3): a treatment that decides d runs
   every pass of every pdfTeX_L protocol run of d (LRunsAs: any legal decision at every call, on every
   pass, the confirming one included), since its loop follows each (lkpass_of_lruns). pdfTeX's own
   protocol's passes are among them (pass_lpass). *)
Theorem kpass_of_lruns : forall (K : Kernel L R) d,
  ObsAdmissible W L R lg Inv same_obs -> Treatment E O W L R lg Inv same_obs K ->
  is_outside (decide_doc L R K d) = false ->
  forall ro fs, LRunsAs O W L R lg d ro fs -> KPass L R K d fs.
Proof.
  intros K d Ha (Hob & Hdr & _ & _ & _ & _ & Hdab & Hcc) Hout.
  exact (lkpass_of_lruns E O W L R lg Inv same_obs K Hob (dr_dec _ _ _ _ Hdr) Hdab Ha Hcc d Hout).
Qed.

(* VERSION 17 (review 16, R16P-1 MEDIUM; brief §2 (b), option 2): A dstuck CALL REFUSES THE PASS.
   VERSION 18 (review 17, R17C-1 = R17K-1 = R17P-5 LOW; brief §3): ON EVERY PASS OF EVERY pdfTeX_L
   PROTOCOL RUN of a member, not its first pass alone: that pass is a pass of the treatment's
   (kpass_of_lruns), so a call a pdfTeX_L run of it reaches where a legal layout that is not absurd
   has no outcome (dstuck, AI0c.v §3) breaks LTwinsHalt there: no PASS lists the document. The first
   pass is the case ro = RLoop 0, fs = the document's own files (llp_first). A KPass file system that
   no protocol run reaches is not covered: LTwinsHalt refuses a dstuck call there for the kernel
   whose pass it is, but no statement over every kernel can. Sentinels.v §R: a dstuck call reached
   only on the confirming pass (dsl_no_pass) and one reached only through a doutD jump
   (dsj_no_pass). No Obligation was added. *)
Theorem no_pass_of_dstuck : forall battery members d ro fs c, In d members ->
  LRunsAs O W L R lg d ro fs -> LReach L R lg (start R (pass_io W d fs)) c -> dstuck R lg c ->
  ~ ai0c_pass_stmt E O W L R lg Inv same_obs battery members.
Proof.
  intros battery members d ro fs c Hin Hr Hl Hd [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [Ht Ho]].
  exact (proj2 (Ht fs (kpass_of_lruns K d Ha HT Ho ro fs Hr) c Hl) Hd).
Qed.

End Meaning.

(* A PASS member at one legality and pair is a KILL at no pair of that legality. *)
Theorem pass_excludes_kill : forall E O W L R lg Inv same_obs Inv' same_obs' battery members d,
  ai0c_pass_stmt E O W L R lg Inv same_obs battery members -> In d members ->
  ~ ai0c_kill_stmt E O W L R lg Inv' same_obs' d.
Proof.
  intros E O W L R lg Inv same_obs Inv' same_obs' battery members d Hp Hin (_ & _ & Hs & _).
  exact (no_pass_of_split E O W L R lg Inv same_obs battery members d Hin Hs Hp).
Qed.

(* The two instances of the legality parameter (brief §2): the headline theorems at LegalAll and
   at LegalChosen. *)
Theorem pass_meaning_all : forall E O W L R Inv same_obs (K : Kernel L R) d,
  ObsAdmissible W L R LegalAll Inv same_obs -> Treatment E O W L R LegalAll Inv same_obs K ->
  pass_meaning_stmt O W L R LegalAll K d.
Proof. intros E O W L R Inv same_obs K d. exact (pass_meaning E O W L R LegalAll Inv same_obs K d). Qed.

Theorem pass_meaning_chosen : forall E O W L R Inv same_obs (K : Kernel L R) d,
  ObsAdmissible W L R LegalChosen Inv same_obs -> Treatment E O W L R LegalChosen Inv same_obs K ->
  pass_meaning_stmt O W L R LegalChosen K d.
Proof. intros E O W L R Inv same_obs K d. exact (pass_meaning E O W L R LegalChosen Inv same_obs K d). Qed.

Theorem kill_of_decision_split_all : forall E O W L R Inv same_obs d,
  ObsAdmissible W L R LegalAll Inv same_obs -> DecisionSplit E O W L R LegalAll d ->
  forall K : Kernel L R, Treatment E O W L R LegalAll Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof. intros E O W L R Inv same_obs d. exact (kill_of_decision_split E O W L R LegalAll Inv same_obs d). Qed.

Theorem kill_of_decision_split_chosen : forall E O W L R Inv same_obs d,
  ObsAdmissible W L R LegalChosen Inv same_obs -> DecisionSplit E O W L R LegalChosen d ->
  forall K : Kernel L R, Treatment E O W L R LegalChosen Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof. intros E O W L R Inv same_obs d. exact (kill_of_decision_split E O W L R LegalChosen Inv same_obs d). Qed.

Theorem kill_v_of_decision_split_all : forall E O W L R Inv same_obs d,
  ObsAdmissible W L R LegalAll Inv same_obs -> DecisionSplitV E O W L R LegalAll d ->
  forall K : Kernel L R, Treatment E O W L R LegalAll Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros E O W L R Inv same_obs d Ha Hs.
  exact (kill_of_decision_split E O W L R LegalAll Inv same_obs d Ha
           (decision_split_of_v E O W L R LegalAll d Hs)).
Qed.

Theorem kill_v_of_decision_split_chosen : forall E O W L R Inv same_obs d,
  ObsAdmissible W L R LegalChosen Inv same_obs -> DecisionSplitV E O W L R LegalChosen d ->
  forall K : Kernel L R, Treatment E O W L R LegalChosen Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros E O W L R Inv same_obs d Ha Hs.
  exact (kill_of_decision_split E O W L R LegalChosen Inv same_obs d Ha
           (decision_split_of_v E O W L R LegalChosen d Hs)).
Qed.

(* ======================================================================== version 15 *)

(* VERSION 15, PART 2 (brief §1 (i)): THE MONOTONICITY THE SUBSET GIVES. Under the premise Hsub
   (AI0c.v §10e, ChosenSub R: every LegalChosen outcome of dout is a LegalAll outcome, which dout's
   prose gives by construction, item (e), and Coq does not check) doutD, COut, pdfTeX_L's steps,
   runs, ends, passes and protocol runs at LegalChosen are all LegalAll's (doutD_mono to
   lrunsas_mono). So:
   - the PASS meaning at LegalAll gives it at LegalChosen (pass_meaning_mono), its existence
     conjunct from the treatment's Obligations (pdfTeX's own protocol run is a run at every
     legality); without them only the other two conjuncts carry over (pass_meaning_mono_runs);
   - a Treatment at LegalAll is one at LegalChosen, CallsCovered over fewer outcomes and ObsClosed
     toward fewer halting twins, under the same pair or a smaller one (treatment_mono,
     treatment_mono_sub, calls_covered_mono, obs_closed_mono, obs_closed_mono_sub), and so is
     LTwinsHalt (ltwins_halt_mono);
   - of ObsAdmissible's eleven fields, the nine that do not bound Inv or same_obs FROM ABOVE carry
     over; adm_inv_upper and adm_obs_upper do not, and given those two the record does (adm_mono).
     They fail wherever LegalChosen reaches less: a pair admissible at both legalities makes every
     configuration LegalAll reaches LegalChosen-reached (adm_both_reach) and every LegalAll twinD
     pair a LegalChosen chain (adm_both_twin);
   - DecisionSplit and DecisionSplitV at LegalChosen are splits at LegalAll (decision_split_mono,
     decision_split_v_mono: LReach and COut grow, GradedOut reads pdfTeX's own continuation);
   - so a KILL at LegalChosen is a KILL at LegalAll under every pair admissible there (kill_mono,
     kill_v_mono), a PASS at LegalAll is a PASS at LegalChosen under a pair admissible there that
     lies inside LegalAll's (pass_stmt_mono), and a PASS member at LegalAll is a KILL at no pair of
     LegalChosen (pass_excludes_kill_chosen).
   No theorem here inspects the legalities beyond Hsub, and none adds an Obligation. *)
Section Mono.
Variables (L : Layout) (R : Resumable).
Hypothesis Hsub : ChosenSub R.

Lemma doutD_mono : forall c o, doutD L R LegalChosen c o -> doutD L R LegalAll c o.
Proof. intros c o [Hd Hr]. split; [exact (proj1 Hsub c o Hd)|exact Hr]. Qed.

Lemma cout_mono : forall c o, COut L R LegalChosen c o -> COut L R LegalAll c o.
Proof. intros c o [H|H]; [left; exact H|right; exact (doutD_mono c o H)]. Qed.

Lemma lstep_mono : forall c c', LStep L R LegalChosen c c' -> LStep L R LegalAll c c'.
Proof.
  intros c c' [H|[Hn H]]; [left; exact H|right; split; [exact Hn|exact (doutD_mono _ _ H)]].
Qed.

Lemma lreach_mono : forall c c', LReach L R LegalChosen c c' -> LReach L R LegalAll c c'.
Proof.
  intros c c' H. induction H as [a b Hs|a|a y b _ IH1 _ IH2].
  - apply rt_step. exact (lstep_mono a b Hs).
  - apply rt_refl.
  - exact (rt_trans _ _ _ _ _ IH1 IH2).
Qed.

Lemma lends_mono : forall c rc st, LEnds L R LegalChosen c rc st -> LEnds L R LegalAll c rc st.
Proof.
  intros c rc st [H|[Hn H]]; [left; exact H|right; split; [exact Hn|exact (doutD_mono _ _ H)]].
Qed.

Lemma lhalts_mono : forall c, LHalts L R LegalChosen c -> LHalts L R LegalAll c.
Proof.
  intros c (ce & code & st & Hl & He). exists ce, code, st.
  split; [exact (lreach_mono _ _ Hl)|exact (lends_mono _ _ _ He)].
Qed.

Lemma twin_mono : forall c c', twin L R LegalChosen c c' -> twin L R LegalAll c c'.
Proof.
  intros c c' [c0 [H1 H2]]. exists c0. split; [exact (cout_mono _ _ H1)|exact (cout_mono _ _ H2)].
Qed.

Lemma twinD_mono : forall c c', twinD L R LegalChosen c c' -> twinD L R LegalAll c c'.
Proof. intros c c' [Ht Hr]. split; [exact (twin_mono _ _ Ht)|exact Hr]. Qed.

Lemma rst_twinD_mono : forall c c', clos_refl_sym_trans (conf R) (twinD L R LegalChosen) c c' ->
  clos_refl_sym_trans (conf R) (twinD L R LegalAll) c c'.
Proof.
  intros c c' H. induction H as [a b Ht|a|a b _ IH|a y b _ IH1 _ IH2].
  - apply rst_step. exact (twinD_mono a b Ht).
  - apply rst_refl.
  - apply rst_sym. exact IH.
  - exact (rst_trans _ _ _ _ _ IH1 IH2).
Qed.

Lemma lreached_mono : forall W c, LReached W L R LegalChosen c -> LReached W L R LegalAll c.
Proof. intros W c [d [fs Hl]]. exists d, fs. exact (lreach_mono _ _ Hl). Qed.

Lemma lpass_mono : forall O W d fs po, LPass O W L R LegalChosen d fs po -> LPass O W L R LegalAll d fs po.
Proof.
  intros O W d fs po (ce & rc & st & Hl & He & Hpo). exists ce, rc, st.
  split; [exact (lreach_mono _ _ Hl)|]. split; [exact (lends_mono _ _ _ He)|exact Hpo].
Qed.

Lemma lprotocol_mono : forall O W d v e, LProtocol O W L R LegalChosen d v e -> LProtocol O W L R LegalAll d v e.
Proof. intros O W d v e H. exact (looprel_mono _ _ _ (lpass_mono O W d) _ _ _ _ H). Qed.

Lemma llooppass_mono : forall O W d k fs, LLoopPass O W L R LegalChosen d k fs -> LLoopPass O W L R LegalAll d k fs.
Proof.
  intros O W d k fs H. induction H as [|k fs rc pdf err fs' _ IH Hp Hrc Hk].
  - apply llp_first.
  - eapply llp_next; [exact IH|exact (lpass_mono _ _ _ _ _ Hp)|exact Hrc|exact Hk].
Qed.

Lemma lrunsas_mono : forall O W d ro fs, LRunsAs O W L R LegalChosen d ro fs -> LRunsAs O W L R LegalAll d ro fs.
Proof.
  intros O W d [k|] fs H; cbn in *.
  - exact (llooppass_mono _ _ _ _ _ H).
  - destruct H as (k & fs0 & pdf & err & H1 & H2). exists k, fs0, pdf, err.
    split; [exact (llooppass_mono _ _ _ _ _ H1)|exact (lpass_mono _ _ _ _ _ H2)].
Qed.

End Mono.

(* THE PASS MEANING CARRIES DOWN: where a treatment's verdict is every LegalAll run's, it is every
   LegalChosen run's, since each of those is a LegalAll run. The existence conjunct needs a
   LegalChosen run: pdfTeX's own protocol, which the Obligations give (decider_exact and
   protocol_lprotocol). *)
Theorem pass_meaning_mono_runs : forall O W L R (K : Kernel L R) d, ChosenSub R ->
  pass_meaning_stmt O W L R LegalAll K d ->
  is_outside (decide_doc L R K d) = false ->
  (forall v e, LProtocol O W L R LegalChosen d v e -> graded_as (decide_doc L R K d) v e) /\
  (forall v e v' e', LProtocol O W L R LegalChosen d v e -> LProtocol O W L R LegalChosen d v' e' ->
     v = v' /\ e = e').
Proof.
  intros O W L R K d Hsub Hm Hout. destruct (Hm Hout) as [_ [Hg Hu]]. split.
  - intros v e Hl. exact (Hg v e (lprotocol_mono L R Hsub O W d v e Hl)).
  - intros v e v' e' H1 H2.
    exact (Hu v e v' e' (lprotocol_mono L R Hsub O W d v e H1) (lprotocol_mono L R Hsub O W d v' e' H2)).
Qed.

Theorem pass_meaning_mono : forall E O W L R (K : Kernel L R) d, ChosenSub R ->
  Obligations E O W L R K ->
  pass_meaning_stmt O W L R LegalAll K d -> pass_meaning_stmt O W L R LegalChosen K d.
Proof.
  intros E O W L R K d Hsub Hob Hm Hout.
  destruct (pass_meaning_mono_runs O W L R K d Hsub Hm Hout) as [Hg Hu].
  split; [|split; [exact Hg|exact Hu]].
  destruct (decider_exact E O W L R K Hob d Hout) as [HR HN].
  assert (Hp : exists v e, Protocol E O W d v e).
  { destruct (decide_doc L R K d) as [|rc pdf err|w] eqn:Hd; try discriminate.
    - destruct (proj1 HR eq_refl) as [e He]. eauto.
    - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl). }
  destruct Hp as (v & e & Hp). exists v, e.
  exact (protocol_lprotocol E O W L R LegalChosen (ob_ai7 _ _ _ _ _ _ Hob) d v e Hp).
Qed.

(* ObsClosed binds toward the twins from which SOME pdfTeX_L run ends; LegalChosen's runs are
   LegalAll's, so a closure at LegalAll is one at LegalChosen, under the same pair or under a pair
   inside it. *)
Theorem obs_closed_mono_sub : forall L R (Inv Inv' : conf R -> Prop) (same_obs same_obs' : conf R -> conf R -> Prop)
    (P : conf R -> Prop), ChosenSub R ->
  (forall c, Inv' c -> Inv c) -> (forall c c', Inv' c -> Inv' c' -> same_obs' c c' -> same_obs c c') ->
  ObsClosed L R LegalAll Inv same_obs P -> ObsClosed L R LegalChosen Inv' same_obs' P.
Proof.
  intros L R Inv Inv' so so' P Hsub HI HS Hc c c' Hi Hi' Hs Hh HP.
  exact (Hc c c' (HI c Hi) (HI c' Hi') (HS c c' Hi Hi' Hs) (lhalts_mono L R Hsub c' Hh) HP).
Qed.

Theorem obs_closed_mono : forall L R Inv same_obs (P : conf R -> Prop), ChosenSub R ->
  ObsClosed L R LegalAll Inv same_obs P -> ObsClosed L R LegalChosen Inv same_obs P.
Proof.
  intros L R Inv so P Hsub. apply (obs_closed_mono_sub L R Inv Inv so so P Hsub); auto.
Qed.

(* CallsCovered asks every doutD outcome of a covered call to be held by a branch; LegalChosen has
   fewer. *)
Theorem calls_covered_mono : forall O L R (Inv Inv' : conf R -> Prop) (K : Kernel L R), ChosenSub R ->
  (forall c, Inv' c -> Inv c) ->
  CallsCovered O L R LegalAll Inv K -> CallsCovered O L R LegalChosen Inv' K.
Proof.
  intros O L R Inv Inv' K Hsub HI Hc B a c u cs r o Hi Hg Hd Hk Hl Hs Ho.
  exact (Hc B a c u cs r o (HI c Hi) Hg Hd Hk Hl Hs (doutD_mono L R Hsub c o Ho)).
Qed.

Theorem treatment_mono_sub : forall E O W L R (Inv Inv' : conf R -> Prop)
    (same_obs same_obs' : conf R -> conf R -> Prop) (K : Kernel L R), ChosenSub R ->
  (forall c, Inv' c -> Inv c) -> (forall c c', Inv' c -> Inv' c' -> same_obs' c c' -> same_obs c c') ->
  Treatment E O W L R LegalAll Inv same_obs K -> Treatment E O W L R LegalChosen Inv' same_obs' K.
Proof.
  intros E O W L R Inv Inv' so so' K Hsub HI HS (Hob & Hdr & Hpin & Hg & Ho & Hk & Hdab & Hcc).
  split; [exact Hob|]. split; [exact Hdr|]. split; [exact Hpin|].
  split; [intros a; exact (obs_closed_mono_sub L R Inv Inv' so so' _ Hsub HI HS (Hg a))|].
  split; [intros B u; exact (obs_closed_mono_sub L R Inv Inv' so so' _ Hsub HI HS (Ho B u))|].
  split; [intros key cs Hin; exact (obs_closed_mono_sub L R Inv Inv' so so' _ Hsub HI HS (Hk key cs Hin))|].
  split; [exact Hdab|exact (calls_covered_mono O L R Inv Inv' K Hsub HI Hcc)].
Qed.

Theorem treatment_mono : forall E O W L R Inv same_obs (K : Kernel L R), ChosenSub R ->
  Treatment E O W L R LegalAll Inv same_obs K -> Treatment E O W L R LegalChosen Inv same_obs K.
Proof.
  intros E O W L R Inv so K Hsub. apply (treatment_mono_sub E O W L R Inv Inv so so K Hsub); auto.
Qed.

(* Version 17: LTwinsHalt's dstuck conjunct carries down by ChosenSub's second half (a call where a
   LegalChosen layout that is not absurd has no outcome is such a LegalAll call). *)
Theorem ltwins_halt_mono : forall W L R (K : Kernel L R) d, ChosenSub R ->
  LTwinsHalt W L R LegalAll K d -> LTwinsHalt W L R LegalChosen K d.
Proof.
  intros W L R K d Hsub Ht fs Hk c Hl. destruct (Ht fs Hk c (lreach_mono L R Hsub _ _ Hl)) as [Hh Hd].
  split; [exact Hh|]. intros Hd'. exact (Hd (proj2 Hsub c Hd')).
Qed.

(* OBSADMISSIBLE, FIELD BY FIELD: the fields that bound Inv and same_obs from BELOW, and those that
   name no legality, carry over (adm_inv_lower's premises shrink: LReached and doutD at
   LegalChosen are LegalAll's; adm_obs_lower's twinD likewise); the two UPPER bounds do not, and
   given them at LegalChosen the record holds there. *)
Theorem adm_mono : forall W L R Inv same_obs, ChosenSub R ->
  ObsAdmissible W L R LegalAll Inv same_obs ->
  (forall c, Inv c -> LReached W L R LegalChosen c) ->
  (forall c c', Inv c -> Inv c' -> same_obs c c' ->
     clos_refl_sym_trans (conf R) (twinD L R LegalChosen) c c') ->
  ObsAdmissible W L R LegalChosen Inv same_obs.
Proof.
  intros W L R Inv so Hsub Ha Hup Houp. constructor.
  - exact (adm_start _ _ _ _ _ _ Ha).
  - exact (adm_step _ _ _ _ _ _ Ha).
  - exact (adm_height _ _ _ _ _ _ Ha).
  - intros c c' Hl Hd.
    exact (adm_inv_lower _ _ _ _ _ _ Ha c c' (lreached_mono L R Hsub W c Hl) (doutD_mono L R Hsub c _ Hd)).
  - exact Hup.
  - exact (adm_refl _ _ _ _ _ _ Ha).
  - exact (adm_sym _ _ _ _ _ _ Ha).
  - exact (adm_trans _ _ _ _ _ _ Ha).
  - intros c c' Hi Hi' Ht. exact (adm_obs_lower _ _ _ _ _ _ Ha c c' Hi Hi' (twinD_mono L R Hsub c c' Ht)).
  - exact Houp.
  - exact (adm_keeps _ _ _ _ _ _ Ha).
Qed.

(* Where the upper bounds break: a pair admissible at BOTH legalities makes LegalAll reach no more
   than LegalChosen, and every LegalAll twin pair of reached configurations a LegalChosen chain.
   So wherever some legal decision outside ChosenDec is reached, no pair is admissible at both,
   and the KILL and PASS statements at the two legalities are about different pairs (kill_mono,
   pass_stmt_mono). *)
Theorem adm_both_reach : forall W L R Inv same_obs,
  ObsAdmissible W L R LegalAll Inv same_obs -> ObsAdmissible W L R LegalChosen Inv same_obs ->
  forall c, LReached W L R LegalAll c -> LReached W L R LegalChosen c.
Proof.
  intros W L R Inv so Ha Hc c Hl.
  exact (adm_inv_upper _ _ _ _ _ _ Hc c (lreached_inv W L R LegalAll Inv so Ha c Hl)).
Qed.

Theorem adm_both_twin : forall W L R Inv same_obs,
  ObsAdmissible W L R LegalAll Inv same_obs -> ObsAdmissible W L R LegalChosen Inv same_obs ->
  forall c c', LReached W L R LegalAll c -> LReached W L R LegalAll c' -> twinD L R LegalAll c c' ->
    clos_refl_sym_trans (conf R) (twinD L R LegalChosen) c c'.
Proof.
  intros W L R Inv so Ha Hc c c' Hl Hl' Ht.
  pose proof (lreached_inv W L R LegalAll Inv so Ha c Hl) as Hi.
  pose proof (lreached_inv W L R LegalAll Inv so Ha c' Hl') as Hi'.
  exact (adm_obs_upper _ _ _ _ _ _ Hc c c' Hi Hi' (adm_obs_lower _ _ _ _ _ _ Ha c c' Hi Hi' Ht)).
Qed.

(* THE SPLITS CARRY UP: a split at LegalChosen is a split at LegalAll. *)
Theorem decision_split_mono : forall E O W L R d, ChosenSub R ->
  DecisionSplit E O W L R LegalChosen d -> DecisionSplit E O W L R LegalAll d.
Proof.
  intros E O W L R d Hsub (ro & fs & c & o & o' & Hr & Hl & Hc & Hc' & Hg).
  exists ro, fs, c, o, o'. split; [exact (lrunsas_mono L R Hsub O W d ro fs Hr)|].
  split; [exact (lreach_mono L R Hsub _ _ Hl)|].
  split; [exact (cout_mono L R Hsub _ _ Hc)|]. split; [exact (cout_mono L R Hsub _ _ Hc')|exact Hg].
Qed.

Theorem decision_split_v_mono : forall E O W L R d, ChosenSub R ->
  DecisionSplitV E O W L R LegalChosen d -> DecisionSplitV E O W L R LegalAll d.
Proof.
  intros E O W L R d Hsub (ro & fs & c & o & o' & Hr & Hl & Hc & Hc' & Hg).
  exists ro, fs, c, o, o'. split; [exact (lrunsas_mono L R Hsub O W d ro fs Hr)|].
  split; [exact (lreach_mono L R Hsub _ _ Hl)|].
  split; [exact (cout_mono L R Hsub _ _ Hc)|]. split; [exact (cout_mono L R Hsub _ _ Hc')|exact Hg].
Qed.

(* THE KILLS CARRY UP, under any pair admissible at LegalAll: the K0 names no legality, the split
   carries up, and every LegalAll treatment is then Outside (kill_of_decision_split). *)
Theorem kill_mono : forall E O W L R Inv same_obs Inv' same_obs' d, ChosenSub R ->
  ai0c_kill_stmt E O W L R LegalChosen Inv same_obs d ->
  ObsAdmissible W L R LegalAll Inv' same_obs' ->
  ai0c_kill_stmt E O W L R LegalAll Inv' same_obs' d.
Proof.
  intros E O W L R Inv so Inv' so' d Hsub (_ & HK0 & Hs & _) Ha'.
  apply (proj2 (kill_iff_decision_split E O W L R LegalAll Inv' so' d)).
  split; [exact Ha'|]. split; [exact HK0|exact (decision_split_mono E O W L R d Hsub Hs)].
Qed.

Theorem kill_v_mono : forall E O W L R Inv same_obs Inv' same_obs' d, ChosenSub R ->
  ai0c_kill_v_stmt E O W L R LegalChosen Inv same_obs d ->
  ObsAdmissible W L R LegalAll Inv' same_obs' ->
  ai0c_kill_v_stmt E O W L R LegalAll Inv' same_obs' d.
Proof.
  intros E O W L R Inv so Inv' so' d Hsub (_ & HK0 & Hs & _) Ha'.
  apply (proj2 (kill_v_iff_decision_split E O W L R LegalAll Inv' so' d)).
  split; [exact Ha'|]. split; [exact HK0|exact (decision_split_v_mono E O W L R d Hsub Hs)].
Qed.

(* THE PASSES CARRY DOWN, to a pair admissible at LegalChosen that lies inside LegalAll's pair
   (Inv' inside Inv, same_obs' inside same_obs on Inv'). LegalChosen's own (LReached, closure of
   twinD) is such a pair wherever LegalAll's is (lreached_mono, rst_twinD_mono) [I: the second
   inclusion then needs same_obs to contain the closure of LegalAll's twinD on reached
   configurations, which (LReached, closure) does]. *)
Theorem pass_stmt_mono : forall E O W L R Inv same_obs Inv' same_obs' battery members, ChosenSub R ->
  ai0c_pass_stmt E O W L R LegalAll Inv same_obs battery members ->
  ObsAdmissible W L R LegalChosen Inv' same_obs' ->
  (forall c, Inv' c -> Inv c) -> (forall c c', Inv' c -> Inv' c' -> same_obs' c c' -> same_obs c c') ->
  ai0c_pass_stmt E O W L R LegalChosen Inv' same_obs' battery members.
Proof.
  intros E O W L R Inv so Inv' so' battery members Hsub [_ [K [HT [Hnc Hm]]]] Ha' HI HS.
  split; [exact Ha'|]. exists K.
  split; [exact (treatment_mono_sub E O W L R Inv Inv' so so' K Hsub HI HS HT)|].
  split; [exact Hnc|]. eapply Forall_impl; [|exact Hm].
  intros d (Hb & Ht & Hd). split; [exact Hb|]. split; [exact (ltwins_halt_mono W L R K d Hsub Ht)|exact Hd].
Qed.

(* A PASS member at LegalAll is a KILL at no pair of LegalChosen: the KILL's split would carry up
   to a LegalAll split, which the PASS excludes. *)
Theorem pass_excludes_kill_chosen : forall E O W L R Inv same_obs Inv' same_obs' battery members d,
  ChosenSub R -> ai0c_pass_stmt E O W L R LegalAll Inv same_obs battery members -> In d members ->
  ~ ai0c_kill_stmt E O W L R LegalChosen Inv' same_obs' d.
Proof.
  intros E O W L R Inv so Inv' so' battery members d Hsub Hp Hin (_ & _ & Hs & _).
  exact (no_pass_of_split E O W L R LegalAll Inv so battery members d Hin
           (decision_split_mono E O W L R d Hsub Hs) Hp).
Qed.
