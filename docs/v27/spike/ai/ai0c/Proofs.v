(* AI-0c part 1, version 11: the PROOF that §10's
   theorems follow from the Obligations, for EVERY Engine, Observation, World, Layout,
   Resumable and Kernel; that the world premises give the per-document ones; what closure
   under the observer equivalence does to a treatment's verdict, and that the KILL fires
   where the body-start class is split over twins of part (3)'s invariant that halt
   differently (review 5, R5M-1, R5M-5; review 6, R6C-2, R6M-2, R6M-3, F6-3, A6-1); that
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
Proof. intros opens B0 u c0 z d Hn Hin Hh. apply Hn. right; right. exists d. split; assumption. Qed.

Lemma segend_atb : segend_boundary_stmt L R K -> forall opens B0 u c0 z,
  SegEnd L R K opens B0 u c0 z -> AtBoundary L R z.
Proof.
  intros Hsb opens B0 u c0 z [Hs|[Hp|[d [_ [lv Hh]]]]].
  - eapply Hsb; eassumption.
  - right; right; right. exists true. exact Hp.
  - right; right; left. eexists; exact Hh.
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

Definition Goal (rc : Z) (pdf : bool) (err : option ErrInfo) (f' : kF K) (c : conf R) : Prop :=
  exists st, HaltsBefore R (fun _ => False) (fun _ => True) c rc st /\
             ob_pdf O st = pdf /\ ob_err O st = err /\ k_gamma_files K f' (ob_files O st).

Lemma main : forall B rc pdf err f' n,
  (forall fr a c, G c -> k_gamma K a c -> AtBoundary L R c -> FramesExcl fr c ->
     fold L R K n B fr a = PEnded rc pdf err f' -> Goal rc pdf err f' c) /\
  (forall fr a c r B0 u c0, G c -> k_gamma K a c -> FramesIncl fr c ->
     SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r ->
     res L R K n B fr a r = PEnded rc pdf err f' -> Goal rc pdf err f' c).
Proof.
  intros B rc pdf err f' n. induction n as [|n IH].
  { split; intros; simpl in *; discriminate. }
  destruct IH as [IHf IHr]. split.
  - (* fold (S n) *)
    intros fr a c Hr Hg Hb Hfr Hf. simpl in Hf.
    destruct (k_popped K a) as [d|] eqn:Hp.
    + destruct fr as [|[d' k] fr']; [discriminate|].
      destruct (Nat.eqb d d') eqn:Hdd; [|discriminate].
      apply Nat.eqb_eq in Hdd. subst d'.
      assert (Hhe : HoleEnd R d c)
        by (apply (proj1 (ob_popped _ _ _ _ _ _ Hob a c Hg) d); exact Hp).
      simpl in Hfr. destruct Hfr as [[c_h [Hat Hcl]] Hfr'].
      destruct Hat as [lv [B0 [u [c0 [Hev [Hh [Hrh [Hlt Hcont]]]]]]]].
      destruct Hcl as [<-|[x [Hx Hsx]]].
      * exfalso. eapply push_not_holeend; eauto.
      * pose proof (clear_until _ _ _ _ Hx Hsx Hhe) as Hu.
        specialize (Hcont c Hu a Hg).
        eapply IHr; [exact Hr|exact Hg| |exact Hcont|exact Hf].
        apply excl_to_incl; [exact Hfr'|].
        intros d0 Hin Hhe0. pose proof (holeend_uniq _ _ _ Hhe Hhe0) as Heq. subst d0.
        rewrite Forall_forall in Hlt. specialize (Hlt d Hin). lia.
    + destruct (negb (nat_list_eqb (k_open K a) (map fst fr))) eqn:Hopen; [discriminate|].
      apply negb_false_iff, nat_list_eqb_eq in Hopen.
      destruct (k_cut K B a) as [u| |] eqn:Hcut; try discriminate.
      destruct (lookup L R K (sg_kind u) a) as [cs|] eqn:Hlk; [|discriminate].
      destruct (Nat.ltb K_cases (length cs)); [discriminate|].
      destruct (select L R K a u cs) as [r| |] eqn:Hsel; try discriminate.
      destruct (lookup_some _ _ _ Hlk) as [key [Hin [Hsk Hka]]].
      assert (Hocc : k_occurs K B u c).
      { pose proof (ob_cut _ _ _ _ _ _ Hob B a c Hg Hb) as Hc. rewrite Hcut in Hc. exact Hc. }
      assert (Hfc : FirstCase L R K c u cs r)
        by (eapply select_firstcase; [exact (ob_guard _ _ _ _ _ _ Hob)|exact Hsel|exact Hg
                                      |exact Hb|exact Hocc]).
      pose proof (ob_cache _ _ _ _ _ _ Hob key cs Hin B u c a r Hsk
                    (ob_keys _ _ _ _ _ _ Hob a key c Hka Hg) Hg Hb Hocc Hfc) as Hsr.
      rewrite Hopen in Hsr.
      eapply IHr; [exact Hr|exact Hg| |exact Hsr|exact Hf].
      apply excl_to_incl; [exact Hfr|]. intros d0 Hin0 Hhe0.
      rewrite <- Hopen in Hin0.
      pose proof (proj2 (ob_popped _ _ _ _ _ _ Hob a c Hg) d0 Hin0 Hhe0) as Hp'. congruence.
  - (* res (S n) *)
    intros fr a c r B0 u c0 Hr Hg Hfr Hsr Hres.
    destruct r as [w dd|rc' pdf' err' w|i j w_h k]; simpl in Hres.
    + (* Post *)
      destruct (k_cap_ok K a (dd a)) eqn:Hcap; [|discriminate].
      destruct (ob_caps _ _ _ _ _ _ Hob a (dd a) c Hcap Hg) as [Hcc Hcf].
      simpl in Hsr. destruct (Hsr Hcc Hcf) as [c' [Hu [_ [_ Hg']]]].
      destruct (until_inv _ _ _ _ Hu) as [_ [x [Hx [Hsx Hend]]]].
      assert (Hfx : FramesIncl fr x).
      { eapply incl_extend; [exact Hfr|]. eapply clear_mono; [|exact Hx].
        intros z [Hz _] d0 Hin. eapply segend_open; eassumption. }
      destruct (IHf fr _ c' (g_until _ _ _ _ Hr Hu) Hg'
                  (segend_atb (ob_segend _ _ _ _ _ _ Hob) _ _ _ _ _ Hend)
                  (incl_snoc_excl _ _ _ Hfx Hsx) Hres) as [st [Hh Hrest]].
      exists st. split; [|exact Hrest]. eapply step_halts; [exact Hx|exact Hsx|exact Hh].
    + (* Ends *)
      inversion Hres; subst. simpl in Hsr. destruct Hsr as [st [Hh [Hpdf [Herr Hfiles]]]].
      exists st. split; [eapply hb_weaken; exact Hh|]. auto.
    + (* Hole: only the push, its depth, γ there and the continuation are used *)
      simpl in Hsr.
      destruct Hsr as [arg [c_h [lv [d [_ [Hnth [Hev [Hgh Hcont]]]]]]]].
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
          split; [|exact Hcont].
          pose proof (incl_depths _ _ _ Hfx2 Hlx2) as Hds.
          rewrite Hlen in Hds. exact Hds.
        - eapply incl_snoc_excl; [exact Hfx2|exact Hs2]. }
      destruct (IHf _ _ c_h Hrh Hgh (lev_atb _ _ Hev) Hfrh Hres) as [st [Hh Hrest]].
      exists st. split; [|exact Hrest]. eapply step_halts; [exact Hcx2|exact Hs2|exact Hh].
Qed.

(* Version 11 (review 10, R10F-3): main's TRACE. Under main's own premises, the fold that
   ends a pass with (rc, pdf, err, f') from c passes every page builder entry c_s the run
   reaches from c at one of its own boundaries: at c_s it is in a state (n', fr', a') with
   γ a' c_s, and its value from there is its value from c. It never passes an entry inside
   a segment: SegEnd lists PageStart, so each Post's Until, each Hole's push and each Ends's
   HaltsBefore stops at the first one (strict_split, hb_strict); the fold then resumes
   there. The frames fr' may be open: page_segments_stmt's second conjunct is what empties
   them (treatment_outside_if_page_split). *)
Lemma main_trace : forall B rc pdf err f' n,
  (forall fr a c, G c -> k_gamma K a c -> AtBoundary L R c -> FramesExcl fr c ->
     fold L R K n B fr a = PEnded rc pdf err f' ->
     forall c_s, Reach R c c_s -> PageStart R c_s ->
       exists n' fr' a', k_gamma K a' c_s /\ fold L R K n' B fr' a' = PEnded rc pdf err f') /\
  (forall fr a c r B0 u c0, G c -> k_gamma K a c -> FramesIncl fr c ->
     SoundRes O L R K (SegEnd L R K (map fst fr) B0 u c0) u a c r ->
     res L R K n B fr a r = PEnded rc pdf err f' ->
     forall x c_s, Reach R c x -> step R x = SNext c_s -> PageStart R c_s ->
       exists n' fr' a', k_gamma K a' c_s /\ fold L R K n' B fr' a' = PEnded rc pdf err f').
Proof.
  intros B rc pdf err f' n. induction n as [|n IH].
  { split; intros; simpl in *; discriminate. }
  destruct IH as [IHf IHr]. split.
  - (* fold (S n) *)
    intros fr a c Hr Hg Hb Hfr Hf c_s Hcs Hps.
    destruct (reach_last _ _ Hcs) as [<-|[xs [Hxs Hsxs]]].
    { exists (S n), fr, a. split; [exact Hg|exact Hf]. }
    simpl in Hf.
    destruct (k_popped K a) as [d|] eqn:Hp.
    + destruct fr as [|[d' k] fr']; [discriminate|].
      destruct (Nat.eqb d d') eqn:Hdd; [|discriminate].
      apply Nat.eqb_eq in Hdd. subst d'.
      assert (Hhe : HoleEnd R d c)
        by (apply (proj1 (ob_popped _ _ _ _ _ _ Hob a c Hg) d); exact Hp).
      simpl in Hfr. destruct Hfr as [[c_h [Hat Hcl]] Hfr'].
      destruct Hat as [lv [B0 [u [c0 [Hev [Hh [Hrh [Hlt Hcont]]]]]]]].
      destruct Hcl as [<-|[x [Hx Hsx]]].
      * exfalso. eapply push_not_holeend; eauto.
      * pose proof (clear_until _ _ _ _ Hx Hsx Hhe) as Hu.
        specialize (Hcont c Hu a Hg).
        eapply IHr; [exact Hr|exact Hg| |exact Hcont|exact Hf|exact Hxs|exact Hsxs|exact Hps].
        apply excl_to_incl; [exact Hfr'|].
        intros d0 Hin Hhe0. pose proof (holeend_uniq _ _ _ Hhe Hhe0) as Heq. subst d0.
        rewrite Forall_forall in Hlt. specialize (Hlt d Hin). lia.
    + destruct (negb (nat_list_eqb (k_open K a) (map fst fr))) eqn:Hopen; [discriminate|].
      apply negb_false_iff, nat_list_eqb_eq in Hopen.
      destruct (k_cut K B a) as [u| |] eqn:Hcut; try discriminate.
      destruct (lookup L R K (sg_kind u) a) as [cs|] eqn:Hlk; [|discriminate].
      destruct (Nat.ltb K_cases (length cs)); [discriminate|].
      destruct (select L R K a u cs) as [r| |] eqn:Hsel; try discriminate.
      destruct (lookup_some _ _ _ Hlk) as [key [Hin [Hsk Hka]]].
      assert (Hocc : k_occurs K B u c).
      { pose proof (ob_cut _ _ _ _ _ _ Hob B a c Hg Hb) as Hc. rewrite Hcut in Hc. exact Hc. }
      assert (Hfc : FirstCase L R K c u cs r)
        by (eapply select_firstcase; [exact (ob_guard _ _ _ _ _ _ Hob)|exact Hsel|exact Hg
                                      |exact Hb|exact Hocc]).
      pose proof (ob_cache _ _ _ _ _ _ Hob key cs Hin B u c a r Hsk
                    (ob_keys _ _ _ _ _ _ Hob a key c Hka Hg) Hg Hb Hocc Hfc) as Hsr.
      rewrite Hopen in Hsr.
      eapply IHr; [exact Hr|exact Hg| |exact Hsr|exact Hf|exact Hxs|exact Hsxs|exact Hps].
      apply excl_to_incl; [exact Hfr|]. intros d0 Hin0 Hhe0.
      rewrite <- Hopen in Hin0.
      pose proof (proj2 (ob_popped _ _ _ _ _ _ Hob a c Hg) d0 Hin0 Hhe0) as Hp'. congruence.
  - (* res (S n) *)
    intros fr a c r B0 u c0 Hr Hg Hfr Hsr Hres xs c_s Hxs Hsxs Hps.
    destruct r as [w dd|rc' pdf' err' w|i j w_h k]; simpl in Hres.
    + (* Post: c_s is not strictly inside the segment, which ends at the first entry *)
      destruct (k_cap_ok K a (dd a)) eqn:Hcap; [|discriminate].
      destruct (ob_caps _ _ _ _ _ _ Hob a (dd a) c Hcap Hg) as [Hcc Hcf].
      simpl in Hsr. destruct (Hsr Hcc Hcf) as [c' [Hu [_ [_ Hg']]]].
      destruct (until_inv _ _ _ _ Hu) as [_ [x [Hx [Hsx Hend]]]].
      assert (Hfx : FramesIncl fr x).
      { eapply incl_extend; [exact Hfr|]. eapply clear_mono; [|exact Hx].
        intros z [Hz _] d0 Hin. eapply segend_open; eassumption. }
      destruct (strict_split _ _ _ _ Hx Hsx _ _ Hxs Hsxs) as [[Hn _]|Hr'].
      * exfalso. apply Hn. right; left. exact Hps.
      * exact (IHf fr _ c' (g_until _ _ _ _ Hr Hu) Hg'
                 (segend_atb (ob_segend _ _ _ _ _ _ Hob) _ _ _ _ _ Hend)
                 (incl_snoc_excl _ _ _ Hfx Hsx) Hres c_s Hr' Hps).
    + (* Ends: the run halts before any entry *)
      simpl in Hsr. destruct Hsr as [st [Hh _]]. exfalso.
      apply (hb_strict _ _ _ _ _ Hh _ _ Hxs Hsxs). right; left. exact Hps.
    + (* Hole: c_s is at or after the push, where the fold resumes *)
      simpl in Hsr.
      destruct Hsr as [arg [c_h [lv [d [_ [Hnth [Hev [Hgh Hcont]]]]]]]].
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
          split; [|exact Hcont].
          pose proof (incl_depths _ _ _ Hfx2 Hlx2) as Hds.
          rewrite Hlen in Hds. exact Hds.
        - eapply incl_snoc_excl; [exact Hfx2|exact Hs2]. }
      destruct (strict_split _ _ _ _ Hx2 Hs2 _ _ Hxs Hsxs) as [[_ Hn]|Hr'].
      * exfalso. apply Hn. right; left. exact Hps.
      * exact (IHf _ _ c_h Hrh Hgh (lev_atb _ _ Hev) Hfrh Hres c_s Hr' Hps).
Qed.

End Compose.

Theorem kpass_exact : forall E O W L R K, kpass_exact_stmt E O W L R K.
Proof.
  intros E O W L R K Hob d cfg B f rc pdf err f' Hparse Hk fs Hgf.
  unfold kpass in Hk. destruct (k_a0 K cfg f) as [a|] eqn:Ha0; [|discriminate].
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hparse Hgf Ha0)
    as [c [Hu [Hb [_ Hg]]]].
  set (x0 := pass_io W d fs).
  destruct (proj1 (main E O W L R K (Reach R (start R x0)) (reach_snoc R (start R x0))
                     (fun c c1 => ob_lev _ _ _ _ _ _ Hob x0 c c1) Hob
                     B rc pdf err f' (k_fuel K)) [] a c (until_reach _ _ _ _ _ Hu) Hg Hb I Hk)
    as [st [Hh [Hpdf [Herr Hfiles]]]].
  destruct (until_inv _ _ _ _ _ Hu) as [_ [x [Hx [Hsx _]]]].
  pose proof (step_halts _ _ _ _ _ _ _ Hx Hsx Hh) as Hh0.
  destruct (ob_ai7 _ _ _ _ _ _ Hob x0) as [_ [Hhalt _]].
  destruct (proj2 (Hhalt rc st) Hh0) as [fuel Hjob].
  exists (ob_files O st). split; [|exact Hfiles].
  exists fuel, rc, st. split; [exact Hjob|]. subst pdf err. reflexivity.
Qed.

(* ------------------------------------------- D. protocol layer and corollaries *)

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

Lemma protocol_functional_from_fuel :
  fuel_monotone_stmt E -> protocol_functional_stmt E O W.
Proof.
  intros Hm d v1 e1 v2 e2 H1 H2. eapply looprel_functional; [|exact H1|exact H2].
  intros; eapply pass_functional; eauto.
Qed.

Variable Hob : Obligations E O W L R K.
Let Hk : kpass_exact_stmt E O W L R K := kpass_exact E O W L R K.

Lemma retry_sound : forall d cfg B, k_parse K d = Some (cfg, B) ->
  forall j k f fs, (j + k = max_passes)%nat -> (1 <= j)%nat -> k_gamma_files K f fs ->
    (retry (kpass L R K cfg B) j f = KReady -> exists e, LoopRel (Pass E O W d) k fs VCompiles e) /\
    (forall rc pdf err, retry (kpass L R K cfg B) j f = KNotReady rc pdf err ->
       LoopRel (Pass E O W d) k fs (VFails rc pdf) err).
Proof.
  intros d cfg B Hparse j. induction j as [|j IH]; intros k f fs Hjk Hj Hgf; [lia|].
  cbn [retry].
  destruct (kpass L R K cfg B f) as [w|rc pdf err f'] eqn:Hp; [split; [discriminate|discriminate]|].
  destruct (Hk Hob d cfg B f rc pdf err f' Hparse Hp fs Hgf) as [fs' [Hpass Hgf']].
  destruct (rc =? 0)%Z eqn:Hrc.
  - apply Z.eqb_eq in Hrc; subst rc.
    destruct (kpass L R K cfg B f') as [w2|rc2 pdf2 err2 f''] eqn:Hp2;
      [split; [discriminate|discriminate]|].
    destruct (Hk Hob d cfg B f' rc2 pdf2 err2 f'' Hparse Hp2 fs' Hgf') as [fs'' [Hpass2 _]].
    unfold kverdict_of. destruct ((rc2 =? 0)%Z && pdf2) eqn:Hv.
    + split; [|discriminate]. intros _. exists err2.
      replace VCompiles with (verdict_of rc2 pdf2) by (unfold verdict_of; rewrite Hv; reflexivity).
      eapply lr_confirm; eassumption.
    + split; [discriminate|]. intros rc' pdf' err' Heq. inversion Heq; subst.
      replace (VFails rc' pdf') with (verdict_of rc' pdf')
        by (unfold verdict_of; rewrite Hv; reflexivity).
      eapply lr_confirm; eassumption.
  - apply Z.eqb_neq in Hrc. destruct j as [|j'].
    + split; [discriminate|]. intros rc' pdf' err' Heq. inversion Heq; subst.
      eapply lr_fail_last; [eassumption|assumption|]. unfold max_passes in *. lia.
    + destruct (IH (S k) f' fs') as [IHr IHn]; [lia|lia|assumption|].
      split.
      * intros Hr. destruct (IHr Hr) as [e He]. exists e.
        eapply lr_retry; [eassumption|assumption|unfold max_passes in *; lia|exact He].
      * intros rc' pdf' err' Hn. eapply lr_retry; [eassumption|assumption|unfold max_passes in *; lia|].
        apply IHn; exact Hn.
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
Lemma inv_reach : ObsAdmissible W L R Inv same_obs ->
  forall a b, Inv a -> Reach R a b -> Inv b.
Proof.
  intros Ha a b Hi H. revert Hi.
  induction H as [c|c c1 c' Hs _ IH]; intros Hi; [exact Hi|].
  exact (IH (adm_step _ _ _ _ _ Ha c c1 Hi Hs)).
Qed.

Theorem reached_inv : ObsAdmissible W L R Inv same_obs -> forall c, Reached W R c -> Inv c.
Proof.
  intros Ha c [d [fs Hr]]. exact (inv_reach Ha _ _ (adm_start _ _ _ _ _ Ha d fs) Hr).
Qed.

(* Inv is NOT a free parameter (version 9; review 8, R8F-2): an admissible Inv is exactly
   the configurations some run reaches from a reached configuration or from one of its
   twins. adm_start, adm_step and adm_inv_lower give one inclusion, adm_inv_upper the
   other. So part (3) chooses only same_obs, and [twin] fixes Inv. *)
Theorem inv_determined : ObsAdmissible W L R Inv same_obs ->
  forall c, Inv c <-> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twin R c0 c1) /\ Reach R c1 c.
Proof.
  intros Ha c. split; [exact (adm_inv_upper _ _ _ _ _ Ha c)|].
  intros (c0 & c1 & Hr & Ht & Hc). apply (inv_reach Ha c1 c); [|exact Hc].
  destruct Ht as [->|Ht]; [exact (reached_inv Ha c0 Hr)|exact (adm_inv_lower _ _ _ _ _ Ha c0 c1 Hr Ht)].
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

(* An admissible observer equivalence keeps the boundaries. *)
Lemma admissible_boundary : ObsAdmissible W L R Inv same_obs ->
  forall c c', same_obs c c' -> AtBoundary L R c -> AtBoundary L R c'.
Proof.
  intros Ha c c' Hs Hb.
  destruct (adm_keeps _ _ _ _ _ Ha c c' Hs) as [Hd [Hl [Hp [Hst _]]]].
  destruct Hb as [[m [l [co [s [t [p [Hd0 Hst0]]]]]]] |
                 [[ty [sp [r [dep [p [Hd0 [below [Hst0 Hlen]]]]]]]] |
                 [[e He] | [b Hb]]]].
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
  - right; right; right. exists b. rewrite <- Hp. exact Hb.
Qed.

(* The per-case fact: the case the fold selects for abstract state a, at a boundary where u
   occurs, is sound at every configuration of Inv that same_obs relates to it and from
   which the model halts. It is cache_sound moved along the closure, and says nothing
   about verdicts (review 5, R5M-5); treatment_outside_if_split below is what closure
   does to a verdict. *)
Theorem treatment_case_blind : forall K : Kernel L R,
  ObsAdmissible W L R Inv same_obs -> Treatment E O W L R Inv same_obs K ->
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
Proof. intros Fx pass n f w H. simpl. rewrite H. reflexivity. Qed.

(* What closure does to a verdict: a treatment is Outside on every document whose
   body-start classes are split over twins of Inv that halt differently. Used: the
   closure of γ toward halting twins, the pinned body start (never late), the admissible
   boundary, the run lemmas on Inv (Section Compose with G := Inv), and that a run ends
   in one way. The twin need not be reached by any run (review 6, R6C-2, A6-1). *)
Theorem treatment_outside_if_split : forall d,
  ObsAdmissible W L R Inv same_obs -> BodySplit O W L R Inv same_obs d ->
  forall K : Kernel L R, Treatment E O W L R Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha Hsplit K [Hob [_ [Hpin [Hg _]]]].
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  destruct (kpass L R K cfg B (k_init_files K cfg)) as [w|rc pdf err f'] eqn:Hk.
  { rewrite (retry_first_outside _ 2 _ _ Hk). reflexivity. }
  exfalso.
  unfold kpass in Hk. destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0;
    [|discriminate].
  set (fs := io_fs (w_doc_io W d)) in *.
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B _ fs a Hp Hinit Ha0) as [c [Hu [Hb0 [_ Hg0]]]].
  destruct (Hpin d cfg B _ fs a c Hp Hinit Ha0 Hu) as [_ Hu'].
  destruct (Hsplit c (until_eq_end _ _ _ _ Hu') Hb0)
    as [c' [Hi' [Hs [rc1 [pdf1 [err1 [rc2 [pdf2 [err2 [He1 [He2 Hne]]]]]]]]]]].
  assert (Hic : Inv c)
    by exact (inv_reach Ha _ _ (adm_start _ _ _ _ _ Ha d fs) (until_reach _ _ _ _ _ Hu)).
  assert (Hh' : Halts R c') by (destruct He2 as [st [Hh _]]; exists rc2, st; exact Hh).
  assert (Hgc' : k_gamma K a c') by exact (Hg a c c' Hic Hi' Hs Hh' Hg0).
  assert (Hbc' : AtBoundary L R c') by exact (admissible_boundary Ha c c' Hs Hb0).
  pose proof (main E O W L R K Inv (adm_step _ _ _ _ _ Ha) (adm_height _ _ _ _ _ Ha) Hob
                   B rc pdf err f' (k_fuel K)) as [Hm _].
  destruct (Hm [] a c Hic Hg0 Hb0 I Hk) as [st [Hh [Hpdf [Herr _]]]].
  destruct (Hm [] a c' Hi' Hgc' Hbc' I Hk) as [st' [Hh2 [Hpdf' [Herr' _]]]].
  assert (E1 : RunEnds O R c rc pdf err) by (exists st; auto).
  assert (E2 : RunEnds O R c' rc pdf err) by (exists st'; auto).
  destruct (runends_functional _ _ _ _ _ _ _ He1 E1) as [-> [-> ->]].
  destruct (runends_functional _ _ _ _ _ _ _ He2 E2) as [-> [-> ->]].
  apply Hne. auto.
Qed.

(* So the KILL fires on a document the model decides wherever its body-start class is
   split (Split.v builds one, over a twin no run reaches). *)
Theorem kill_of_split : forall d,
  ObsAdmissible W L R Inv same_obs -> BodySplit O W L R Inv same_obs d ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  ai0c_kill_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha Hsplit HK0. split; [exact Ha|]. split; [exact HK0|].
  intros K HK. exact (treatment_outside_if_split d Ha Hsplit K HK).
Qed.

(* Version 11 (review 10, R10F-3): a treatment is Outside on every document split at ONE page
   builder entry of its first pass after a statement body start (PageSplit). Used: the
   pinned body start (so the kernel's body start is at or before c_b), main_trace (the fold
   resumes c_s in a state a' with γ a' c_s, with the pass's own value from there),
   page_segments_stmt's second conjunct (no frame is open there, so the fold's value from
   (a', no frame) is its value), the closure of γ toward the halting twin, the admissible
   boundary, main at both configurations, and that a run ends in one way. *)
Theorem treatment_outside_if_page_split : forall d,
  ObsAdmissible W L R Inv same_obs -> PageSplit O W L R Inv same_obs d ->
  forall K : Kernel L R, Treatment E O W L R Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha Hsplit K [Hob [Hdr [Hpin [Hg _]]]].
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  destruct (kpass L R K cfg B (k_init_files K cfg)) as [w|rc pdf err f'] eqn:Hk.
  { rewrite (retry_first_outside _ 2 _ _ Hk). reflexivity. }
  exfalso.
  unfold kpass in Hk. destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0;
    [|discriminate].
  set (fs := io_fs (w_doc_io W d)) in *.
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B _ fs a Hp Hinit Ha0) as [c [Hu [Hb0 [_ Hg0]]]].
  destruct (Hpin d cfg B _ fs a c Hp Hinit Ha0 Hu) as [_ Hu'].
  destruct Hsplit as (c_b & c_s & Hrb & Hbs & Hbcs & Hps & c' & Hi' & Hs &
                      rc1 & pdf1 & err1 & rc2 & pdf2 & err2 & He1 & He2 & Hne).
  (* the kernel's body start c is at or before the statement body start c_b *)
  assert (Hcb : Reach R c c_b).
  { destruct (until_inv _ _ _ _ _ Hu') as [Hq0 [x [Hx [Hsx _]]]].
    destruct (reach_last _ _ _ Hrb) as [Heq|[y [Hy Hsy]]].
    - exfalso. rewrite <- Heq in Hbs. exact (Hq0 Hbs).
    - destruct (strict_split _ _ _ _ _ Hx Hsx _ _ Hy Hsy) as [[_ Hn]|Hr];
        [exfalso; exact (Hn Hbs)|exact Hr]. }
  assert (Hcs : Reach R c c_s) by exact (reach_trans _ _ _ _ Hcb Hbcs).
  assert (Hic : Inv c)
    by exact (inv_reach Ha _ _ (adm_start _ _ _ _ _ Ha d fs) (until_reach _ _ _ _ _ Hu)).
  destruct (main_trace E O W L R K Inv (adm_step _ _ _ _ _ Ha) (adm_height _ _ _ _ _ Ha) Hob
              B rc pdf err f' (k_fuel K)) as [Ht _].
  destruct (Ht [] a c Hic Hg0 Hb0 I Hk c_s Hcs Hps) as [n' [fr' [a' [Hga' Hf']]]].
  destruct (proj2 (dr_page _ _ _ _ Hdr) a' c_s Hga' Hps) as [Hop Hpop].
  assert (Hfr : fr' = []).
  { destruct n' as [|n'']; [discriminate|]. simpl in Hf'. rewrite Hpop in Hf'.
    destruct (negb (nat_list_eqb (k_open K a') (map fst fr'))) eqn:Hn; [discriminate|].
    apply negb_false_iff, nat_list_eqb_eq in Hn. rewrite Hop in Hn.
    destruct fr'; [reflexivity|discriminate]. }
  subst fr'.
  assert (Hics : Inv c_s) by exact (inv_reach Ha _ _ Hic Hcs).
  assert (Hh' : Halts R c') by (destruct He2 as [st [Hh _]]; exists rc2, st; exact Hh).
  assert (Hgc' : k_gamma K a' c') by exact (Hg a' c_s c' Hics Hi' Hs Hh' Hga').
  assert (Hbs' : AtBoundary L R c_s) by (right; right; right; exists true; exact Hps).
  assert (Hbc' : AtBoundary L R c') by exact (admissible_boundary Ha c_s c' Hs Hbs').
  pose proof (main E O W L R K Inv (adm_step _ _ _ _ _ Ha) (adm_height _ _ _ _ _ Ha) Hob
                   B rc pdf err f' n') as [Hm _].
  destruct (Hm [] a' c_s Hics Hga' Hbs' I Hf') as [st [Hh [Hpdf [Herr _]]]].
  destruct (Hm [] a' c' Hi' Hgc' Hbc' I Hf') as [st' [Hh2 [Hpdf' [Herr' _]]]].
  assert (E1 : RunEnds O R c_s rc pdf err) by (exists st; auto).
  assert (E2 : RunEnds O R c' rc pdf err) by (exists st'; auto).
  destruct (runends_functional _ _ _ _ _ _ _ He1 E1) as [-> [-> ->]].
  destruct (runends_functional _ _ _ _ _ _ _ He2 E2) as [-> [-> ->]].
  apply Hne. auto.
Qed.

(* So the KILL fires on a document the model decides wherever one page builder entry after
   its body start is split (Sentinels.v §G builds one where BodySplit fails at the first
   boundary). *)
Theorem kill_of_page_split : forall d,
  ObsAdmissible W L R Inv same_obs -> PageSplit O W L R Inv same_obs d ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  ai0c_kill_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha Hsplit HK0. split; [exact Ha|]. split; [exact HK0|].
  intros K HK. exact (treatment_outside_if_page_split d Ha Hsplit K HK).
Qed.

(* PASS and KILL are graded under ONE (Inv, same_obs): a member PASS lists is never a
   KILL witness (review 6, R6C-3, R6M-4). Re-proved for version 8's member conditions. *)
Theorem pass_kill_exclusive : forall battery members d,
  ai0c_pass_stmt E O W L R Inv same_obs battery members -> In d members ->
  ~ ai0c_kill_stmt E O W L R Inv same_obs d.
Proof.
  intros battery members d [_ [K [HT [_ Hm]]]] Hin [_ [_ Hall]].
  rewrite Forall_forall in Hm. destruct (Hm d Hin) as [_ [_ H1]]. rewrite (Hall K HT) in H1.
  discriminate.
Qed.

(* Under equality the KILL never fires, whatever Inv: the KILL's own K0 is then a
   treatment. So the KILL is entirely about what same_obs forgets (review 6, R6M-4;
   first proved by review 6's meaning lens, R6MEq.v). Since version 8 equality is also
   not admissible wherever a reached configuration has a twin other than itself
   (eq_not_admissible below). *)
Theorem kill_never_under_eq : forall d, ~ ai0c_kill_stmt E O W L R Inv (@eq (conf R)) d.
Proof.
  intros d [_ [[K0 [Hob [Hdr [Hpin Ho]]]] Hall]].
  assert (HT : Treatment E O W L R Inv (@eq (conf R)) K0).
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
   KILL needs a [twin] other than equality: the KILL's meaning rests on [twin]. *)
Theorem kill_needs_twin : forall d, (forall c c', twin R c c' -> c = c') ->
  ~ ai0c_kill_stmt E O W L R Inv same_obs d.
Proof.
  intros d Htw [Ha [[K0 [Hob [Hdr [Hpin Ho]]]] Hall]].
  assert (Hcl : forall P : conf R -> Prop, ObsClosed R Inv same_obs P).
  { intros P c c' Hi Hi' Hs _ Hp.
    rewrite <- (rst_eq _ _ Htw _ _ (adm_obs_upper _ _ _ _ _ Ha c c' Hi Hi' Hs)). exact Hp. }
  assert (HT : Treatment E O W L R Inv same_obs K0).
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
  ai0c_kill_stmt E O W L R Inv same_obs d -> exists v e, Protocol E O W d v e.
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
  ai0c_pass_stmt E O W L R Inv same_obs battery members ->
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
   it ends with (a confirming pass after rc 0, a retry otherwise), and a pass without a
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
  unfold decide, protocol_loop, max_passes in Ho. cbn [retry] in Ho.
  destruct (kpass L R K cfg B (k_init_files K cfg)) as [w|rc pdf err f1] eqn:Hk1;
    [discriminate|].
  destruct (kpass_exact E O W L R K Hob d cfg B (k_init_files K cfg) rc pdf err f1 Hp Hk1
              (io_fs (w_doc_io W d)) (ob_init _ _ _ _ _ _ Hob d cfg B Hp)) as [fs1 [Hpass Hg]].
  exists rc, pdf, err, fs1. split; [exact Hpass|].
  destruct (k_a0 K cfg f1) as [a|] eqn:Ha.
  - exists cfg, B, f1, a. split; [exact Hp|]. split; [exact Hg|exact Ha].
  - exfalso.
    assert (Hk2 : kpass L R K cfg B f1 = POutside WPreamble) by (unfold kpass; rewrite Ha; reflexivity).
    destruct (rc =? 0)%Z; rewrite Hk2 in Ho; discriminate.
Qed.

(* On a member whose twins halt (TwinsHalt), the closure toward halting twins is the
   UNRESTRICTED closure at every configuration its passes reach from which the model
   halts (review 7, R7C-1). *)
Theorem closed_on_member : forall (K : Kernel L R) d (P : conf R -> Prop),
  ObsAdmissible W L R Inv same_obs -> TwinsHalt W L R Inv same_obs K d ->
  ObsClosed R Inv same_obs P ->
  forall fs, KPass L R K d fs ->
  forall c, Reach R (start R (pass_io W d fs)) c -> Halts R c ->
  forall c', Inv c' -> same_obs c c' -> P c -> P c'.
Proof.
  intros K d P Ha Ht Hc fs Hk c Hr Hh c' Hi' Hs Hp.
  apply (Hc c c'); [|exact Hi'|exact Hs|exact (Ht fs Hk c Hr Hh c' Hi' Hs)|exact Hp].
  exact (inv_reach Ha _ _ (adm_start _ _ _ _ _ Ha d fs) Hr).
Qed.

(* The unrestricted closure implies the closure toward halting twins: restricting it only
   ADDS treatments, so on the KILL side the restriction is conservative toward Stuck
   twins (review 7, R7C-1). *)
Theorem obs_closed_weaker : forall P : conf R -> Prop,
  (forall c c', Inv c -> Inv c' -> same_obs c c' -> P c -> P c') ->
  ObsClosed R Inv same_obs P.
Proof. intros P H c c' Hi Hi' Hs _ Hp. exact (H c c' Hi Hi' Hs Hp). Qed.

(* So a PASS's treatment cannot tell apart, by γ, occurrence or a cached key, any member's
   halting configuration from any of its Inv twins related by same_obs, Stuck twins
   included: PASS (3) no longer rests on the model being Stuck on a twin (review 7,
   R7C-1, R7StuckPass). *)
Theorem pass_closed_on_members : forall battery members,
  ai0c_pass_stmt E O W L R Inv same_obs battery members ->
  exists K : Kernel L R, Treatment E O W L R Inv same_obs K /\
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
  ai0c_pass_stmt E O W L R Inv same_obs battery members ->
  exists K : Kernel L R, Treatment E O W L R Inv same_obs K /\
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

Theorem eq_not_admissible : forall c c', Reached W R c -> twin R c c' -> c' <> c ->
  forall Inv, ~ ObsAdmissible W L R Inv (@eq (conf R)).
Proof.
  intros c c' Hr Ht Hne Inv Ha.
  pose proof (reached_inv W L R Inv (@eq (conf R)) Ha c Hr) as Hi.
  pose proof (adm_inv_lower _ _ _ _ _ Ha c c' Hr Ht) as Hi'.
  apply Hne. symmetry. exact (adm_obs_lower _ _ _ _ _ Ha c c' Hi Hi' Ht).
Qed.

Theorem reached_not_admissible : forall c c', Reached W R c -> twin R c c' -> ~ Reached W R c' ->
  forall same_obs, ~ ObsAdmissible W L R (Reached W R) same_obs.
Proof.
  intros c c' Hr Ht Hn same_obs Ha. exact (Hn (adm_inv_lower _ _ _ _ _ Ha c c' Hr Ht)).
Qed.

End LowerBounds.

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

Definition matches (kv : KVerdict) (v : Verdict) (e : option ErrInfo) : Prop :=
  match kv with
  | KReady => v = VCompiles
  | KNotReady rc pdf err => v = VFails rc pdf /\ e = err
  | KOutside _ => False
  end.

Ltac rw_p :=
  simpl; repeat (match goal with H : ?q ?x = PEnded _ _ _ _ |- context [?q ?x] => rewrite H end; simpl).

Ltac open_rel H :=
  unfold rel_of in H;
  match type of H with
  | match ?ps with _ => _ end => destruct ps eqn:?; [contradiction | destruct H as [? [? [? ?]]]; subst]
  end.

(* Every derivation of LoopRel is retry's answer: no extra verdicts. *)
Lemma loop_sound {Fx : Type} (p : Fx -> PassRes Fx) :
  forall k f v e, LoopRel (rel_of p) k f v e ->
    forall n, (k < max_passes)%nat -> (k + n = max_passes)%nat -> matches (retry p n f) v e.
Proof.
  intros k f v e H. induction H as [k s rc pdf err s' Hp Hrc Hk
                                   | k s rc pdf err s' v e Hp Hrc Hk HL IH
                                   | k s pdf err s' rc2 pdf2 err2 s'' Hp1 Hp2];
    intros n Hlt Hn; unfold max_passes in *.
  - open_rel Hp. assert (n = 1%nat) by lia. subst n. rw_p.
    rewrite (proj2 (Z.eqb_neq _ _) Hrc). simpl. split; reflexivity.
  - open_rel Hp. destruct n as [|[|n]]; try lia. rw_p.
    rewrite (proj2 (Z.eqb_neq _ _) Hrc). simpl.
    pose proof (IH (S n) ltac:(lia) ltac:(lia)) as M. simpl in M. exact M.
  - open_rel Hp1. open_rel Hp2. destruct n as [|n]; try lia. rw_p.
    unfold kverdict_of, verdict_of.
    destruct ((_ =? 0) && _); simpl; [reflexivity | split; reflexivity].
Qed.

(* Every answer of retry is derivable. *)
Lemma loop_complete {Fx : Type} (p : Fx -> PassRes Fx) :
  forall n k f, (S k + n = S max_passes)%nat -> (1 <= n)%nat ->
    (retry p n f = KReady -> exists e, LoopRel (rel_of p) k f VCompiles e) /\
    (forall rc pdf err, retry p n f = KNotReady rc pdf err -> LoopRel (rel_of p) k f (VFails rc pdf) err).
Proof.
  induction n as [|n IH]; intros k f Hn H1; [lia|]. unfold max_passes in *.
  simpl. destruct (p f) as [w|rc pdf err f'] eqn:Ep.
  - split; intros; discriminate.
  - destruct (rc =? 0) eqn:Ez.
    + apply Z.eqb_eq in Ez; subst rc.
      destruct (p f') as [w|rc2 pdf2 err2 f''] eqn:Ep2; [split; intros; discriminate|].
      unfold kverdict_of.
      assert (Hc : forall v e, v = verdict_of rc2 pdf2 -> e = err2 -> LoopRel (rel_of p) k f v e).
      { intros v e -> ->. eapply lr_confirm with (s' := f') (s'' := f'').
        - unfold rel_of; rewrite Ep; repeat split.
        - unfold rel_of; rewrite Ep2; repeat split. }
      split.
      * intros Hr. exists err2. apply Hc; [|reflexivity].
        unfold verdict_of. destruct ((rc2 =? 0) && pdf2); [reflexivity|discriminate].
      * intros rc' pdf' err' Hr. apply Hc; unfold verdict_of;
          destruct ((rc2 =? 0) && pdf2); try discriminate; inversion Hr; reflexivity.
    + apply Z.eqb_neq in Ez. destruct n as [|n].
      * split; [intros; discriminate|]. intros rc' pdf' err' Hr. inversion Hr; subst.
        eapply lr_fail_last with (s' := f'); [unfold rel_of; rewrite Ep; repeat split | assumption | unfold max_passes; lia].
      * destruct (IH (S k) f' ltac:(unfold max_passes; lia) ltac:(lia)) as [IHa IHb].
        split.
        -- intros Hr. destruct (IHa Hr) as [e He]. exists e.
           eapply lr_retry with (s' := f'); [unfold rel_of; rewrite Ep; repeat split | assumption | unfold max_passes; lia | exact He].
        -- intros rc' pdf' err' Hr.
           eapply lr_retry with (s' := f'); [unfold rel_of; rewrite Ep; repeat split | assumption | unfold max_passes; lia | apply IHb; exact Hr].
Qed.

Theorem loop_rel_agrees : loop_rel_agrees_stmt.
Proof.
  intros Fx p f0. unfold protocol_loop. split.
  - split.
    + intros H. apply (proj1 (loop_complete p max_passes 0 f0 ltac:(reflexivity) ltac:(unfold max_passes; lia))); exact H.
    + intros [e H]. pose proof (loop_sound p 0 f0 VCompiles e H max_passes ltac:(unfold max_passes; lia) ltac:(reflexivity)) as M.
      destruct (retry p max_passes f0); simpl in M; try contradiction; try reflexivity.
      destruct M as [M _]; discriminate.
  - intros rc pdf err. split.
    + intros H. apply (proj2 (loop_complete p max_passes 0 f0 ltac:(reflexivity) ltac:(unfold max_passes; lia))); exact H.
    + intros H. pose proof (loop_sound p 0 f0 _ _ H max_passes ltac:(unfold max_passes; lia) ltac:(reflexivity)) as M.
      destruct (retry p max_passes f0); simpl in M; try contradiction; try discriminate.
      destruct M as [M1 M2]. inversion M1; subst; reflexivity.
Qed.

(* Each toy has exactly the verdict its functional test states, and toy_out has none. *)
Lemma rel_of_functional {Fx : Type} (p : Fx -> PassRes Fx) :
  forall s r1 r2, rel_of p s r1 -> rel_of p s r2 -> r1 = r2.
Proof.
  intros s [rc1 pdf1 e1 n1] [rc2 pdf2 e2 n2] H1 H2. unfold rel_of in *.
  destruct (p s); [contradiction|].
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
  exact M.
Qed.
