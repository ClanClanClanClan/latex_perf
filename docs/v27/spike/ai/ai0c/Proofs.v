(* AI-0c part 1, version 6: the PROOF that §10's theorems follow from the Obligations, for
   EVERY Engine, Observation, World, Layout, Resumable and Kernel; that the world premises
   give the per-document ones; what closure under the observer equivalence does to a
   treatment's verdict, and that the KILL fires where the body-start class is split
   (review 5, R5M-1, R5M-5); that PASS and KILL speak only of documents the model decides;
   and that the relational protocol loop agrees with the functional one for every
   deterministic pass.

   Provenance: review 3's composition lens proved version 3's theorems
   (~/.cache/lp-ai0c/review3/composition/r2/Compose.v, 594 lines, audited against the
   byte-identical version 3); review 3's F4 refuter proved the loop agreement
   (refute-f4-x/agree/Agree.v). This file ports both: the stack invariant counts heights
   (lev_coherent_stmt), on reachable configurations, and a hole is the j-th push of its
   argument's tokens (SoundRes Hole). Review 5's meaning lens proved the first form of
   treatment_outside_if_split (review5/meaning/att5/LateBody.v); it is restated here for
   the pinned body start.

   Part A: run lemmas.  Part B: the stack's height.  Part C: the fold invariant and
   kpass_exact_stmt.  Part D: the protocol layer, the corollaries, and treatments.
   Part E: the loop agreement and the toys' unique verdicts.

   What the proof uses, and so what an Obligation must say, is visible below; what it
   discards ([_] patterns) is what NOTE.md §1 calls admission. *)
From Coq Require Import ZArith List Bool Lia.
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

(* ------------------------------------------------------- B. the stack's height *)

Variable x0 : io.
Let s0 := start R x0.

(* At x the stack has a level at depth d (more than d levels). *)
Definition HAt (d : nat) (x : conf R) : Prop :=
  exists lvs, l_stack L (store R x) = Some lvs /\ (d < length lvs)%nat.

Lemma hat_step : lev_coherent_stmt L R -> forall d x y,
  Reach R s0 x -> HAt d x -> step R x = SNext y -> ~ HoleEnd R d y -> HAt d y.
Proof.
  intros Hcoh d x y Hr [lvs [Hl Hlt]] Hstep Hnh.
  destruct (Hcoh x0 x y Hr Hstep) as [lvs0 [lvs1 [Hl0 [Hl1 Hm]]]].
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

Lemma hat_push : lev_coherent_stmt L R -> forall x y lv d,
  Reach R s0 x -> step R x = SNext y -> lev R y = Some (EvPush lv d) ->
  HAt d y /\ exists lvs, l_stack L (store R x) = Some lvs /\ length lvs = d.
Proof.
  intros Hcoh x y lv d Hr Hs Hev.
  destruct (Hcoh x0 x y Hr Hs) as [lvs [lvs1 [Hl0 [Hl1 Hm]]]]. rewrite Hev in Hm.
  destruct Hm as [Hlen Hlen1]. split.
  - exists lvs1. split; [exact Hl1|lia].
  - exists lvs. split; assumption.
Qed.

Lemma hat_clear : lev_coherent_stmt L R -> forall d a b,
  Reach R s0 a -> HAt d a -> Clear (fun z => ~ HoleEnd R d z) a b -> HAt d b.
Proof.
  intros Hcoh d a b Hr Ha H. revert Hr Ha.
  induction H as [c|c c1 c' Hs Hp Hc IH]; intros Hr Ha; [assumption|].
  apply IH; [eapply reach_snoc; eauto|]. eapply hat_step; eauto.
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
    HAt d c_h /\ Reach R s0 c_h /\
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

Lemma incl_depths : lev_coherent_stmt L R -> forall fr x lvs, FramesIncl fr x ->
  l_stack L (store R x) = Some lvs -> Forall (fun d => (d < length lvs)%nat) (map fst fr).
Proof.
  intros Hcoh. induction fr as [|[d k] fr IH]; intros x lvs Hi Hl; [constructor|].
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
  (forall fr a c, Reach R s0 c -> k_gamma K a c -> AtBoundary L R c -> FramesExcl fr c ->
     fold L R K n B fr a = PEnded rc pdf err f' -> Goal rc pdf err f' c) /\
  (forall fr a c r B0 u c0, Reach R s0 c -> k_gamma K a c -> FramesIncl fr c ->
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
      destruct (IHf fr _ c' (reach_trans _ _ _ Hr (until_reach _ _ _ _ Hu)) Hg'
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
      assert (Hr2 : Reach R s0 x2) by (eapply reach_trans; [exact Hr|eapply clear_reach; exact Hcx2]).
      assert (Hrh : Reach R s0 c_h) by (eapply reach_snoc; [exact Hr2|exact Hs2]).
      destruct (hat_push (ob_lev _ _ _ _ _ _ Hob) _ _ _ _ Hr2 Hs2 Hev)
        as [Hhh [lvs [Hlx2 Hlen]]].
      assert (Hdep : k_depth K (k_apply K a w_h) = d).
      { destruct (ob_depth _ _ _ _ _ _ Hob _ _ Hgh) as [lvs1 [Hl1 Hlen1]].
        destruct (ob_lev _ _ _ _ _ _ Hob x0 x2 c_h Hr2 Hs2) as [lvs' [lvs1' [Hl' [Hl1' Hm]]]].
        rewrite Hev in Hm. destruct Hm as [_ Hlen'].
        assert (Hsame : lvs1 = lvs1') by congruence. subst lvs1. lia. }
      assert (Hfrh : FramesExcl ((k_depth K (k_apply K a w_h), k) :: fr) c_h).
      { split.
        - exists c_h. split; [|left; reflexivity]. rewrite Hdep.
          exists lv, B0, u, c0. split; [exact Hev|]. split; [exact Hhh|]. split; [exact Hrh|].
          split; [|exact Hcont].
          pose proof (incl_depths (ob_lev _ _ _ _ _ _ Hob) _ _ _ Hfx2 Hlx2) as Hds.
          rewrite Hlen in Hds. exact Hds.
        - eapply incl_snoc_excl; [exact Hfx2|exact Hs2]. }
      destruct (IHf _ _ c_h Hrh Hgh (lev_atb _ _ Hev) Hfrh Hres) as [st [Hh Hrest]].
      exists st. split; [|exact Hrest]. eapply step_halts; [exact Hcx2|exact Hs2|exact Hh].
Qed.

End Compose.

Theorem kpass_exact : forall E O W L R K, kpass_exact_stmt E O W L R K.
Proof.
  intros E O W L R K Hob d cfg B f rc pdf err f' Hparse Hk fs Hgf.
  unfold kpass in Hk. destruct (k_a0 K cfg f) as [a|] eqn:Ha0; [|discriminate].
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B f fs a Hparse Hgf Ha0)
    as [c [Hu [Hb [_ Hg]]]].
  set (x0 := pass_io W d fs).
  destruct (proj1 (main E O W L R K x0 Hob B rc pdf err f' (k_fuel K)) [] a c
              (until_reach _ _ _ _ _ Hu) Hg Hb I Hk)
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
Proof. intros E O W inst oracle H d Hin v e Hp v' Ho. exact (proj2 (H d Hin v e Hp) v' Ho). Qed.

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

Section TreatmentFacts.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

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

(* An admissible observer equivalence keeps the boundaries. *)
Lemma admissible_boundary : ObsAdmissible W L R Inv same_obs ->
  forall c c', same_obs c c' -> AtBoundary L R c -> AtBoundary L R c'.
Proof.
  intros [_ [_ [_ [_ Hk]]]] c c' Hs Hb.
  destruct (Hk c c' Hs) as [Hd [Hl [Hp [Hst _]]]].
  destruct Hb as [[m [l [co [s [t [p [Hd0 Hst0]]]]]]] |
                 [[ty [sp [r [dep [p [Hd0 [below [Hst0 Hlen]]]]]]]] |
                 [[e He] | [b Hb]]]].
  - left. rewrite Hd0 in Hd. destruct (dispatch R c') as [p'|] eqn:Hd'; [|discriminate].
    rewrite Hst0 in Hst. destruct (l_stack L (store R c')) as [lvs'|] eqn:Hl'; [|discriminate].
    injection Hst as Hst. symmetry in Hst.
    destruct (shape_bnd _ _ _ _ _ _ Hst) as [tau' [m' [l' [co' [s' Heq]]]]].
    exists m', l', co', s', tau', p'. split; [exact Hd'|]. rewrite Hl', Heq. reflexivity.
  - right; left. rewrite Hd0 in Hd. destruct (dispatch R c') as [p'|] eqn:Hd'; [|discriminate].
    rewrite Hst0 in Hst. destruct (l_stack L (store R c')) as [lvs'|] eqn:Hl'; [|discriminate].
    injection Hst as Hst. destruct lvs' as [|x below']; simpl in Hst; [discriminate|].
    destruct x as [|m' l' co' s'|ty' sp' r']; simpl in Hst; try discriminate.
    injection Hst as Hty Hbelow. subst ty'.
    exists ty, sp', r', dep, p'. split; [exact Hd'|]. exists below'. split; [exact Hl'|].
    rewrite <- Hlen. rewrite <- (map_length lv_shape below), <- (map_length lv_shape below').
    rewrite Hbelow. reflexivity.
  - right; right; left. rewrite He in Hl. destruct (lev R c') as [e'|]; [exists e'; reflexivity|].
    destruct e; discriminate.
  - right; right; right. rewrite Hb in Hp. destruct (pb R c') as [b'|]; [exists b'; reflexivity|].
    discriminate.
Qed.

(* The per-case fact: the case the fold selects for abstract state a, at a boundary where u
   occurs, is sound at every configuration of Inv that same_obs relates to it. It is
   cache_sound moved along the closure, and says nothing about verdicts (review 5,
   R5M-5); treatment_outside_if_split below is what closure does to a verdict. *)
Theorem treatment_case_blind : forall K : Kernel L R,
  ObsAdmissible W L R Inv same_obs -> Treatment E O W L R Inv same_obs K ->
  forall key cs B u a c c' r,
    In (key, cs) (k_cache K) -> k_sk_eqb K (key_kind key) (sg_kind u) = true ->
    k_key_agrees K a key = true ->
    select L R K a u cs = SelOk _ r ->
    k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    Inv c -> Inv c' -> same_obs c c' ->
    SoundRes O L R K (SegEnd L R K (k_open K a) B u c') u a c' r.
Proof.
  intros K Ha [Hob [_ [_ [Hg [Ho Hk]]]]] key cs B u a c c' r Hin Hsk Hka Hsel Hgc Hbc Hoc
         Hi Hi' Hs.
  assert (Hg' : k_gamma K a c') by exact (Hg a c c' Hi Hi' Hs Hgc).
  assert (Hb' : AtBoundary L R c') by exact (admissible_boundary Ha c c' Hs Hbc).
  assert (Ho' : k_occurs K B u c') by exact (Ho B u c c' Hi Hi' Hs Hoc).
  eapply (ob_cache _ _ _ _ _ _ Hob key cs Hin B u c' a r Hsk); try eassumption.
  - exact (ob_keys _ _ _ _ _ _ Hob a key c' Hka Hg').
  - exact (select_firstcase L R K (ob_guard _ _ _ _ _ _ Hob) a u cs r B c' Hsel Hg' Hb' Ho').
Qed.

Lemma until_det : forall (P Q : conf R -> Prop) a b1 b2,
  Until R P Q a b1 -> Until R P Q a b2 -> b1 = b2.
Proof.
  intros P Q a b1 b2 H1. revert b2.
  induction H1 as [c c1 Hq Hs Hp | c c1 c' Hq Hs Hnp Hu IH]; intros b2 H2;
    inversion H2 as [c0 c2 Hq' Hs' Hp' | c0 c2 c3 Hq' Hs' Hnp' Hu']; subst;
    rewrite Hs in Hs'; injection Hs' as <-; try reflexivity; try contradiction.
  apply IH. exact Hu'.
Qed.

Lemma until_iff : forall (P P' Q : conf R -> Prop) a b,
  (forall x, P x <-> P' x) -> Until R P Q a b -> Until R P' Q a b.
Proof.
  intros P P' Q a b Hiff H. induction H as [c c1 Hq Hs Hp | c c1 c' Hq Hs Hnp Hu IH].
  - eapply until_one; [exact Hq|exact Hs|apply Hiff; exact Hp].
  - eapply until_more; [exact Hq|exact Hs| |exact IH]. intros Hp. apply Hnp, Hiff, Hp.
Qed.

Lemma retry_first_outside : forall {Fx : Type} (pass : Fx -> PassRes Fx) n f w,
  pass f = POutside w -> retry pass (S n) f = KOutside w.
Proof. intros Fx pass n f w H. simpl. rewrite H. reflexivity. Qed.

(* What closure does to a verdict: a treatment is Outside on every document whose
   body-start class is split. Only the closure of γ, the pinned body start and the
   admissible boundary are used. *)
Theorem treatment_outside_if_split : forall d,
  ObsAdmissible W L R Inv same_obs -> BodySplit O W L R same_obs d ->
  forall K : Kernel L R, Treatment E O W L R Inv same_obs K ->
    is_outside (decide_doc L R K d) = true.
Proof.
  intros d Ha [c [c' [Hu [Hr' [Hs Hn]]]]] K [Hob [_ [[Hpin _] [Hg _]]]].
  pose proof Ha as [HInv _].
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  destruct (kpass L R K cfg B (k_init_files K cfg)) as [w|rc pdf err f'] eqn:Hk.
  { rewrite (retry_first_outside _ 2 _ _ Hk). reflexivity. }
  exfalso. apply Hn.
  unfold kpass in Hk. destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0;
    [|discriminate].
  set (fs := io_fs (w_doc_io W d)) in *.
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B _ fs a Hp Hinit Ha0) as [c0 [Hu0 [Hb0 [_ Hg0]]]].
  assert (Hu0' : Until R (BodyStart L R d) (fun _ => True) (start R (pass_io W d fs)) c0)
    by (eapply until_iff; [|exact Hu0]; intros x; apply (Hpin d cfg B Hp x)).
  pose proof (until_det _ _ _ _ _ Hu Hu0') as <-.
  assert (Hrc : Reached W R c) by (exists d, fs; eapply until_reach; exact Hu).
  assert (Hgc' : k_gamma K a c') by exact (Hg a c c' (HInv c Hrc) (HInv c' Hr') Hs Hg0).
  assert (Hbc' : AtBoundary L R c') by exact (admissible_boundary Ha c c' Hs Hb0).
  destruct Hr' as [d' [fs' Hreach']].
  destruct (proj1 (main E O W L R K (pass_io W d fs) Hob B rc pdf err f' (k_fuel K)) [] a c
              (until_reach _ _ _ _ _ Hu) Hg0 Hb0 I Hk) as [st [Hh [Hpdf [Herr _]]]].
  destruct (proj1 (main E O W L R K (pass_io W d' fs') Hob B rc pdf err f' (k_fuel K)) [] a c'
              Hreach' Hgc' Hbc' I Hk) as [st' [Hh' [Hpdf' [Herr' _]]]].
  exists rc, pdf, err. split; [exists st|exists st']; auto.
Qed.

(* So the KILL fires on a document the model decides wherever its body-start class is
   split (Split.v builds one). *)
Theorem kill_of_split : forall d,
  ObsAdmissible W L R Inv same_obs -> BodySplit O W L R same_obs d ->
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) ->
  ai0c_kill_stmt E O W L R Inv same_obs d.
Proof.
  intros d Ha Hsplit HK0. split; [exact Ha|]. split; [exact HK0|].
  intros K HK. exact (treatment_outside_if_split d Ha Hsplit K HK).
Qed.

(* A document whose main file has no literal \begin{document} has no body start, so no
   pinned kernel decides it: it is neither a PASS member nor a KILL witness. *)
Theorem pinned_needs_body_start : forall (K : Kernel L R) d,
  Pinned W L R K -> Obligations E O W L R K -> body_pos (d_main d) = None ->
  is_outside (decide_doc L R K d) = true.
Proof.
  intros K d [Hpin _] Hob Hnone.
  unfold decide_doc. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|reflexivity].
  unfold decide, protocol_loop, max_passes.
  destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0.
  - exfalso.
    destruct (ob_a0 _ _ _ _ _ _ Hob d cfg B _ _ a Hp (ob_init _ _ _ _ _ _ Hob d cfg B Hp) Ha0)
      as [c [Hu _]].
    destruct (until_inv _ _ _ _ _ Hu) as [_ [x [_ [_ Hbs]]]].
    destruct (proj1 (Hpin d cfg B Hp c) Hbs) as [bl [bc [Hb _]]]. congruence.
  - rewrite (retry_first_outside _ 2 _ WPreamble); [reflexivity|].
    unfold kpass. rewrite Ha0. reflexivity.
Qed.

(* A KILL is about a document the model gives a verdict (so not a Stuck site, F21). *)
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
  apply Forall_forall. intros d Hin. rewrite Forall_forall in Hm. pose proof (Hm d Hin) as Ho.
  destruct (decider_exact E O W L R K Hob d Ho) as [HR HN].
  destruct (decide_doc L R K d) as [|rc pdf err|w] eqn:Hd; try discriminate.
  - destruct (proj1 HR eq_refl) as [e He]. eauto.
  - exists (VFails rc pdf), err. exact (proj1 (HN rc pdf err) eq_refl).
Qed.

End TreatmentFacts.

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
