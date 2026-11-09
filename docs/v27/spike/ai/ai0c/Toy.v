(* AI-0c part 1, version 5: the Obligations, the DesignRequirements and the Treatment of
   §10b hold TOGETHER for a toy, with a verdict that is not Outside. Two things follow.

   1. The statements are not contradictory: a kernel exists that meets every one of them.
   2. They do not discriminate on their own (review 3, H1, M4). The toy's step* has no
      intermediate configurations: one step runs the whole job at the next fuel. Under it
      no hole, no page-builder entry and no scan can occur, every configuration looks
      alike, and a kernel with one cache entry whose read set is EMPTY is a Treatment even
      for the coarsest admissible [same_obs] (all configurations alike): PASS (2) and (3)
      hold for it (toy_pass) and the KILL cannot fire (toy_no_kill). So what the side
      claims mean, and whether AI-0c's PASS (3) and KILL can discriminate, rest on AI-7's
      step* being pdfTeX's program, statement by statement: NOTE.md §5 lists that as
      trusted.

   Provenance: review 3's new-vacuity lens (~/.cache/lp-ai0c/review3/newvac/orig/NonVac.v),
   ported to version 4 and extended to the DesignRequirements and the Treatment. *)
From Coq Require Import ZArith List Bool PArray Uint63 Lia.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= A. a step* with no intermediate states *)
Section Deep.
Variable E : Engine.

Definition dconf : Type := (io * nat)%type.

Definition dstep (c : dconf) : StepRes dconf :=
  match job E (snd c) (fst c) with
  | EHalt code st => SHalted code st
  | EStk s st => if stuck_is_fuel s then SNext (fst c, S (snd c)) else SStuck s st
  | EOk _ _ => SNext (fst c, S (snd c))
  end.

Definition Rdeep : Resumable :=
  mkRes dconf (fun c => e_init E (fst c)) (fun x => (x, O)) dstep
        (fun _ => Some None) (fun _ => None) (fun _ => None) (fun _ => None).

Lemma dstep_eq : forall c, step Rdeep c = dstep c.
Proof. reflexivity. Qed.

Lemma dstep_fst : forall c c1, dstep c = SNext c1 -> fst c1 = fst c.
Proof.
  intros [x n] c1 Hs. unfold dstep in Hs. cbn [fst snd] in Hs.
  destruct (job E n x) as [v st'|c' st'|s' st']; try discriminate.
  - injection Hs as <-. reflexivity.
  - destruct (stuck_is_fuel s'); [injection Hs as <-; reflexivity|discriminate].
Qed.

Hypothesis Hfm : fuel_monotone_stmt E.

Lemma deep_halts_fwd : forall x code st f,
  job E f x = EHalt code st ->
  forall k n, (n + k = f)%nat -> HaltsBefore Rdeep (fun _ => False) (fun _ => True) (x, n) code st.
Proof.
  intros x code st f Hj k. induction k as [|k IH]; intros n Hn.
  - rewrite Nat.add_0_r in Hn. subst n. apply hb_now; [exact I|]. rewrite dstep_eq. unfold dstep.
    cbn [fst snd]. rewrite Hj. reflexivity.
  - destruct (job E n x) as [v st'|c' st'|s st'] eqn:Jn.
    + exfalso. assert (H := Hfm x n f ltac:(lia)). rewrite Jn in H.
      specialize (H eq_refl). rewrite Hj in H. discriminate.
    + assert (H := Hfm x n f ltac:(lia)). rewrite Jn in H. specialize (H eq_refl).
      rewrite Hj in H. injection H as -> ->. apply hb_now; [exact I|]. rewrite dstep_eq; unfold dstep.
      cbn [fst snd]. rewrite Jn. reflexivity.
    + destruct (stuck_is_fuel s) eqn:Hs.
      * eapply hb_more with (c1 := (x, S n)); [exact I| |intros []|].
        -- rewrite dstep_eq; unfold dstep; cbn [fst snd]. rewrite Jn, Hs. reflexivity.
        -- apply IH. lia.
      * exfalso. assert (H := Hfm x n f ltac:(lia)). rewrite Jn in H. cbn in H.
        rewrite Hs in H. specialize (H eq_refl). rewrite Hj in H. discriminate.
Qed.

Lemma deep_halts_bwd : forall c code st,
  HaltsBefore Rdeep (fun _ => False) (fun _ => True) c code st ->
  exists fuel, job E fuel (fst c) = EHalt code st.
Proof.
  intros c code st H. induction H as [c code st _ Hs|c c1 code st _ Hs _ _ IH].
  - destruct c as [x n]. rewrite dstep_eq in Hs; unfold dstep in Hs; cbn [fst snd] in Hs.
    destruct (job E n x) as [v st'|c' st'|s st'] eqn:J; try discriminate.
    + injection Hs as -> ->. exists n. exact J.
    + destruct (stuck_is_fuel s); discriminate.
  - rewrite (dstep_fst c c1 Hs) in IH. exact IH.
Qed.

Lemma deep_stuck_fwd : forall x s st f,
  job E f x = EStk s st -> stuck_is_fuel s = false ->
  forall k n, (n + k = f)%nat -> StuckFrom Rdeep (x, n) s st.
Proof.
  intros x s st f Hj Hnf k. induction k as [|k IH]; intros n Hn.
  - rewrite Nat.add_0_r in Hn. subst n. apply sf_now. rewrite dstep_eq; unfold dstep; cbn [fst snd].
    rewrite Hj, Hnf. reflexivity.
  - destruct (job E n x) as [v st'|c' st'|s' st'] eqn:Jn.
    + exfalso. assert (H := Hfm x n f ltac:(lia)). rewrite Jn in H.
      specialize (H eq_refl). rewrite Hj in H. discriminate.
    + exfalso. assert (H := Hfm x n f ltac:(lia)). rewrite Jn in H.
      specialize (H eq_refl). rewrite Hj in H. discriminate.
    + destruct (stuck_is_fuel s') eqn:Hs.
      * eapply sf_more with (c1 := (x, S n)).
        -- rewrite dstep_eq; unfold dstep; cbn [fst snd]. rewrite Jn, Hs. reflexivity.
        -- apply IH. lia.
      * assert (H := Hfm x n f ltac:(lia)). rewrite Jn in H. cbn in H.
        rewrite Hs in H. specialize (H eq_refl). rewrite Hj in H.
        injection H as -> ->. apply sf_now. rewrite dstep_eq; unfold dstep; cbn [fst snd].
        rewrite Jn, Hnf. reflexivity.
Qed.

Lemma deep_stuck_bwd : forall c s st, StuckFrom Rdeep c s st ->
  exists fuel, job E fuel (fst c) = EStk s st /\ stuck_is_fuel s = false.
Proof.
  intros c s st H. induction H as [c s st Hs|c c1 s st Hs _ IH].
  - destruct c as [x n]. rewrite dstep_eq in Hs; unfold dstep in Hs; cbn [fst snd] in Hs.
    destruct (job E n x) as [v st'|c' st'|s' st'] eqn:J; try discriminate.
    destruct (stuck_is_fuel s') eqn:Hf; [discriminate|]. injection Hs as -> ->.
    exists n. split; assumption.
  - rewrite (dstep_fst c c1 Hs) in IH. exact IH.
Qed.

Theorem deep_ai7 : ai7_agrees_stmt E Rdeep.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. exact (deep_halts_fwd x code st f Hj f O eq_refl).
    + intros H. exact (deep_halts_bwd _ _ _ H).
  - intros s st. split.
    + intros [f [Hj Hnf]]. exact (deep_stuck_fwd x s st f Hj Hnf f O eq_refl).
    + intros H. exact (deep_stuck_bwd _ _ _ H).
Qed.

Theorem deep_lev : forall L, (forall x, exists lvs, l_stack L (e_init E x) = Some lvs) ->
  lev_coherent_stmt L Rdeep.
Proof.
  intros L HL x c c1 _ Hs. rewrite dstep_eq in Hs.
  pose proof (dstep_fst c c1 Hs) as Hc1.
  destruct (HL (fst c)) as [lvs Hl]. exists lvs, lvs. cbn. rewrite Hc1.
  split; [exact Hl|]. split; [exact Hl|]. reflexivity.
Qed.

Theorem deep_no_hole : forall O L (K : Kernel L Rdeep) endP u a c i j w_h k,
  ~ SoundRes O L Rdeep K endP u a c (Hole i j w_h k).
Proof.
  intros O L K endP u a c i j w_h k H. cbn in H.
  destruct H as [arg [c_h [lv [d [_ [_ [Hev _]]]]]]]. discriminate.
Qed.

Theorem deep_no_page : forall c, ~ PageStart Rdeep c.
Proof. intros c H. discriminate. Qed.

Theorem deep_no_holeend : forall d c, ~ HoleEnd Rdeep d c.
Proof. intros d c [lv H]. discriminate. Qed.

Theorem deep_no_scan : forall c, ~ is_scan Rdeep c.
Proof. intros c [p [ts H]]. discriminate. Qed.

End Deep.

(* ======================================================================= B. a toy engine and world *)

Definition io0 : io := mkio [] [] [] true [] 0 [] [] [] [] [] [] [] [].

(* main = one procedure whose body is an external call; the external is exit(0) *)
Definition toy_proc : proc := mkproc [] 1%uint63 None (SExt 0%uint63 []).
Definition Etoy : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => EHalt 0 st) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

Lemma toy_job0 : forall x, job Etoy 0 x = EStk StFuel (e_init Etoy x).
Proof. reflexivity. Qed.
Lemma toy_job1 : forall x, exists st, job Etoy 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma toy_job2 : forall x, exists st, job Etoy 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.

Definition toy_halt_state (x : io) : state :=
  match job Etoy 3 x with EHalt _ st => st | _ => e_init Etoy x end.

Lemma toy_job3 : forall f x, job Etoy (S (S (S f))) x = EHalt 0 (toy_halt_state x).
Proof. intros f x. reflexivity. Qed.

Theorem toy_fuel : fuel_monotone_stmt Etoy.
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite toy_job0 in Hnf. discriminate.
  - destruct (toy_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (toy_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !toy_job3. reflexivity.
Qed.

Definition Otoy : Observation := mkObs (fun _ => true) (fun _ => None) (fun _ => []).

(* A pass starts from exactly the files it is given (world_clears_stmt holds). *)
Definition with_fs (x : io) (fs : fsnap) : io :=
  mkio (io_out x) (io_stdin x) (io_argv x) (io_char_signed x) (io_files x)
       (io_next_handle x) fs (io_env x) (io_kpse x) (io_kpsefind x) (io_in x) (io_gz x)
       (io_clock x) (io_cstate x).
Definition Wtoy : World := mkWorld (fun _ => io0) with_fs (fun _ fs => fs) (fun _ => []).

Definition Ltoy : Layout :=
  mkLayout (fun _ => Some [LvToks tt_backed_up 0 []]) (fun _ _ => None) (fun _ _ => None)
           (fun _ _ => None) (fun _ => None) (fun _ => Some 0) [].

Definition Rtoy : Resumable := Rdeep Etoy.

Definition Ktoy : Kernel Ltoy Rtoy :=
  mkKernel Ltoy Rtoy unit unit unit unit unit unit Doc unit unit
    (fun d => Some (d, tt))                                   (* k_parse *)
    (fun _ => tt) (fun _ _ => Some tt) (fun _ _ => tt) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))                         (* k_cut *)
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]              (* k_cache: an EMPTY read set *)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => O) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ _ => True) (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])                            (* k_occurs: the cut segment *)
    (fun _ _ _ _ => False)                                    (* k_segend *)
    (fun _ _ c => snd c = 1%nat)                              (* k_body_start *)
    (fun d => mkInst (e_rev Etoy) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma toy_halts_from : forall x n endP,
  (forall c, ~ endP c) ->
  HaltsBefore Rtoy endP (fun _ => True) (x, n) 0 (toy_halt_state x).
Proof.
  intros x n endP Hn.
  assert (Hgen : forall k m, (m + k = 3)%nat \/ (3 <= m)%nat ->
            HaltsBefore Rtoy endP (fun _ => True) (x, m) 0 (toy_halt_state x)).
  { induction k as [|k IH]; intros m Hm.
    - apply hb_now; [exact I|].
      destruct m as [|[|[|m]]]; try lia. reflexivity.
    - destruct m as [|[|[|m]]].
      + eapply hb_more with (c1 := (x, 1%nat)); [exact I| |apply Hn|].
        * reflexivity.
        * apply IH. lia.
      + eapply hb_more with (c1 := (x, 2%nat)); [exact I| |apply Hn|].
        * reflexivity.
        * apply IH. lia.
      + eapply hb_more with (c1 := (x, 3%nat)); [exact I| |apply Hn|].
        * reflexivity.
        * apply IH. lia.
      + apply hb_now; [exact I|]. reflexivity. }
  destruct (Nat.le_gt_cases 3 n) as [H3|H3].
  - apply (Hgen 0%nat n). right; exact H3.
  - apply (Hgen (3 - n)%nat n). left; lia.
Qed.

Theorem toy_obligations : Obligations Etoy Otoy Wtoy Ltoy Rtoy Ktoy.
Proof.
  constructor.
  - exact toy_fuel.
  - exact (deep_ai7 Etoy toy_fuel).
  - apply deep_lev. intros x. eexists. reflexivity.
  - (* cache_sound: the one entry, empty key *)
    intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ _ _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct pre as [|e pre].
    + injection Hcs as _ <- _. cbn. destruct c as [x n].
      exists (toy_halt_state x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply toy_halts_from. intros c' [Hs|[Hp|[d [Hd _]]]]; [exact Hs|discriminate|exact Hd].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. exists [LvToks tt_backed_up 0 []]. split; reflexivity.
  - intros a d c H. discriminate.
  - (* a0_sound *)
    intros d cfg B f fs a _ _ _. exists (pass_io Wtoy d fs, 1%nat). split.
    + apply until_one; [exact I|reflexivity|reflexivity].
    + split.
      * right; left. exists tt_backed_up, 0, [], O, None. split; [reflexivity|].
        exists []. split; reflexivity.
      * split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|exact I].
  - intros d cfg B _. exact I.
  - intros d cfg B H. injection H as <- _. repeat split.
Qed.

Theorem toy_design : DesignRequirements Wtoy Ltoy Rtoy Ktoy.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - intros B u c c' Hp. discriminate.
  - intros d fs. reflexivity.
Qed.

(* Even the coarsest observer equivalence admits this kernel: the step* is too coarse
   for "without concrete layout" to mean anything (NOTE.md §5). *)
Theorem toy_treatment : Treatment Etoy Otoy Wtoy Ltoy Rtoy (fun _ _ => True) Ktoy.
Proof.
  split; [exact toy_obligations|]. split; [exact toy_design|].
  split; [intros a c c' _ _; exact I|]. split; [intros B u c c' _ H; exact H|].
  intros key cs Hin c c' _ _. destruct Hin as [Heq|[]]. injection Heq as <- <-.
  unfold KeyHolds. constructor.
Qed.

Theorem toy_ready : forall d, decide_doc Ltoy Rtoy Ktoy d = KReady.
Proof. intros d. reflexivity. Qed.

Lemma toy_admissible : ObsAdmissible Ltoy Rtoy (fun _ _ => True).
Proof. intros c c' _. repeat split. Qed.

(* PASS (2) and (3) hold for the toy with the coarsest observer equivalence... *)
Theorem toy_pass : forall members,
  ai0c_pass_stmt Etoy Otoy Wtoy Ltoy Rtoy (fun _ _ => True) [] members.
Proof.
  intros members. split; [exact toy_admissible|]. exists Ktoy.
  split; [exact toy_treatment|]. split; [intros w []|].
  apply Forall_forall. intros d _. rewrite toy_ready. reflexivity.
Qed.

(* ...and the KILL cannot fire on any document: the toy kernel is a treatment that
   decides it. *)
Theorem toy_no_kill : forall d, ~ ai0c_kill_stmt Etoy Otoy Wtoy Ltoy Rtoy (fun _ _ => True) d.
Proof.
  intros d [_ [_ Hall]]. pose proof (Hall Ktoy toy_treatment) as H.
  rewrite toy_ready in H. discriminate.
Qed.

Theorem toy_protocol : forall d, Protocol Etoy Otoy Wtoy d VCompiles None.
Proof.
  intros d. unfold Protocol. change VCompiles with (verdict_of 0 true).
  apply lr_confirm with (pdf := true) (err := None) (s' := []) (s'' := []).
  - exists 3%nat, 0, (toy_halt_state (pass_io Wtoy d (io_fs (w_doc_io Wtoy d)))).
    split; [apply toy_job3|reflexivity].
  - exists 3%nat, 0, (toy_halt_state (pass_io Wtoy d [])). split; [apply toy_job3|reflexivity].
Qed.
