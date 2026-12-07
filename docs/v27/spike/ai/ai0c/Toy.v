(* AI-0c part 1, version 25 (version 24's but for this header; version 24 was version 23's but for its header; version 23 was version 22's but for its header; version 22 was version 21's but for its header; version 21 was version 20's but for its header; version 20
   was version 19's but for its header; version 19 was version 18's but for its header; version 18 was version 17's but for
   its header; version 17 was version 16's but for its header, Rtoy's dstuck field, fun _ _ => False, and toy_twins_halt's
   dstuck conjunct, which that field makes trivial; version 16 was version 15's, and so version 14's, but for its header;
   version 14, part 2a, was version 13's but for the Resumable's dcall (None: no decision call) and dout (no outcome) in
   place of twin (equality), DesignRequirements' dr_call, and version 14's statements: Treatment with DecAfterBody at calls
   and CallsCovered, both from nocall_after_body and nocall_calls_covered; twinD and doutD are empty, so pdfTeX_L is the
   toy's own step, and toy_pass_meaning is version 14's pass_meaning). Version 13 (version 12's but for the Resumable's
   dret (None: the toy has no decision return) and twin's legality argument, the DesignRequirements' dr_dec, and the
   statements under pdfTeX_L: ObsAdmissible, Treatment (with DecAfterBody), LTwinsHalt, PASS and KILL of §10c at every
   legality, and toy_pass_meaning; version 12 was version 11's but for two bullets of toy_admissible and of
   toy_obs_not_admissible's chain, for ObsAdmissible's bounds over twinK, which is equality
   here; version 11's was 10's but for dr_page's second conjunct in toy_design and the twin
   sentence below): the Obligations, the DesignRequirements and the Treatment
   of §10b hold TOGETHER for a toy, with a verdict that is not Outside. Two things follow.

   1. The statements are not contradictory: a kernel exists that meets every one of them,
      with its body start pinned: never later than the end of the unique literal
      \begin{document} (review 5, R5M-1; review 6, F6-2), for an admissible (Inv,
      same_obs) whose Inv is an invariant of every pass (review 6, R6C-2).
   2. They do not discriminate on their own (review 3, H1, M4). The toy's step* has no
      intermediate configurations: one step runs the whole job at the next fuel. Under it
      no hole, no page-builder entry and no scan can occur, and no node list can differ,
      so AI-7's twin relation (AI0c.v §3, review 7's R7F-2) is EQUALITY: a
      configuration's only twin is itself (the toy's own instance of the abstract relation,
      not pdfTeX_L's generated twin of AI0c.v §3, since version 11). Since version 9 ObsAdmissible bounds the
      observer equivalence and the invariant from ABOVE by that relation too (review 8,
      R8F-2), so the only admissible Inv is [Inv := Reached] (inv_determined, for twin :=
      eq), on which the only admissible [same_obs] is equality (toy_admissible): version 8's
      "coarsest admissible same_obs", obs_toy, related configurations of different
      documents and is no longer admissible for any Inv (toy_obs_not_admissible). Under
      that one pair a kernel with one cache entry whose read set is EMPTY is a Treatment
      (toy_treatment): PASS (2) and (3) hold for it on every battery its protocol grades
      (toy_pass) and the KILL cannot fire (toy_no_kill; also kill_never_under_eq and
      kill_needs_twin). With the body start pinned, what remains for AI-0c's PASS (3) and
      KILL to discriminate rests on two things: AI-7's step* being pdfTeX's program,
      statement by statement, with its twin relation relating what layout decides, and
      part (3)'s [same_obs] (NOTE.md §5, §6; review 6, R6C-3). Split.v shows the KILL
      firing on a finer step* where a forgotten node list decides the outcome.

   Every configuration of the toy halts, so every PASS member has halting twins
   (toy_twins_halt) and reaches its body start on every pass (toy_reaches_body).

   The toy's job carries the main file's text in io_stdin, and its Layout reads the main
   file's position from it: that is the TOY's binding of d_main to the engine's input
   only. pdfTeX never reads its main file from stdin; for the real engine d_main is the
   bytes of the file opened for the toplevel name, a trusted binding (AI0c.v §1, NOTE.md
   §5; review 6, F6-4).

   Provenance: review 3's new-vacuity lens (~/.cache/lp-ai0c/review3/newvac/orig/NonVac.v),
   ported to version 4 and extended to the DesignRequirements and the Treatment; version
   9's toy_obs_not_admissible is review 8's toy_obs_not_upper (review8/fresh/upper/Upper.v)
   with the upper bound as ObsAdmissible's field. *)
From Coq Require Import ZArith List Bool PArray Uint63 Lia Relation_Operators.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c Proofs.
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

(* Every configuration but the job's start is a dispatch point: as in pdfTeX, the start
   (before initialization) is not one. The start's store is the engine's initial state;
   every later configuration's store is that state marked by fsp = 1, so a Layout can
   tell the job's start from the rest (since version 7 the body start is read at any
   configuration, not only at dispatch points). *)
Definition past (st : state) : state := mkst (heap st) (hp st) (fp st) 1 (st_io st).
Definition dstore (c : dconf) : state :=
  match snd c with O => e_init E (fst c) | S _ => past (e_init E (fst c)) end.

Definition Rdeep : Resumable :=
  mkRes dconf dstore (fun x => (x, O)) dstep
        (fun c => if Nat.eqb (snd c) 0 then None else Some None)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun _ => None) (fun _ => None)                   (* no decision return, no call *)
        (fun _ _ _ => False)
        (fun _ _ => False).                             (* dout: no call, so no outcome *)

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

(* With no stack events, the height is coherent on EVERY step (so on every step from any
   Inv) when the Layout reads stacks of one height from every state. *)
Theorem deep_height : forall L n, (forall st, exists lvs, l_stack L st = Some lvs /\ List.length lvs = n) ->
  forall c c1, step Rdeep c = SNext c1 -> HeightStep L Rdeep c c1.
Proof.
  intros L n HL c c1 _.
  destruct (HL (store Rdeep c)) as [lvs [Hl Hn]]. destruct (HL (store Rdeep c1)) as [lvs1 [Hl1 Hn1]].
  exists lvs, lvs1. split; [exact Hl|]. split; [exact Hl1|]. cbn. congruence.
Qed.

Theorem deep_lev : forall L n, (forall st, exists lvs, l_stack L st = Some lvs /\ List.length lvs = n) ->
  lev_coherent_stmt L Rdeep.
Proof. intros L n HL x c c1 _ Hs. exact (deep_height L n HL c c1 Hs). Qed.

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
Proof. intros c [p [ts [b H]]]. discriminate. Qed.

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

(* A pass starts from exactly the files it is given (world_clears_stmt holds). The job's
   stdin carries the main file's text, so the Layout can read the main file's position
   (the toy's binding of d_main only; see the header). *)
Definition with_fs (x : io) (fs : fsnap) : io :=
  mkio (io_out x) (io_stdin x) (io_argv x) (io_char_signed x) (io_files x)
       (io_next_handle x) fs (io_env x) (io_kpse x) (io_kpsefind x) (io_in x) (io_gz x)
       (io_clock x) (io_cstate x).
Definition doc_io (d : Doc) : io := mkio [] (d_main d) [] true [] 0 [] [] [] [] [] [] [] [].
Definition Wtoy : World := mkWorld doc_io with_fs (fun _ fs => fs) (fun _ => []).

(* The main file's level: at the job's start (fsp = 0) at line 0, before any line is read;
   at every later configuration at the END of the literal \begin{document} in the text. *)
Definition toy_pos (st : state) : Z * Z :=
  if fsp st =? 0 then (0, 0) else
  match body_pos (io_stdin (st_io st)) with Some p => p | None => (0, 0) end.
Definition Ltoy : Layout :=
  mkLayout (fun st => Some [LvFile 0 (fst (toy_pos st)) (snd (toy_pos st)) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Definition Rtoy : Resumable := Rdeep Etoy.

Definition toy_parse (d : Doc) : option (Doc * unit) :=
  match body_pos (d_main d) with Some _ => Some (d, tt) | None => None end.

Definition Ktoy : Kernel Ltoy Rtoy :=
  mkKernel Ltoy Rtoy unit unit unit unit unit unit Doc unit unit
    toy_parse                                                 (* k_parse *)
    (fun _ => tt) (fun _ _ => Some tt) (fun _ _ => tt) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))                         (* k_cut *)
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]              (* k_cache: an EMPTY read set *)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ _ => True) (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])                            (* k_occurs: the cut segment *)
    (fun _ _ _ _ => False)                                    (* k_segend *)
    (fun d _ c => BodyStart Ltoy Rtoy d c)                    (* k_body_start: PINNED *)
    (fun d => mkInst (e_rev Etoy) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma toy_parse_some : forall d cfg B, toy_parse d = Some (cfg, B) ->
  cfg = d /\ exists bl bc, body_pos (d_main d) = Some (bl, bc).
Proof.
  intros d cfg B H. unfold toy_parse in H. destruct (body_pos (d_main d)) as [[bl bc]|] eqn:E;
    [|discriminate]. injection H as <- _. eauto.
Qed.

Lemma toy_stack : forall d fs n bl bc, body_pos (d_main d) = Some (bl, bc) ->
  l_stack Ltoy (store Rtoy (pass_io Wtoy d fs, S n)) = Some [LvFile 0 bl bc 0; LvTerminal].
Proof.
  intros d fs n bl bc E.
  assert (Hp : toy_pos (past (e_init Etoy (pass_io Wtoy d fs))) = (bl, bc)).
  { unfold toy_pos. change (fsp (past (e_init Etoy (pass_io Wtoy d fs))) =? 0) with (1 =? 0).
    change (io_stdin (st_io (past (e_init Etoy (pass_io Wtoy d fs))))) with (d_main d).
    rewrite E. reflexivity. }
  change (l_stack Ltoy (store Rtoy (pass_io Wtoy d fs, S n))) with
    (Some [LvFile 0 (fst (toy_pos (past (e_init Etoy (pass_io Wtoy d fs)))))
                    (snd (toy_pos (past (e_init Etoy (pass_io Wtoy d fs))))) 0; LvTerminal]).
  rewrite Hp. reflexivity.
Qed.

(* Every configuration of a pass of d after its start has the main file past d's
   literal; the start is not one: there the main file's level is at line 0. *)
Lemma toy_body_start : forall d fs n bl bc, body_pos (d_main d) = Some (bl, bc) ->
  BodyStart Ltoy Rtoy d (pass_io Wtoy d fs, S n).
Proof.
  intros d fs n bl bc E. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split.
  - rewrite (toy_stack d fs n bl bc E). reflexivity.
  - right. split; lia.
Qed.

Lemma toy_start_not_body : forall d x, ~ BodyStart Ltoy Rtoy d (x, O).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack Ltoy (store Rtoy (x, O))) with (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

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
  - apply (deep_lev Etoy Ltoy 2%nat). intros st. eexists. split; reflexivity.
  - (* cache_sound: the one entry, empty key *)
    intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ _ _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct pre as [|e pre].
    + injection Hcs as _ <- _. cbn. destruct c as [x n].
      exists (toy_halt_state x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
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
    intros d cfg B f fs a Hp _ _. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
    exists (pass_io Wtoy d fs, 1%nat). split.
    + apply until_one; [exact I|reflexivity|exact (toy_body_start d fs 1 bl bc E)].
    + split.
      * left. exists 0, bl, bc, 0, [], None. split; [reflexivity|].
        rewrite (toy_stack d fs 0 bl bc E). reflexivity.
      * split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|exact I].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (toy_parse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem toy_design : DesignRequirements Wtoy Ltoy Rtoy Ktoy.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - exact (nocall_dec_segments Ltoy Rtoy Ktoy (fun _ => eq_refl) (fun _ => eq_refl)).
  - exact (nocall_call_segments Ltoy Rtoy Ktoy (fun _ => eq_refl)).
Qed.

(* The toy's body starts at the first configuration after the job's start, which is the
   statement's body start: never late. *)
Theorem toy_pinned : Pinned Wtoy Ltoy Rtoy Ktoy.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply toy_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (toy_body_start d fs 0 bl bc E).
Qed.

(* The toy's invariant: the reached configurations. With twin := eq this is the one
   admissible Inv (Proofs.v, inv_determined: a twin of a reached configuration is itself). *)
Definition Itoy : conf Rtoy -> Prop := Reached Wtoy Rtoy.

(* Version 8's "coarsest admissible equivalence": it keeps only whether a configuration is
   the job's start, since every other observer is constant. It relates the starts of two
   documents with different text, which no chain of twins joins, so since version 9 it is
   admissible for no Inv (toy_obs_not_admissible; review 8's toy_obs_not_upper). *)
Definition obs_toy (c c' : conf Rtoy) : Prop := snd c = O <-> snd c' = O.

(* Equality on the reached configurations is admissible here, and admits this kernel: the
   step* is too coarse for "without concrete layout" to mean anything (NOTE.md §5). Version 13:
   the toy has no decision return (dret is None), so twinD is empty and pdfTeX_L is the toy's
   own step; version 14: nor a decision call (dcall is None), so dout has no outcome (Proofs.v,
   nocall_twinD, nocall_doutD, nocall_lreach): the bounds under pdfTeX_L hold for equality on the
   reached configurations, at either legality. *)
Lemma toy_admissible : forall lg, ObsAdmissible Wtoy Ltoy Rtoy lg Itoy (@eq (conf Rtoy)).
Proof.
  intros lg. constructor.
  - intros d fs. exists d, fs. constructor.
  - intros c c1 [d [fs Hr]] Hs. exists d, fs. exact (reach_snoc _ _ _ _ Hr Hs).
  - intros c c1 _ Hs. apply (deep_height Etoy Ltoy 2%nat); [|exact Hs].
    intros st. eexists. split; reflexivity.
  - intros c c' _ Ht. exfalso. exact (nocall_doutD Ltoy Rtoy lg (fun _ => eq_refl) _ _ Ht).
  - intros c [d [fs Hr]]. exists d, fs. exact (reach_lreach Ltoy Rtoy lg _ _ Hr).
  - intros c; reflexivity.
  - intros c c' H; symmetry; exact H.
  - intros c1 c2 c3 H1 H2; congruence.
  - intros c c' _ _ Ht. exfalso. exact (nocall_twinD Ltoy Rtoy lg (fun _ => eq_refl) _ _ Ht).
  - intros c c' _ _ <-. apply rst_refl.
  - intros c c' <-. apply keeps_refl.
Qed.

(* Two documents with different text: their passes start in different configurations,
   which obs_toy relates and no chain of twins (equality) joins. *)
Definition dA : Doc := mkDoc [] [].
Definition dB : Doc := mkDoc [] [65].

Theorem toy_obs_not_admissible : forall lg Inv, ~ ObsAdmissible Wtoy Ltoy Rtoy lg Inv obs_toy.
Proof.
  intros lg Inv Ha.
  pose proof (adm_start _ _ _ _ _ _ Ha dA []) as HA. pose proof (adm_start _ _ _ _ _ _ Ha dB []) as HB.
  assert (Hs : obs_toy (start Rtoy (pass_io Wtoy dA [])) (start Rtoy (pass_io Wtoy dB []))).
  { unfold obs_toy. cbn. tauto. }
  pose proof (rst_eq _ _ (fun c c' (h : twinD Ltoy Rtoy lg c c') =>
                            False_ind _ (nocall_twinD Ltoy Rtoy lg (fun _ => eq_refl) _ _ h)) _ _
                (adm_obs_upper _ _ _ _ _ _ Ha _ _ HA HB Hs)) as E.
  cbn in E. injection E as E. discriminate E.
Qed.

(* Version 13: DecAfterBody holds, the toy having no decision return (Proofs.v,
   nodec_after_body); version 14: at calls, and CallsCovered, the toy having no decision call
   (nocall_after_body, nocall_calls_covered). *)
Theorem toy_treatment : forall lg, Treatment Etoy Otoy Wtoy Ltoy Rtoy lg Itoy (@eq (conf Rtoy)) Ktoy.
Proof.
  intros lg.
  split; [exact toy_obligations|]. split; [exact toy_design|]. split; [exact toy_pinned|].
  split; [intros a c c' _ _ _ _ _; exact I|]. split; [intros B u c c' _ _ _ _ H; exact H|].
  split; [|split; [exact (nocall_after_body Wtoy Ltoy Rtoy Ktoy (fun _ => eq_refl))|
                   exact (nocall_calls_covered Otoy Ltoy Rtoy lg Itoy Ktoy (fun _ => eq_refl))]].
  intros key cs Hin c c' _ _ _ _ _. destruct Hin as [Heq|[]]. injection Heq as <- <-.
  unfold KeyHolds. constructor.
Qed.

Theorem toy_ready : forall d, body_pos (d_main d) <> None -> decide_doc Ltoy Rtoy Ktoy d = KReady.
Proof.
  intros d H. unfold decide_doc. cbn [k_parse Ktoy]. unfold toy_parse.
  destruct (body_pos (d_main d)); [reflexivity|contradiction].
Qed.

Theorem toy_protocol : forall d, Protocol Etoy Otoy Wtoy d VCompiles None.
Proof.
  intros d. unfold Protocol. change VCompiles with (verdict_of 0 true).
  apply lr_confirm with (pdf := true) (err := None) (s' := []) (s'' := []).
  - exists 3%nat, 0, (toy_halt_state (pass_io Wtoy d (io_fs (w_doc_io Wtoy d)))).
    split; [apply toy_job3|reflexivity].
  - exists 3%nat, 0, (toy_halt_state (pass_io Wtoy d [])). split; [apply toy_job3|reflexivity].
Qed.

(* A battery graded by this world's own protocol: every verdict grade is the model's. *)
Definition graded (battery : list Witness) : Prop :=
  forall w, In w battery -> forall v, w_grade w = OVerdict v ->
    exists e, Protocol Etoy Otoy Wtoy (w_doc w) v e.

(* Every document with a body start reaches it on every pass, one step in. *)
Theorem toy_reaches_body : forall d, body_pos (d_main d) <> None ->
  ReachesBody Wtoy Ltoy Rtoy Ktoy d.
Proof.
  intros d H. destruct (body_pos (d_main d)) as [[bl bc]|] eqn:E; [|contradiction].
  split.
  - exists (pass_io Wtoy d (io_fs (w_doc_io Wtoy d)), 1%nat). split.
    + eapply reach_step; [reflexivity|constructor].
    + exact (toy_body_start d _ 0 bl bc E).
  - intros fs _. exists (pass_io Wtoy d fs, 1%nat). split.
    + eapply reach_step; [reflexivity|constructor].
    + exact (toy_body_start d fs 0 bl bc E).
Qed.

(* Every configuration of the toy halts, so every document's pdfTeX_L configurations halt
   (version 13's LTwinsHalt); the toy has no dstuck call (version 17). *)
Theorem toy_twins_halt : forall lg d, LTwinsHalt Wtoy Ltoy Rtoy lg Ktoy d.
Proof.
  intros lg d fs _ [x n] _. split; [|intros []]. exists 0, (toy_halt_state x).
  apply toy_halts_from. intros _ [].
Qed.

(* PASS (2) and (3) hold for the toy under its one admissible pair, on every battery its
   protocol grades, for any members whose main file has a body start (review 5, A5-7)... *)
Theorem toy_pass : forall lg battery members, graded battery ->
  Forall (fun d => body_pos (d_main d) <> None) members ->
  ai0c_pass_stmt Etoy Otoy Wtoy Ltoy Rtoy lg Itoy (@eq (conf Rtoy)) battery members.
Proof.
  intros lg battery members Hg Hm. split; [exact (toy_admissible lg)|]. exists Ktoy.
  split; [exact (toy_treatment lg)|]. split.
  - intros w Hin. unfold decide_doc. cbn [k_parse Ktoy]. unfold toy_parse.
    destruct (body_pos (d_main (w_doc w))); [|exact I]. cbn.
    destruct (w_grade w) as [v| |] eqn:Ew; try exact I.
    destruct (Hg w Hin v Ew) as [e He].
    destruct (protocol_functional Etoy Otoy Wtoy toy_fuel _ _ _ _ _ He (toy_protocol (w_doc w)))
      as [-> _]. exact I.
  - eapply Forall_impl; [|exact Hm]. intros d Hd.
    split; [exact (toy_reaches_body d Hd)|]. split; [exact (toy_twins_halt lg d)|].
    rewrite (toy_ready d Hd). reflexivity.
Qed.

(* ...and the KILL cannot fire on any document: where the main file has a body start the
   toy kernel is a treatment that decides it, and where it has none no pinned kernel
   decides it. *)
Theorem toy_no_kill : forall lg d,
  ~ ai0c_kill_stmt Etoy Otoy Wtoy Ltoy Rtoy lg Itoy (@eq (conf Rtoy)) d.
Proof.
  intros lg d [_ [[K0 [Hob [_ [Hpin Ho]]]] [_ Hall]]].
  destruct (body_pos (d_main d)) as [p|] eqn:E.
  - pose proof (Hall Ktoy (toy_treatment lg)) as H.
    rewrite toy_ready in H; [discriminate|congruence].
  - rewrite (pinned_needs_body_start Etoy Otoy Wtoy Ltoy Rtoy K0 d Hpin Hob E) in Ho.
    discriminate.
Qed.

(* Version 13: the PASS MEANING holds on the toy (Proofs.v, pass_meaning): where the toy kernel
   decides d, every pdfTeX_L run of d's protocol has its outcome, at either legality. Here
   pdfTeX_L is the toy's own step, so this shows pass_meaning_stmt satisfiable, not that it
   discriminates (Sentinels.v's version 14 sections, §L, §M, §H (d), §A and §K ported, do that). *)
Theorem toy_pass_meaning : forall lg d, pass_meaning_stmt Otoy Wtoy Ltoy Rtoy lg Ktoy d.
Proof.
  intros lg d.
  exact (pass_meaning Etoy Otoy Wtoy Ltoy Rtoy lg Itoy (@eq (conf Rtoy)) Ktoy d
           (toy_admissible lg) (toy_treatment lg)).
Qed.
