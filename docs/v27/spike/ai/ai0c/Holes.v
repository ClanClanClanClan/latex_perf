(* AI-0c part 1, version 4: what a hole can STATE. Review 3 proved, against version 3,
   that the scoping's own holes could not be stated for any kernel (review3/faith/probe/
   Hole2.v, vacuity3/HoleSplit.v, port2/new/ScanAnchor.v, port2/new/Coherence.v). Each
   test below is the same situation as a small trace of input-stack events, coherent
   with its stack by a checked computation, and a proof that version 4 states it:

   1. \emph's #1 (AI-scoping §7.2, §7.5 "HOLE #1"): the list of #1 is pushed when
      pass_text skips the math branch, again when \text@command scans {#1}, its copy when
      \text@command's body reads its own #1, and only then for the EXECUTION. Version 4's
      hole names it: the 4th push (j = 3) of a parameter level holding #1's tokens.
   2. \def\foo#1#2{#1#2}: both arguments are scanned before #1 is pushed. A second hole,
      for #2, in #1's continuation.
   3. \textbf{x} at a paragraph start in vertical mode: the scan, then new_graf's
      build_page, then the push. The segment that resumes after the page builder holes
      an argument scanned before it; the segment before it states the scan and the
      tokenization-time table there.
   4. A segment that starts AT the page builder's entry, where its own end condition
      holds, takes a hole (review 3, PORT-L1).
   5. pdfTeX's in-place stack windows (begin_file_reading then start_input's name:=,
      show_context's walk) are coherent statement by statement (review 3, PORT-M1).

   The kernel in every test is the plainest one: γ a c := a = c. These are statements
   about what CAN be said; nothing here is a treatment of a real document. *)
From Coq Require Import ZArith List Bool PArray Uint63 Lia.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------ a trace Resumable *)

Record TC : Type := mkTC { tc_stack : list LevelView; tc_lev : option LevelEvent;
                           tc_scan : option (Z * list Z); tc_pb : option bool }.
Definition tc0 : TC := mkTC [] None None None.

Definition io0 : io := mkio [] [] [] true [] 0 [] [] [] [] [] [] [] [].
Definition st_at (n : nat) : state :=
  mkst (PArray.make 1%uint63 empty_block) 0 0 (Z.of_nat n) io0.

(* tokens: 7 is the letter x, 8 the letter y; lists in mem: 10 and 11 hold x, 12 holds y *)
Definition ltok (_ : state) (t : Z) : option ktok :=
  if t =? 7 then Some (KChar 11 120) else if t =? 8 then Some (KChar 11 121) else None.
Definition ltoklist (_ : state) (p : Z) : option (list Z) :=
  if (p =? 10) || (p =? 11) then Some [7] else if p =? 12 then Some [8] else None.

Section Trace.
Variable tr : list TC.

Definition at_ (n : nat) : TC := nth n tr tc0.

Definition Rtr : Resumable :=
  mkRes nat st_at (fun _ => 0%nat)
        (fun n => if Nat.ltb (S n) (List.length tr) then SNext (S n) else SHalted 0 (st_at n))
        (fun _ => None) (fun n => tc_lev (at_ n)) (fun n => tc_scan (at_ n))
        (fun n => tc_pb (at_ n)).

Definition Ltr : Layout :=
  mkLayout (fun st => Some (tc_stack (at_ (Z.to_nat (fsp st))))) ltok ltoklist
           (fun _ _ => Some 0) (fun _ => Some 13) (fun _ => Some 0) [].

(* The plainest kernel: an abstract state IS a configuration. *)
Definition Ktr : Kernel Ltr Rtr :=
  mkKernel Ltr Rtr nat unit nat unit unit unit unit unit unit
    (fun _ => None) (fun _ => tt) (fun _ _ => None) (fun _ w => w) (fun _ => tt)
    (fun _ _ => CutStuck) [] (fun _ _ => false) (fun _ _ => true) (fun _ _ _ => None)
    (fun _ _ => true) (fun _ => O) (fun _ => []) (fun _ => None) (fun _ => []) O
    (fun a c => a = c) (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True) (fun _ _ _ _ => False) (fun _ _ _ => False)
    (fun _ => mkInst [] true [] fs_exact) (fun _ _ => None).

(* heights agree with the events, checked by computation *)
Definition coh_step (s s1 : list LevelView) (e : option LevelEvent) : bool :=
  match e with
  | Some (EvPush _ d) => Nat.eqb (List.length s) d && Nat.eqb (List.length s1) (S d)
  | Some (EvPop _ d) => Nat.eqb (List.length s) (S d) && Nat.eqb (List.length s1) d
  | None => Nat.eqb (List.length s1) (List.length s)
  end.

Fixpoint coh_ok (l : list TC) : bool :=
  match l with
  | c :: ((c1 :: _) as tl) => coh_step (tc_stack c) (tc_stack c1) (tc_lev c1) && coh_ok tl
  | _ => true
  end.

Lemma coh_ok_nth : forall l n, coh_ok l = true -> (S n < List.length l)%nat ->
  coh_step (tc_stack (nth n l tc0)) (tc_stack (nth (S n) l tc0)) (tc_lev (nth (S n) l tc0)) = true.
Proof.
  induction l as [|c l IH]; intros n H Hlt; [simpl in Hlt; lia|].
  destruct l as [|c1 l']; [simpl in Hlt; lia|].
  simpl in H. apply andb_true_iff in H. destruct H as [H1 H2].
  destruct n as [|n]; [exact H1|].
  apply (IH n H2). simpl in *. lia.
Qed.

Lemma coh_sound : coh_ok tr = true -> lev_coherent_stmt Ltr Rtr.
Proof.
  intros H x c c1 _ Hs. simpl in Hs.
  destruct (Nat.ltb (S c) (List.length tr)) eqn:E; [|discriminate].
  injection Hs as <-. apply Nat.ltb_lt in E.
  pose proof (coh_ok_nth tr c H E) as Hc.
  exists (tc_stack (at_ c)), (tc_stack (at_ (S c))).
  cbn [Ltr Rtr l_stack store lev st_at fsp]. rewrite !Nat2Z.id.
  split; [reflexivity|]. split; [reflexivity|].
  unfold at_ in *. unfold coh_step in Hc.
  destruct (tc_lev (nth (S c) tr tc0)) as [[lv d|lv d]|].
  - apply andb_true_iff in Hc. destruct Hc as [H1 H2].
    apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2. split; assumption.
  - apply andb_true_iff in Hc. destruct Hc as [H1 H2].
    apply Nat.eqb_eq in H1. apply Nat.eqb_eq in H2. split; assumption.
  - apply Nat.eqb_eq in Hc. exact Hc.
Qed.

Lemma pushof_intro : forall x p r d ts toks,
  lev Rtr x = Some (EvPush (LvToks tt_parameter p r) d) ->
  l_toklist Ltr (store Rtr x) p = Some ts ->
  decode Ltr (store Rtr x) ts = Some toks ->
  PushOf Ltr Rtr toks x.
Proof. intros x p r d ts toks H1 H2 H3. exists p, r, d, ts. auto. Qed.

End Trace.

Lemma until_first : forall R P Q c c' c1,
  Until R P Q c c' -> step R c = SNext c1 -> P c1 -> c' = c1.
Proof.
  intros R P Q c c' c1 H Hs Hp. inversion H as [c0 c2 Hq Hs' Hp' | c0 c2 c3 Hq Hs' Hnp Hu]; subst.
  - rewrite Hs in Hs'. injection Hs' as <-. reflexivity.
  - rewrite Hs in Hs'. injection Hs' as <-. contradiction.
Qed.

Ltac hist := exists 0; split; [reflexivity|unfold warning_issued; lia].
Ltac not_end := let H := fresh in intro H; vm_compute in H;
  repeat (match goal with H0 : _ \/ _ |- _ => destruct H0 as [H0|H0] end); discriminate.
Ltac qtac := split; [hist | not_end].
Ltac notpush := let p := fresh in let r := fresh in let d := fresh in let ts := fresh in
  let H := fresh in intros (p & r & d & ts & H & _); vm_compute in H; discriminate H.
Ltac walk_push :=
  repeat (first
    [ eapply nth_here; [reflexivity | eapply pushof_intro; reflexivity]
    | eapply nth_count; [reflexivity | eapply pushof_intro; reflexivity | qtac | ]
    | eapply nth_skip; [reflexivity | notpush | qtac | ] ]).
Ltac qpost := split; [hist | let g := fresh in let pk := fresh in let en := fresh in
                             let H := fresh in intros g pk en H; destruct H].
Ltac at_end := vm_compute; first [reflexivity | left; reflexivity | right; reflexivity].
Ltac walk_until :=
  repeat (first
    [ eapply until_one; [qpost | reflexivity | at_end]
    | eapply until_more; [qpost | reflexivity | not_end | ] ]).
Ltac post_to c := intros _ _; exists c; split; [walk_until|];
  split; [hist|]; split; [let g := fresh in let pk := fresh in let en := fresh in
                          let H := fresh in intros g pk en H; destruct H | reflexivity].

Definition T := LvTerminal.
Definition F := LvFile 1 1 0 0.
Definition M := LvToks 5 30 [].
Definition X := LvToks 5 31 [].
Definition P10 := LvToks tt_parameter 10 [7].
Definition P11 := LvToks tt_parameter 11 [7].
Definition P12 := LvToks tt_parameter 12 [8].
Definition ev (s : list LevelView) (e : option LevelEvent) : TC := mkTC s e None None.
Definition env0 : TokEnv := mkTokEnv [] 13.
Definition arg_x (s : option nat) : Arg := mkArg [KChar 11 120] env0 s.
Definition arg_y (s : option nat) : Arg := mkArg [KChar 11 121] env0 s.

(* ------------------------------------------------------------ 1. \emph's #1 *)

Definition tr_emph : list TC :=
  [ ev [F;T] None;                              (* 0 *)
    ev [M;F;T] (Some (EvPush M 2));             (* 1 \emph<space>'s body *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 2 pass_text skips \nfss@text{\em #1} *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 3 *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 4 \text@command scans {#1} *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 5 *)
    mkTC [M;F;T] None (Some (11, [7])) None;    (* 6 the scan stored its copy, list 11 *)
    ev [X;M;F;T] (Some (EvPush X 3));           (* 7 \text@command's body *)
    ev [P11;X;M;F;T] (Some (EvPush P11 4));     (* 8 its own #1, the copy *)
    ev [X;M;F;T] (Some (EvPop P11 4));          (* 9 *)
    ev [M;F;T] (Some (EvPop X 3));              (* 10 *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 11 \check@icl #1: the EXECUTION *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 12 *)
    ev [F;T] (Some (EvPop M 2));                (* 13 *)
    ev [F;T] None ].                            (* 14 *)

Lemma emph_coherent : lev_coherent_stmt (Ltr tr_emph) (Rtr tr_emph).
Proof. apply coh_sound. reflexivity. Qed.

Theorem emph_execution_hole : forall O,
  SoundRes O (Ltr tr_emph) (Rtr tr_emph) (Ktr tr_emph) (fun x => x = 14%nat)
           (mkSeg tt [arg_x None]) 1%nat 1%nat
           (Hole 0 3 11%nat (fun _ => Post 14%nat (fun _ => []))).
Proof.
  intros O. cbn [SoundRes]. exists (arg_x None), 11%nat, P10, 3%nat.
  split; [reflexivity|]. split; [walk_push|]. split; [reflexivity|]. split; [reflexivity|].
  intros c_after Hu a_after Hg.
  assert (c_after = 12%nat) as ->
    by (eapply until_first; [exact Hu|reflexivity|exists P10; reflexivity]).
  cbn in Hg. subst a_after. cbn [SoundRes]. post_to 14%nat.
Qed.

(* ------------------------------------------------------------ 2. a second hole *)

Definition tr_foo : list TC :=
  [ ev [F;T] None;                              (* 0 at \foo *)
    mkTC [F;T] None (Some (10, [7])) None;      (* 1 #1 scanned: x *)
    mkTC [F;T] None (Some (12, [8])) None;      (* 2 #2 scanned: y *)
    ev [M;F;T] (Some (EvPush M 2));             (* 3 \foo's body *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 4 #1 *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 5 *)
    ev [P12;M;F;T] (Some (EvPush P12 3));       (* 6 #2 *)
    ev [M;F;T] (Some (EvPop P12 3));            (* 7 *)
    ev [F;T] (Some (EvPop M 2));                (* 8 *)
    ev [F;T] None ].                            (* 9 *)

Lemma foo_coherent : lev_coherent_stmt (Ltr tr_foo) (Rtr tr_foo).
Proof. apply coh_sound. reflexivity. Qed.

Theorem foo_two_holes : forall O,
  SoundRes O (Ltr tr_foo) (Rtr tr_foo) (Ktr tr_foo) (fun x => x = 9%nat)
           (mkSeg tt [arg_x (Some 0%nat); arg_y (Some 1%nat)]) 0%nat 0%nat
           (Hole 0 0 4%nat (fun _ => Hole 1 0 6%nat (fun _ => Post 9%nat (fun _ => [])))).
Proof.
  intros O. cbn [SoundRes]. exists (arg_x (Some 0%nat)), 4%nat, P10, 3%nat.
  split; [reflexivity|]. split; [walk_push|]. split; [reflexivity|]. split; [reflexivity|].
  intros c1 Hu1 a1 Hg1.
  assert (c1 = 5%nat) as -> by (eapply until_first; [exact Hu1|reflexivity|exists P10; reflexivity]).
  cbn in Hg1. subst a1. cbn [SoundRes].
  (* the second hole, from #1's pop *)
  exists (arg_y (Some 1%nat)), 6%nat, P12, 3%nat.
  split; [reflexivity|]. split; [walk_push|]. split; [reflexivity|]. split; [reflexivity|].
  intros c2 Hu2 a2 Hg2.
  assert (c2 = 7%nat) as -> by (eapply until_first; [exact Hu2|reflexivity|exists P12; reflexivity]).
  cbn in Hg2. subst a2. cbn [SoundRes]. post_to 9%nat.
Qed.

(* ------------------------------------------------------------ 3. across the page builder *)

Definition tr_page : list TC :=
  [ ev [F;T] None;                              (* 0 at \textbf, vertical mode *)
    mkTC [F;T] None (Some (10, [7])) None;      (* 1 #1 scanned from the file: x *)
    ev [M;F;T] (Some (EvPush M 2));             (* 2 \textbf's body: \hmode@bgroup ... *)
    mkTC [M;F;T] None None (Some true);         (* 3 \leavevmode, new_graf: build_page entry *)
    ev [M;F;T] None;                            (* 4 the page builder *)
    mkTC [M;F;T] None None (Some false);        (* 5 build_page returns *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 6 #1 executed *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 7 *)
    ev [F;T] (Some (EvPop M 2));                (* 8 *)
    ev [F;T] None ].                            (* 9 *)

Lemma page_coherent : lev_coherent_stmt (Ltr tr_page) (Rtr tr_page).
Proof. apply coh_sound. reflexivity. Qed.

Definition endP_page (x : nat) : Prop := PageStart (Rtr tr_page) x \/ x = 9%nat.

(* The segment before the page builder states the scan and the table (ArgScanned, as
   args_scanned_stmt requires for arg_scan = Some 0), and ends at the page builder. *)
Theorem page_scan_before : forall O,
  ArgScanned (Ltr tr_page) (Rtr tr_page) endP_page 0 (arg_x (Some 0%nat)) 0%nat 1%nat /\
  SoundRes O (Ltr tr_page) (Rtr tr_page) (Ktr tr_page) endP_page
           (mkSeg tt [arg_x (Some 0%nat)]) 0%nat 0%nat (Post 3%nat (fun _ => [])).
Proof.
  intros O. split.
  - exists 10, [7]. split; [eapply nth_here; [reflexivity|exists 10, [7]; reflexivity]|].
    split; [reflexivity|]. split; [reflexivity|].
    intros nm ln co st lvs _. split; [|reflexivity].
    intros b _. cbn. destruct (Z.to_nat b); reflexivity.
  - cbn [SoundRes]. post_to 3%nat.
Qed.

(* The segment that resumes after the page builder holes the argument scanned before it
   (version 3 counted scans from the segment's start, and there is none after it). *)
Theorem page_hole_after : forall O,
  SoundRes O (Ltr tr_page) (Rtr tr_page) (Ktr tr_page) endP_page
           (mkSeg tt [arg_x None]) 5%nat 5%nat
           (Hole 0 0 6%nat (fun _ => Post 9%nat (fun _ => []))).
Proof.
  intros O. cbn [SoundRes]. exists (arg_x None), 6%nat, P10, 3%nat.
  split; [reflexivity|]. split; [walk_push|]. split; [reflexivity|]. split; [reflexivity|].
  intros c_after Hu a_after Hg.
  assert (c_after = 7%nat) as -> by (eapply until_first; [exact Hu|reflexivity|exists P10; reflexivity]).
  cbn in Hg. subst a_after. cbn [SoundRes]. post_to 9%nat.
Qed.

(* ------------------------------------------------------------ 4. a hole from build_page's entry *)

Definition tr_pb : list TC :=
  [ ev [F;T] None;                              (* 0 *)
    mkTC [F;T] None None (Some true);           (* 1 build_page's entry *)
    ev [P10;F;T] (Some (EvPush P10 2));         (* 2 a parameter level the output routine reads *)
    ev [F;T] (Some (EvPop P10 2));              (* 3 *)
    mkTC [F;T] None None (Some false) ].        (* 4 build_page returns *)

Lemma pb_coherent : lev_coherent_stmt (Ltr tr_pb) (Rtr tr_pb).
Proof. apply coh_sound. reflexivity. Qed.

Theorem hole_at_page_start : forall O,
  PageStart (Rtr tr_pb) 1%nat /\
  SoundRes O (Ltr tr_pb) (Rtr tr_pb) (Ktr tr_pb)
           (fun x => PageStart (Rtr tr_pb) x \/ x = 4%nat)
           (mkSeg tt [arg_x None]) 1%nat 1%nat
           (Hole 0 0 2%nat (fun _ => Post 4%nat (fun _ => []))).
Proof.
  intros O. split; [reflexivity|]. cbn [SoundRes]. exists (arg_x None), 2%nat, P10, 2%nat.
  split; [reflexivity|]. split; [walk_push|]. split; [reflexivity|]. split; [reflexivity|].
  intros c_after Hu a_after Hg.
  assert (c_after = 3%nat) as -> by (eapply until_first; [exact Hu|reflexivity|exists P10; reflexivity]).
  cbn in Hg. subst a_after. cbn [SoundRes]. post_to 4%nat.
Qed.

(* ------------------------------------------------------------ 5. in-place stack windows *)

(* begin_file_reading: push_input copies the old top; name:=0; then start_input's
   name:=a_make_name_string (pdftex.web l.8319-8329, l.12566); then show_context's walk
   puts a lower level's copy in cur_input and restores it (l.8019-8033). Version 3's
   identity check refused the steps after the push; heights accept them. *)
Definition tr_window : list TC :=
  [ ev [T] None;
    ev [T; T] (Some (EvPush (LvFile 0 0 0 0) 1));
    ev [LvFile 0 0 0 0; T] None;
    ev [LvFile 42 1 0 0; T] None;
    ev [T; T] None;
    ev [LvFile 42 1 0 0; T] None ].

Lemma window_coherent : lev_coherent_stmt (Ltr tr_window) (Rtr tr_window).
Proof. apply coh_sound. reflexivity. Qed.
