(* AI-0c part 1, version 6: what a hole can STATE. Review 3 proved, against version 3,
   that the scoping's own holes could not be stated for any kernel (review3/faith/probe/
   Hole2.v, vacuity3/HoleSplit.v, port2/new/ScanAnchor.v, port2/new/Coherence.v). Each
   test below is such a situation as a small trace of input-stack events, coherent with
   its stack by a checked computation, and a proof that the statements can state it, with
   the segment's end condition SegEnd as SoundEntry would give it.

   1. \emph{x} in horizontal mode, in the order latex.ltx and pdfTeX run it (review 4's
      faithfulness lens measured it with \tracingmacros=2; its trace,
      review4/faith/coq/EmphReal.v, is used here, with review 5's correction that
      \check@nocorr@'s #1 is stored BEFORE its level is popped, since #1 is undelimited,
      pdftex.web l.9402-9421, latex.ltx l.14825): #1's tokens are pushed when pass_text
      skips \nfss@text{\em #1}, when \text@command scans {#1}, twice for \text@command's
      copy (\edef ... \unexpanded{#1}, and \check@nocorr@'s scan), once for
      \check@nocorr@'s own copy (\def\reserved@b{#1}), and only then for the EXECUTION at
      \check@icl's \futurelet: the 6th push, j = 5, in upright text. The argument is
      declared scanned before the segment, and the declaration is admissible: the copies'
      scans read from token-list levels.
   2. \def\foo#1#2{#1#2}: both arguments are scanned before #1 is pushed. A second hole,
      for #2, in #1's continuation.
   3. \textbf{x} at a paragraph start in vertical mode, in the measured order (review 4,
      review4/faith/coq/PageReal.v): the scan; pass_text's push of #1; new_graf's
      build_page; \everypar's \par and \noindent, each entering the page builder again;
      then \text@command's pushes and scans and the execution, the 5th push after the
      last return from build_page (j = 4). The segment before the page builder states the
      scan and the tokenization-time table, and could not have declared the argument
      scanned before it; the segment after it can.
   4. A segment that starts AT the page builder's entry, where its own end condition
      holds, takes a hole (review 3, PORT-L1). HYPOTHETICAL in LaTeX: the only push inside
      build_page is fire_up's \output, read up to its brace, so LaTeX's page-builder
      segments are Post or Ends (review 4, FA-7). The test shows what the statement allows.
   5. pdfTeX's in-place stack windows (begin_file_reading then start_input's name:=,
      show_context's walk) are coherent statement by statement (review 3, PORT-M1).
   6. Version 5's None rule could be dodged (review 5, R5M-3): a push of equal tokens
      earlier in the segment excused an argument's own scan from the file. Version 6's
      rule refuses it.

   The traces were measured with the local TL2026 (pdfTeX 1.40.29, LaTeX2e <2026-11-01>,
   format 2026.11.3), a newer LaTeX than the pinned image's (<2026-06-01>, format
   2026.8.30). The changes between the two releases do not appear to touch
   \DeclareTextFontCommand, \text@command, \check@nocorr@ or the standard \everypar
   (review 5, R5F-6), but that is unchecked: part (3) must re-run both traces in the
   pinned image before it relies on them.

   Simplifications, which the statements do not depend on: the plainest kernel
   (γ a c := a = c); the history is spotless and there are no capacity globals, so hist_ok
   and the capacity conditions hold throughout; a trace shows the new level on top at its
   push step, where a statement-level step* would show it a few statements later
   (AI0c.v §3; heights are all coherence compares). Only parameter levels, the macro
   levels that hold them and the scans that store copies are shown. Left out: the robust
   wrapper (\emph -> \protect \emph<sp>), \hmode@bgroup, \leavevmode, back_input's
   levels, \everypar's level (pushed by new_graf before its build_page, pdftex.web
   l.29936-29937; \everypar's \par and \noindent are read from it), \em, \maybe@ic,
   empty-argument pushes (\def\reserved@c{#3}) and the scans of empty arguments
   (review 5, R5C-9, R5F-2). These are statements about what CAN be
   said: the same hole can also be stated for a j that names a copy (review 4, A4), so
   that j is the execution is the kernel's choice. *)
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

(* tokens: 7 is the letter x, 8 the letter y; lists in mem: 10, 11 and 13 hold x, 12 holds y *)
Definition ltok (_ : state) (t : Z) : option ktok :=
  if t =? 7 then Some (KChar 11 120) else if t =? 8 then Some (KChar 11 121) else None.
Definition ltoklist (_ : state) (p : Z) : option (list Z) :=
  if (p =? 10) || (p =? 11) || (p =? 13) then Some [7] else if p =? 12 then Some [8] else None.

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

(* The plainest kernel: an abstract state IS a configuration; its segments end where
   [ends] says. *)
Definition Ktr (ends : nat -> Prop) : Kernel Ltr Rtr :=
  mkKernel Ltr Rtr nat unit nat unit unit unit unit unit unit
    (fun _ => None) (fun _ => tt) (fun _ _ => None) (fun _ w => w) (fun _ => tt)
    (fun _ _ => CutStuck) [] (fun _ _ => false) (fun _ _ => true) (fun _ _ _ => None)
    (fun _ _ => true) (fun _ => O) (fun _ => []) (fun _ => None) (fun _ => []) O
    (fun a c => a = c) (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True) (fun _ _ _ c' => ends c') (fun _ _ _ => False)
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

(* In a trace, c' is reachable from c exactly when c <= c' < length. *)
Lemma reach_le : forall a b, Reach Rtr a b -> (a <= b)%nat.
Proof.
  intros a b H. induction H as [c|c c1 c' Hs _ IH]; [lia|].
  simpl in Hs. destruct (Nat.ltb (S c) (List.length tr)); [injection Hs as <-; lia|discriminate].
Qed.

Lemma reach_up : forall k a, (a + k < List.length tr)%nat -> Reach Rtr a (a + k)%nat.
Proof.
  induction k as [|k IH]; intros a H; [rewrite Nat.add_0_r; constructor|].
  eapply reach_step with (c1 := S a).
  - simpl. destruct (Nat.ltb (S a) (List.length tr)) eqn:E; [reflexivity|].
    apply Nat.ltb_ge in E. lia.
  - replace (a + S k)%nat with (S a + k)%nat by lia. apply IH. lia.
Qed.

Lemma nthafter_reach : forall P Q n c c', NthAfter Rtr P Q n c c' -> (c < c')%nat.
Proof.
  intros P Q n c c' H; induction H as [c c1 Hs _ | n c c1 c' Hs _ _ _ IH | n c c1 c' Hs _ _ _ IH];
    simpl in Hs; destruct (Nat.ltb (S c) (List.length tr)); try discriminate;
    injection Hs as <-; lia.
Qed.

End Trace.

Lemma until_first : forall R P Q c c' c1,
  Until R P Q c c' -> step R c = SNext c1 -> P c1 -> c' = c1.
Proof.
  intros R P Q c c' c1 H Hs Hp. inversion H as [c0 c2 Hq Hs' Hp' | c0 c2 c3 Hq Hs' Hnp Hu]; subst.
  - rewrite Hs in Hs'. injection Hs' as <-. reflexivity.
  - rewrite Hs in Hs'. injection Hs' as <-. contradiction.
Qed.

Lemma nthafter_det : forall R P Q n c c1,
  NthAfter R P Q n c c1 -> forall c2, NthAfter R P Q n c c2 -> c1 = c2.
Proof.
  intros R P Q n c c1 Hfirst. induction Hfirst; intros c2 Hother; inversion Hother; subst;
  repeat match goal with
  | Ha : step _ ?x = SNext ?a, Hb : step _ ?x = SNext ?b |- _ =>
      rewrite Ha in Hb; injection Hb as Hb; subst
  end; try contradiction; try reflexivity; eauto.
Qed.

Ltac hist := exists 0; split; [reflexivity|unfold warning_issued; lia].
(* ~ SegEnd at a configuration that is not one of the segment's ends *)
Ltac not_end := let H := fresh in let dd := fresh in let Hin := fresh in
  intro H; unfold SegEnd in H; destruct H as [H|[H|[dd [Hin _]]]];
  [ vm_compute in H; discriminate | vm_compute in H; discriminate | destruct Hin ].
Ltac qtac := split; [hist | not_end].
Ltac notpush := let p := fresh in let r := fresh in let d := fresh in let ts := fresh in
  let H := fresh in intros (p & r & d & ts & H & _); vm_compute in H; discriminate H.
Ltac walk_push_with q :=
  repeat (first
    [ eapply nth_here; [reflexivity | eapply pushof_intro; reflexivity]
    | eapply nth_count; [reflexivity | eapply pushof_intro; reflexivity | q | ]
    | eapply nth_skip; [reflexivity | notpush | q | ] ]).
Ltac walk_push := walk_push_with qtac.
Ltac qpost := split; [hist | let g := fresh in let pk := fresh in let en := fresh in
                             let H := fresh in intros g pk en H; destruct H].
Ltac at_end := unfold SegEnd; first [ left; vm_compute; reflexivity
                                    | right; left; vm_compute; reflexivity ].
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
Definition CN := LvToks 5 32 [].
Definition P10 := LvToks tt_parameter 10 [7].
Definition P11 := LvToks tt_parameter 11 [7].
Definition P12 := LvToks tt_parameter 12 [8].
Definition P13 := LvToks tt_parameter 13 [7].
Definition ev (s : list LevelView) (e : option LevelEvent) : TC := mkTC s e None None.
Definition pbe (s : list LevelView) (b : bool) : TC := mkTC s None None (Some b).
Definition env0 : TokEnv := mkTokEnv (repeat 0 256) 13.
Definition arg_x (s : option nat) : Arg := mkArg [KChar 11 120] env0 s.
Definition arg_y (s : option nat) : Arg := mkArg [KChar 11 121] env0 s.
Definition tok_x : list ktok := [KChar 11 120].

(* ------------------------------------------------------------ 1. \emph's #1 *)

Definition tr_emph : list TC :=
  [ ev [F;T] None;                              (* 0 *)
    ev [M;F;T] (Some (EvPush M 2));             (* 1 \emph<sp>'s body *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 2 pass_text skips \nfss@text{\em #1} *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 3 *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 4 \text@command scans {#1} *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 5 *)
    mkTC [M;F;T] None (Some (11, [7])) None;    (* 6 the scan stored its copy, list 11 *)
    ev [X;M;F;T] (Some (EvPush X 3));           (* 7 \text@command's body *)
    ev [P11;X;M;F;T] (Some (EvPush P11 4));     (* 8 \edef\reserved@a{\unexpanded{#1}} *)
    ev [X;M;F;T] (Some (EvPop P11 4));          (* 9 *)
    ev [P11;X;M;F;T] (Some (EvPush P11 4));     (* 10 \check@nocorr@ #1\nocorr\@nil: its scan *)
    mkTC [P11;X;M;F;T] None (Some (13, [7])) None; (* 11 its undelimited #1 stored: list 13 *)
    ev [X;M;F;T] (Some (EvPop P11 4));          (* 12 #2's get_token pops the level *)
    ev [CN;X;M;F;T] (Some (EvPush CN 4));       (* 13 \check@nocorr@'s body *)
    ev [P13;CN;X;M;F;T] (Some (EvPush P13 5));  (* 14 \def\reserved@b{#1} *)
    ev [CN;X;M;F;T] (Some (EvPop P13 5));       (* 15 *)
    ev [X;M;F;T] (Some (EvPop CN 4));           (* 16 *)
    ev [M;F;T] (Some (EvPop X 3));              (* 17 *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 18 \check@icl #1: the EXECUTION *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 19 back_input pops it at the peek *)
    ev [F;T] (Some (EvPop M 2));                (* 20 *)
    ev [F;T] None ].                            (* 21 *)

Lemma emph_coherent : lev_coherent_stmt (Ltr tr_emph) (Rtr tr_emph).
Proof. apply coh_sound. reflexivity. Qed.

Definition K_emph : Kernel (Ltr tr_emph) (Rtr tr_emph) := Ktr tr_emph (fun x => x = 21%nat).
Definition u_emph : Seg unit := mkSeg tt [arg_x None].
Definition end_emph : nat -> Prop := SegEnd (Ltr tr_emph) (Rtr tr_emph) K_emph [] tt u_emph 1%nat.

Theorem emph_execution_hole : forall O,
  SoundRes O (Ltr tr_emph) (Rtr tr_emph) K_emph end_emph u_emph 1%nat 1%nat
           (Hole 0 5 18%nat (fun _ => Post 21%nat (fun _ => []))).
Proof.
  intros O. cbn [SoundRes]. exists (arg_x None), 18%nat, P10, 3%nat.
  split; [reflexivity|]. split; [walk_push|]. split; [reflexivity|]. split; [reflexivity|].
  intros c_after Hu a_after Hg.
  assert (c_after = 19%nat) as ->
    by (eapply until_first; [exact Hu|reflexivity|exists P10; reflexivity]).
  cbn in Hg. subst a_after. cbn [SoundRes]. post_to 21%nat.
Qed.

(* Declaring #1 scanned before the segment (arg_scan = None) is admissible here: the two
   scans in the segment that store x (the copies, at 6 and 11) read from token-list
   levels. This is args_scanned_stmt's None clause at this segment. *)
Theorem emph_none_admissible :
  NoFileScan (Ltr tr_emph) (Rtr tr_emph) end_emph (arg_x None) 1%nat.
Proof.
  intros n c_s p ts Hn Hs _ [nm [ln [co [st [lvs Hst]]]]].
  assert (Hcs : c_s = 6%nat \/ c_s = 11%nat).
  { do 22 (destruct c_s as [|c_s]; [vm_compute in Hs; try discriminate; auto|]).
    destruct c_s; vm_compute in Hs; discriminate. }
  destruct Hcs as [->| ->]; vm_compute in Hst; discriminate.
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

Definition K_foo : Kernel (Ltr tr_foo) (Rtr tr_foo) := Ktr tr_foo (fun x => x = 9%nat).
Definition u_foo : Seg unit := mkSeg tt [arg_x (Some 0%nat); arg_y (Some 1%nat)].

Theorem foo_two_holes : forall O,
  SoundRes O (Ltr tr_foo) (Rtr tr_foo) K_foo
           (SegEnd (Ltr tr_foo) (Rtr tr_foo) K_foo [] tt u_foo 0%nat) u_foo 0%nat 0%nat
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
  [ ev [F;T] None;                              (* 0 at \textbf<sp>, vertical mode *)
    mkTC [F;T] None (Some (10, [7])) None;      (* 1 #1 scanned from the file *)
    ev [M;F;T] (Some (EvPush M 2));             (* 2 \textbf<sp>'s body *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 3 pass_text skips \nfss@text{\bfseries #1} *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 4 *)
    pbe [M;F;T] true;                           (* 5 \unhbox in vmode: new_graf's build_page *)
    pbe [M;F;T] false;                          (* 6 *)
    pbe [M;F;T] true;                           (* 7 \everypar's \par: build_page *)
    pbe [M;F;T] false;                          (* 8 *)
    pbe [M;F;T] true;                           (* 9 \everypar's \noindent: new_graf's build_page *)
    pbe [M;F;T] false;                          (* 10 *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 11 \text@command scans {#1} *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 12 *)
    mkTC [M;F;T] None (Some (11, [7])) None;    (* 13 the scan stored its copy, list 11 *)
    ev [X;M;F;T] (Some (EvPush X 3));           (* 14 *)
    ev [P11;X;M;F;T] (Some (EvPush P11 4));     (* 15 \edef ... \unexpanded{#1} *)
    ev [X;M;F;T] (Some (EvPop P11 4));          (* 16 *)
    ev [P11;X;M;F;T] (Some (EvPush P11 4));     (* 17 \check@nocorr@'s scan *)
    mkTC [P11;X;M;F;T] None (Some (13, [7])) None; (* 18 its #1 stored: list 13 *)
    ev [X;M;F;T] (Some (EvPop P11 4));          (* 19 *)
    ev [CN;X;M;F;T] (Some (EvPush CN 4));       (* 20 *)
    ev [P13;CN;X;M;F;T] (Some (EvPush P13 5));  (* 21 \def\reserved@b{#1} *)
    ev [CN;X;M;F;T] (Some (EvPop P13 5));       (* 22 *)
    ev [X;M;F;T] (Some (EvPop CN 4));           (* 23 *)
    ev [M;F;T] (Some (EvPop X 3));              (* 24 *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 25 the EXECUTION *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 26 *)
    ev [F;T] (Some (EvPop M 2));                (* 27 *)
    ev [F;T] None ].                            (* 28 *)

Lemma page_coherent : lev_coherent_stmt (Ltr tr_page) (Rtr tr_page).
Proof. apply coh_sound. reflexivity. Qed.

Definition K_page : Kernel (Ltr tr_page) (Rtr tr_page) := Ktr tr_page (fun x => x = 28%nat).
Definition u_page_before : Seg unit := mkSeg tt [arg_x (Some 0%nat)].
Definition u_page_after : Seg unit := mkSeg tt [arg_x None].
Definition end_page (u : Seg unit) (c : nat) : nat -> Prop :=
  SegEnd (Ltr tr_page) (Rtr tr_page) K_page [] tt u c.

(* The segment before the page builder states the scan and the table (args_scanned_stmt
   for arg_scan = Some 0), and ends at new_graf's build_page. *)
Theorem page_scan_before : forall O,
  ArgScanned (Ltr tr_page) (Rtr tr_page) (end_page u_page_before 0%nat) 0 (arg_x (Some 0%nat))
             0%nat 1%nat /\
  SoundRes O (Ltr tr_page) (Rtr tr_page) K_page (end_page u_page_before 0%nat)
           u_page_before 0%nat 0%nat (Post 5%nat (fun _ => [])).
Proof.
  intros O. split.
  - exists 10, [7]. split; [eapply nth_here; [reflexivity|exists 10, [7]; reflexivity]|].
    split; [reflexivity|]. split; [reflexivity|].
    intros _. split; [reflexivity|]. split; [|reflexivity].
    intros b _. cbv [arg_x env0 arg_env te_cat]. rewrite nth_repeat. reflexivity.
  - cbn [SoundRes]. post_to 5%nat.
Qed.

(* ... and it could NOT declare the argument scanned before it: the scan at 1 reads x
   from the file. *)
Theorem page_none_refused :
  ~ NoFileScan (Ltr tr_page) (Rtr tr_page) (end_page u_page_before 0%nat) (arg_x None) 0%nat.
Proof.
  intros H. apply (H 0%nat 1%nat 10 [7]).
  - eapply nth_here; [reflexivity | exists 10, [7]; reflexivity].
  - reflexivity.
  - reflexivity.
  - exists 1, 1, 0, 0, [T]. reflexivity.
Qed.

(* The segment that resumes after the LAST return from build_page holes the argument
   scanned before the page builder ran: the execution is the 5th push of x from there. *)
Theorem page_hole_after : forall O,
  SoundRes O (Ltr tr_page) (Rtr tr_page) K_page (end_page u_page_after 10%nat)
           u_page_after 10%nat 10%nat
           (Hole 0 4 25%nat (fun _ => Post 28%nat (fun _ => []))).
Proof.
  intros O. cbn [SoundRes]. exists (arg_x None), 25%nat, P10, 3%nat.
  split; [reflexivity|]. split; [unfold end_page; walk_push|]. split; [reflexivity|].
  split; [reflexivity|].
  intros c_after Hu a_after Hg.
  assert (c_after = 26%nat) as -> by (eapply until_first; [exact Hu|reflexivity|exists P10; reflexivity]).
  cbn in Hg. subst a_after. cbn [SoundRes]. unfold end_page. post_to 28%nat.
Qed.

(* ... and its None declaration is admissible: the copies' scans in it (13, 18) read from
   token-list levels. *)
Theorem page_after_none_admissible :
  NoFileScan (Ltr tr_page) (Rtr tr_page) (end_page u_page_after 10%nat) (arg_x None) 10%nat.
Proof.
  intros n c_s p ts Hn Hs _ [nm [ln [co [st [lvs Hst]]]]].
  pose proof (nthafter_reach tr_page _ _ _ _ _ Hn) as Hlt.
  assert (Hcs : c_s = 1%nat \/ c_s = 13%nat \/ c_s = 18%nat).
  { do 29 (destruct c_s as [|c_s]; [vm_compute in Hs; try discriminate; auto|]).
    destruct c_s; vm_compute in Hs; discriminate. }
  destruct Hcs as [->|[->| ->]]; [lia| |]; vm_compute in Hst; discriminate.
Qed.

(* ------------------------------------------------------------ 4. a hole from build_page's entry *)

Definition tr_pb : list TC :=
  [ ev [F;T] None;                              (* 0 *)
    pbe [F;T] true;                             (* 1 build_page's entry *)
    ev [P10;F;T] (Some (EvPush P10 2));         (* 2 a parameter level (hypothetical in LaTeX) *)
    ev [F;T] (Some (EvPop P10 2));              (* 3 *)
    pbe [F;T] false ].                          (* 4 build_page returns *)

Lemma pb_coherent : lev_coherent_stmt (Ltr tr_pb) (Rtr tr_pb).
Proof. apply coh_sound. reflexivity. Qed.

Definition K_pb : Kernel (Ltr tr_pb) (Rtr tr_pb) := Ktr tr_pb (fun x => x = 4%nat).
Definition u_pb : Seg unit := mkSeg tt [arg_x None].

Theorem hole_at_page_start : forall O,
  SegEnd (Ltr tr_pb) (Rtr tr_pb) K_pb [] tt u_pb 0%nat 1%nat /\
  SoundRes O (Ltr tr_pb) (Rtr tr_pb) K_pb (SegEnd (Ltr tr_pb) (Rtr tr_pb) K_pb [] tt u_pb 1%nat)
           u_pb 1%nat 1%nat (Hole 0 0 2%nat (fun _ => Post 4%nat (fun _ => []))).
Proof.
  intros O. split; [right; left; reflexivity|]. cbn [SoundRes].
  exists (arg_x None), 2%nat, P10, 2%nat.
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

(* ------------------------------------------------------------ 6. version 5's None dodge *)

(* \foo{x}\bar{x}: \foo's #1 was scanned before the segment and is pushed at 2; then \bar
   scans {x} from the FILE at 5, inside the segment, and its #1 is pushed at 7. Declaring
   \bar's argument None hides that scan's table. *)
Definition tr_dodge : list TC :=
  [ ev [F;T] None;                              (* 0 *)
    ev [M;F;T] (Some (EvPush M 2));             (* 1 \foo's body *)
    ev [P10;M;F;T] (Some (EvPush P10 3));       (* 2 \foo's #1 = x *)
    ev [M;F;T] (Some (EvPop P10 3));            (* 3 *)
    ev [F;T] (Some (EvPop M 2));                (* 4 *)
    mkTC [F;T] None (Some (11, [7])) None;      (* 5 \bar's #1 = x scanned from the file *)
    ev [X;F;T] (Some (EvPush X 2));             (* 6 \bar's body *)
    ev [P11;X;F;T] (Some (EvPush P11 3));       (* 7 \bar's #1 *)
    ev [X;F;T] (Some (EvPop P11 3));            (* 8 *)
    ev [F;T] (Some (EvPop X 2));                (* 9 *)
    ev [F;T] None ].                            (* 10 *)

Lemma dodge_coherent : lev_coherent_stmt (Ltr tr_dodge) (Rtr tr_dodge).
Proof. apply coh_sound. reflexivity. Qed.

Definition K_dodge : Kernel (Ltr tr_dodge) (Rtr tr_dodge) := Ktr tr_dodge (fun x => x = 10%nat).
Definition u_dodge : Seg unit := mkSeg tt [arg_x None].
Definition end_dodge : nat -> Prop :=
  SegEnd (Ltr tr_dodge) (Rtr tr_dodge) K_dodge [] tt u_dodge 0%nat.

(* Version 5's rule (every in-segment scan of these tokens comes after a push of them)
   admitted the None declaration: the push at 2 comes before the scan at 5. *)
Theorem dodge_v5_rule_admitted : forall n c_s p ts,
  NthAfter (Rtr tr_dodge) (is_scan (Rtr tr_dodge)) (fun x => ~ end_dodge x) n 0%nat c_s ->
  scan (Rtr tr_dodge) c_s = Some (p, ts) ->
  decode (Ltr tr_dodge) (store (Rtr tr_dodge) c_s) ts = Some tok_x ->
  exists c_p, NthAfter (Rtr tr_dodge) (PushOf (Ltr tr_dodge) (Rtr tr_dodge) tok_x)
                       (fun x => ~ end_dodge x) 0 0%nat c_p /\ Reach (Rtr tr_dodge) c_p c_s.
Proof.
  intros n c_s p ts Hn Hs _. exists 2%nat. split.
  - unfold end_dodge. walk_push_with not_end.
  - assert (Hcs : c_s = 5%nat).
    { do 11 (destruct c_s as [|c_s]; [vm_compute in Hs; try discriminate; auto|]).
      destruct c_s; vm_compute in Hs; discriminate. }
    subst c_s. exact (reach_up tr_dodge 3 2 ltac:(vm_compute; lia)).
Qed.

(* Version 6's rule refuses it: the scan at 5 reads x from the file. *)
Theorem dodge_none_refused :
  ~ NoFileScan (Ltr tr_dodge) (Rtr tr_dodge) end_dodge (arg_x None) 0%nat.
Proof.
  intros H. apply (H 0%nat 5%nat 11 [7]).
  - unfold end_dodge.
    repeat (first [ eapply nth_here; [reflexivity | exists 11, [7]; reflexivity]
                  | eapply nth_skip; [reflexivity | intros (pp & tt' & Hsc); vm_compute in Hsc;
                                                    discriminate Hsc | not_end | ] ]).
  - reflexivity.
  - reflexivity.
  - exists 1, 1, 0, 0, [T]. reflexivity.
Qed.

(* And the hole on that argument, the push at 7, is still statable: so under version 5 a
   holed argument read from the file in its own segment could skip its table. *)
Theorem dodge_hole : forall O,
  SoundRes O (Ltr tr_dodge) (Rtr tr_dodge) K_dodge end_dodge u_dodge 0%nat 0%nat
           (Hole 0 1 7%nat (fun _ => Post 10%nat (fun _ => []))).
Proof.
  intros O. cbn [SoundRes]. exists (arg_x None), 7%nat, P11, 3%nat.
  split; [reflexivity|]. split; [unfold end_dodge; walk_push|]. split; [reflexivity|].
  split; [reflexivity|].
  intros c_after Hu a_after Hg.
  assert (c_after = 8%nat) as -> by (eapply until_first; [exact Hu|reflexivity|exists P11; reflexivity]).
  cbn in Hg. subst a_after. cbn [SoundRes]. unfold end_dodge. post_to 10%nat.
Qed.
