(* Under mutant m3 (a 4th retry allowed), a job that fails 3 times and compiles on pass 4
   derives VCompiles, while the protocol stops at 3 passes: KNotReady 1 false. *)
From Coq Require Import ZArith List.
From AI0c Require Import AI0c.
Local Open Scope Z_scope.
Definition toy_late (f : nat) : PassRes nat :=
  if Nat.ltb f 3 then PEnded 1%Z false None (S f) else PEnded 0%Z true None (S f).
Theorem m3_wrong : ~ loop_rel_agrees_stmt.
Proof.
  intros H. destruct (H nat toy_late 0%nat
                   ltac:(intros f rc0 f' Hx; unfold toy_late in Hx; destruct (Nat.ltb f 3); discriminate Hx))
    as [[_ Hr] _].
  assert (D : exists e, LoopRel (rel_of toy_late) 0 0%nat VCompiles e).
  { exists None.
    eapply lr_retry with (rc := 1%Z) (pdf := false) (err := None) (s' := 1%nat); [repeat split|discriminate|cbv; auto|].
    eapply lr_retry with (rc := 1%Z) (pdf := false) (err := None) (s' := 2%nat); [repeat split|discriminate|cbv; auto|].
    eapply lr_retry with (rc := 1%Z) (pdf := false) (err := None) (s' := 3%nat); [repeat split|discriminate|cbv; auto|].
    change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (pdf := true) (err := None) (s' := 4%nat) (s'' := 5%nat); repeat split. }
  specialize (Hr D). discriminate.
Qed.
