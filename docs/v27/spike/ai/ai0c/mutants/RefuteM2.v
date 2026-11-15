(* Under mutant m2 (lr_fail_last at any pass), h1 derives VFails 1 false, while the
   protocol says KReady. *)
From Coq Require Import ZArith List.
From AI0c Require Import AI0c.
Local Open Scope Z_scope.
Theorem m2_wrong : ~ loop_rel_agrees_stmt.
Proof.
  intros H. destruct (H nat toy_h1 0%nat ltac:(intros [|f] rc0 f' Hx; discriminate Hx)) as [_ Hn].
  assert (D : LoopRel (rel_of toy_h1) 0 0%nat (VFails 1 false) None).
  { eapply lr_fail_last with (s' := 1%nat); [repeat split|discriminate|cbv; auto]. }
  pose proof (proj2 (Hn 1%Z false None) D). discriminate.
Qed.
