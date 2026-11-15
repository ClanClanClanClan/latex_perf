(* Under mutant m1 (lr_confirm keeps the FIRST rc-0 pass's verdict), the agreement is false:
   the oscillating .aux derives VCompiles, while the protocol says KNotReady 1 false. *)
From Coq Require Import ZArith List.
From AI0c Require Import AI0c.
Local Open Scope Z_scope.
Theorem m1_wrong : ~ loop_rel_agrees_stmt.
Proof.
  intros H. destruct (H nat toy_osc 0%nat ltac:(intros [|f] rc0 f' Hx; discriminate Hx)) as [[_ Hr] _].
  assert (D : exists e, LoopRel (rel_of toy_osc) 0 0%nat VCompiles e).
  { exists None. change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := 1%nat) (rc2 := 1%Z) (pdf2 := false) (err2 := None) (s'' := 2%nat);
      repeat split. }
  specialize (Hr D). discriminate.
Qed.
