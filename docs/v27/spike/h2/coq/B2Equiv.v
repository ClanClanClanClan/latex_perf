(* B2 (spike H.5 stage 2): the restructured interpreter IS the pre-B2 interpreter.

   Each member of Interp.v's mutual block is equal to the same member of RefInterp.v (the
   pre-B2 block, verbatim up to the later changes listed in h5/tools/b2gen.py) by reflexivity:
   the kernel unfolds NAME_body and beta-reduces, and the two fixpoints then have the same
   bodies. So is the whole program's run (Main.run, whose text is unchanged, states it over
   Interp.callp). Proof obligations: these eleven equalities, nothing else. Print Assumptions
   lists only the kernel's primitive types and operations (PrimInt63, PrimFloat, PArray), which
   the statements' own terms use: no axiom. Two more lemmas, further down, say what the changes
   of 2026-12-26 do.
   The negative control shows reflexivity is not vacuous here: a member is NOT convertible to
   its pre-B2 counterpart run with one more unit of fuel. *)

From Coq Require Import ZArith List String Lia.
Local Open Scope string_scope.
From PS Require Import Syntax Values Interp RefInterp ProgGlobals Prog Boundary CMain Main.
Import ListNotations.
Local Open Scope Z_scope.

Lemma evale_b2 : Interp.evale = RefInterp.evale. Proof. reflexivity. Qed.
Lemma evall_b2 : Interp.evall = RefInterp.evall. Proof. reflexivity. Qed.
Lemma evalargs_b2 : Interp.evalargs = RefInterp.evalargs. Proof. reflexivity. Qed.
Lemma evalx_b2 : Interp.evalx = RefInterp.evalx. Proof. reflexivity. Qed.
Lemma callp_b2 : Interp.callp = RefInterp.callp. Proof. reflexivity. Qed.
Lemma exec_b2 : Interp.exec = RefInterp.exec. Proof. reflexivity. Qed.
Lemma for_loop_b2 : Interp.for_loop = RefInterp.for_loop. Proof. reflexivity. Qed.
Lemma exec_list_b2 : Interp.exec_list = RefInterp.exec_list. Proof. reflexivity. Qed.
Lemma goto_in_b2 : Interp.goto_in = RefInterp.goto_in. Proof. reflexivity. Qed.
Lemma write_items_b2 : Interp.write_items = RefInterp.write_items. Proof. reflexivity. Qed.

(* the program's semantics: Main.run with the pre-B2 interpreter in place of the new one *)
Lemma run_b2 :
  Main.run = fun fuel x => RefInterp.callp procs_array nglobals ext fuel P_mainbody [] (initial_state x).
Proof. reflexivity. Qed.

(* ---------------------------------------------------------------- the changes of 2026-12-26
   (h5/tools/b2gen.py, LATER). Reading a whole memory word that was never set used to be Stuck.
   It now gives a word whose bytes are all unset, unless the word is a procedure's own variable.
   Every other read is as before. *)
Definition read_loc_before (st : state) (t : ty) (l : loc) : ld_res :=
  match cell_at st (lb l) (lo l) with
  | None => LdStuck (StBounds "read")
  | Some k =>
    match lsl l with
    | None => load_cell (io_char_signed (st_io st)) t k
    | Some (boff, nb, sk) =>
      match word_of k with
      | Some (bits, mask) => load_slice boff nb sk bits mask
      | None => LdStuck (StType "slice of a non-word")
      end
    end
  end.

Lemma read_loc_change : forall st t l,
  read_loc st t l = read_loc_before st t l \/
  (read_loc_before st t l = LdStuck StUninit /\ lb l < frame_base /\
   (read_loc st t l = LdOk (VW 8 0 0) \/ read_loc st t l = LdOk (VW 4 0 0))).
Proof.
  intros st t l. unfold read_loc, read_loc_before.
  destruct (cell_at st (lb l) (lo l)) as [k|]; [|left; reflexivity].
  destruct (lsl l) as [[[boff nb] sk]|]; [left; reflexivity|].
  destruct k; try (left; reflexivity).
  destruct t; try (left; reflexivity); destruct (lb l <? frame_base) eqn:E;
    try (left; reflexivity); right; (split; [reflexivity|]); (split; [apply Z.ltb_lt; exact E|]);
    [left|right]; reflexivity.
Qed.

(* a block the C boundary allocates is never a procedure's frame *)
Lemma alloc_cells_below : forall cs st st' b, alloc_cells cs st = Some (st', b) -> b < frame_base.
Proof.
  intros cs st st' b. unfold alloc_cells.
  destruct (frame_base <=? hp st + 1) eqn:E; [discriminate|].
  destruct (put_cells _ _ _ _); [|discriminate]. intro H. injection H as _ <-.
  apply Z.leb_gt in E. lia.
Qed.

(* negative control *)
Goal Interp.exec = fun procs sb ext fuel s st => RefInterp.exec procs sb ext (S fuel) s st.
Proof. Fail reflexivity. Abort.

Print Assumptions run_b2.
