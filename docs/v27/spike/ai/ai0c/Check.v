(* The type of every headline statement and every proved theorem, for a reader. The
   assumption audit is build.sh's: it runs Print Assumptions on every declared constant
   of AI0c.v, Proofs.v, Holes.v and Toy.v. *)
From AI0c Require Import AI0c Proofs Holes Toy.
Check Protocol.                  Check FaithfulEngine.          Check FaithfulCause.
Check Installed.                 Check ai7_agrees_stmt.         Check lev_coherent_stmt.
Check popped_exact_stmt.         Check SoundRes.                Check SoundEntry.
Check Obligations.               Check DesignRequirements.      Check Treatment.
Check kpass_exact_stmt.          Check static_decider_exact_stmt.
Check static_ready_iff_pdflatex_stmt.  Check static_not_ready_pdflatex_stmt.
Check static_cause_pdflatex_stmt.      Check ai0c_no_contradiction_stmt.
Check ai0c_treats_stmt.          Check ai0c_kill_stmt.          Check loop_rel_agrees_stmt.
(* Proofs.v *)
Check kpass_exact.  Check decider_exact.  Check ready_iff.  Check not_ready.  Check cause.
Check protocol_functional.  Check loop_rel_agrees.  Check oscillating_only.  Check outside_none.
(* Holes.v *)
Check emph_execution_hole.  Check foo_two_holes.  Check page_scan_before.
Check page_hole_after.  Check hole_at_page_start.  Check window_coherent.
(* Toy.v *)
Check toy_obligations.  Check toy_design.  Check toy_treatment.  Check toy_treats.
Check toy_protocol.
