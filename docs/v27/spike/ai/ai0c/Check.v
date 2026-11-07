(* Build-time checks for AI0c.v: what the statements quantify over, and that the only
   proof terms (the Examples) rest on no assumption. Run by build.sh. *)
From AI0c Require Import AI0c.
Check fuel_monotone_stmt.
Check Protocol.
Check FaithfulEngine.
Check ai7_agrees_stmt.
Check Bnd.
Check BndTok.
Check Sound.
Check decide.
Check Obligations.
Check kpass_exact_stmt.
Check static_decider_exact_stmt.
Check static_ready_iff_pdflatex_stmt.
Check static_not_ready_pdflatex_stmt.
Check ai0c_no_contradiction_stmt.
Print Assumptions h1_retry.
Print Assumptions nopages.
Print Assumptions third_pass.
Print Assumptions oscillating.
Print Assumptions outside_later.
Print Assumptions static_decider_exact_stmt.
