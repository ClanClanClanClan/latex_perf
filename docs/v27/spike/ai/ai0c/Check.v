(* Build-time checks for AI0c.v: the type of every statement, and Print Assumptions of
   every statement and every test. Statements are Definitions of Props, so they may
   mention only Coq's primitive types (which Values.v uses); the tests must be closed. *)
From AI0c Require Import AI0c.
Check world_pass1_stmt.        Print Assumptions world_pass1_stmt.
Check fuel_monotone_stmt.      Print Assumptions fuel_monotone_stmt.
Check Protocol.                Print Assumptions Protocol.
Check protocol_functional_stmt. Print Assumptions protocol_functional_stmt.
Check FaithfulEngine.          Print Assumptions FaithfulEngine.
Check FaithfulCause.           Print Assumptions FaithfulCause.
Check ai7_agrees_stmt.         Print Assumptions ai7_agrees_stmt.
Check Bnd.                     Check BndTok.            Check AtBoundary.
Check SoundEntry.              Print Assumptions SoundEntry.
Check decide.                  Check decide_doc.
Check Obligations.             Print Assumptions Obligations.
Check arg_env_honest_stmt.     Print Assumptions arg_env_honest_stmt.
Check kpass_exact_stmt.        Print Assumptions kpass_exact_stmt.
Check static_decider_exact_stmt.        Print Assumptions static_decider_exact_stmt.
Check static_ready_iff_pdflatex_stmt.   Print Assumptions static_ready_iff_pdflatex_stmt.
Check static_not_ready_pdflatex_stmt.   Print Assumptions static_not_ready_pdflatex_stmt.
Check ai0c_no_contradiction_stmt.       Print Assumptions ai0c_no_contradiction_stmt.
Print Assumptions h1_retry.     Print Assumptions nopages.      Print Assumptions third_pass.
Print Assumptions oscillating.  Print Assumptions outside_later.
Print Assumptions h1_rel.       Print Assumptions nopages_rel.  Print Assumptions third_pass_rel.
