(* Every headline theorem, by its FULLY QUALIFIED name, checked against the statement it
   claims: a constant of the same short name in another file cannot stand in for it
   (review 5, A5-1). build.sh compiles this file and runs Print Assumptions on each of
   these names; the assumption audit over every constant is build.sh's stage 3. *)
From AI0c Require Import AI0c Proofs Holes Toy Split LoopTable.

(* §10's theorems, for every instantiation that meets the Obligations *)
Check (AI0c.Proofs.kpass_exact : forall E O W L R K, AI0c.AI0c.kpass_exact_stmt E O W L R K).
Check (AI0c.Proofs.decider_exact :
         forall E O W L R K, AI0c.AI0c.static_decider_exact_stmt E O W L R K).
Check (AI0c.Proofs.ready_iff :
         forall E O W L R K, AI0c.AI0c.static_ready_iff_pdflatex_stmt E O W L R K).
Check (AI0c.Proofs.not_ready :
         forall E O W L R K, AI0c.AI0c.static_not_ready_pdflatex_stmt E O W L R K).
Check (AI0c.Proofs.cause :
         forall E O W L R K, AI0c.AI0c.static_cause_pdflatex_stmt E O W L R K).
Check (AI0c.Proofs.ready_iff_at :
         forall E O W L R K, AI0c.AI0c.static_ready_iff_at_stmt E O W L R K).
Check (AI0c.Proofs.not_ready_at :
         forall E O W L R K, AI0c.AI0c.static_not_ready_at_stmt E O W L R K).
Check (AI0c.Proofs.cause_at : forall E O W L R K, AI0c.AI0c.static_cause_at_stmt E O W L R K).
Check (AI0c.Proofs.faithful_agrees_at : forall E O W inst oracle,
         AI0c.AI0c.FaithfulEngine E O W inst oracle ->
         forall d, AI0c.AI0c.OracleAgreesAt E O W inst oracle d).
Check (AI0c.Proofs.protocol_functional :
         forall E O W, AI0c.AI0c.fuel_monotone_stmt E -> AI0c.AI0c.protocol_functional_stmt E O W).
Check (AI0c.Proofs.loop_rel_agrees : AI0c.AI0c.loop_rel_agrees_stmt).

(* treatments *)
Check (AI0c.Proofs.treatment_outside_if_split : forall E O W L R Inv same_obs d,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs -> AI0c.AI0c.BodySplit O W L R same_obs d ->
         forall K, AI0c.AI0c.Treatment E O W L R Inv same_obs K ->
           AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true).
Check (AI0c.Proofs.kill_of_split : forall E O W L R Inv same_obs d,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs -> AI0c.AI0c.BodySplit O W L R same_obs d ->
         (exists K0, AI0c.AI0c.Obligations E O W L R K0 /\ AI0c.AI0c.DesignRequirements W L R K0 /\
                     AI0c.AI0c.Pinned W L R K0 /\
                     AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) ->
         AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d).
Check (AI0c.Proofs.kill_has_verdict : forall E O W L R Inv same_obs d,
         AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d ->
         exists v e, AI0c.AI0c.Protocol E O W d v e).
Check (AI0c.Proofs.pass_member_has_verdict : forall E O W L R Inv same_obs battery members,
         AI0c.AI0c.ai0c_pass_stmt E O W L R Inv same_obs battery members ->
         List.Forall (fun d => exists v e, AI0c.AI0c.Protocol E O W d v e) members).
Check (AI0c.Proofs.pinned_needs_body_start : forall E O W L R K d,
         AI0c.AI0c.Pinned W L R K -> AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = None ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true).
Check AI0c.Proofs.treatment_case_blind.

(* Holes.v, Toy.v, Split.v, LoopTable.v *)
Check AI0c.Holes.emph_execution_hole.  Check AI0c.Holes.emph_none_admissible.
Check AI0c.Holes.foo_two_holes.  Check AI0c.Holes.page_scan_before.
Check AI0c.Holes.page_none_refused.  Check AI0c.Holes.page_hole_after.
Check AI0c.Holes.page_after_none_admissible.  Check AI0c.Holes.hole_at_page_start.
Check AI0c.Holes.window_coherent.  Check AI0c.Holes.dodge_v5_rule_admitted.
Check AI0c.Holes.dodge_none_refused.  Check AI0c.Holes.dodge_hole.
Check (AI0c.Toy.toy_treatment : AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy
         AI0c.Toy.Ltoy AI0c.Toy.Rtoy AI0c.Toy.Itoy AI0c.Toy.obs_toy AI0c.Toy.Ktoy).
Check AI0c.Toy.toy_pass.  Check AI0c.Toy.toy_no_kill.  Check AI0c.Toy.toy_protocol.
Check (AI0c.Split.split_kill : AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit AI0c.Split.Osplit
         AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.Isplit
         AI0c.Split.obs_split AI0c.Split.d0).
Check (AI0c.Split.no_kill_under_eq : ~ AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit
         AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.Isplit
         (@eq AI0c.Split.SC) AI0c.Split.d0).
Check (AI0c.LoopTable.loop_table_ok : AI0c.LoopTable.table_failures = nil).
