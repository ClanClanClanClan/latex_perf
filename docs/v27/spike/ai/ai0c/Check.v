(* Every theorem the answers cite, by its FULLY QUALIFIED name, bound to the FULL statement
   it claims:
     Definition <File>_<name> : <statement> := @AI0c.<File>.<name>.
   A constant of the same short name in another file cannot stand in for it (review 5,
   A5-1). The `@` stops Coq from inserting implicit arguments and a Definition refuses
   unresolved holes, so a theorem restated as True, or given a premise its statement does
   not have (a False section hypothesis, an implicit False argument, a type-class premise
   filled by a hint), fails to compile here (review 6, R6C-6, A6-2, A6-3). A bare `Check`
   is not enough: Coq 8.18's Check accepts a term with unresolved holes. The AI0c libraries
   are Required but NOT Imported, so every AI0c name below is written in full and none can
   shadow a standard name (nil, eq, List.In) inside a statement.
   What build.sh does with this file (its stage 3), since version 7: it compiles it; it
   parses it, and nothing may follow the three lines below but bindings of the form above,
   each named after its head, none twice, no statement ending a command or running a
   tactic, every AI0c name written AI0c.<File>.<name> in full (a partially qualified or
   nested name fails); for every AI0c.<File>.<name> it mentions, `Locate` must print
   exactly `Constant AI0c.<File>.<name>` for a head (a statement's other names may also be
   an Inductive or a Constructor), so an alias standing in for a theorem fails (A6-2); and
   stage 4 runs Print Assumptions on every binding, every head and every other name here,
   and every assumption they use must be one of Coq's Primitive declarations. *)
From Coq Require Import ZArith List.
From AI0c Require AI0c Proofs Holes Toy Split LoopTable.
Import ListNotations.

(* §10's theorems, for every instantiation that meets the Obligations *)
Definition Proofs_kpass_exact : forall E O W L R K, AI0c.AI0c.kpass_exact_stmt E O W L R K
  := @AI0c.Proofs.kpass_exact.
Definition Proofs_decider_exact :
         forall E O W L R K, AI0c.AI0c.static_decider_exact_stmt E O W L R K
  := @AI0c.Proofs.decider_exact.
Definition Proofs_ready_iff :
         forall E O W L R K, AI0c.AI0c.static_ready_iff_pdflatex_stmt E O W L R K
  := @AI0c.Proofs.ready_iff.
Definition Proofs_not_ready :
         forall E O W L R K, AI0c.AI0c.static_not_ready_pdflatex_stmt E O W L R K
  := @AI0c.Proofs.not_ready.
Definition Proofs_cause :
         forall E O W L R K, AI0c.AI0c.static_cause_pdflatex_stmt E O W L R K
  := @AI0c.Proofs.cause.
Definition Proofs_ready_iff_at :
         forall E O W L R K, AI0c.AI0c.static_ready_iff_at_stmt E O W L R K
  := @AI0c.Proofs.ready_iff_at.
Definition Proofs_not_ready_at :
         forall E O W L R K, AI0c.AI0c.static_not_ready_at_stmt E O W L R K
  := @AI0c.Proofs.not_ready_at.
Definition Proofs_cause_at : forall E O W L R K, AI0c.AI0c.static_cause_at_stmt E O W L R K
  := @AI0c.Proofs.cause_at.
Definition Proofs_faithful_agrees_at : forall E O W inst oracle,
         AI0c.AI0c.FaithfulEngine E O W inst oracle ->
         forall d, AI0c.AI0c.OracleAgreesAt E O W inst oracle d
  := @AI0c.Proofs.faithful_agrees_at.
Definition Proofs_faithful_cause_at : forall E O W inst oracle_cause,
         AI0c.AI0c.FaithfulCause E O W inst oracle_cause ->
         forall d, AI0c.AI0c.CauseAgreesAt E O W inst oracle_cause d
  := @AI0c.Proofs.faithful_cause_at.
Definition Proofs_protocol_functional :
         forall E O W, AI0c.AI0c.fuel_monotone_stmt E -> AI0c.AI0c.protocol_functional_stmt E O W
  := @AI0c.Proofs.protocol_functional.
Definition Proofs_loop_rel_agrees : AI0c.AI0c.loop_rel_agrees_stmt
  := @AI0c.Proofs.loop_rel_agrees.

(* treatments *)
Definition Proofs_reached_inv : forall W L R Inv same_obs,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c, AI0c.AI0c.Reached W R c -> Inv c
  := @AI0c.Proofs.reached_inv.
Definition Proofs_runends_functional : forall O R c rc pdf err rc' pdf' err',
         AI0c.AI0c.RunEnds O R c rc pdf err -> AI0c.AI0c.RunEnds O R c rc' pdf' err' ->
         rc = rc' /\ pdf = pdf' /\ err = err'
  := @AI0c.Proofs.runends_functional.
Definition Proofs_treatment_outside_if_split : forall E O W L R Inv same_obs d,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         AI0c.AI0c.BodySplit O W L R Inv same_obs d ->
         forall K, AI0c.AI0c.Treatment E O W L R Inv same_obs K ->
           AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.treatment_outside_if_split.
Definition Proofs_kill_of_split : forall E O W L R Inv same_obs d,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         AI0c.AI0c.BodySplit O W L R Inv same_obs d ->
         (exists K0, AI0c.AI0c.Obligations E O W L R K0 /\ AI0c.AI0c.DesignRequirements W L R K0 /\
                     AI0c.AI0c.Pinned W L R K0 /\
                     AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) ->
         AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_of_split.
Definition Proofs_pass_kill_exclusive : forall E O W L R Inv same_obs battery members d,
         AI0c.AI0c.ai0c_pass_stmt E O W L R Inv same_obs battery members -> List.In d members ->
         ~ AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.pass_kill_exclusive.
Definition Proofs_kill_never_under_eq : forall E O W L R Inv d,
         ~ AI0c.AI0c.ai0c_kill_stmt E O W L R Inv (@eq (AI0c.AI0c.conf R)) d
  := @AI0c.Proofs.kill_never_under_eq.
Definition Proofs_kill_has_verdict : forall E O W L R Inv same_obs d,
         AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d ->
         exists v e, AI0c.AI0c.Protocol E O W d v e
  := @AI0c.Proofs.kill_has_verdict.
Definition Proofs_pass_member_has_verdict : forall E O W L R Inv same_obs battery members,
         AI0c.AI0c.ai0c_pass_stmt E O W L R Inv same_obs battery members ->
         List.Forall (fun d => exists v e, AI0c.AI0c.Protocol E O W d v e) members
  := @AI0c.Proofs.pass_member_has_verdict.
Definition Proofs_pinned_needs_body_start : forall E O W L R K d,
         AI0c.AI0c.Pinned W L R K -> AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = None ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.pinned_needs_body_start.
Definition Proofs_treatment_case_blind : forall E O W L R Inv same_obs K,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R Inv same_obs K ->
         forall key cs B u a c c' r,
           List.In (key, cs) (AI0c.AI0c.k_cache K) ->
           AI0c.AI0c.k_sk_eqb K (AI0c.AI0c.key_kind key) (AI0c.AI0c.sg_kind u) = true ->
           AI0c.AI0c.k_key_agrees K a key = true ->
           AI0c.AI0c.select L R K a u cs = AI0c.AI0c.SelOk _ r ->
           AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.AtBoundary L R c -> AI0c.AI0c.k_occurs K B u c ->
           Inv c -> Inv c' -> same_obs c c' -> AI0c.AI0c.Halts R c' ->
           AI0c.AI0c.SoundRes O L R K
             (AI0c.AI0c.SegEnd L R K (AI0c.AI0c.k_open K a) B u c') u a c' r
  := @AI0c.Proofs.treatment_case_blind.
Definition Proofs_body_pos_line : forall t bl bc,
         AI0c.AI0c.body_pos t = Some (bl, bc) -> (1 <= bl)%Z
  := @AI0c.Proofs.body_pos_line.

(* Holes.v *)
Definition Holes_emph_execution_hole : forall O,
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_emph) (AI0c.Holes.Rtr AI0c.Holes.tr_emph)
           AI0c.Holes.K_emph AI0c.Holes.end_emph AI0c.Holes.u_emph 1%nat 1%nat
           (AI0c.AI0c.Hole 0 5 18%nat (fun _ => AI0c.AI0c.Post 21%nat (fun _ => [])))
  := @AI0c.Holes.emph_execution_hole.
Definition Holes_emph_none_admissible :
         AI0c.AI0c.NoTokScan (AI0c.Holes.Ltr AI0c.Holes.tr_emph) (AI0c.Holes.Rtr AI0c.Holes.tr_emph)
           AI0c.Holes.end_emph (AI0c.Holes.arg_x None) 1%nat
  := @AI0c.Holes.emph_none_admissible.
Definition Holes_foo_two_holes : forall O,
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_foo) (AI0c.Holes.Rtr AI0c.Holes.tr_foo)
           AI0c.Holes.K_foo
           (AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_foo) (AI0c.Holes.Rtr AI0c.Holes.tr_foo)
              AI0c.Holes.K_foo [] tt AI0c.Holes.u_foo 0%nat)
           AI0c.Holes.u_foo 0%nat 0%nat
           (AI0c.AI0c.Hole 0 0 4%nat (fun _ =>
              AI0c.AI0c.Hole 1 0 6%nat (fun _ => AI0c.AI0c.Post 9%nat (fun _ => []))))
  := @AI0c.Holes.foo_two_holes.
Definition Holes_page_scan_before : forall O,
         AI0c.AI0c.ArgScanned (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
           (AI0c.Holes.end_page AI0c.Holes.u_page_before 0%nat) 0
           (AI0c.Holes.arg_x (Some 0%nat)) 0%nat 1%nat /\
         AI0c.AI0c.TokScansHold (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
           (AI0c.Holes.end_page AI0c.Holes.u_page_before 0%nat)
           (AI0c.Holes.arg_x (Some 0%nat)) 0%nat /\
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
           AI0c.Holes.K_page (AI0c.Holes.end_page AI0c.Holes.u_page_before 0%nat)
           AI0c.Holes.u_page_before 0%nat 0%nat (AI0c.AI0c.Post 5%nat (fun _ => []))
  := @AI0c.Holes.page_scan_before.
Definition Holes_page_none_refused :
         ~ AI0c.AI0c.NoTokScan (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
             (AI0c.Holes.end_page AI0c.Holes.u_page_before 0%nat) (AI0c.Holes.arg_x None) 0%nat
  := @AI0c.Holes.page_none_refused.
Definition Holes_page_hole_after : forall O,
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
           AI0c.Holes.K_page (AI0c.Holes.end_page AI0c.Holes.u_page_after 10%nat)
           AI0c.Holes.u_page_after 10%nat 10%nat
           (AI0c.AI0c.Hole 0 4 25%nat (fun _ => AI0c.AI0c.Post 28%nat (fun _ => [])))
  := @AI0c.Holes.page_hole_after.
Definition Holes_page_after_none_admissible :
         AI0c.AI0c.NoTokScan (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
           (AI0c.Holes.end_page AI0c.Holes.u_page_after 10%nat) (AI0c.Holes.arg_x None) 10%nat
  := @AI0c.Holes.page_after_none_admissible.
Definition Holes_hole_at_page_start : forall O,
         AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_pb) (AI0c.Holes.Rtr AI0c.Holes.tr_pb)
           AI0c.Holes.K_pb [] tt AI0c.Holes.u_pb 0%nat 1%nat /\
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_pb) (AI0c.Holes.Rtr AI0c.Holes.tr_pb)
           AI0c.Holes.K_pb
           (AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_pb) (AI0c.Holes.Rtr AI0c.Holes.tr_pb)
              AI0c.Holes.K_pb [] tt AI0c.Holes.u_pb 1%nat)
           AI0c.Holes.u_pb 1%nat 1%nat
           (AI0c.AI0c.Hole 0 0 2%nat (fun _ => AI0c.AI0c.Post 4%nat (fun _ => [])))
  := @AI0c.Holes.hole_at_page_start.
Definition Holes_window_coherent :
         AI0c.AI0c.lev_coherent_stmt (AI0c.Holes.Ltr AI0c.Holes.tr_window)
           (AI0c.Holes.Rtr AI0c.Holes.tr_window)
  := @AI0c.Holes.window_coherent.
Definition Holes_dodge_v5_rule_admitted : forall n c_s p ts b,
         AI0c.AI0c.NthAfter (AI0c.Holes.Rtr AI0c.Holes.tr_dodge)
           (AI0c.AI0c.is_scan (AI0c.Holes.Rtr AI0c.Holes.tr_dodge))
           (fun x => ~ AI0c.Holes.end_dodge x) n 0%nat c_s ->
         AI0c.AI0c.scan (AI0c.Holes.Rtr AI0c.Holes.tr_dodge) c_s = Some (p, ts, b) ->
         AI0c.AI0c.decode (AI0c.Holes.Ltr AI0c.Holes.tr_dodge)
           (AI0c.AI0c.store (AI0c.Holes.Rtr AI0c.Holes.tr_dodge) c_s) ts = Some AI0c.Holes.tok_x ->
         exists c_p, AI0c.AI0c.NthAfter (AI0c.Holes.Rtr AI0c.Holes.tr_dodge)
                       (AI0c.AI0c.PushOf (AI0c.Holes.Ltr AI0c.Holes.tr_dodge)
                          (AI0c.Holes.Rtr AI0c.Holes.tr_dodge) AI0c.Holes.tok_x)
                       (fun x => ~ AI0c.Holes.end_dodge x) 0 0%nat c_p /\
                     AI0c.AI0c.Reach (AI0c.Holes.Rtr AI0c.Holes.tr_dodge) c_p c_s
  := @AI0c.Holes.dodge_v5_rule_admitted.
Definition Holes_dodge_none_refused :
         ~ AI0c.AI0c.NoTokScan (AI0c.Holes.Ltr AI0c.Holes.tr_dodge) (AI0c.Holes.Rtr AI0c.Holes.tr_dodge)
             AI0c.Holes.end_dodge (AI0c.Holes.arg_x None) 0%nat
  := @AI0c.Holes.dodge_none_refused.
Definition Holes_dodge_hole : forall O,
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_dodge) (AI0c.Holes.Rtr AI0c.Holes.tr_dodge)
           AI0c.Holes.K_dodge AI0c.Holes.end_dodge AI0c.Holes.u_dodge 0%nat 0%nat
           (AI0c.AI0c.Hole 0 1 7%nat (fun _ => AI0c.AI0c.Post 10%nat (fun _ => [])))
  := @AI0c.Holes.dodge_hole.
Definition Holes_everyeof_scan_ends_on_list :
         AI0c.AI0c.l_stack (AI0c.Holes.Ltr AI0c.Holes.tr_eof)
           (AI0c.AI0c.store (AI0c.Holes.Rtr AI0c.Holes.tr_eof) 3%nat) =
           Some [AI0c.Holes.EOFL; AI0c.Holes.G2; AI0c.Holes.F; AI0c.Holes.T] /\
         AI0c.AI0c.scan (AI0c.Holes.Rtr AI0c.Holes.tr_eof) 3%nat = Some (11%Z, [7%Z], true)
  := @AI0c.Holes.everyeof_scan_ends_on_list.
Definition Holes_everyeof_none_refused :
         ~ AI0c.AI0c.NoTokScan (AI0c.Holes.Ltr AI0c.Holes.tr_eof) (AI0c.Holes.Rtr AI0c.Holes.tr_eof)
             AI0c.Holes.end_eof (AI0c.Holes.arg_x None) 0%nat
  := @AI0c.Holes.everyeof_none_refused.
Definition Holes_retoken_wrong_table_refused :
         ~ AI0c.AI0c.args_scanned_stmt (AI0c.Holes.Ltr AI0c.Holes.tr_s) (AI0c.Holes.Rtr AI0c.Holes.tr_s)
             (AI0c.Holes.K_s (AI0c.Holes.arg_xw (Some 1%nat)))
  := @AI0c.Holes.retoken_wrong_table_refused.
Definition Holes_retoken_right_table_admitted :
         AI0c.AI0c.args_scanned_stmt (AI0c.Holes.Ltr AI0c.Holes.tr_s) (AI0c.Holes.Rtr AI0c.Holes.tr_s)
           (AI0c.Holes.K_s (AI0c.Holes.arg_x (Some 1%nat)))
  := @AI0c.Holes.retoken_right_table_admitted.

(* Toy.v *)
Definition Toy_toy_treatment : AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy
         AI0c.Toy.Ltoy AI0c.Toy.Rtoy AI0c.Toy.Itoy AI0c.Toy.obs_toy AI0c.Toy.Ktoy
  := @AI0c.Toy.toy_treatment.
Definition Toy_toy_admissible : AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy
         AI0c.Toy.Rtoy AI0c.Toy.Itoy AI0c.Toy.obs_toy
  := @AI0c.Toy.toy_admissible.
Definition Toy_toy_pass : forall battery members, AI0c.Toy.graded battery ->
         List.Forall (fun d => AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None) members ->
         AI0c.AI0c.ai0c_pass_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
           AI0c.Toy.Rtoy AI0c.Toy.Itoy AI0c.Toy.obs_toy battery members
  := @AI0c.Toy.toy_pass.
Definition Toy_toy_no_kill : forall d,
         ~ AI0c.AI0c.ai0c_kill_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
             AI0c.Toy.Rtoy AI0c.Toy.Itoy AI0c.Toy.obs_toy d
  := @AI0c.Toy.toy_no_kill.
Definition Toy_toy_protocol : forall d,
         AI0c.AI0c.Protocol AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy d AI0c.AI0c.VCompiles None
  := @AI0c.Toy.toy_protocol.

(* Split.v *)
Definition Split_split_admissible : AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit AI0c.Split.Isplit AI0c.Split.obs_split
  := @AI0c.Split.split_admissible.
Definition Split_twin_unreached : forall x,
         ~ AI0c.AI0c.Reach AI0c.Split.Rsplit (AI0c.AI0c.start AI0c.Split.Rsplit x) AI0c.Split.twin
  := @AI0c.Split.twin_unreached.
Definition Split_split_body : AI0c.AI0c.BodySplit AI0c.Split.Osplit AI0c.Toy.Wtoy
         AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.Isplit AI0c.Split.obs_split AI0c.Split.d0
  := @AI0c.Split.split_body.
Definition Split_k0_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.K0 AI0c.Split.d0 =
           AI0c.AI0c.KReady
  := @AI0c.Split.k0_decides.
Definition Split_split_kill : AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit AI0c.Split.Osplit
         AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.Isplit
         AI0c.Split.obs_split AI0c.Split.d0
  := @AI0c.Split.split_kill.
Definition Split_no_kill_under_eq : ~ AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit
         AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.Isplit
         (@eq AI0c.Split.SC) AI0c.Split.d0
  := @AI0c.Split.no_kill_under_eq.

(* LoopTable.v *)
Definition LoopTable_loop_table_ok : AI0c.LoopTable.table_failures = nil
  := @AI0c.LoopTable.loop_table_ok.
