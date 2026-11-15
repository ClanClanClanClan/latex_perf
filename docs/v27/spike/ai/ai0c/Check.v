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
   and every assumption they use must be one of Coq's Primitive declarations.
   Since version 8 (review 7, R7C-3, R7F-4): a Definition fills a hole in its statement
   from the head's own type, so a statement `_`, or `forall E O W L R K, _`, bound a
   theorem restated as True. Stage 3 now refuses a standalone `_` and every `?` (an
   existential such as `?[P]`) anywhere in a statement, so SelOk's type argument is written
   out below; and the sorted heads must be exactly the committed manifest Check.heads, one
   per line, so a dropped, added or doubled binding fails. That refusal is lexical, and a
   binder written WITHOUT its type is a hole too, which the Definition filled from the
   head's type: `forall h E O W L R K, ...` bound ready_iff with a hidden False premise
   (review 8, R8C-1, R8F-1). Many binders below are written without a type (`forall d`,
   `forall E O W L R K`). So since version 9 stage 3 ELABORATES EACH STATEMENT ALONE: it
   compiles, for every binding b here, `Definition S_<b> := <statement>.` with no head in
   sight, and only then `Definition <b> : S_<b> := @<head>.` (or the equation's `fun`); a
   statement whose own text does not fix every binder's type, every implicit argument and
   every hole fails, and the message names the binding. What stage 3 checks is that each
   statement elaborates alone, not that each binder's type is written out.
   Since version 9 (review 8, R8C-2, R8F-4): a change to a definition's BODY that kept every
   proof left this file, and so the build's log, byte for byte the same (ReachesBody's
   every-pass clause weakened to True; KPass narrowed to the kernel's initial abstract
   files). So this file also holds, at its end, a DEFINITIONAL EQUATION
     Definition <Name>_eq : forall <typed binders>, AI0c.AI0c.<Name> <args> = (<body>)
       := fun <args> => eq_refl.
   for every Prop-valued definition the PASS, KILL and ready_iff statements reach through
   Prop-valued definitions, for §10's other statements, for BodySplit's chain and what
   ObsAdmissible's fields name, and for four computational definitions (decide, decide_doc,
   is_outside, pass_io); the body is the definition's own, written out (Coq printed it;
   ~/.cache/lp-ai0c/v9/tools/mkeq.py turned the print into this form), and the committed
   manifest Check.defs lists the names, one per line, which stage 3 compares with the
   equations exactly. Stage 4 then COMPUTES, in Coq (an Ltac2 search over the elaborated
   terms, not a text search), every Prop-valued AI0c constant reachable from the PASS,
   KILL and ready_iff statements and from Check.defs's names through Prop-valued
   definitions, and fails if one is neither in Check.defs nor a record field bound here
   with its type. The search does not go through records or inductive predicates (the
   Obligations' statements, for one, are not pinned here: a LIMIT, NOTE §7, whose names the
   log prints). ObsAdmissible's fields, the Resumable fields and the Kernel fields
   these definitions use are bound with their types written out. Sentinels.v's theorems
   are bound with the statements they refute written out, so that no name hides what is
   refuted. Computational definitions (body_pos and its helpers, decide's fold, the
   protocol loop) stay pinned by AI0c.v's Examples, LoopTable.v and the mutants. *)
From Coq Require Import ZArith List.
From AI0c Require AI0c Proofs Holes Toy Split Sentinels LoopTable.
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
           AI0c.AI0c.select L R K a u cs =
             AI0c.AI0c.SelOk (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) r ->
           AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.AtBoundary L R c -> AI0c.AI0c.k_occurs K B u c ->
           Inv c -> Inv c' -> same_obs c c' -> AI0c.AI0c.Halts R c' ->
           AI0c.AI0c.SoundRes O L R K
             (AI0c.AI0c.SegEnd L R K (AI0c.AI0c.k_open K a) B u c') u a c' r
  := @AI0c.Proofs.treatment_case_blind.
Definition Proofs_body_pos_line : forall t bl bc,
         AI0c.AI0c.body_pos t = Some (bl, bc) -> (1 <= bl)%Z
  := @AI0c.Proofs.body_pos_line.

(* version 8: PASS members' twins halt (review 7, R7C-1); the lower bounds (R7F-2) *)
Definition Proofs_decided_kpass : forall E O W L R K,
         AI0c.AI0c.Obligations E O W L R K ->
         forall d, AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
           AI0c.AI0c.KPass L R K d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
  := @AI0c.Proofs.decided_kpass.
Definition Proofs_closed_on_member : forall W L R Inv same_obs K d P,
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         AI0c.AI0c.TwinsHalt W L R Inv same_obs K d ->
         AI0c.AI0c.ObsClosed R Inv same_obs P ->
         forall fs, AI0c.AI0c.KPass L R K d fs ->
         forall c, AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
           AI0c.AI0c.Halts R c ->
           forall c', Inv c' -> same_obs c c' -> P c -> P c'
  := @AI0c.Proofs.closed_on_member.
Definition Proofs_obs_closed_weaker : forall R Inv same_obs (P : AI0c.AI0c.conf R -> Prop),
         (forall c c', Inv c -> Inv c' -> same_obs c c' -> P c -> P c') ->
         AI0c.AI0c.ObsClosed R Inv same_obs P
  := @AI0c.Proofs.obs_closed_weaker.
Definition Proofs_pass_closed_on_members : forall E O W L R Inv same_obs battery members,
         AI0c.AI0c.ai0c_pass_stmt E O W L R Inv same_obs battery members ->
         exists K, AI0c.AI0c.Treatment E O W L R Inv same_obs K /\
           List.Forall (fun d =>
             AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false /\
             forall fs, AI0c.AI0c.KPass L R K d fs ->
             forall c, AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
               AI0c.AI0c.Halts R c ->
               forall c', Inv c' -> same_obs c c' ->
                 (forall a, AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.k_gamma K a c') /\
                 (forall B u, AI0c.AI0c.k_occurs K B u c -> AI0c.AI0c.k_occurs K B u c') /\
                 (forall key cs, List.In (key, cs) (AI0c.AI0c.k_cache K) ->
                    AI0c.AI0c.KeyHolds L R K key c -> AI0c.AI0c.KeyHolds L R K key c'))
             members
  := @AI0c.Proofs.pass_closed_on_members.
Definition Proofs_eq_not_admissible : forall W L R c c',
         AI0c.AI0c.Reached W R c -> AI0c.AI0c.twin R c c' -> c' <> c ->
         forall Inv, ~ AI0c.AI0c.ObsAdmissible W L R Inv (@eq (AI0c.AI0c.conf R))
  := @AI0c.Proofs.eq_not_admissible.
Definition Proofs_reached_not_admissible : forall W L R c c',
         AI0c.AI0c.Reached W R c -> AI0c.AI0c.twin R c c' -> ~ AI0c.AI0c.Reached W R c' ->
         forall same_obs, ~ AI0c.AI0c.ObsAdmissible W L R (AI0c.AI0c.Reached W R) same_obs
  := @AI0c.Proofs.reached_not_admissible.
(* version 9: the upper bounds; Inv determined; the KILL needs a twin; the second pass
   (review 8, R8F-2, R8F-4, R8C-2) *)
Definition Proofs_rst_eq : forall (A : Type) (r : A -> A -> Prop),
         (forall x y : A, r x y -> x = y) ->
         forall x y : A, Coq.Relations.Relation_Operators.clos_refl_sym_trans A r x y -> x = y
  := @AI0c.Proofs.rst_eq.
Definition Proofs_inv_determined : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c : AI0c.AI0c.conf R,
           Inv c <->
           exists c0 c1 : AI0c.AI0c.conf R,
             AI0c.AI0c.Reached W R c0 /\ (c1 = c0 \/ AI0c.AI0c.twin R c0 c1) /\
             AI0c.AI0c.Reach R c1 c
  := @AI0c.Proofs.inv_determined.
Definition Proofs_kill_needs_twin : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
         (forall c c' : AI0c.AI0c.conf R, AI0c.AI0c.twin R c c' -> c = c') ->
         ~ AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_needs_twin.
Definition Proofs_decided_kpass_next : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         forall d : AI0c.AI0c.Doc,
           AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
           exists (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (fs1 : AI0c.AI0c.fsnap),
             AI0c.AI0c.Pass E O W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
               (AI0c.AI0c.PO rc pdf err fs1) /\
             AI0c.AI0c.KPass L R K d fs1
  := @AI0c.Proofs.decided_kpass_next.
Definition Proofs_pass_members_reach_body : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass_stmt E O W L R Inv same_obs battery members ->
         exists K : AI0c.AI0c.Kernel L R, AI0c.AI0c.Treatment E O W L R Inv same_obs K /\
           List.Forall (fun d : AI0c.AI0c.Doc =>
             AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false /\
             (exists c : AI0c.AI0c.conf R,
                AI0c.AI0c.Reach R (AI0c.AI0c.start R
                  (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)))) c /\
                AI0c.AI0c.BodyStart L R d c) /\
             forall fs : AI0c.AI0c.fsnap, AI0c.AI0c.KPass L R K d fs ->
               exists c : AI0c.AI0c.conf R,
                 AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
                 AI0c.AI0c.BodyStart L R d c)
             members
  := @AI0c.Proofs.pass_members_reach_body.

(* AI0c.v §11: body_pos on review 7's cases and on version 7's (review 7, R7F-1, R7C-2,
   R7F-6) *)
Definition AI0c_begin_document_split :
         AI0c.AI0c.begin_document = AI0c.AI0c.begin_cs ++ AI0c.AI0c.env_document
  := @AI0c.AI0c.begin_document_split.
Definition AI0c_bp_hat0 : AI0c.AI0c.body_pos AI0c.AI0c.hat0_text = None
  := @AI0c.AI0c.bp_hat0.
Definition AI0c_bp_hat1 : AI0c.AI0c.body_pos AI0c.AI0c.hat1_text = None
  := @AI0c.AI0c.bp_hat1.
Definition AI0c_bp_hat0x : AI0c.AI0c.body_pos AI0c.AI0c.hat0x_text = Some (4%Z, 26%Z)
  := @AI0c.AI0c.bp_hat0x.
Definition AI0c_bp_hat1x : AI0c.AI0c.body_pos AI0c.AI0c.hat1x_text = None
  := @AI0c.AI0c.bp_hat1x.
Definition AI0c_bp_space_then_comment :
         AI0c.AI0c.body_pos (AI0c.AI0c.begin_sp_doc ++ [10%Z; 37%Z; 32%Z] ++
                             AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_space_then_comment.
Definition AI0c_bp_comment_split :
         AI0c.AI0c.body_pos (AI0c.AI0c.begin_cs ++ [37%Z; 10%Z] ++ AI0c.AI0c.env_document ++
                             [10%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_comment_split.
Definition AI0c_bp_usepackage :
         AI0c.AI0c.body_pos (AI0c.AI0c.usepackage_hyperref ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_usepackage.
Definition AI0c_bp_after_percent :
         AI0c.AI0c.body_pos ([120%Z; 92%Z; 37%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_after_percent.
Definition AI0c_bp_after_end :
         AI0c.AI0c.body_pos (AI0c.AI0c.begin_document ++ [10%Z] ++ AI0c.AI0c.end_document ++
                             [10%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_after_end.
Definition AI0c_bp_space_inside :
         AI0c.AI0c.body_pos (AI0c.AI0c.begin_sp_env ++ [10%Z] ++ AI0c.AI0c.begin_document) =
           Some (2%Z, 16%Z)
  := @AI0c.AI0c.bp_space_inside.
Definition AI0c_bp_unique : AI0c.AI0c.body_pos AI0c.AI0c.begin_document = Some (1%Z, 16%Z)
  := @AI0c.AI0c.bp_unique.
Definition AI0c_bp_z : AI0c.AI0c.body_pos ([90%Z] ++ AI0c.AI0c.begin_document) = Some (1%Z, 17%Z)
  := @AI0c.AI0c.bp_z.
Definition AI0c_bp_twice :
         AI0c.AI0c.body_pos (AI0c.AI0c.begin_document ++ [10%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_twice.
Definition AI0c_bp_empty : AI0c.AI0c.body_pos [] = None
  := @AI0c.AI0c.bp_empty.
Definition AI0c_bp_crlf :
         AI0c.AI0c.body_pos ([65%Z; 13%Z; 10%Z] ++ AI0c.AI0c.begin_document) = Some (2%Z, 16%Z)
  := @AI0c.AI0c.bp_crlf.
Definition AI0c_bp_cr :
         AI0c.AI0c.body_pos ([65%Z; 13%Z] ++ AI0c.AI0c.begin_document) = Some (2%Z, 16%Z)
  := @AI0c.AI0c.bp_cr.
Definition AI0c_bp_cr_crlf :
         AI0c.AI0c.body_pos ([65%Z; 13%Z; 13%Z; 10%Z] ++ AI0c.AI0c.begin_document) =
           Some (3%Z, 16%Z)
  := @AI0c.AI0c.bp_cr_crlf.
Definition AI0c_bp_bom :
         AI0c.AI0c.body_pos ([239%Z; 187%Z; 191%Z] ++ AI0c.AI0c.begin_document) = Some (1%Z, 19%Z)
  := @AI0c.AI0c.bp_bom.
Definition AI0c_bp_trailing_cr :
         AI0c.AI0c.body_pos (AI0c.AI0c.begin_document ++ [13%Z]) = Some (1%Z, 16%Z)
  := @AI0c.AI0c.bp_trailing_cr.
Definition AI0c_bp_sp_alone : AI0c.AI0c.body_pos AI0c.AI0c.begin_sp_doc = None
  := @AI0c.AI0c.bp_sp_alone.
(* AI0c.v §11, version 9: a `%&` first line is GRAY (review 8, R8F-3) *)
Definition AI0c_bp_pct_amp :
         AI0c.AI0c.body_pos ([37%Z; 38%Z; 108%Z; 97%Z; 116%Z; 101%Z; 120%Z; 10%Z] ++
                             AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_pct_amp.
Definition AI0c_bp_pct_amp_bare :
         AI0c.AI0c.body_pos ([37%Z; 38%Z; 10%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_pct_amp_bare.
Definition AI0c_bp_pct_amp_crlf :
         AI0c.AI0c.body_pos ([37%Z; 38%Z; 120%Z; 13%Z; 10%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_pct_amp_crlf.
Definition AI0c_bp_nul_pct_amp :
         AI0c.AI0c.body_pos ([0%Z; 37%Z; 38%Z; 120%Z; 10%Z] ++ AI0c.AI0c.begin_document) = None
  := @AI0c.AI0c.bp_nul_pct_amp.
Definition AI0c_bp_sp_pct_amp :
         AI0c.AI0c.body_pos ([32%Z; 37%Z; 38%Z; 120%Z; 10%Z] ++ AI0c.AI0c.begin_document) =
           Some (2%Z, 16%Z)
  := @AI0c.AI0c.bp_sp_pct_amp.
Definition AI0c_bp_bom_pct_amp :
         AI0c.AI0c.body_pos ([239%Z; 187%Z; 191%Z; 37%Z; 38%Z; 120%Z; 10%Z] ++
                             AI0c.AI0c.begin_document) = Some (2%Z, 16%Z)
  := @AI0c.AI0c.bp_bom_pct_amp.
Definition AI0c_bp_cr_pct_amp :
         AI0c.AI0c.body_pos ([13%Z; 37%Z; 38%Z; 120%Z; 10%Z] ++ AI0c.AI0c.begin_document) =
           Some (3%Z, 16%Z)
  := @AI0c.AI0c.bp_cr_pct_amp.
Definition AI0c_bp_pct_lf :
         AI0c.AI0c.body_pos ([37%Z; 10%Z] ++ AI0c.AI0c.begin_document) = Some (2%Z, 16%Z)
  := @AI0c.AI0c.bp_pct_lf.

(* The fields the statements use, with their types written out (version 9; review 8,
   R8C-2): ObsAdmissible's eleven, both upper bounds included (R8F-2); Resumable's; and the
   Kernel's that KPass, Pinned, Treatment and KeyHolds read *)
Definition AI0c_adm_start :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap), Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))
  := @AI0c.AI0c.adm_start.
Definition AI0c_adm_step :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1
  := @AI0c.AI0c.adm_step.
Definition AI0c_adm_height :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1
  := @AI0c.AI0c.adm_height.
Definition AI0c_adm_inv_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, AI0c.AI0c.Reached W R c -> AI0c.AI0c.twin R c c' -> Inv c'
  := @AI0c.AI0c.adm_inv_lower.
Definition AI0c_adm_inv_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c : AI0c.AI0c.conf R,
         Inv c ->
         exists c0 c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c0 /\ (c1 = c0 \/ AI0c.AI0c.twin R c0 c1) /\ AI0c.AI0c.Reach R c1 c
  := @AI0c.AI0c.adm_inv_upper.
Definition AI0c_adm_refl :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs -> forall c : AI0c.AI0c.conf R, same_obs c c
  := @AI0c.AI0c.adm_refl.
Definition AI0c_adm_sym :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c
  := @AI0c.AI0c.adm_sym.
Definition AI0c_adm_trans :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c1 c2 c3 : AI0c.AI0c.conf R, same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3
  := @AI0c.AI0c.adm_trans.
Definition AI0c_adm_obs_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, Inv c -> Inv c' -> AI0c.AI0c.twin R c c' -> same_obs c c'
  := @AI0c.AI0c.adm_obs_lower.
Definition AI0c_adm_obs_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' -> Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R) (AI0c.AI0c.twin R) c c'
  := @AI0c.AI0c.adm_obs_upper.
Definition AI0c_adm_keeps :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         same_obs c c' ->
         AI0c.AI0c.disp_shape (AI0c.AI0c.dispatch R c) = AI0c.AI0c.disp_shape (AI0c.AI0c.dispatch R c') /\
         AI0c.AI0c.ev_shape (AI0c.AI0c.lev R c) = AI0c.AI0c.ev_shape (AI0c.AI0c.lev R c') /\
         AI0c.AI0c.pb R c = AI0c.AI0c.pb R c' /\
         option_map (List.map AI0c.AI0c.lv_shape) (AI0c.AI0c.l_stack L (AI0c.AI0c.store R c)) =
         option_map (List.map AI0c.AI0c.lv_shape) (AI0c.AI0c.l_stack L (AI0c.AI0c.store R c')) /\
         (AI0c.AI0c.hist_ok L R c <-> AI0c.AI0c.hist_ok L R c') /\
         (forall b : Z, AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b = AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b) /\
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) = AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c')
  := @AI0c.AI0c.adm_keeps.
Definition AI0c_conf :
         AI0c.AI0c.Resumable -> Type
  := @AI0c.AI0c.conf.
Definition AI0c_store :
         forall r : AI0c.AI0c.Resumable, AI0c.AI0c.conf r -> PS.Values.state
  := @AI0c.AI0c.store.
Definition AI0c_start :
         forall r : AI0c.AI0c.Resumable, PS.Values.io -> AI0c.AI0c.conf r
  := @AI0c.AI0c.start.
Definition AI0c_step :
         forall r : AI0c.AI0c.Resumable, AI0c.AI0c.conf r -> AI0c.AI0c.StepRes (AI0c.AI0c.conf r)
  := @AI0c.AI0c.step.
Definition AI0c_scan :
         forall r : AI0c.AI0c.Resumable, AI0c.AI0c.conf r -> option (Z * list Z * bool)
  := @AI0c.AI0c.scan.
Definition AI0c_twin :
         forall r : AI0c.AI0c.Resumable, AI0c.AI0c.conf r -> AI0c.AI0c.conf r -> Prop
  := @AI0c.AI0c.twin.
Definition AI0c_k_parse :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Doc -> option (AI0c.AI0c.kCfg k * AI0c.AI0c.kBody k)
  := @AI0c.AI0c.k_parse.
Definition AI0c_k_init_files :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kCfg k -> AI0c.AI0c.kF k
  := @AI0c.AI0c.k_init_files.
Definition AI0c_k_a0 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kCfg k -> AI0c.AI0c.kF k -> option (AI0c.AI0c.kA k)
  := @AI0c.AI0c.k_a0.
Definition AI0c_k_gamma_files :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kF k -> AI0c.AI0c.fsnap -> Prop
  := @AI0c.AI0c.k_gamma_files.
Definition AI0c_k_body_start :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kCfg k -> AI0c.AI0c.kBody k -> AI0c.AI0c.conf R -> Prop
  := @AI0c.AI0c.k_body_start.
Definition AI0c_k_gamma :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kA k -> AI0c.AI0c.conf R -> Prop
  := @AI0c.AI0c.k_gamma.
Definition AI0c_k_occurs :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kBody k -> AI0c.AI0c.Seg (AI0c.AI0c.kSK k) -> AI0c.AI0c.conf R -> Prop
  := @AI0c.AI0c.k_occurs.
Definition AI0c_k_cache :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         list
         (AI0c.AI0c.Key (AI0c.AI0c.kSK k) (AI0c.AI0c.kAV k) * AI0c.AI0c.Summary (AI0c.AI0c.kG k) (AI0c.AI0c.kWr k) (AI0c.AI0c.kA k))
  := @AI0c.AI0c.k_cache.
Definition AI0c_k_av_gamma :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kAV k -> AI0c.AI0c.obsloc -> PS.Values.state -> Prop
  := @AI0c.AI0c.k_av_gamma.

(* Holes.v *)
Definition Holes_emph_execution_hole : forall O,
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_emph) (AI0c.Holes.Rtr AI0c.Holes.tr_emph)
           AI0c.Holes.K_emph AI0c.Holes.end_emph AI0c.Holes.u_emph 1%nat 1%nat
           (AI0c.AI0c.Hole 0 5 18%nat
             (fun (a : nat) => AI0c.AI0c.Post 21%nat (fun (a : nat) => [])))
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
           (AI0c.AI0c.Hole 0 0 4%nat (fun (a : nat) =>
              AI0c.AI0c.Hole 1 0 6%nat
                (fun (a : nat) => AI0c.AI0c.Post 9%nat (fun (a : nat) => []))))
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
           AI0c.Holes.u_page_before 0%nat 0%nat (AI0c.AI0c.Post 5%nat (fun (a : nat) => []))
  := @AI0c.Holes.page_scan_before.
Definition Holes_page_none_refused :
         ~ AI0c.AI0c.NoTokScan (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
             (AI0c.Holes.end_page AI0c.Holes.u_page_before 0%nat) (AI0c.Holes.arg_x None) 0%nat
  := @AI0c.Holes.page_none_refused.
Definition Holes_page_hole_after : forall O,
         AI0c.AI0c.SoundRes O (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page)
           AI0c.Holes.K_page (AI0c.Holes.end_page AI0c.Holes.u_page_after 10%nat)
           AI0c.Holes.u_page_after 10%nat 10%nat
           (AI0c.AI0c.Hole 0 4 25%nat
             (fun (a : nat) => AI0c.AI0c.Post 28%nat (fun (a : nat) => [])))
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
           (AI0c.AI0c.Hole 0 0 2%nat
             (fun (a : nat) => AI0c.AI0c.Post 4%nat (fun (a : nat) => [])))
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
           (AI0c.AI0c.Hole 0 1 7%nat
             (fun (a : nat) => AI0c.AI0c.Post 10%nat (fun (a : nat) => [])))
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
         AI0c.Toy.Ltoy AI0c.Toy.Rtoy AI0c.Toy.Itoy (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy))
         AI0c.Toy.Ktoy
  := @AI0c.Toy.toy_treatment.
Definition Toy_toy_admissible : AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy
         AI0c.Toy.Rtoy AI0c.Toy.Itoy (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy))
  := @AI0c.Toy.toy_admissible.
Definition Toy_toy_obs_not_admissible : forall Inv : AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop,
         ~ AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy Inv AI0c.Toy.obs_toy
  := @AI0c.Toy.toy_obs_not_admissible.
Definition Toy_toy_pass : forall battery members, AI0c.Toy.graded battery ->
         List.Forall (fun d => AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None) members ->
         AI0c.AI0c.ai0c_pass_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
           AI0c.Toy.Rtoy AI0c.Toy.Itoy (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy)) battery members
  := @AI0c.Toy.toy_pass.
Definition Toy_toy_no_kill : forall d,
         ~ AI0c.AI0c.ai0c_kill_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
             AI0c.Toy.Rtoy AI0c.Toy.Itoy (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy)) d
  := @AI0c.Toy.toy_no_kill.
Definition Toy_toy_protocol : forall d,
         AI0c.AI0c.Protocol AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy d AI0c.AI0c.VCompiles None
  := @AI0c.Toy.toy_protocol.
Definition Toy_toy_reaches_body : forall d,
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None ->
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy AI0c.Toy.Ktoy d
  := @AI0c.Toy.toy_reaches_body.
Definition Toy_toy_twins_halt : forall d,
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy AI0c.Toy.Itoy
           (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy)) AI0c.Toy.Ktoy d
  := @AI0c.Toy.toy_twins_halt.

(* Split.v *)
Definition Split_split_admissible : AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit AI0c.Split.Isplit AI0c.Split.obs_split
  := @AI0c.Split.split_admissible.
Definition Split_twin_unreached : forall x,
         ~ AI0c.AI0c.Reach AI0c.Split.Rsplit (AI0c.AI0c.start AI0c.Split.Rsplit x) AI0c.Split.twin0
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
Definition Split_body0_reached : AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Split.Rsplit AI0c.Split.body0
  := @AI0c.Split.body0_reached.
Definition Split_body0_twin0 :
         AI0c.AI0c.twin AI0c.Split.Rsplit AI0c.Split.body0 AI0c.Split.twin0 /\
         AI0c.Split.twin0 <> AI0c.Split.body0
  := @AI0c.Split.body0_twin0.
Definition Split_split_eq_not_admissible : forall Inv,
         ~ AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit Inv
             (@eq AI0c.Split.SC)
  := @AI0c.Split.split_eq_not_admissible.
Definition Split_split_no_pass_under_eq : forall Inv battery members,
         ~ AI0c.AI0c.ai0c_pass_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy
             AI0c.Split.Lsplit AI0c.Split.Rsplit Inv (@eq AI0c.Split.SC) battery members
  := @AI0c.Split.split_no_pass_under_eq.
Definition Split_split_reached_not_admissible : forall same_obs,
         ~ AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit
             (AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Split.Rsplit) same_obs
  := @AI0c.Split.split_reached_not_admissible.
Definition Split_twin0_inv : AI0c.Split.Isplit AI0c.Split.twin0
  := @AI0c.Split.twin0_inv.
Definition Split_obs_split_twin : forall c c' : AI0c.Split.SC,
         AI0c.Split.obs_split c c' <-> AI0c.AI0c.twin AI0c.Split.Rsplit c c'
  := @AI0c.Split.obs_split_twin.
Definition Split_split_kill_with_upper :
         (forall c c' : AI0c.Split.SC, AI0c.Split.Isplit c -> AI0c.Split.Isplit c' ->
            AI0c.Split.obs_split c c' ->
            Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf AI0c.Split.Rsplit)
              (AI0c.AI0c.twin AI0c.Split.Rsplit) c c') /\
         (forall c : AI0c.Split.SC, AI0c.Split.Isplit c ->
            exists c0 c1 : AI0c.AI0c.conf AI0c.Split.Rsplit,
              AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Split.Rsplit c0 /\
              (c1 = c0 \/ AI0c.AI0c.twin AI0c.Split.Rsplit c0 c1) /\
              AI0c.AI0c.Reach AI0c.Split.Rsplit c1 c) /\
         AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
           AI0c.Split.Rsplit AI0c.Split.Isplit AI0c.Split.obs_split AI0c.Split.d0
  := @AI0c.Split.split_kill_with_upper.

(* Sentinels.v (version 9; review 8, R8C-2, R8F-2, R8F-4): each refuted statement written
   out, so that no name hides what is refuted *)
(* A. TwinsHalt refutes review 7's Stuck-twin PASS *)
Definition Sentinels_st_admissible : AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split
  := @AI0c.Sentinels.st_admissible.
Definition Sentinels_k0s_treatment : AI0c.AI0c.Treatment AI0c.Sentinels.Est AI0c.Split.Osplit
         AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split
         AI0c.Sentinels.K0s
  := @AI0c.Sentinels.k0s_treatment.
Definition Sentinels_stuck_twin :
         AI0c.Split.c1_of AI0c.Split.x0 = AI0c.Split.body0 /\
         AI0c.Sentinels.Ist AI0c.Split.twin0 /\
         AI0c.Split.obs_split AI0c.Split.body0 AI0c.Split.twin0 /\
         ~ AI0c.AI0c.Halts AI0c.Sentinels.Rst AI0c.Split.twin0
  := @AI0c.Sentinels.stuck_twin.
Definition Sentinels_d0_fails_twins_halt :
         forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rst,
         AI0c.AI0c.Obligations AI0c.Sentinels.Est AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
           AI0c.Sentinels.Rst K ->
         AI0c.AI0c.is_outside
           (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rst K AI0c.Split.d0) = false ->
         ~ (forall fs : AI0c.AI0c.fsnap,
              AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rst K AI0c.Split.d0 fs ->
              forall c : AI0c.AI0c.conf AI0c.Sentinels.Rst,
                AI0c.AI0c.Reach AI0c.Sentinels.Rst
                  (AI0c.AI0c.start AI0c.Sentinels.Rst
                     (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c ->
                AI0c.AI0c.Halts AI0c.Sentinels.Rst c ->
                forall c' : AI0c.AI0c.conf AI0c.Sentinels.Rst,
                  AI0c.Sentinels.Ist c' -> AI0c.Split.obs_split c c' ->
                  AI0c.AI0c.Halts AI0c.Sentinels.Rst c')
  := @AI0c.Sentinels.d0_fails_twins_halt.
Definition Sentinels_stuck_pass_refuted : forall battery : list AI0c.AI0c.Witness,
         ~ (AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst
              AI0c.Sentinels.Ist AI0c.Split.obs_split /\
            exists K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rst,
              AI0c.AI0c.Treatment AI0c.Sentinels.Est AI0c.Split.Osplit AI0c.Toy.Wtoy
                AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split K /\
              AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rst K battery /\
              List.Forall (fun d : AI0c.AI0c.Doc =>
                AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst K d /\
                (forall fs : AI0c.AI0c.fsnap,
                   AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rst K d fs ->
                   forall c : AI0c.AI0c.conf AI0c.Sentinels.Rst,
                     AI0c.AI0c.Reach AI0c.Sentinels.Rst
                       (AI0c.AI0c.start AI0c.Sentinels.Rst (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
                     AI0c.AI0c.Halts AI0c.Sentinels.Rst c ->
                     forall c' : AI0c.AI0c.conf AI0c.Sentinels.Rst,
                       AI0c.Sentinels.Ist c' -> AI0c.Split.obs_split c c' ->
                       AI0c.AI0c.Halts AI0c.Sentinels.Rst c') /\
                AI0c.AI0c.is_outside
                  (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rst K d) = false)
                [AI0c.Split.d0])
  := @AI0c.Sentinels.stuck_pass_refuted.
Definition Sentinels_only_twins_halt_fails :
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst
           AI0c.Sentinels.Ist AI0c.Split.obs_split /\
         AI0c.AI0c.Treatment AI0c.Sentinels.Est AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
           AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split AI0c.Sentinels.K0s /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rst
           AI0c.Sentinels.K0s AI0c.Split.d0) = false /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst
           AI0c.Sentinels.K0s AI0c.Split.d0 /\
         ~ (forall fs : AI0c.AI0c.fsnap,
              AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.K0s AI0c.Split.d0 fs ->
              forall c : AI0c.AI0c.conf AI0c.Sentinels.Rst,
                AI0c.AI0c.Reach AI0c.Sentinels.Rst
                  (AI0c.AI0c.start AI0c.Sentinels.Rst
                     (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c ->
                AI0c.AI0c.Halts AI0c.Sentinels.Rst c ->
                forall c' : AI0c.AI0c.conf AI0c.Sentinels.Rst,
                  AI0c.Sentinels.Ist c' -> AI0c.Split.obs_split c c' ->
                  AI0c.AI0c.Halts AI0c.Sentinels.Rst c')
  := @AI0c.Sentinels.only_twins_halt_fails.
(* B. ReachesBody's every-pass clause refutes a PASS whose second pass misses the body *)
Definition Sentinels_k2_second_pass_files :
         AI0c.AI0c.KPass AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2
           AI0c.Sentinels.fs1 /\
         (forall cfg : AI0c.AI0c.kCfg AI0c.Sentinels.K2,
            ~ AI0c.AI0c.k_gamma_files AI0c.Sentinels.K2
                (AI0c.AI0c.k_init_files AI0c.Sentinels.K2 cfg) AI0c.Sentinels.fs1)
  := @AI0c.Sentinels.k2_second_pass_files.
Definition Sentinels_two_pass_refuted :
         forall (Inv : AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop)
           (same_obs : AI0c.AI0c.conf AI0c.Toy.Rtoy -> AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop)
           (battery : list AI0c.AI0c.Witness),
         ~ (AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy Inv same_obs /\
            exists K : AI0c.AI0c.Kernel AI0c.Sentinels.L2 AI0c.Toy.Rtoy,
              AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2
                AI0c.Toy.Rtoy Inv same_obs K /\
              AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Sentinels.L2 AI0c.Toy.Rtoy K battery /\
              List.Forall (fun d : AI0c.AI0c.Doc =>
                ((exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
                    AI0c.AI0c.Reach AI0c.Toy.Rtoy
                      (AI0c.AI0c.start AI0c.Toy.Rtoy (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d
                         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d)))) c /\
                    AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy d c) /\
                 (forall fs : AI0c.AI0c.fsnap,
                    AI0c.AI0c.KPass AI0c.Sentinels.L2 AI0c.Toy.Rtoy K d fs ->
                    exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
                      AI0c.AI0c.Reach AI0c.Toy.Rtoy
                        (AI0c.AI0c.start AI0c.Toy.Rtoy (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c /\
                      AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy d c)) /\
                AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy Inv same_obs K d /\
                AI0c.AI0c.is_outside
                  (AI0c.AI0c.decide_doc AI0c.Sentinels.L2 AI0c.Toy.Rtoy K d) = false)
                [AI0c.Sentinels.d2])
  := @AI0c.Sentinels.two_pass_refuted.
Definition Sentinels_only_every_pass_fails :
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.I2
           (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy)) /\
         AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2
           AI0c.Toy.Rtoy AI0c.Sentinels.I2 (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy)) AI0c.Sentinels.K2 /\
         AI0c.AI0c.is_outside
           (AI0c.AI0c.decide_doc AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2) =
           false /\
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.I2
           (@eq (AI0c.AI0c.conf AI0c.Toy.Rtoy)) AI0c.Sentinels.K2 AI0c.Sentinels.d2 /\
         (exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
            AI0c.AI0c.Reach AI0c.Toy.Rtoy
              (AI0c.AI0c.start AI0c.Toy.Rtoy (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.d2
                 (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Sentinels.d2)))) c /\
            AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.d2 c) /\
         ~ (forall fs : AI0c.AI0c.fsnap,
              AI0c.AI0c.KPass AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2 fs ->
              exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
                AI0c.AI0c.Reach AI0c.Toy.Rtoy
                  (AI0c.AI0c.start AI0c.Toy.Rtoy
                     (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.d2 fs)) c /\
                AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.d2 c)
  := @AI0c.Sentinels.only_every_pass_fails.
(* C. Kill68's no-layout KILL is refuted by either upper bound *)
Definition Sentinels_kill68_obs_upper_fails :
         ~ (forall c c' : AI0c.AI0c.conf AI0c.Sentinels.Rb,
              AI0c.Sentinels.Iloose c -> AI0c.Sentinels.Iloose c' -> AI0c.Sentinels.same_obs_b c c' ->
              Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf AI0c.Sentinels.Rb)
                (AI0c.AI0c.twin AI0c.Sentinels.Rb) c c')
  := @AI0c.Sentinels.kill68_obs_upper_fails.
Definition Sentinels_kill68_inv_upper_fails :
         ~ (forall c : AI0c.AI0c.conf AI0c.Sentinels.Rb, AI0c.Sentinels.Iloose c ->
              exists c0 c1 : AI0c.AI0c.conf AI0c.Sentinels.Rb,
                AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Sentinels.Rb c0 /\
                (c1 = c0 \/ AI0c.AI0c.twin AI0c.Sentinels.Rb c0 c1) /\
                AI0c.AI0c.Reach AI0c.Sentinels.Rb c1 c)
  := @AI0c.Sentinels.kill68_inv_upper_fails.
Definition Sentinels_kill68_refuted : forall d : AI0c.AI0c.Doc,
         ~ (AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
              AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b /\
            (exists K0 : AI0c.AI0c.Kernel AI0c.Toy.Ltoy AI0c.Sentinels.Rb,
               AI0c.AI0c.Obligations AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
                 AI0c.Sentinels.Rb K0 /\
               AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb K0 /\
               AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb K0 /\
               AI0c.AI0c.is_outside
                 (AI0c.AI0c.decide_doc AI0c.Toy.Ltoy AI0c.Sentinels.Rb K0 d) = false) /\
            (forall K : AI0c.AI0c.Kernel AI0c.Toy.Ltoy AI0c.Sentinels.Rb,
               AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
                 AI0c.Sentinels.Rb AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b K ->
               AI0c.AI0c.is_outside
                 (AI0c.AI0c.decide_doc AI0c.Toy.Ltoy AI0c.Sentinels.Rb K d) = true))
  := @AI0c.Sentinels.kill68_refuted.
Definition Sentinels_kill68_not_admissible :
         ~ AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
             AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b
  := @AI0c.Sentinels.kill68_not_admissible.
Definition Sentinels_kill68_rest : forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None ->
         AI0c.AI0c.BodySplit AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
           AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b d /\
         AI0c.AI0c.Obligations AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy
           AI0c.Sentinels.Rb AI0c.Sentinels.K0b /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
           AI0c.Sentinels.K0b /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b /\
         AI0c.AI0c.is_outside
           (AI0c.AI0c.decide_doc AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b d) = false
  := @AI0c.Sentinels.kill68_rest.

(* LoopTable.v *)
Definition LoopTable_loop_table_ok : AI0c.LoopTable.table_failures = nil
  := @AI0c.LoopTable.loop_table_ok.

(* The DEFINITIONAL EQUATIONS (version 9; review 8, R8C-2, R8F-4): each statement-layer
   definition's body written out, so that a change to a body fails here even where every
   proof survives it. Check.defs lists their names. *)
Definition AtBoundary_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R),
         AI0c.AI0c.AtBoundary L R c =
         ((exists (m l co s : Z) (t : list (Z * list Z)) (p : option (Z * Z * Z)),
              AI0c.AI0c.Bnd L R c m l co s t p) \/
           (exists (ty sp : Z) (r : list Z) (d : nat) (p : option (Z * Z * Z)), AI0c.AI0c.BndTok L R c ty sp r d p) \/
           (exists e : AI0c.AI0c.LevelEvent, AI0c.AI0c.lev R c = Some e) \/ (exists b : bool, AI0c.AI0c.pb R c = Some b))
  := fun L R c => eq_refl.
Definition Bnd_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R) (main line col scan : Z) (tau : list (Z * list Z))
         (pend : option (Z * Z * Z)),
         AI0c.AI0c.Bnd L R c main line col scan tau pend =
         (AI0c.AI0c.dispatch R c = Some pend /\
           AI0c.AI0c.l_stack L (AI0c.AI0c.store R c) =
           Some
             (List.map (fun lv : Z * list Z => AI0c.AI0c.LvToks AI0c.AI0c.tt_backed_up (fst lv) (snd lv)) tau ++
              [AI0c.AI0c.LvFile main line col scan; AI0c.AI0c.LvTerminal]))
  := fun L R c main line col scan tau pend => eq_refl.
Definition BndTok_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R) (ty startp : Z) (rest : list Z) (depth : nat)
         (pend : option (Z * Z * Z)),
         AI0c.AI0c.BndTok L R c ty startp rest depth pend =
         (AI0c.AI0c.dispatch R c = Some pend /\
           (exists below : list AI0c.AI0c.LevelView,
              AI0c.AI0c.l_stack L (AI0c.AI0c.store R c) = Some (AI0c.AI0c.LvToks ty startp rest :: below) /\
              List.length below = depth))
  := fun L R c ty startp rest depth pend => eq_refl.
Definition BodySplit_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.BodySplit O W L R Inv same_obs d =
         (forall c : AI0c.AI0c.conf R,
           AI0c.AI0c.NotLate L R d (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))) c ->
           AI0c.AI0c.AtBoundary L R c ->
           exists c' : AI0c.AI0c.conf R,
             Inv c' /\
             same_obs c c' /\
             (exists
                (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (rc' : Z) (pdf' : bool) 
              (err' : option AI0c.AI0c.ErrInfo),
                AI0c.AI0c.RunEnds O R c rc pdf err /\
                AI0c.AI0c.RunEnds O R c' rc' pdf' err' /\ ~ (rc = rc' /\ pdf = pdf' /\ err = err')))
  := fun O W L R Inv same_obs d => eq_refl.
Definition BodyStart_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (d : AI0c.AI0c.Doc) (c : AI0c.AI0c.conf R),
         AI0c.AI0c.BodyStart L R d c =
         (exists bl bc : Z,
             AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) /\
             (exists (above : list AI0c.AI0c.LevelView) (m l co s : Z),
                AI0c.AI0c.l_stack L (AI0c.AI0c.store R c) = Some (above ++ [AI0c.AI0c.LvFile m l co s; AI0c.AI0c.LvTerminal]) /\
                ((bl < l)%Z \/ bl = l /\ (bc <= co)%Z)))
  := fun L R d c => eq_refl.
Definition CauseAgreesAt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (inst : AI0c.AI0c.Installation)
         (oracle_cause : AI0c.AI0c.Doc -> option AI0c.AI0c.ErrInfo -> Prop) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.CauseAgreesAt E O W inst oracle_cause d =
         (AI0c.AI0c.Installed E W inst d ->
           forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.Protocol E O W d v e -> forall e' : option AI0c.AI0c.ErrInfo, oracle_cause d e' -> e' = e)
  := fun E O W inst oracle_cause d => eq_refl.
Definition FaithfulCause_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (inst : AI0c.AI0c.Installation)
         (oracle_cause : AI0c.AI0c.Doc -> option AI0c.AI0c.ErrInfo -> Prop),
         AI0c.AI0c.FaithfulCause E O W inst oracle_cause =
         (forall d : AI0c.AI0c.Doc,
           AI0c.AI0c.Installed E W inst d ->
           forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.Protocol E O W d v e -> forall e' : option AI0c.AI0c.ErrInfo, oracle_cause d e' -> e' = e)
  := fun E O W inst oracle_cause => eq_refl.
Definition FaithfulEngine_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (inst : AI0c.AI0c.Installation)
         (oracle : AI0c.AI0c.Doc -> AI0c.AI0c.OracleOut -> Prop),
         AI0c.AI0c.FaithfulEngine E O W inst oracle =
         (forall d : AI0c.AI0c.Doc,
           AI0c.AI0c.Installed E W inst d ->
           forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.Protocol E O W d v e -> forall v' : AI0c.AI0c.Verdict, oracle d (AI0c.AI0c.OVerdict v') -> v' = v)
  := fun E O W inst oracle => eq_refl.
Definition Halts_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R),
         AI0c.AI0c.Halts R c =
         (exists (code : Z) (st : PS.Values.state),
             AI0c.AI0c.HaltsBefore R (fun ign : AI0c.AI0c.conf R => False) (fun ign : AI0c.AI0c.conf R => True) c code st)
  := fun R c => eq_refl.
Definition HeightStep_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c1 : AI0c.AI0c.conf R),
         AI0c.AI0c.HeightStep L R c c1 =
         (exists lvs lvs1 : list AI0c.AI0c.LevelView,
             AI0c.AI0c.l_stack L (AI0c.AI0c.store R c) = Some lvs /\
             AI0c.AI0c.l_stack L (AI0c.AI0c.store R c1) = Some lvs1 /\
             match AI0c.AI0c.lev R c1 with
             | Some (AI0c.AI0c.EvPush lv0 d) => List.length lvs = d /\ List.length lvs1 = S d
             | Some (AI0c.AI0c.EvPop lv0 d) => List.length lvs = S d /\ List.length lvs1 = d
             | None => List.length lvs1 = List.length lvs
             end)
  := fun L R c c1 => eq_refl.
Definition Installed_eq : forall (E : AI0c.AI0c.Engine) (W : AI0c.AI0c.World)
         (inst : AI0c.AI0c.Installation) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.Installed E W inst d =
         (AI0c.AI0c.e_rev E = AI0c.AI0c.inst_rev inst /\
           PS.Values.io_char_signed (AI0c.AI0c.w_doc_io W d) = AI0c.AI0c.inst_char_signed inst /\
           AI0c.AI0c.w_tree_digest W (AI0c.AI0c.w_doc_io W d) = AI0c.AI0c.inst_tree inst /\ AI0c.AI0c.inst_fs inst = AI0c.AI0c.fs_exact)
  := fun E W inst d => eq_refl.
Definition KPass_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.KPass L R K d fs =
         (exists (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K) (a : AI0c.AI0c.kA K),
             AI0c.AI0c.k_parse K d = Some (cfg, B) /\ AI0c.AI0c.k_gamma_files K f fs /\ AI0c.AI0c.k_a0 K cfg f = Some a)
  := fun L R K d fs => eq_refl.
Definition KeyHolds_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
         (c : AI0c.AI0c.conf R),
         AI0c.AI0c.KeyHolds L R K key c =
         (List.Forall (fun p : AI0c.AI0c.obsloc * AI0c.AI0c.kAV K => AI0c.AI0c.k_av_gamma K (snd p) (fst p) (AI0c.AI0c.store R c))
             (AI0c.AI0c.key_reads key))
  := fun L R K key c => eq_refl.
Definition NotLate_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (d : AI0c.AI0c.Doc) (x : PS.Values.io) (c : AI0c.AI0c.conf R),
         AI0c.AI0c.NotLate L R d x c =
         (AI0c.AI0c.Until R (fun y : AI0c.AI0c.conf R => y = c) (fun y : AI0c.AI0c.conf R => ~ AI0c.AI0c.BodyStart L R d y)
             (AI0c.AI0c.start R x) c)
  := fun L R d x c => eq_refl.
Definition ObsClosed_eq : forall (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsClosed R Inv same_obs P =
         (forall c c' : AI0c.AI0c.conf R, Inv c -> Inv c' -> same_obs c c' -> AI0c.AI0c.Halts R c' -> P c -> P c')
  := fun R Inv same_obs P => eq_refl.
Definition OracleAgreesAt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (inst : AI0c.AI0c.Installation)
         (oracle : AI0c.AI0c.Doc -> AI0c.AI0c.OracleOut -> Prop) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.OracleAgreesAt E O W inst oracle d =
         (AI0c.AI0c.Installed E W inst d ->
           forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.Protocol E O W d v e -> forall v' : AI0c.AI0c.Verdict, oracle d (AI0c.AI0c.OVerdict v') -> v' = v)
  := fun E O W inst oracle d => eq_refl.
Definition Pass_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (r : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.Pass E O W d fs r =
         (exists (fuel : nat) (code : Z) (st : PS.Values.state),
             AI0c.AI0c.job E fuel (AI0c.AI0c.pass_io W d fs) = PS.Interp.EHalt code st /\
             r = AI0c.AI0c.PO code (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st))
  := fun E O W d fs r => eq_refl.
Definition Pinned_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Pinned W L R K =
         (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K) 
             (fs : AI0c.AI0c.fsnap) (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.k_gamma_files K f fs ->
           AI0c.AI0c.k_a0 K cfg f = Some a ->
           AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B) (fun ign : AI0c.AI0c.conf R => True)
             (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
           AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None /\
           AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B) (fun y : AI0c.AI0c.conf R => ~ AI0c.AI0c.BodyStart L R d y)
             (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c)
  := fun W L R K => eq_refl.
Definition Protocol_eq : forall (E : AI0c.AI0c.Engine) (O0 : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict)
         (err : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O0 W d v err =
         (AI0c.AI0c.LoopRel (AI0c.AI0c.Pass E O0 W d) 0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)) v err)
  := fun E O0 W d v err => eq_refl.
Definition Reached_eq : forall (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R),
         AI0c.AI0c.Reached W R c =
         (exists (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap), AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c)
  := fun W R c => eq_refl.
Definition ReachesBody_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ReachesBody W L R K d =
         ((exists c : AI0c.AI0c.conf R,
              AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)))) c /\
              AI0c.AI0c.BodyStart L R d c) /\
           (forall fs : AI0c.AI0c.fsnap,
            AI0c.AI0c.KPass L R K d fs ->
            exists c : AI0c.AI0c.conf R,
              AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\ AI0c.AI0c.BodyStart L R d c))
  := fun W L R K d => eq_refl.
Definition RunEnds_eq : forall (O : AI0c.AI0c.Observation) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R) (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.RunEnds O R c rc pdf err =
         (exists st : PS.Values.state,
             AI0c.AI0c.HaltsBefore R (fun ign : AI0c.AI0c.conf R => False) (fun ign : AI0c.AI0c.conf R => True) c rc st /\
             AI0c.AI0c.ob_pdf O st = pdf /\ AI0c.AI0c.ob_err O st = err)
  := fun O R c rc pdf err => eq_refl.
Definition Treatment_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Treatment E O W L R Inv same_obs K =
         (AI0c.AI0c.Obligations E O W L R K /\
           AI0c.AI0c.DesignRequirements W L R K /\
           AI0c.AI0c.Pinned W L R K /\
           (forall a : AI0c.AI0c.kA K, AI0c.AI0c.ObsClosed R Inv same_obs (AI0c.AI0c.k_gamma K a)) /\
           (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
            AI0c.AI0c.ObsClosed R Inv same_obs (AI0c.AI0c.k_occurs K B u)) /\
           (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
              (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
            List.In (key, cs) (AI0c.AI0c.k_cache K) -> AI0c.AI0c.ObsClosed R Inv same_obs (AI0c.AI0c.KeyHolds L R K key)))
  := fun E O W L R Inv same_obs K => eq_refl.
Definition TwinsHalt_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (K : AI0c.AI0c.Kernel L R)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.TwinsHalt W L R Inv same_obs K d =
         (forall fs : AI0c.AI0c.fsnap,
           AI0c.AI0c.KPass L R K d fs ->
           forall c : AI0c.AI0c.conf R,
           AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
           AI0c.AI0c.Halts R c -> forall c' : AI0c.AI0c.conf R, Inv c' -> same_obs c c' -> AI0c.AI0c.Halts R c')
  := fun W L R Inv same_obs K d => eq_refl.
Definition agrees_with_eq : forall (v : AI0c.AI0c.KVerdict) (g : AI0c.AI0c.OracleOut),
         AI0c.AI0c.agrees_with v g =
         (match v with
           | AI0c.AI0c.KReady =>
               match g with
               | AI0c.AI0c.OVerdict (AI0c.AI0c.VFails rc0 pdf0) => False
               | _g0 => True
               end
           | AI0c.AI0c.KNotReady rc pdf e0 =>
               match g with
               | AI0c.AI0c.OVerdict AI0c.AI0c.VCompiles => False
               | AI0c.AI0c.OVerdict (AI0c.AI0c.VFails rc' pdf') => rc = rc' /\ pdf = pdf'
               | _g0 => True
               end
           | AI0c.AI0c.KOutside w0 => True
           end)
  := fun v g => eq_refl.
Definition ai0c_kill_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill_stmt E O W L R Inv same_obs d =
         (AI0c.AI0c.ObsAdmissible W L R Inv same_obs /\
           (exists K0 : AI0c.AI0c.Kernel L R,
              AI0c.AI0c.Obligations E O W L R K0 /\
              AI0c.AI0c.DesignRequirements W L R K0 /\
              AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
           (forall K : AI0c.AI0c.Kernel L R,
            AI0c.AI0c.Treatment E O W L R Inv same_obs K -> AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition ai0c_no_contradiction_stmt_eq : forall (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (battery : list AI0c.AI0c.Witness),
         AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery =
         (forall w : AI0c.AI0c.Witness,
           List.In w battery -> AI0c.AI0c.agrees_with (AI0c.AI0c.decide_doc L R K (AI0c.AI0c.w_doc w)) (AI0c.AI0c.w_grade w))
  := fun L R K battery => eq_refl.
Definition ai0c_pass_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass_stmt E O W L R Inv same_obs battery members =
         (AI0c.AI0c.ObsAdmissible W L R Inv same_obs /\
           (exists K : AI0c.AI0c.Kernel L R,
              AI0c.AI0c.Treatment E O W L R Inv same_obs K /\
              AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery /\
              List.Forall
                (fun d : AI0c.AI0c.Doc =>
                 AI0c.AI0c.ReachesBody W L R K d /\
                 AI0c.AI0c.TwinsHalt W L R Inv same_obs K d /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false)
                members))
  := fun E O W L R Inv same_obs battery members => eq_refl.
Definition decide_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
         AI0c.AI0c.decide L R K cfg B =
         (AI0c.AI0c.protocol_loop (AI0c.AI0c.kpass L R K cfg B) (AI0c.AI0c.k_init_files K cfg))
  := fun L R K cfg B => eq_refl.
Definition decide_doc_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.decide_doc L R K d =
         (match AI0c.AI0c.k_parse K d with
           | Some (cfg, B) => AI0c.AI0c.decide L R K cfg B
           | None => AI0c.AI0c.KOutside AI0c.AI0c.WParse
           end)
  := fun L R K d => eq_refl.
Definition hist_ok_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R),
         AI0c.AI0c.hist_ok L R c =
         (exists h : Z, AI0c.AI0c.l_history L (AI0c.AI0c.store R c) = Some h /\ (h <= AI0c.AI0c.warning_issued)%Z)
  := fun L R c => eq_refl.
Definition is_outside_eq : forall v : AI0c.AI0c.KVerdict,
         AI0c.AI0c.is_outside v =
         (match v with
           | AI0c.AI0c.KOutside w0 => true
           | _v0 => false
           end)
  := fun v => eq_refl.
Definition kpass_exact_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kpass_exact_stmt E O W L R K =
         (AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K) 
             (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (f' : AI0c.AI0c.kF K),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.kpass L R K cfg B f = AI0c.AI0c.PEnded rc pdf err f' ->
           forall fs : AI0c.AI0c.fsnap,
           AI0c.AI0c.k_gamma_files K f fs ->
           exists fs' : AI0c.AI0c.fsnap,
             AI0c.AI0c.Pass E O W d fs (AI0c.AI0c.PO rc pdf err fs') /\ AI0c.AI0c.k_gamma_files K f' fs')
  := fun E O W L R K => eq_refl.
Definition pass_io_eq : forall (W : AI0c.AI0c.World) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.pass_io W d fs =
         (AI0c.AI0c.w_next_pass W (AI0c.AI0c.w_doc_io W d) (AI0c.AI0c.w_clear W d fs))
  := fun W d fs => eq_refl.
Definition static_cause_at_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_cause_at_stmt E O W L R K =
         (forall oracle_cause : AI0c.AI0c.Installation -> AI0c.AI0c.Doc -> option AI0c.AI0c.ErrInfo -> Prop,
           AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (rc : Z) (pdf : bool)
             (err : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.CauseAgreesAt E O W (AI0c.AI0c.k_inst K cfg) (oracle_cause (AI0c.AI0c.k_inst K cfg)) d ->
           AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KNotReady rc pdf err ->
           forall e' : option AI0c.AI0c.ErrInfo, oracle_cause (AI0c.AI0c.k_inst K cfg) d e' -> e' = err)
  := fun E O W L R K => eq_refl.
Definition static_cause_pdflatex_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_cause_pdflatex_stmt E O W L R K =
         (forall oracle_cause : AI0c.AI0c.Installation -> AI0c.AI0c.Doc -> option AI0c.AI0c.ErrInfo -> Prop,
           AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (rc : Z) (pdf : bool)
             (err : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.FaithfulCause E O W (AI0c.AI0c.k_inst K cfg) (oracle_cause (AI0c.AI0c.k_inst K cfg)) ->
           AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KNotReady rc pdf err ->
           forall e' : option AI0c.AI0c.ErrInfo, oracle_cause (AI0c.AI0c.k_inst K cfg) d e' -> e' = err)
  := fun E O W L R K => eq_refl.
Definition static_decider_exact_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_decider_exact_stmt E O W L R K =
         (AI0c.AI0c.Obligations E O W L R K ->
           forall d : AI0c.AI0c.Doc,
           AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
           (AI0c.AI0c.decide_doc L R K d = AI0c.AI0c.KReady <->
            (exists e : option AI0c.AI0c.ErrInfo, AI0c.AI0c.Protocol E O W d AI0c.AI0c.VCompiles e)) /\
           (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
            AI0c.AI0c.decide_doc L R K d = AI0c.AI0c.KNotReady rc pdf err <->
            AI0c.AI0c.Protocol E O W d (AI0c.AI0c.VFails rc pdf) err))
  := fun E O W L R K => eq_refl.
Definition static_not_ready_at_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_not_ready_at_stmt E O W L R K =
         (forall oracle : AI0c.AI0c.Installation -> AI0c.AI0c.Doc -> AI0c.AI0c.OracleOut -> Prop,
           AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (rc : Z) (pdf : bool)
             (err : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.OracleAgreesAt E O W (AI0c.AI0c.k_inst K cfg) (oracle (AI0c.AI0c.k_inst K cfg)) d ->
           AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KNotReady rc pdf err ->
           forall v : AI0c.AI0c.Verdict, oracle (AI0c.AI0c.k_inst K cfg) d (AI0c.AI0c.OVerdict v) -> v = AI0c.AI0c.VFails rc pdf)
  := fun E O W L R K => eq_refl.
Definition static_not_ready_pdflatex_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_not_ready_pdflatex_stmt E O W L R K =
         (forall oracle : AI0c.AI0c.Installation -> AI0c.AI0c.Doc -> AI0c.AI0c.OracleOut -> Prop,
           AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (rc : Z) (pdf : bool)
             (err : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.FaithfulEngine E O W (AI0c.AI0c.k_inst K cfg) (oracle (AI0c.AI0c.k_inst K cfg)) ->
           AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KNotReady rc pdf err ->
           forall v : AI0c.AI0c.Verdict, oracle (AI0c.AI0c.k_inst K cfg) d (AI0c.AI0c.OVerdict v) -> v = AI0c.AI0c.VFails rc pdf)
  := fun E O W L R K => eq_refl.
Definition static_ready_iff_at_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_ready_iff_at_stmt E O W L R K =
         (forall oracle : AI0c.AI0c.Installation -> AI0c.AI0c.Doc -> AI0c.AI0c.OracleOut -> Prop,
           AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.OracleAgreesAt E O W (AI0c.AI0c.k_inst K cfg) (oracle (AI0c.AI0c.k_inst K cfg)) d ->
           (AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KReady ->
            forall v : AI0c.AI0c.Verdict, oracle (AI0c.AI0c.k_inst K cfg) d (AI0c.AI0c.OVerdict v) -> v = AI0c.AI0c.VCompiles) /\
           (oracle (AI0c.AI0c.k_inst K cfg) d (AI0c.AI0c.OVerdict AI0c.AI0c.VCompiles) ->
            AI0c.AI0c.is_outside (AI0c.AI0c.decide L R K cfg B) = false -> AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KReady))
  := fun E O W L R K => eq_refl.
Definition static_ready_iff_pdflatex_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.static_ready_iff_pdflatex_stmt E O W L R K =
         (forall oracle : AI0c.AI0c.Installation -> AI0c.AI0c.Doc -> AI0c.AI0c.OracleOut -> Prop,
           AI0c.AI0c.Obligations E O W L R K ->
           forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
           AI0c.AI0c.k_parse K d = Some (cfg, B) ->
           AI0c.AI0c.FaithfulEngine E O W (AI0c.AI0c.k_inst K cfg) (oracle (AI0c.AI0c.k_inst K cfg)) ->
           (AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KReady ->
            forall v : AI0c.AI0c.Verdict, oracle (AI0c.AI0c.k_inst K cfg) d (AI0c.AI0c.OVerdict v) -> v = AI0c.AI0c.VCompiles) /\
           (oracle (AI0c.AI0c.k_inst K cfg) d (AI0c.AI0c.OVerdict AI0c.AI0c.VCompiles) ->
            AI0c.AI0c.is_outside (AI0c.AI0c.decide L R K cfg B) = false -> AI0c.AI0c.decide L R K cfg B = AI0c.AI0c.KReady))
  := fun E O W L R K => eq_refl.
