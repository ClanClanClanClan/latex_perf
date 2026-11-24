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
   files). So this file also holds DEFINITIONAL EQUATIONS
     Definition <Name>_eq : forall <typed binders>, AI0c.AI0c.<Name> <args> = (<body>)
       := fun <args> => eq_refl.
   whose body is the definition's own, written out, and the committed manifest Check.defs
   lists the names they pin, one per line, which stage 3 compares exactly. Version 9 wrote
   41 of them (the Prop-valued definitions the PASS, KILL and ready_iff statements reach
   through Prop-valued definitions, §10's other statements, BodySplit's chain, what
   ObsAdmissible's fields name, and decide, decide_doc, is_outside, pass_io; Coq printed
   them and ~/.cache/lp-ai0c/v9/tools/mkeq.py turned the print into this form).
   VERSION 10 (review 9, R9F-1, R9F-3, R9C-F1): what the statements mean also lay in the
   field sets of records, the constructors of inductives and the bodies of computational
   definitions, which nothing here pinned (an added Obligations field turned review 9's
   relocation toy's proved PASS into a proved KILL with this file unchanged; job, fs_exact,
   warning_issued, tt_backed_up and K_cases changed with only AI0c.v's sha256 in the log).
   So this file now pins EVERY AI0c object reached from any of its statements (through
   definition and fixpoint bodies, the types of constants, inductives' constructors and
   records' fields, stopping at PS, h2.sha256's three files alone since version 15, and Coq's library):
   - every reached Definition or Fixpoint, Prop-valued or computational, of every AI0c
     library (the toys' too), by a definitional equation: the forms above, the left side
     written @AI0c.<File>.<Name> or AI0c.<File>.<Name>, named <Name>_eq for AI0c.v and
     <File>_<Name>_eq otherwise, and, where Coq prints a body that is not a fun (a fixpoint,
     a constant), Definition <..>_eq : @AI0c.<File>.<Name> = (<body>) := eq_refl.;
   - every reached Inductive and Record by the binding of its ELIMINATOR <I>_ind with its
     full type, which Coq computes from the declaration (AI0c.v, Holes.v and Split.v set
     Nonrecursive Elimination Schemes, so that records have one too): an added, dropped or
     reordered field or constructor changes that type. A record's fields are pinned by it
     only because each reached field is a plain projection (`fun <params> r => match r with
     <ctor> x1 .. xn => xj end`) and no reached constructor's type holds a let, which build.sh
     checks since version 11 (review 10, R10T-1): a manifest field `f : T := t` is a let in
     the constructor's type, which conversion erases where unused, so this binding would not
     pin t (review10/trust/mfB changed pass_io with this file byte for byte the same). The
     belt refuses such a field, stage 4a fails on the let, and a field that is not a plain
     projection needs its own equation. The fields the statements use are also bound below
     with their types.
   The 224 new equations and the 44 eliminator bindings were printed by Coq and turned into this form by
   ~/.cache/lp-ai0c/v10/tools/gen10.py (names qualified, wildcards named _wc<n>, a printed `_` kept only where Coq
   requires it, for the parameter of Sel's constructors in a match branch); stage 3 elaborates each alone, so a
   transformation that changed a meaning fails there. Check.defs lists every name these pin (equations and eliminator
   bindings), and stage 3 fails on a Check.defs line without its pin and on a pin Check.defs does not list. What
   still slips is a body changed TOGETHER with its equation, which this file's diff and sha256 show (NOTE §7, LIMIT).
   Which objects the statements reach is computed by Coq in every build (build.sh's stage 4a: a search from every
   statement here that is not a pin, through Coq's own bodies, types, constructors and fields, to PS and Coq's
   library), and the build fails on a reached object without its pin and on a pin of an object the search does not
   reach. A record in Type has a dependent eliminator, whose type writes the constructor with each field named at its
   position ({| f := f; ... |}), so even two fields of one type cannot swap unseen; a record in Prop has a
   non-dependent one, which lists its fields' types in order, so two of its fields of ONE type could swap without
   failing here, which changes no meaning: its fields are a conjunction [I]. Sentinels.v's theorems are bound with
   the statements they prove or refute written out, so that no name hides what is refuted. The preamble imports
   Uint63 since version 10, so that the toys' primitive integers print and parse.
   Version 12 (review 11, R11F-1, R11F-2, R11T-1): the pins whose objects changed reprinted by Coq, and the new
   statements bound and pinned at the end (~/.cache/lp-ai0c/v12/p1/gen/gen12.py, spec12.txt;
   ~/.cache/lp-ai0c/v12/p2/gen/spec_changed.txt, spec_new.txt); stage 3 strips this file's comments as Coq lexes
   them, a string inside a comment included (review11/trust/pc1), and stage 4 requires the Check library's constants
   to be exactly the bindings it parsed.
   Version 13 (review 12): part 1's 13 reprinted bindings and 33 new heads and pins (the alternative-outcome class,
   the KILL's split conjunct, Sentinels.v §H (c)); part 2a's 86 new heads and 33 new pins (dret, twinD, pdfTeX_L,
   pass_meaning, DecisionSplit, both legalities); part 2b's 146 regenerated bindings, 42 new heads and 22 new pins,
   17 bindings dropped; by ~/.cache/lp-ai0c/v13/p1/gen/, p2a/ and p2b/gen/. Part 3 (R12T-1, trust item 8): an
   equation naming its own pinned constant is refused (stage 3), and so is every pinned eliminator that is not Coq's
   own scheme (stage 4c: Minimality for a Prop inductive, else Induction).
   VERSION 14 (review 13): the branching class (part 1); the decision calls (part 2a: dcall, dout, doutD, pdfTeX_L
   from calls, CallsCovered, the meanings over call outcomes, version 13's statements and removed names bound as *13
   records); the sentinels (part 2b: Sentinels.v §L, §M, §H (d), §A and §K ported, Split.v's version 14 block); by
   ~/.cache/lp-ai0c/v14/p1/gen/, p2a/gen/ and p2b/gen/. Part 3 (R13T-1): stage 3 also refuses any cycle in the pin
   graph and any alias.
   VERSION 15 (review 14): part 1 changed comments only (dout by decision); part 2 adds, at the end, ChosenSub's pin,
   the monotonicity theorems that the subset premise gives (Proofs.v §Mono), Sentinels.v §H (c) ported and §N, each
   new theorem bound with its full statement and each new reached definition pinned (~/.cache/lp-ai0c/v15/coq/gen/).
   VERSION 16 (review 15): DecisionSplit's and DecisionSplitV's equations with the capacity conjunct, at the end
   CapErr's pins and the new theorems' bindings (AI0c.v §1, Proofs.v, Sentinels.v §O; ~/.cache/lp-ai0c/v16/coq/gen/).
   Part 2 (review 16; review 15, R15K-2, R15K-3): CapErr's, DecisionSplit's and DecisionSplitV's equations reprinted
   in place (CapErr's free prefix and new-line substitution; NoCapOut), cap_prefix's and cap_room_prefix's pins
   dropped, at the end NoCapOut's definitions and lemmas, §O (b), §O (c), §P (~/.cache/lp-ai0c/v16/coq/gen2/). Part
   3: at the end §O (d)'s 11 bindings (save_not_caperr, save_split; ~/.cache/lp-ai0c/v16/p3/gen/).
   VERSION 17 (review 16; review 17's design checks): part 1 reprints in place the pins and bindings its changes
   reach (NoCapOut, DecisionSplit, DecisionSplitV, LTwinsHalt, ChosenSub, Resumable and every toy Resumable,
   nocap_of_obs, cap2_own_cap), drops GradedPass's, LaterPass's and four Proofs.v lemmas' bindings, and adds at the
   end the new lemmas and sentinels (nocap_graded_confirm, no_pass_of_dstuck, §O's cap_cout_halt and cap_nocap_cout,
   §O (e), §L's ct_dstuck, §Q; ~/.cache/lp-ai0c/v17/coq/gen/); part 2 adds at the end §O (c)'s room-error lines and
   §O (f) (~/.cache/lp-ai0c/v17/coq/gen2/); part 3 reprints cap_names_eq in place, in twin/caps.txt's order
   (R16T-1).
   VERSION 18, PART 2 (review 17, R17C-1 = R17K-1 = R17P-5, R17C-2): reprints in place Proofs.v's
   no_pass_of_dstuck (every pass of every pdfTeX_L protocol run), §L's ct_dstuck (the byte 76 on a pass
   whose files are not empty) and ct_no_dstuck, and adds at the end Proofs.v's lkernel_loop, lkpass_of_lruns and kpass_of_lruns,
   §L's ct_no_dstuck_nofiles and Sentinels.v §R (a later-pass and a jump-only dstuck call, each with its
   witness); ~/.cache/lp-ai0c/v18/coq/gen/ (gen18.py, spec_changed.txt, spec_new.txt, splice18.py).
   VERSION 19, PART 2 (review 18, R18C-6, R18K-1): adds at the end Sentinels.v §O (c)'s two measured overflows
   with their show_context lines and l.N (cap_ctx1_caperr, cap_ctx2_caperr) and §O's pair over them (Ocapx,
   capx_pair_a, capx_no_split, capx_no_kill), §R (c) (Rjl, Kjl: a dstuck call reached only on a later pass
   and only through a jump, dsjl_no_pass, dsjl_weak) and §R (d) (R2j, K2j: one reached only after two jumps,
   dsj2_no_pass, dsj2_weak, dsj2_one_jump_clean), with the lemmas they rest on; ~/.cache/lp-ai0c/v19/coq/gen/
   (gen19.py, spec_new19.txt, new19.out, splice19.py). *)
From Coq Require Import ZArith List Uint63.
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
Definition Proofs_reached_inv :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.Reached W R c -> Inv c
  := @AI0c.Proofs.reached_inv.
Definition Proofs_runends_functional : forall O R c rc pdf err rc' pdf' err',
         AI0c.AI0c.RunEnds O R c rc pdf err -> AI0c.AI0c.RunEnds O R c rc' pdf' err' ->
         rc = rc' /\ pdf = pdf' /\ err = err'
  := @AI0c.Proofs.runends_functional.
Definition Proofs_treatment_outside_if_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         AI0c.AI0c.BodySplit E O W L R Inv same_obs d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.treatment_outside_if_split.
Definition Proofs_kill_of_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         AI0c.AI0c.BodySplit E O W L R Inv same_obs d ->
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) ->
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_of_split.
Definition Proofs_treatment_outside_if_page_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         AI0c.AI0c.PageSplit E O W L R Inv same_obs d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.treatment_outside_if_page_split.
Definition Proofs_kill_of_page_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         AI0c.AI0c.PageSplit E O W L R Inv same_obs d ->
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) ->
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_of_page_split.
(* version 12 (review 11, R11F-1): the graded outcome; LoopAfter is LoopRel after a pass *)
Definition Proofs_looprel_after :
         forall (St : Type) (P : St -> AI0c.AI0c.PassOut St -> Prop)
         (k : nat) (s : St) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel P k s v e <->
         (exists po : AI0c.AI0c.PassOut St, P s po /\ AI0c.AI0c.LoopAfter P k po v e)
  := @AI0c.Proofs.looprel_after.
Definition Proofs_graded_functional :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.fuel_monotone_stmt E ->
         forall (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (c : AI0c.AI0c.conf R)
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedIn E O W R d ro c v e ->
         AI0c.AI0c.GradedIn E O W R d ro c v' e' -> v = v' /\ e = e'
  := @AI0c.Proofs.graded_functional.
Definition Proofs_graded_from_start :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (k : nat) (fs : AI0c.AI0c.fsnap)
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedIn E O W R d (AI0c.AI0c.RLoop k)
         (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) v e <->
         AI0c.AI0c.LoopRel (AI0c.AI0c.Pass E O W d) k fs v e
  := @AI0c.Proofs.graded_from_start.
Definition Proofs_graded_protocol :
         forall (E : AI0c.AI0c.Engine) (O0 : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedIn E O0 W R d (AI0c.AI0c.RLoop 0)
         (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)))) v
         e <-> AI0c.AI0c.Protocol E O0 W d v e
  := @AI0c.Proofs.graded_protocol.
Definition Proofs_pass_kill_exclusive :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
         In d members -> ~ AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.pass_kill_exclusive.
Definition Proofs_kill_never_under_eq :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
         ~ AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv eq d
  := @AI0c.Proofs.kill_never_under_eq.
Definition Proofs_kill_has_verdict :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d ->
         exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e
  := @AI0c.Proofs.kill_has_verdict.
Definition Proofs_pass_member_has_verdict :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
         Forall
         (fun d : AI0c.AI0c.Doc =>
         exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e) members
  := @AI0c.Proofs.pass_member_has_verdict.
Definition Proofs_pinned_needs_body_start : forall E O W L R K d,
         AI0c.AI0c.Pinned W L R K -> AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = None ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.pinned_needs_body_start.
Definition Proofs_treatment_case_blind :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
         forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (a : AI0c.AI0c.kA K) (c c' : AI0c.AI0c.conf R)
         (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         In (key, cs) (AI0c.AI0c.k_cache K) ->
         AI0c.AI0c.k_sk_eqb K (AI0c.AI0c.key_kind key) (AI0c.AI0c.sg_kind u) = true ->
         AI0c.AI0c.k_key_agrees K a key = true ->
         AI0c.AI0c.select L R K a u cs =
         AI0c.AI0c.SelOk (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) r ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.AI0c.k_occurs K B u c ->
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         AI0c.AI0c.Halts R c' ->
         AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (AI0c.AI0c.k_open K a) B u c') u a
         c' r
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
Definition Proofs_closed_on_member :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc) (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         AI0c.AI0c.TwinsHalt W L R Inv same_obs K d ->
         AI0c.AI0c.ObsClosed12 R Inv same_obs P ->
         forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass L R K d fs ->
         forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.Halts R c ->
         forall c' : AI0c.AI0c.conf R, Inv c' -> same_obs c c' -> P c -> P c'
  := @AI0c.Proofs.closed_on_member.
Definition Proofs_obs_closed_weaker :
         forall (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         (forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> same_obs c c' -> P c -> P c') ->
         AI0c.AI0c.ObsClosed12 R Inv same_obs P
  := @AI0c.Proofs.obs_closed_weaker.
Definition Proofs_pass_closed_on_members :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
         exists K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment12 E O W L R Inv same_obs K /\
         Forall
         (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass L R K d fs ->
         forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.Halts R c ->
         forall c' : AI0c.AI0c.conf R,
         Inv c' ->
         same_obs c c' ->
         (forall a : AI0c.AI0c.kA K, AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.k_gamma K a c') /\
         (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
         AI0c.AI0c.k_occurs K B u c -> AI0c.AI0c.k_occurs K B u c') /\
         (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         In (key, cs) (AI0c.AI0c.k_cache K) ->
         AI0c.AI0c.KeyHolds L R K key c -> AI0c.AI0c.KeyHolds L R K key c')))
         members
  := @AI0c.Proofs.pass_closed_on_members.
Definition Proofs_eq_not_admissible :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.Reached W R c ->
         AI0c.AI0c.twinK L R c c' ->
         c' <> c ->
         forall Inv : AI0c.AI0c.conf R -> Prop, ~ AI0c.AI0c.ObsAdmissible12 W L R Inv eq
  := @AI0c.Proofs.eq_not_admissible.
Definition Proofs_reached_not_admissible :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.Reached W R c ->
         AI0c.AI0c.twinK L R c c' ->
         ~ AI0c.AI0c.Reached W R c' ->
         forall same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop,
         ~ AI0c.AI0c.ObsAdmissible12 W L R (AI0c.AI0c.Reached W R) same_obs
  := @AI0c.Proofs.reached_not_admissible.
(* version 9: the upper bounds; Inv determined; the KILL needs a twin; the second pass
   (review 8, R8F-2, R8F-4, R8C-2) *)
Definition Proofs_rst_eq : forall (A : Type) (r : A -> A -> Prop),
         (forall x y : A, r x y -> x = y) ->
         forall x y : A, Coq.Relations.Relation_Operators.clos_refl_sym_trans A r x y -> x = y
  := @AI0c.Proofs.rst_eq.
Definition Proofs_inv_determined :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c : AI0c.AI0c.conf R,
         Inv c <->
         (exists c0 c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c0 /\
         (c1 = c0 \/ AI0c.AI0c.twinK L R c0 c1) /\ AI0c.AI0c.Reach R c1 c)
  := @AI0c.Proofs.inv_determined.
Definition Proofs_kill_needs_twin :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         (forall c c' : AI0c.AI0c.conf R, AI0c.AI0c.twinK L R c c' -> c = c') ->
         ~ AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d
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
Definition Proofs_pass_members_reach_body :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass12_stmt E O W L R Inv same_obs battery members ->
         exists K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment12 E O W L R Inv same_obs K /\
         Forall
         (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false /\
         (exists c : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R
         (AI0c.AI0c.start R
         (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)))) c /\
         AI0c.AI0c.BodyStart L R d c) /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass L R K d fs ->
         exists c : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
         AI0c.AI0c.BodyStart L R d c)) members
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
   Kernel's that KPass, Pinned, Treatment and KeyHolds read, with k_gmean and k_segend,
   which the Obligations' statements read (version 10). Every record's whole field set is
   pinned by its eliminator's binding below. *)
Definition AI0c_adm_start :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))
  := @AI0c.AI0c.adm_start.
Definition AI0c_adm_step :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1
  := @AI0c.AI0c.adm_step.
Definition AI0c_adm_height :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1
  := @AI0c.AI0c.adm_height.
Definition AI0c_adm_inv_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached W L R lg c -> AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') -> Inv c'
  := @AI0c.AI0c.adm_inv_lower.
Definition AI0c_adm_inv_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached W L R lg c
  := @AI0c.AI0c.adm_inv_upper.
Definition AI0c_adm_refl :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, same_obs c c
  := @AI0c.AI0c.adm_refl.
Definition AI0c_adm_sym :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c
  := @AI0c.AI0c.adm_sym.
Definition AI0c_adm_trans :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c1 c2 c3 : AI0c.AI0c.conf R,
         same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3
  := @AI0c.AI0c.adm_trans.
Definition AI0c_adm_obs_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> AI0c.AI0c.twinD L R lg c c' -> same_obs c c'
  := @AI0c.AI0c.adm_obs_lower.
Definition AI0c_adm_obs_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R lg) c c'
  := @AI0c.AI0c.adm_obs_upper.
Definition AI0c_adm_keeps :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c'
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
Definition AI0c_dout :
         forall r : AI0c.AI0c.Resumable,
         AI0c.AI0c.Legality -> AI0c.AI0c.conf r -> AI0c.AI0c.DOut (AI0c.AI0c.conf r) -> Prop
  := @AI0c.AI0c.dout.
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
Definition AI0c_k_gmean :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kG k -> AI0c.AI0c.conf R -> AI0c.AI0c.Seg (AI0c.AI0c.kSK k) -> Prop
  := @AI0c.AI0c.k_gmean.
Definition AI0c_k_segend :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (k : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.kBody k ->
         AI0c.AI0c.Seg (AI0c.AI0c.kSK k) -> AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop
  := @AI0c.AI0c.k_segend.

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
Definition Toy_toy_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg AI0c.Toy.Itoy
         eq AI0c.Toy.Ktoy
  := @AI0c.Toy.toy_treatment.
Definition Toy_toy_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg AI0c.Toy.Itoy eq
  := @AI0c.Toy.toy_admissible.
Definition Toy_toy_obs_not_admissible :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop),
         ~ AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg Inv AI0c.Toy.obs_toy
  := @AI0c.Toy.toy_obs_not_admissible.
Definition Toy_toy_pass :
         forall (lg : AI0c.AI0c.Legality) (battery : list AI0c.AI0c.Witness)
         (members : list AI0c.AI0c.Doc),
         AI0c.Toy.graded battery ->
         Forall (fun d : AI0c.AI0c.Doc => AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None)
         members ->
         AI0c.AI0c.ai0c_pass_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg
         AI0c.Toy.Itoy eq battery members
  := @AI0c.Toy.toy_pass.
Definition Toy_toy_no_kill :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg
         AI0c.Toy.Itoy eq d
  := @AI0c.Toy.toy_no_kill.
Definition Toy_toy_protocol : forall d,
         AI0c.AI0c.Protocol AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy d AI0c.AI0c.VCompiles None
  := @AI0c.Toy.toy_protocol.
Definition Toy_toy_reaches_body : forall d,
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None ->
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy AI0c.Toy.Ktoy d
  := @AI0c.Toy.toy_reaches_body.
Definition Toy_toy_twins_halt :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.LTwinsHalt AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg AI0c.Toy.Ktoy d
  := @AI0c.Toy.toy_twins_halt.

(* Split.v *)
Definition Split_split_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg
         (AI0c.Split.Isplit lg) AI0c.Split.obs_split
  := @AI0c.Split.split_admissible.
Definition Split_twin_unreached :
         forall x : PS.Values.io,
         ~ AI0c.AI0c.Reach AI0c.Split.Rsplit (AI0c.AI0c.start AI0c.Split.Rsplit x) AI0c.Split.twin0
  := @AI0c.Split.twin_unreached.
Definition Split_k0_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.K0 AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Split.k0_decides.
Definition Split_split_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) AI0c.Split.obs_split AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill13_v_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) AI0c.Split.obs_split AI0c.Split.d0
  := @AI0c.Split.split_kill.
Definition Split_no_kill_under_eq :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) eq AI0c.Split.d0
  := @AI0c.Split.no_kill_under_eq.
Definition Split_body0_reached :
         AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Split.Rsplit AI0c.Split.body0
  := @AI0c.Split.body0_reached.
Definition Split_body0_twin0 :
         AI0c.AI0c.twin13 AI0c.Split.Rsplit AI0c.AI0c.LegalAll AI0c.Split.body0 AI0c.Split.twin0 /\
         AI0c.Split.twin0 <> AI0c.Split.body0
  := @AI0c.Split.body0_twin0.
Definition Split_split_eq_not_admissible :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop),
         ~ AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg Inv eq
  := @AI0c.Split.split_eq_not_admissible.
Definition Split_split_no_pass_under_eq :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg Inv eq battery members
  := @AI0c.Split.split_no_pass_under_eq.
Definition Split_split_reached_not_admissible :
         forall (lg : AI0c.AI0c.Legality)
         (same_obs : AI0c.AI0c.conf AI0c.Split.Rsplit -> AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop),
         ~
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg
         (AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Split.Rsplit) same_obs
  := @AI0c.Split.split_reached_not_admissible.
Definition Split_twin0_inv :
         forall lg : AI0c.AI0c.Legality, AI0c.Split.Isplit lg AI0c.Split.twin0
  := @AI0c.Split.twin0_inv.
Definition Split_obs_split_twin :
         forall c c' : AI0c.Split.SC,
         AI0c.Split.obs_split c c' <-> AI0c.AI0c.twin13 AI0c.Split.Rsplit AI0c.AI0c.LegalAll c c'
  := @AI0c.Split.obs_split_twin.
Definition Split_split_kill_with_upper :
         forall lg : AI0c.AI0c.Legality,
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.Isplit lg c ->
         AI0c.Split.Isplit lg c' ->
         AI0c.Split.obs_split c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf AI0c.Split.Rsplit)
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Split.Rsplit lg) c c') /\
         (forall c : AI0c.Split.SC,
         AI0c.Split.Isplit lg c ->
         AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg c) /\
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) AI0c.Split.obs_split AI0c.Split.d0
  := @AI0c.Split.split_kill_with_upper.

(* Sentinels.v (version 9; review 8, R8C-2, R8F-2, R8F-4): each refuted statement written
   out, so that no name hides what is refuted *)
(* A. TwinsHalt refutes review 7's Stuck-twin PASS *)
Definition Sentinels_st_admissible :
         AI0c.AI0c.ObsAdmissible12 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.Ist
         AI0c.Split.obs_split
  := @AI0c.Sentinels.st_admissible.
Definition Sentinels_k0s_treatment :
         AI0c.AI0c.Treatment12 AI0c.Sentinels.Est AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split AI0c.Sentinels.K0s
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
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rst K AI0c.Split.d0) =
         false ->
         ~
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.Ist
         AI0c.Split.obs_split K AI0c.Split.d0
  := @AI0c.Sentinels.d0_fails_twins_halt.
Definition Sentinels_stuck_pass_refuted :
         forall battery : list AI0c.AI0c.Witness,
         ~
         AI0c.AI0c.ai0c_pass12_stmt AI0c.Sentinels.Est AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split battery [AI0c.Split.d0]
  := @AI0c.Sentinels.stuck_pass_refuted.
Definition Sentinels_only_twins_halt_fails :
         AI0c.AI0c.ObsAdmissible12 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.Ist
         AI0c.Split.obs_split /\
         AI0c.AI0c.Treatment12 AI0c.Sentinels.Est AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rst AI0c.Sentinels.Ist AI0c.Split.obs_split AI0c.Sentinels.K0s /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.K0s AI0c.Split.d0) =
         false /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.K0s
         AI0c.Split.d0 /\
         ~
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rst AI0c.Sentinels.Ist
         AI0c.Split.obs_split AI0c.Sentinels.K0s AI0c.Split.d0
  := @AI0c.Sentinels.only_twins_halt_fails.
(* B. ReachesBody's every-pass clause refutes a PASS whose second pass misses the body *)
Definition Sentinels_k2_second_pass_files :
         AI0c.AI0c.KPass AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2 AI0c.Sentinels.fs1 /\
         (forall cfg : AI0c.AI0c.kCfg AI0c.Sentinels.K2,
         ~
         AI0c.AI0c.k_gamma_files AI0c.Sentinels.K2 (AI0c.AI0c.k_init_files AI0c.Sentinels.K2 cfg)
         AI0c.Sentinels.fs1)
  := @AI0c.Sentinels.k2_second_pass_files.
Definition Sentinels_two_pass_refuted :
         forall (Inv : AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Toy.Rtoy -> AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop)
         (battery : list AI0c.AI0c.Witness),
         ~
         AI0c.AI0c.ai0c_pass12_stmt AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2
         AI0c.Toy.Rtoy Inv same_obs battery [AI0c.Sentinels.d2]
  := @AI0c.Sentinels.two_pass_refuted.
Definition Sentinels_only_every_pass_fails :
         AI0c.AI0c.ObsAdmissible12 AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.I2 eq /\
         AI0c.AI0c.Treatment12 AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy
         AI0c.Sentinels.I2 eq AI0c.Sentinels.K2 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2) =
         false /\
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.I2 eq
         AI0c.Sentinels.K2 AI0c.Sentinels.d2 /\
         (exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
         AI0c.AI0c.Reach AI0c.Toy.Rtoy
         (AI0c.AI0c.start AI0c.Toy.Rtoy
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.d2
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Sentinels.d2)))) c /\
         AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.d2 c) /\
         ~
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2 fs ->
         exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
         AI0c.AI0c.Reach AI0c.Toy.Rtoy
         (AI0c.AI0c.start AI0c.Toy.Rtoy (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.d2 fs)) c /\
         AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.d2 c)
  := @AI0c.Sentinels.only_every_pass_fails.
(* C. Kill68's no-layout KILL is refuted by either upper bound *)
Definition Sentinels_kill68_obs_upper_fails :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c c' : AI0c.AI0c.conf AI0c.Sentinels.Rb,
         AI0c.Sentinels.Iloose c ->
         AI0c.Sentinels.Iloose c' ->
         AI0c.Sentinels.same_obs_b c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf AI0c.Sentinels.Rb)
         (AI0c.AI0c.twinD13 AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg) c c')
  := @AI0c.Sentinels.kill68_obs_upper_fails.
Definition Sentinels_kill68_inv_upper_fails :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c : AI0c.AI0c.conf AI0c.Sentinels.Rb,
         AI0c.Sentinels.Iloose c ->
         AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg c)
  := @AI0c.Sentinels.kill68_inv_upper_fails.
Definition Sentinels_kill68_refuted :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
         lg AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b d
  := @AI0c.Sentinels.kill68_refuted.
Definition Sentinels_kill68_not_admissible :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg AI0c.Sentinels.Iloose
         AI0c.Sentinels.same_obs_b
  := @AI0c.Sentinels.kill68_not_admissible.
Definition Sentinels_kill68_rest :
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None ->
         AI0c.AI0c.BodySplit AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
         AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b d /\
         AI0c.AI0c.Obligations AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
         AI0c.Sentinels.K0b /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b d) =
         false
  := @AI0c.Sentinels.kill68_rest.

(* D. A relocation: a PASS, and so no KILL, with a distinct, unreached, halting twin
   (version 10; review 9, R9F-1, R9F-4) *)
Definition Sentinels_reloc_pass :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg (AI0c.Sentinels.Ir lg) AI0c.Split.obs_split [] [AI0c.Split.d0]
  := @AI0c.Sentinels.reloc_pass.
Definition Sentinels_reloc_no_kill :
         forall (lg : AI0c.AI0c.Legality) (Inv' : AI0c.AI0c.conf AI0c.Sentinels.Rr -> Prop)
         (same_obs' : AI0c.AI0c.conf AI0c.Sentinels.Rr -> AI0c.AI0c.conf AI0c.Sentinels.Rr -> Prop),
         ~
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg Inv' same_obs' AI0c.Split.d0
  := @AI0c.Sentinels.reloc_no_kill.

(* E. TwinsHalt's every-pass clause refutes a PASS whose Stuck twin is on the second pass
   only; TwinsHalt on the first pass alone holds (version 10; review 9, R9F-4) *)
Definition Sentinels_late_twin_stuck :
         AI0c.AI0c.Reach AI0c.Sentinels.Rl
         (AI0c.AI0c.start AI0c.Sentinels.Rl
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 AI0c.Sentinels.fs1)) AI0c.Sentinels.b1 /\
         AI0c.AI0c.Halts AI0c.Sentinels.Rl AI0c.Sentinels.b1 /\
         AI0c.Sentinels.Il AI0c.Sentinels.t1 /\
         AI0c.Split.obs_split AI0c.Sentinels.b1 AI0c.Sentinels.t1 /\
         ~ AI0c.AI0c.Halts AI0c.Sentinels.Rl AI0c.Sentinels.t1
  := @AI0c.Sentinels.late_twin_stuck.
Definition Sentinels_late_fails_twins_halt :
         forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rl,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rl K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rl K AI0c.Split.d0) =
         false ->
         ~
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rl AI0c.Sentinels.Il
         AI0c.Split.obs_split K AI0c.Split.d0
  := @AI0c.Sentinels.late_fails_twins_halt.
Definition Sentinels_late_pass_refuted :
         forall battery : list AI0c.AI0c.Witness,
         ~
         AI0c.AI0c.ai0c_pass12_stmt AI0c.Split.Esplit AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rl AI0c.Sentinels.Il AI0c.Split.obs_split battery [AI0c.Split.d0]
  := @AI0c.Sentinels.late_pass_refuted.
Definition Sentinels_only_late_twins_fail :
         AI0c.AI0c.ObsAdmissible12 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rl AI0c.Sentinels.Il
         AI0c.Split.obs_split /\
         AI0c.AI0c.Treatment12 AI0c.Split.Esplit AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rl AI0c.Sentinels.Il AI0c.Split.obs_split AI0c.Sentinels.Kl /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rl AI0c.Sentinels.Kl AI0c.Split.d0) =
         false /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rl AI0c.Sentinels.Kl
         AI0c.Split.d0 /\
         (forall c : AI0c.AI0c.conf AI0c.Sentinels.Rl,
         AI0c.AI0c.Reach AI0c.Sentinels.Rl
         (AI0c.AI0c.start AI0c.Sentinels.Rl
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Split.d0)))) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rl c ->
         forall c' : AI0c.Split.SC,
         AI0c.Sentinels.Il c' -> AI0c.Split.obs_split c c' -> AI0c.AI0c.Halts AI0c.Sentinels.Rl c') /\
         ~
         AI0c.AI0c.TwinsHalt AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rl AI0c.Sentinels.Il
         AI0c.Split.obs_split AI0c.Sentinels.Kl AI0c.Split.d0
  := @AI0c.Sentinels.only_late_twins_fail.

(* F. adm_obs_upper refutes a KILL where twin is not equality, everything else holding
   (version 10; review 9, R9F-4) *)
Definition Sentinels_split_twin_nontrivial :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c c' : AI0c.AI0c.conf AI0c.Split.Rsplit,
         AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Split.Rsplit lg c c' -> c = c')
  := @AI0c.Sentinels.split_twin_nontrivial.
Definition Sentinels_wide_obs_upper_fails :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.Isplit lg c ->
         AI0c.Split.Isplit lg c' ->
         AI0c.Sentinels.obs_wide c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Split.Rsplit lg) c c')
  := @AI0c.Sentinels.wide_obs_upper_fails.
Definition Sentinels_wide_refuted :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) AI0c.Sentinels.obs_wide d
  := @AI0c.Sentinels.wide_refuted.
Definition Sentinels_wide_rest :
         forall lg : AI0c.AI0c.Legality,
         (forall c : AI0c.Split.SC, AI0c.Sentinels.obs_wide c c) /\
         (forall c c' : AI0c.Split.SC,
         AI0c.Sentinels.obs_wide c c' -> AI0c.Sentinels.obs_wide c' c) /\
         (forall c1 c2 c3 : AI0c.Split.SC,
         AI0c.Sentinels.obs_wide c1 c2 ->
         AI0c.Sentinels.obs_wide c2 c3 -> AI0c.Sentinels.obs_wide c1 c3) /\
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.Isplit lg c ->
         AI0c.Split.Isplit lg c' ->
         AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Split.Rsplit lg c c' ->
         AI0c.Sentinels.obs_wide c c') /\
         (forall c c' : AI0c.Split.SC,
         AI0c.Sentinels.obs_wide c c' -> AI0c.AI0c.Keeps AI0c.Split.Lsplit AI0c.Split.Rsplit c c') /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Split.Rsplit,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit K0 /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Split.Rsplit K0 AI0c.Split.d0) = false) /\
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg AI0c.Split.d0 /\
         (forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Split.Rsplit,
         AI0c.AI0c.Treatment13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) AI0c.Sentinels.obs_wide K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Split.Rsplit K AI0c.Split.d0) =
         true)
  := @AI0c.Sentinels.wide_rest.

(* F, rebuilt on D's relocation (version 11; review 10, R10F-4): adm_obs_upper flips a
   verdict. d0 is a PASS under (Ir, obs_split); with the upper bound as a premise the KILL
   fires on d0 under (Ir, obs_wide); adm_obs_upper refutes it *)
Definition Sentinels_wide_reloc_upper_fails :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c c' : AI0c.Split.SC,
         AI0c.Sentinels.Ir lg c ->
         AI0c.Sentinels.Ir lg c' ->
         AI0c.Sentinels.obs_wide c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rr lg) c c')
  := @AI0c.Sentinels.wide_reloc_upper_fails.
Definition Sentinels_wide_reloc_refuted :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg (AI0c.Sentinels.Ir lg) AI0c.Sentinels.obs_wide AI0c.Split.d0
  := @AI0c.Sentinels.wide_reloc_refuted.

(* G. A page split (version 11; review 10, R10F-3): BodySplit fails at d0's first boundary,
   PageSplit holds at its page builder entry, the KILL fires through kill_of_page_split, and
   with dr_page at version 10's a kernel holding a hole open across the entry is a treatment
   that decides d0 *)
Definition Sentinels_page_first_boundary :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.NotLate AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Split.d0 AI0c.Split.x0 AI0c.Sentinels.c0p /\
         AI0c.AI0c.AtBoundary AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.c0p /\
         (forall c' : AI0c.AI0c.conf AI0c.Sentinels.Rp,
         ~ AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg AI0c.Sentinels.c0p c')
  := @AI0c.Sentinels.page_first_boundary.
Definition Sentinels_page_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp
         AI0c.Sentinels.Rp lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp
         AI0c.Sentinels.Rp lg AI0c.Split.d0
  := @AI0c.Sentinels.page_split.
Definition Sentinels_page_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp
         AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)) AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill13_v_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp
         AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)) AI0c.Split.d0
  := @AI0c.Sentinels.page_kill.
Definition Sentinels_page_weak_rest :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp
         AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         AI0c.AI0c.av_local_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         AI0c.AI0c.args_scanned_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         AI0c.AI0c.gamma_copies_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.K1p)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.K1p))
         (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rp),
         AI0c.AI0c.PageStart AI0c.Sentinels.Rp c ->
         AI0c.AI0c.k_segend AI0c.Sentinels.K1p B u c c' <-> AI0c.AI0c.PageEnd AI0c.Sentinels.Rp c') /\
         AI0c.AI0c.world_clears_stmt AI0c.Toy.Wtoy /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.K1p,
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.K1p a)) /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.K1p)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.K1p)),
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
         (AI0c.AI0c.k_occurs AI0c.Sentinels.K1p B u)) /\
         (forall
         (key : AI0c.AI0c.Key (AI0c.AI0c.kSK AI0c.Sentinels.K1p) (AI0c.AI0c.kAV AI0c.Sentinels.K1p))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG AI0c.Sentinels.K1p)
         (AI0c.AI0c.kWr AI0c.Sentinels.K1p) (AI0c.AI0c.kA AI0c.Sentinels.K1p)),
         In (key, cs) (AI0c.AI0c.k_cache AI0c.Sentinels.K1p) ->
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
         (AI0c.AI0c.KeyHolds AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p key)) /\
         AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p AI0c.Split.d0) =
         false /\
         ~ AI0c.AI0c.page_segments_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p /\
         ~ AI0c.AI0c.dec_segments_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp AI0c.Sentinels.K1p
  := @AI0c.Sentinels.page_weak_rest.

(* H. The graded outcome (version 12; review 11, R11F-1): (a) on lo0's shape the twins
   differ only in the first pass's error, so version 11's first-pass split holds and the
   graded PageSplit does not, a treatment that ends the first pass with EndsRc decides d0,
   so no KILL holds, while under version 11's class (every pass's triple exact) the KILL
   holds; (b) the twins' first passes end alike and leave different files: the graded
   PageSplit and the KILL hold, and version 11's first-pass split misses it *)
Definition Sentinels_lo_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg))
         AI0c.Sentinels.Klo /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)
         AI0c.Sentinels.Klo AI0c.Split.d0) = false /\
         ~
         (forall (cfg : AI0c.AI0c.kCfg AI0c.Sentinels.Klo) (B : AI0c.AI0c.kBody AI0c.Sentinels.Klo)
         (f : AI0c.AI0c.kF AI0c.Sentinels.Klo),
         AI0c.AI0c.StatesTriple
         (AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)
         AI0c.Sentinels.Klo cfg B f))
  := @AI0c.Sentinels.lo_treatment.
Definition Sentinels_lo_no_kill :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg AI0c.Split.d0 /\
         (forall (Inv' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) -> Prop)
         (same_obs' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) ->
         AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) -> Prop),
         ~
         AI0c.AI0c.ai0c_kill13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg Inv'
         same_obs' AI0c.Split.d0)
  := @AI0c.Sentinels.lo_no_kill.
Definition Sentinels_lo_v11_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg)) /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo),
         AI0c.AI0c.Obligations (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K0 /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K0
         AI0c.Split.d0) = false) /\
         (forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo),
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg)) K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K),
         AI0c.AI0c.StatesTriple
         (AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K cfg B f)) ->
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K
         AI0c.Split.d0) = true)
  := @AI0c.Sentinels.lo_v11_kill.
Definition Sentinels_fw_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_fw) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg))
         AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill13_v_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_fw) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg))
         AI0c.Split.d0
  := @AI0c.Sentinels.fw_kill.
Definition Sentinels_fw_no_split11 :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.Sentinels.PageSplit11 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw)
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg))
         AI0c.Split.d0
  := @AI0c.Sentinels.fw_no_split11.

(* LoopTable.v *)
Definition LoopTable_loop_table_ok : AI0c.LoopTable.table_failures = nil
  := @AI0c.LoopTable.loop_table_ok.

(* The DEFINITIONAL EQUATIONS (version 9; review 8, R8C-2, R8F-4): each statement-layer
   definition's body written out, so that a change to a body fails here even where every
   proof survives it. Check.defs lists their names. *)
Definition AtBoundary_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.AtBoundary L R c =
  ((exists (m l co s : Z) (t : list (Z * list Z)) (p : option (Z * Z * Z)),
      AI0c.AI0c.Bnd L R c m l co s t p) \/
   (exists (ty sp : Z) (r : list Z) (d : nat) (p : option (Z * Z * Z)),
      AI0c.AI0c.BndTok L R c ty sp r d p) \/
   (exists e : AI0c.AI0c.LevelEvent, AI0c.AI0c.lev R c = Some e) \/
   (exists b : bool, AI0c.AI0c.pb R c = Some b) \/ AI0c.AI0c.DecRet R c \/ AI0c.AI0c.DecCall R c)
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
Definition BodySplit_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.BodySplit E O W L R Inv same_obs d =
  (exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
     AI0c.AI0c.RunsAs E O W d ro fs /\
     (forall c : AI0c.AI0c.conf R,
      AI0c.AI0c.NotLate L R d (AI0c.AI0c.pass_io W d fs) c ->
      AI0c.AI0c.AtBoundary L R c ->
      exists c' : AI0c.AI0c.conf R,
        Inv c' /\
        same_obs c c' /\
        (exists
           (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) 
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.GradedIn E O W R d ro c v e /\
           AI0c.AI0c.GradedIn E O W R d ro c' v' e' /\ ~ (v = v' /\ e = e'))))
  := fun E O W L R Inv same_obs d => eq_refl.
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
Definition ObsClosed_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
  @AI0c.AI0c.ObsClosed L R lg Inv same_obs P =
  (forall c c' : AI0c.AI0c.conf R,
   Inv c -> Inv c' -> same_obs c c' -> AI0c.AI0c.LHalts L R lg c' -> P c -> P c')
  := fun L R lg Inv same_obs P => eq_refl.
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
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.Treatment E O W L R lg Inv same_obs K =
  (AI0c.AI0c.Obligations E O W L R K /\
   AI0c.AI0c.DesignRequirements W L R K /\
   AI0c.AI0c.Pinned W L R K /\
   (forall a : AI0c.AI0c.kA K, AI0c.AI0c.ObsClosed L R lg Inv same_obs (AI0c.AI0c.k_gamma K a)) /\
   (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
    AI0c.AI0c.ObsClosed L R lg Inv same_obs (AI0c.AI0c.k_occurs K B u)) /\
   (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
      (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
    In (key, cs) (AI0c.AI0c.k_cache K) ->
    AI0c.AI0c.ObsClosed L R lg Inv same_obs (AI0c.AI0c.KeyHolds L R K key)) /\
   AI0c.AI0c.DecAfterBody W L R K /\ AI0c.AI0c.CallsCovered O L R lg Inv K)
  := fun E O W L R lg Inv same_obs K => eq_refl.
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
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   AI0c.AI0c.DecisionSplit E O W L R lg d /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R lg Inv same_obs d => eq_refl.
Definition ai0c_no_contradiction_stmt_eq : forall (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (battery : list AI0c.AI0c.Witness),
         AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery =
         (forall w : AI0c.AI0c.Witness,
           List.In w battery -> AI0c.AI0c.agrees_with (AI0c.AI0c.decide_doc L R K (AI0c.AI0c.w_doc w)) (AI0c.AI0c.w_grade w))
  := fun L R K battery => eq_refl.
Definition ai0c_pass_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members =
  (AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs /\
   (exists K : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Treatment E O W L R lg Inv same_obs K /\
      AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery /\
      Forall
        (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.ReachesBody W L R K d /\
         AI0c.AI0c.LTwinsHalt W L R lg K d /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false) members))
  := fun E O W L R lg Inv same_obs battery members => eq_refl.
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
  @AI0c.AI0c.kpass_exact_stmt E O W L R K =
  (AI0c.AI0c.Obligations E O W L R K ->
   (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) 
      (f : AI0c.AI0c.kF K) (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
      (f' : AI0c.AI0c.kF K),
    AI0c.AI0c.k_parse K d = Some (cfg, B) ->
    AI0c.AI0c.kpass L R K cfg B f = AI0c.AI0c.PEnded rc pdf err f' ->
    forall fs : AI0c.AI0c.fsnap,
    AI0c.AI0c.k_gamma_files K f fs ->
    exists fs' : AI0c.AI0c.fsnap,
      AI0c.AI0c.Pass E O W d fs (AI0c.AI0c.PO rc pdf err fs') /\ AI0c.AI0c.k_gamma_files K f' fs') /\
   (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) 
      (f : AI0c.AI0c.kF K) (rc0 : bool) (f' : AI0c.AI0c.kF K),
    AI0c.AI0c.k_parse K d = Some (cfg, B) ->
    AI0c.AI0c.kpass L R K cfg B f = AI0c.AI0c.PEndedRc rc0 f' ->
    forall fs : AI0c.AI0c.fsnap,
    AI0c.AI0c.k_gamma_files K f fs ->
    exists (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) 
    (fs' : AI0c.AI0c.fsnap),
      AI0c.AI0c.Pass E O W d fs (AI0c.AI0c.PO rc pdf err fs') /\
      (rc =? 0)%Z = rc0 /\ AI0c.AI0c.k_gamma_files K f' fs') /\
   (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) 
      (f : AI0c.AI0c.kF K) (alts : list (AI0c.AI0c.Alt (AI0c.AI0c.kF K))),
    AI0c.AI0c.k_parse K d = Some (cfg, B) ->
    AI0c.AI0c.kpass L R K cfg B f = AI0c.AI0c.PEndedAlt alts ->
    forall fs : AI0c.AI0c.fsnap,
    AI0c.AI0c.k_gamma_files K f fs ->
    exists (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) 
    (fs' : AI0c.AI0c.fsnap),
      AI0c.AI0c.Pass E O W d fs (AI0c.AI0c.PO rc pdf err fs') /\
      (exists al : AI0c.AI0c.Alt (AI0c.AI0c.kF K),
         In al alts /\ AI0c.AI0c.AltHolds L R K al rc pdf err fs')))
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

(* The ELIMINATORS (version 10; review 9, R9F-1): every inductive and record the statements
   reach, by its <I>_ind with the full type Coq computes from its declaration (gen10.py).
   Check.defs lists <I>. *)
Definition AI0c_Arg_ind :
         forall P : AI0c.AI0c.Arg -> Prop,
         (forall (arg_toks : list AI0c.AI0c.ktok) (arg_env : AI0c.AI0c.TokEnv)
         (arg_scan : option nat),
         P
         {|
         AI0c.AI0c.arg_toks := arg_toks;
         AI0c.AI0c.arg_env := arg_env;
         AI0c.AI0c.arg_scan := arg_scan
         |}) -> forall a : AI0c.AI0c.Arg, P a
  := @AI0c.AI0c.Arg_ind.
Definition AI0c_CTok_ind :
         forall P : AI0c.AI0c.CTok -> Prop,
         (forall t : AI0c.AI0c.ktok, P (AI0c.AI0c.CLit t)) ->
         (forall a : AI0c.AI0c.Arg, P (AI0c.AI0c.CArgCopy a)) -> forall c : AI0c.AI0c.CTok, P c
  := @AI0c.AI0c.CTok_ind.
Definition AI0c_CutRes_ind :
         forall (SK : Type) (P : AI0c.AI0c.CutRes SK -> Prop),
         (forall u : AI0c.AI0c.Seg SK, P (AI0c.AI0c.CutSeg u)) ->
         P AI0c.AI0c.CutBodyEnd -> P AI0c.AI0c.CutStuck -> forall c : AI0c.AI0c.CutRes SK, P c
  := @AI0c.AI0c.CutRes_ind.
Definition AI0c_DesignRequirements_ind :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (P : Prop),
         (AI0c.AI0c.av_local_stmt L R K ->
         AI0c.AI0c.args_scanned_stmt L R K ->
         AI0c.AI0c.gamma_copies_stmt L R K ->
         AI0c.AI0c.page_segments_stmt L R K ->
         AI0c.AI0c.world_clears_stmt W ->
         AI0c.AI0c.dec_segments_stmt L R K -> AI0c.AI0c.call_segments_stmt L R K -> P) ->
         AI0c.AI0c.DesignRequirements W L R K -> P
  := @AI0c.AI0c.DesignRequirements_ind.
Definition AI0c_Doc_ind :
         forall P : AI0c.AI0c.Doc -> Prop,
         (forall (d_files : AI0c.AI0c.fsnap) (d_main : list Z),
         P {| AI0c.AI0c.d_files := d_files; AI0c.AI0c.d_main := d_main |}) ->
         forall d : AI0c.AI0c.Doc, P d
  := @AI0c.AI0c.Doc_ind.
Definition AI0c_Engine_ind :
         forall P : AI0c.AI0c.Engine -> Prop,
         (forall (e_procs : PArray.array PS.Syntax.proc)
         (e_strings_base : Z)
         (e_ext : (Z -> list PS.Values.cell -> PS.Values.state -> PS.Interp.eres) ->
         Z -> list PS.Interp.xarg -> PS.Values.state -> PS.Interp.eres)
         (e_main : Z) (e_init : PS.Values.io -> PS.Values.state)
         (e_rev : list Z),
         P
         {|
         AI0c.AI0c.e_procs := e_procs;
         AI0c.AI0c.e_strings_base := e_strings_base;
         AI0c.AI0c.e_ext := e_ext;
         AI0c.AI0c.e_main := e_main;
         AI0c.AI0c.e_init := e_init;
         AI0c.AI0c.e_rev := e_rev
         |}) -> forall e : AI0c.AI0c.Engine, P e
  := @AI0c.AI0c.Engine_ind.
Definition AI0c_ErrInfo_ind :
         forall P : AI0c.AI0c.ErrInfo -> Prop,
         (forall (er_msg : list Z) (er_context : list (list Z))
         (er_line : option Z),
         P
         {|
         AI0c.AI0c.er_msg := er_msg;
         AI0c.AI0c.er_context := er_context;
         AI0c.AI0c.er_line := er_line
         |}) -> forall e : AI0c.AI0c.ErrInfo, P e
  := @AI0c.AI0c.ErrInfo_ind.
Definition AI0c_FsSem_ind :
         forall P : AI0c.AI0c.FsSem -> Prop,
         (forall fs_case_fold fs_normalise : bool,
         P
         {|
         AI0c.AI0c.fs_case_fold := fs_case_fold;
         AI0c.AI0c.fs_normalise := fs_normalise
         |}) -> forall f0 : AI0c.AI0c.FsSem, P f0
  := @AI0c.AI0c.FsSem_ind.
Definition AI0c_HaltsBefore_ind :
         forall (R : AI0c.AI0c.Resumable) (P Q : AI0c.AI0c.conf R -> Prop)
         (P0 : AI0c.AI0c.conf R -> Z -> PS.Values.state -> Prop),
         (forall (c : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         Q c -> AI0c.AI0c.step R c = AI0c.AI0c.SHalted code st -> P0 c code st) ->
         (forall (c c1 : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         Q c ->
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         ~ P c1 ->
         AI0c.AI0c.HaltsBefore R P Q c1 code st -> P0 c1 code st -> P0 c code st) ->
         forall (c : AI0c.AI0c.conf R) (z : Z) (s : PS.Values.state),
         AI0c.AI0c.HaltsBefore R P Q c z s -> P0 c z s
  := @AI0c.AI0c.HaltsBefore_ind.
Definition AI0c_Installation_ind :
         forall P : AI0c.AI0c.Installation -> Prop,
         (forall (inst_rev : list Z) (inst_char_signed : bool)
         (inst_tree : list Z) (inst_fs : AI0c.AI0c.FsSem),
         P
         {|
         AI0c.AI0c.inst_rev := inst_rev;
         AI0c.AI0c.inst_char_signed := inst_char_signed;
         AI0c.AI0c.inst_tree := inst_tree;
         AI0c.AI0c.inst_fs := inst_fs
         |}) -> forall i : AI0c.AI0c.Installation, P i
  := @AI0c.AI0c.Installation_ind.
Definition AI0c_KVerdict_ind :
         forall P : AI0c.AI0c.KVerdict -> Prop,
         P AI0c.AI0c.KReady ->
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
         P (AI0c.AI0c.KNotReady rc pdf err)) ->
         (forall w : AI0c.AI0c.Why, P (AI0c.AI0c.KOutside w)) ->
         forall k : AI0c.AI0c.KVerdict, P k
  := @AI0c.AI0c.KVerdict_ind.
Definition AI0c_Kernel_ind :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (P : AI0c.AI0c.Kernel L R -> Prop),
         (forall (kA kF kWr kSK kG kAV kCfg kBody kCopyId : Type)
         (k_parse : AI0c.AI0c.Doc -> option (kCfg * kBody))
         (k_init_files : kCfg -> kF) (k_a0 : kCfg -> kF -> option kA)
         (k_apply : kA -> kWr -> kA) (k_files : kA -> kF)
         (k_cut : kBody -> kA -> AI0c.AI0c.CutRes kSK)
         (k_cache : list (AI0c.AI0c.Key kSK kAV * AI0c.AI0c.Summary kG kWr kA))
         (k_key_agrees : kA -> AI0c.AI0c.Key kSK kAV -> bool)
         (k_sk_eqb : kSK -> kSK -> bool)
         (k_geval : kG -> kA -> AI0c.AI0c.Seg kSK -> option bool)
         (k_cap_ok : kA -> AI0c.AI0c.Delta -> bool) (k_depth : kA -> nat)
         (k_open : kA -> list nat) (k_popped : kA -> option nat)
         (k_copies : kA -> list (kCopyId * AI0c.AI0c.CopyVal))
         (k_fuel : nat) (k_gamma : kA -> AI0c.AI0c.conf R -> Prop)
         (k_gamma_files : kF -> AI0c.AI0c.fsnap -> Prop)
         (k_av_gamma : kAV -> AI0c.AI0c.obsloc -> PS.Values.state -> Prop)
         (k_gmean : kG -> AI0c.AI0c.conf R -> AI0c.AI0c.Seg kSK -> Prop)
         (k_occurs : kBody -> AI0c.AI0c.Seg kSK -> AI0c.AI0c.conf R -> Prop)
         (k_segend : kBody ->
         AI0c.AI0c.Seg kSK -> AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (k_body_start : kCfg -> kBody -> AI0c.AI0c.conf R -> Prop)
         (k_inst : kCfg -> AI0c.AI0c.Installation)
         (k_copy_ptr : AI0c.AI0c.conf R -> kCopyId -> option Z),
         P
         {|
         AI0c.AI0c.kA := kA;
         AI0c.AI0c.kF := kF;
         AI0c.AI0c.kWr := kWr;
         AI0c.AI0c.kSK := kSK;
         AI0c.AI0c.kG := kG;
         AI0c.AI0c.kAV := kAV;
         AI0c.AI0c.kCfg := kCfg;
         AI0c.AI0c.kBody := kBody;
         AI0c.AI0c.kCopyId := kCopyId;
         AI0c.AI0c.k_parse := k_parse;
         AI0c.AI0c.k_init_files := k_init_files;
         AI0c.AI0c.k_a0 := k_a0;
         AI0c.AI0c.k_apply := k_apply;
         AI0c.AI0c.k_files := k_files;
         AI0c.AI0c.k_cut := k_cut;
         AI0c.AI0c.k_cache := k_cache;
         AI0c.AI0c.k_key_agrees := k_key_agrees;
         AI0c.AI0c.k_sk_eqb := k_sk_eqb;
         AI0c.AI0c.k_geval := k_geval;
         AI0c.AI0c.k_cap_ok := k_cap_ok;
         AI0c.AI0c.k_depth := k_depth;
         AI0c.AI0c.k_open := k_open;
         AI0c.AI0c.k_popped := k_popped;
         AI0c.AI0c.k_copies := k_copies;
         AI0c.AI0c.k_fuel := k_fuel;
         AI0c.AI0c.k_gamma := k_gamma;
         AI0c.AI0c.k_gamma_files := k_gamma_files;
         AI0c.AI0c.k_av_gamma := k_av_gamma;
         AI0c.AI0c.k_gmean := k_gmean;
         AI0c.AI0c.k_occurs := k_occurs;
         AI0c.AI0c.k_segend := k_segend;
         AI0c.AI0c.k_body_start := k_body_start;
         AI0c.AI0c.k_inst := k_inst;
         AI0c.AI0c.k_copy_ptr := k_copy_ptr
         |}) -> forall k : AI0c.AI0c.Kernel L R, P k
  := @AI0c.AI0c.Kernel_ind.
Definition AI0c_Key_ind :
         forall (SK AV : Type) (P : AI0c.AI0c.Key SK AV -> Prop),
         (forall (key_kind : SK) (key_reads : list (AI0c.AI0c.obsloc * AV)),
         P {| AI0c.AI0c.key_kind := key_kind; AI0c.AI0c.key_reads := key_reads |}) ->
         forall k : AI0c.AI0c.Key SK AV, P k
  := @AI0c.AI0c.Key_ind.
Definition AI0c_Layout_ind :
         forall P : AI0c.AI0c.Layout -> Prop,
         (forall (l_stack : PS.Values.state -> option (list AI0c.AI0c.LevelView))
         (l_tok : PS.Values.state -> Z -> option AI0c.AI0c.ktok)
         (l_toklist : PS.Values.state -> Z -> option (list Z))
         (l_cat : PS.Values.state -> Z -> option Z)
         (l_endlinechar l_history : PS.Values.state -> option Z)
         (l_caps : list (Z * Z)),
         P
         {|
         AI0c.AI0c.l_stack := l_stack;
         AI0c.AI0c.l_tok := l_tok;
         AI0c.AI0c.l_toklist := l_toklist;
         AI0c.AI0c.l_cat := l_cat;
         AI0c.AI0c.l_endlinechar := l_endlinechar;
         AI0c.AI0c.l_history := l_history;
         AI0c.AI0c.l_caps := l_caps
         |}) -> forall l : AI0c.AI0c.Layout, P l
  := @AI0c.AI0c.Layout_ind.
Definition AI0c_LevelEvent_ind :
         forall P : AI0c.AI0c.LevelEvent -> Prop,
         (forall (lv : AI0c.AI0c.LevelView) (depth : nat), P (AI0c.AI0c.EvPush lv depth)) ->
         (forall (lv : AI0c.AI0c.LevelView) (depth : nat), P (AI0c.AI0c.EvPop lv depth)) ->
         forall l : AI0c.AI0c.LevelEvent, P l
  := @AI0c.AI0c.LevelEvent_ind.
Definition AI0c_LevelView_ind :
         forall P : AI0c.AI0c.LevelView -> Prop,
         P AI0c.AI0c.LvTerminal ->
         (forall name line col scan : Z, P (AI0c.AI0c.LvFile name line col scan)) ->
         (forall (ttype startp : Z) (rest : list Z),
         P (AI0c.AI0c.LvToks ttype startp rest)) -> forall l : AI0c.AI0c.LevelView, P l
  := @AI0c.AI0c.LevelView_ind.
Definition AI0c_LoopRel_ind :
         forall (St : Type) (P : St -> AI0c.AI0c.PassOut St -> Prop)
         (P0 : nat -> St -> AI0c.AI0c.Verdict -> option AI0c.AI0c.ErrInfo -> Prop),
         (forall (k : nat) (s : St) (rc : Z) (pdf : bool)
         (err : option AI0c.AI0c.ErrInfo) (s' : St),
         P s (AI0c.AI0c.PO rc pdf err s') ->
         rc <> 0%Z -> S k = AI0c.AI0c.max_passes -> P0 k s (AI0c.AI0c.VFails rc pdf) err) ->
         (forall (k : nat) (s : St) (rc : Z) (pdf : bool)
         (err : option AI0c.AI0c.ErrInfo) (s' : St) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         P s (AI0c.AI0c.PO rc pdf err s') ->
         rc <> 0%Z ->
         S k < AI0c.AI0c.max_passes ->
         AI0c.AI0c.LoopRel P (S k) s' v e -> P0 (S k) s' v e -> P0 k s v e) ->
         (forall (k : nat) (s : St) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (s' : St) (rc2 : Z) (pdf2 : bool) (err2 : option AI0c.AI0c.ErrInfo)
         (s'' : St),
         P s (AI0c.AI0c.PO 0 pdf err s') ->
         P s' (AI0c.AI0c.PO rc2 pdf2 err2 s'') ->
         P0 k s (AI0c.AI0c.verdict_of rc2 pdf2) err2) ->
         forall (n : nat) (y : St) (v : AI0c.AI0c.Verdict) (o : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel P n y v o -> P0 n y v o
  := @AI0c.AI0c.LoopRel_ind.
Definition AI0c_LvShape_ind :
         forall P : AI0c.AI0c.LvShape -> Prop,
         P AI0c.AI0c.ShTerminal ->
         P AI0c.AI0c.ShFile ->
         (forall ttype : Z, P (AI0c.AI0c.ShToks ttype)) ->
         forall l : AI0c.AI0c.LvShape, P l
  := @AI0c.AI0c.LvShape_ind.
Definition AI0c_NthAfter_ind :
         forall (R : AI0c.AI0c.Resumable) (P Q : AI0c.AI0c.conf R -> Prop)
         (P0 : nat -> AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> P c1 -> P0 0 c c1) ->
         (forall (n : nat) (c c1 c' : AI0c.AI0c.conf R),
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         ~ P c1 ->
         Q c1 -> AI0c.AI0c.NthAfter R P Q n c1 c' -> P0 n c1 c' -> P0 n c c') ->
         (forall (n : nat) (c c1 c' : AI0c.AI0c.conf R),
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         P c1 ->
         Q c1 -> AI0c.AI0c.NthAfter R P Q n c1 c' -> P0 n c1 c' -> P0 (S n) c c') ->
         forall (n : nat) (c c0 : AI0c.AI0c.conf R),
         AI0c.AI0c.NthAfter R P Q n c c0 -> P0 n c c0
  := @AI0c.AI0c.NthAfter_ind.
Definition AI0c_Obligations_ind :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (P : Prop),
         (AI0c.AI0c.fuel_monotone_stmt E ->
         AI0c.AI0c.ai7_agrees_stmt E R ->
         AI0c.AI0c.lev_coherent_stmt L R ->
         AI0c.AI0c.cache_sound_stmt O L R K ->
         AI0c.AI0c.key_agrees_sound_stmt L R K ->
         AI0c.AI0c.guard_sound_stmt L R K ->
         AI0c.AI0c.cut_sound_stmt L R K ->
         AI0c.AI0c.popped_exact_stmt L R K ->
         AI0c.AI0c.segend_boundary_stmt L R K ->
         AI0c.AI0c.depth_sound_stmt L R K ->
         AI0c.AI0c.cap_ok_sound_stmt L R K ->
         AI0c.AI0c.a0_sound_stmt W L R K ->
         AI0c.AI0c.init_files_sound_stmt W L R K ->
         AI0c.AI0c.parse_installed_stmt E W L R K -> P) ->
         AI0c.AI0c.Obligations E O W L R K -> P
  := @AI0c.AI0c.Obligations_ind.
Definition AI0c_ObsAdmissible_ind :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : Prop),
         ((forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         (forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached W L R lg c ->
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') -> Inv c') ->
         (forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached W L R lg c) ->
         (forall c : AI0c.AI0c.conf R, same_obs c c) ->
         (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c) ->
         (forall c1 c2 c3 : AI0c.AI0c.conf R,
         same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> AI0c.AI0c.twinD L R lg c c' -> same_obs c c') ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R lg) c c') ->
         (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c') -> P) ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs -> P
  := @AI0c.AI0c.ObsAdmissible_ind.
Definition AI0c_Observation_ind :
         forall P : AI0c.AI0c.Observation -> Prop,
         (forall (ob_pdf : PS.Values.state -> bool)
         (ob_err : PS.Values.state -> option AI0c.AI0c.ErrInfo)
         (ob_files : PS.Values.state -> AI0c.AI0c.fsnap),
         P
         {|
         AI0c.AI0c.ob_pdf := ob_pdf;
         AI0c.AI0c.ob_err := ob_err;
         AI0c.AI0c.ob_files := ob_files
         |}) -> forall o : AI0c.AI0c.Observation, P o
  := @AI0c.AI0c.Observation_ind.
Definition AI0c_OracleOut_ind :
         forall P : AI0c.AI0c.OracleOut -> Prop,
         (forall v : AI0c.AI0c.Verdict, P (AI0c.AI0c.OVerdict v)) ->
         P AI0c.AI0c.OTimeout -> P AI0c.AI0c.ORefused -> forall o : AI0c.AI0c.OracleOut, P o
  := @AI0c.AI0c.OracleOut_ind.
Definition AI0c_PassOut_ind :
         forall (St : Type) (P : AI0c.AI0c.PassOut St -> Prop),
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (next : St),
         P (AI0c.AI0c.PO rc pdf err next)) -> forall p : AI0c.AI0c.PassOut St, P p
  := @AI0c.AI0c.PassOut_ind.
Definition AI0c_PassRes_ind :
         forall (F : Type) (P : AI0c.AI0c.PassRes F -> Prop),
         (forall w : AI0c.AI0c.Why, P (AI0c.AI0c.POutside w)) ->
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (files : F),
         P (AI0c.AI0c.PEnded rc pdf err files)) ->
         (forall (rc0 : bool) (files : F), P (AI0c.AI0c.PEndedRc rc0 files)) ->
         (forall alts : list (AI0c.AI0c.Alt F), P (AI0c.AI0c.PEndedAlt alts)) ->
         forall p : AI0c.AI0c.PassRes F, P p
  := @AI0c.AI0c.PassRes_ind.
Definition AI0c_Reach_ind :
         forall (R : AI0c.AI0c.Resumable) (P : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall c : AI0c.AI0c.conf R, P c c) ->
         (forall c c1 c' : AI0c.AI0c.conf R,
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.Reach R c1 c' -> P c1 c' -> P c c') ->
         forall c c0 : AI0c.AI0c.conf R, AI0c.AI0c.Reach R c c0 -> P c c0
  := @AI0c.AI0c.Reach_ind.
Definition AI0c_Res_ind :
         forall (Wr A : Type) (P : AI0c.AI0c.Res Wr A -> Prop),
         (forall (w : Wr) (d : A -> AI0c.AI0c.Delta), P (AI0c.AI0c.Post w d)) ->
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (w : Wr),
         P (AI0c.AI0c.Ends rc pdf err w)) ->
         (forall (rc0 : bool) (w : Wr), P (AI0c.AI0c.EndsRc rc0 w)) ->
         (forall alts : list (AI0c.AI0c.Alt Wr), P (AI0c.AI0c.EndsAlt alts)) ->
         (forall (b : AI0c.AI0c.Branch Wr A) (bs : list (AI0c.AI0c.Branch Wr A)),
         P (AI0c.AI0c.Branches b bs)) ->
         (forall (i j : nat) (w_h : Wr) (k : A -> AI0c.AI0c.Res Wr A),
         (forall a : A, P (k a)) -> P (AI0c.AI0c.Hole i j w_h k)) ->
         forall r : AI0c.AI0c.Res Wr A, P r
  := @AI0c.AI0c.Res_ind.
Definition AI0c_Resumable_ind :
         forall P : AI0c.AI0c.Resumable -> Prop,
         (forall (conf : Type) (store : conf -> PS.Values.state)
         (start : PS.Values.io -> conf) (step : conf -> AI0c.AI0c.StepRes conf)
         (dispatch : conf -> option (option (Z * Z * Z)))
         (lev : conf -> option AI0c.AI0c.LevelEvent)
         (scan : conf -> option (Z * list Z * bool))
         (pb : conf -> option bool) (dret dcall : conf -> option AI0c.AI0c.DKind)
         (dout : AI0c.AI0c.Legality -> conf -> AI0c.AI0c.DOut conf -> Prop)
         (dstuck : AI0c.AI0c.Legality -> conf -> Prop),
         P
         {|
         AI0c.AI0c.conf := conf;
         AI0c.AI0c.store := store;
         AI0c.AI0c.start := start;
         AI0c.AI0c.step := step;
         AI0c.AI0c.dispatch := dispatch;
         AI0c.AI0c.lev := lev;
         AI0c.AI0c.scan := scan;
         AI0c.AI0c.pb := pb;
         AI0c.AI0c.dret := dret;
         AI0c.AI0c.dcall := dcall;
         AI0c.AI0c.dout := dout;
         AI0c.AI0c.dstuck := dstuck
         |}) -> forall r : AI0c.AI0c.Resumable, P r
  := @AI0c.AI0c.Resumable_ind.
Definition AI0c_Seg_ind :
         forall (SK : Type) (P : AI0c.AI0c.Seg SK -> Prop),
         (forall (sg_kind : SK) (sg_args : list AI0c.AI0c.Arg),
         P {| AI0c.AI0c.sg_kind := sg_kind; AI0c.AI0c.sg_args := sg_args |}) ->
         forall s : AI0c.AI0c.Seg SK, P s
  := @AI0c.AI0c.Seg_ind.
Definition AI0c_Sel_ind :
         forall (X : Type) (P : AI0c.AI0c.Sel X -> Prop),
         (forall x : X, P (AI0c.AI0c.SelOk X x)) ->
         P (AI0c.AI0c.SelNone X) ->
         P (AI0c.AI0c.SelUndecided X) -> forall s : AI0c.AI0c.Sel X, P s
  := @AI0c.AI0c.Sel_ind.
Definition AI0c_StepRes_ind :
         forall (C : Type) (P : AI0c.AI0c.StepRes C -> Prop),
         (forall c : C, P (AI0c.AI0c.SNext c)) ->
         (forall (code : Z) (st : PS.Values.state), P (AI0c.AI0c.SHalted code st)) ->
         (forall (s : PS.Values.stuck) (st : PS.Values.state), P (AI0c.AI0c.SStuck s st)) ->
         forall s : AI0c.AI0c.StepRes C, P s
  := @AI0c.AI0c.StepRes_ind.
Definition AI0c_StuckFrom_ind :
         forall (R : AI0c.AI0c.Resumable)
         (P : AI0c.AI0c.conf R -> PS.Values.stuck -> PS.Values.state -> Prop),
         (forall (c : AI0c.AI0c.conf R) (s : PS.Values.stuck) (st : PS.Values.state),
         AI0c.AI0c.step R c = AI0c.AI0c.SStuck s st -> P c s st) ->
         (forall (c c1 : AI0c.AI0c.conf R) (s : PS.Values.stuck) (st : PS.Values.state),
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.StuckFrom R c1 s st -> P c1 s st -> P c s st) ->
         forall (c : AI0c.AI0c.conf R) (s : PS.Values.stuck) (s0 : PS.Values.state),
         AI0c.AI0c.StuckFrom R c s s0 -> P c s s0
  := @AI0c.AI0c.StuckFrom_ind.
Definition AI0c_TokEnv_ind :
         forall P : AI0c.AI0c.TokEnv -> Prop,
         (forall (te_cat : list Z) (te_endlinechar : Z),
         P {| AI0c.AI0c.te_cat := te_cat; AI0c.AI0c.te_endlinechar := te_endlinechar |}) ->
         forall t : AI0c.AI0c.TokEnv, P t
  := @AI0c.AI0c.TokEnv_ind.
Definition AI0c_Until_ind :
         forall (R : AI0c.AI0c.Resumable) (P Q : AI0c.AI0c.conf R -> Prop)
         (P0 : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R,
         Q c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> P c1 -> P0 c c1) ->
         (forall c c1 c' : AI0c.AI0c.conf R,
         Q c ->
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         ~ P c1 -> AI0c.AI0c.Until R P Q c1 c' -> P0 c1 c' -> P0 c c') ->
         forall c c0 : AI0c.AI0c.conf R, AI0c.AI0c.Until R P Q c c0 -> P0 c c0
  := @AI0c.AI0c.Until_ind.
Definition AI0c_Verdict_ind :
         forall P : AI0c.AI0c.Verdict -> Prop,
         P AI0c.AI0c.VCompiles ->
         (forall (rc : Z) (pdf : bool), P (AI0c.AI0c.VFails rc pdf)) ->
         forall v : AI0c.AI0c.Verdict, P v
  := @AI0c.AI0c.Verdict_ind.
Definition AI0c_Why_ind :
         forall P : AI0c.AI0c.Why -> Prop,
         P AI0c.AI0c.WFuel ->
         P AI0c.AI0c.WCut ->
         P AI0c.AI0c.WNoEnd ->
         P AI0c.AI0c.WHole ->
         P AI0c.AI0c.WNoSummary ->
         P AI0c.AI0c.WTooManyCases ->
         P AI0c.AI0c.WNoCase ->
         P AI0c.AI0c.WUndecided ->
         P AI0c.AI0c.WCapacity ->
         P AI0c.AI0c.WPreamble ->
         P AI0c.AI0c.WParse ->
         P AI0c.AI0c.WUngraded -> P AI0c.AI0c.WAlternatives -> forall w : AI0c.AI0c.Why, P w
  := @AI0c.AI0c.Why_ind.
Definition AI0c_Witness_ind :
         forall P : AI0c.AI0c.Witness -> Prop,
         (forall (w_doc : AI0c.AI0c.Doc) (w_grade : AI0c.AI0c.OracleOut),
         P {| AI0c.AI0c.w_doc := w_doc; AI0c.AI0c.w_grade := w_grade |}) ->
         forall w : AI0c.AI0c.Witness, P w
  := @AI0c.AI0c.Witness_ind.
Definition AI0c_World_ind :
         forall P : AI0c.AI0c.World -> Prop,
         (forall (w_doc_io : AI0c.AI0c.Doc -> PS.Values.io)
         (w_next_pass : PS.Values.io -> AI0c.AI0c.fsnap -> PS.Values.io)
         (w_clear : AI0c.AI0c.Doc -> AI0c.AI0c.fsnap -> AI0c.AI0c.fsnap)
         (w_tree_digest : PS.Values.io -> list Z),
         P
         {|
         AI0c.AI0c.w_doc_io := w_doc_io;
         AI0c.AI0c.w_next_pass := w_next_pass;
         AI0c.AI0c.w_clear := w_clear;
         AI0c.AI0c.w_tree_digest := w_tree_digest
         |}) -> forall w : AI0c.AI0c.World, P w
  := @AI0c.AI0c.World_ind.
Definition AI0c_iofield_ind :
         forall P : AI0c.AI0c.iofield -> Prop,
         P AI0c.AI0c.FOut ->
         P AI0c.AI0c.FStdin ->
         P AI0c.AI0c.FArgv ->
         P AI0c.AI0c.FCharSigned ->
         P AI0c.AI0c.FFiles ->
         P AI0c.AI0c.FNextHandle ->
         P AI0c.AI0c.FFs ->
         P AI0c.AI0c.FEnv ->
         P AI0c.AI0c.FKpse ->
         P AI0c.AI0c.FKpsefind ->
         P AI0c.AI0c.FIn ->
         P AI0c.AI0c.FGz ->
         P AI0c.AI0c.FClock -> P AI0c.AI0c.FCstate -> forall i : AI0c.AI0c.iofield, P i
  := @AI0c.AI0c.iofield_ind.
Definition AI0c_ktok_ind :
         forall P : AI0c.AI0c.ktok -> Prop,
         (forall cat chr : Z, P (AI0c.AI0c.KChar cat chr)) ->
         (forall name : list Z, P (AI0c.AI0c.KCs name)) -> forall k : AI0c.AI0c.ktok, P k
  := @AI0c.AI0c.ktok_ind.
Definition AI0c_obsloc_ind :
         forall P : AI0c.AI0c.obsloc -> Prop,
         (forall b o : Z, P (AI0c.AI0c.OCell b o)) ->
         P AI0c.AI0c.OHp ->
         P AI0c.AI0c.OFp ->
         P AI0c.AI0c.OFsp ->
         (forall b : Z, P (AI0c.AI0c.OBsize b)) ->
         (forall f : AI0c.AI0c.iofield, P (AI0c.AI0c.OIo f)) -> forall o : AI0c.AI0c.obsloc, P o
  := @AI0c.AI0c.obsloc_ind.
Definition Holes_TC_ind :
         forall P : AI0c.Holes.TC -> Prop,
         (forall (tc_stack : list AI0c.AI0c.LevelView)
         (tc_lev : option AI0c.AI0c.LevelEvent)
         (tc_scan : option (Z * list Z * bool)) (tc_pb : option bool),
         P
         {|
         AI0c.Holes.tc_stack := tc_stack;
         AI0c.Holes.tc_lev := tc_lev;
         AI0c.Holes.tc_scan := tc_scan;
         AI0c.Holes.tc_pb := tc_pb
         |}) -> forall t : AI0c.Holes.TC, P t
  := @AI0c.Holes.TC_ind.
Definition LoopTable_Expect_ind :
         forall P : AI0c.LoopTable.Expect -> Prop,
         P AI0c.LoopTable.EReady ->
         (forall (rc : Z) (pdf : bool) (tag : Z), P (AI0c.LoopTable.ENot rc pdf tag)) ->
         P AI0c.LoopTable.EOut -> forall e : AI0c.LoopTable.Expect, P e
  := @AI0c.LoopTable.Expect_ind.
Definition Split_SC_ind :
         forall P : AI0c.Split.SC -> Prop,
         (forall (sc_pc : nat) (sc_bit : bool) (sc_line sc_col : Z)
         (sc_io : PS.Values.io),
         P
         {|
         AI0c.Split.sc_pc := sc_pc;
         AI0c.Split.sc_bit := sc_bit;
         AI0c.Split.sc_line := sc_line;
         AI0c.Split.sc_col := sc_col;
         AI0c.Split.sc_io := sc_io
         |}) -> forall s : AI0c.Split.SC, P s
  := @AI0c.Split.SC_ind.

(* The DEFINITIONAL EQUATIONS of version 10 (review 9, R9F-1, R9F-3, R9C-F1): every other
   definition the statements reach, computational ones and the toys' included, its body
   as Coq prints it (gen10.py). Check.defs lists their names. *)
Definition ArgScanned_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (endP : AI0c.AI0c.conf R -> Prop) (n : nat) (arg : AI0c.AI0c.Arg)
         (c c_s : AI0c.AI0c.conf R),
  @AI0c.AI0c.ArgScanned L R endP n arg c c_s =
  (exists (p : Z) (ts : list Z) (b : bool),
     AI0c.AI0c.NthAfter R (AI0c.AI0c.is_scan R) (fun x : AI0c.AI0c.conf R => ~ endP x) n c c_s /\
     AI0c.AI0c.scan R c_s = Some (p, ts, b) /\
     AI0c.AI0c.decode L (AI0c.AI0c.store R c_s) ts = Some (AI0c.AI0c.arg_toks arg))
  := fun L R endP n arg c c_s => eq_refl.
Definition CopyVal_eq :
  @AI0c.AI0c.CopyVal =
  (list AI0c.AI0c.CTok)
  := eq_refl.
Definition Delta_eq :
  @AI0c.AI0c.Delta =
  (list (Z * (Z * Z)))
  := eq_refl.
Definition FirstCase_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (c : AI0c.AI0c.conf R) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
  @AI0c.AI0c.FirstCase L R K c u cs r =
  (exists
     (pre : list (AI0c.AI0c.kG K * AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))) 
   (g : AI0c.AI0c.kG K) (post : list (AI0c.AI0c.kG K * AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))),
     cs = pre ++ (g, r) :: post /\
     AI0c.AI0c.k_gmean K g c u /\
     Forall
       (fun e : AI0c.AI0c.kG K * AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K) =>
        ~ AI0c.AI0c.k_gmean K (fst e) c u) pre)
  := fun L R K c u cs r => eq_refl.
Definition Frame_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.Frame L R K =
  ((nat * (AI0c.AI0c.kA K -> AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)))%type)
  := fun L R K => eq_refl.
Definition HoleEnd_eq : forall (R : AI0c.AI0c.Resumable) (d : nat) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.HoleEnd R d c =
  (exists lv : AI0c.AI0c.LevelView, AI0c.AI0c.lev R c = Some (AI0c.AI0c.EvPop lv d))
  := fun R d c => eq_refl.
Definition K_cases_eq :
  @AI0c.AI0c.K_cases =
  (64)
  := eq_refl.
Definition NoTokScan_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (endP : AI0c.AI0c.conf R -> Prop) (arg : AI0c.AI0c.Arg) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.NoTokScan L R endP arg c =
  (forall c_s : AI0c.AI0c.conf R, ~ AI0c.AI0c.TokScan L R endP (AI0c.AI0c.arg_toks arg) c c_s)
  := fun L R endP arg c => eq_refl.
Definition PageEnd_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.PageEnd R c =
  (AI0c.AI0c.pb R c = Some false)
  := fun R c => eq_refl.
Definition PageStart_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.PageStart R c =
  (AI0c.AI0c.pb R c = Some true)
  := fun R c => eq_refl.
Definition PushOf_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (toks : list AI0c.AI0c.ktok) (x : AI0c.AI0c.conf R),
  @AI0c.AI0c.PushOf L R toks x =
  (exists (p : Z) (r : list Z) (d : nat) (ts : list Z),
     AI0c.AI0c.lev R x = Some (AI0c.AI0c.EvPush (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter p r) d) /\
     AI0c.AI0c.l_toklist L (AI0c.AI0c.store R x) p = Some ts /\
     AI0c.AI0c.decode L (AI0c.AI0c.store R x) ts = Some toks)
  := fun L R toks x => eq_refl.
Definition SegEnd_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (opens : list nat) (B : AI0c.AI0c.kBody K)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.SegEnd L R K opens B u c c' =
  (AI0c.AI0c.k_segend K B u c c' \/
   AI0c.AI0c.PageStart R c' \/
   (exists d : nat, In d opens /\ AI0c.AI0c.HoleEnd R d c') \/
   AI0c.AI0c.DecRet R c' \/ AI0c.AI0c.DecCall R c')
  := fun L R K opens B u c c' => eq_refl.
Definition SoundEntry_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R)
         (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
  @AI0c.AI0c.SoundEntry O L R K key cs =
  (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
     (c : AI0c.AI0c.conf R) (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
   AI0c.AI0c.k_sk_eqb K (AI0c.AI0c.key_kind key) (AI0c.AI0c.sg_kind u) = true ->
   AI0c.AI0c.KeyHolds L R K key c ->
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.AtBoundary L R c ->
   AI0c.AI0c.k_occurs K B u c ->
   AI0c.AI0c.FirstCase L R K c u cs r ->
   AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (AI0c.AI0c.k_open K a) B u c) u a c r)
  := fun O L R K key cs => eq_refl.
Definition SoundRes_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.SoundRes O L R K =
  (fix SoundRes
     (endP : AI0c.AI0c.conf R -> Prop) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
     (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
     {struct r} : Prop :=
     match r with
     | AI0c.AI0c.Post w d =>
         AI0c.AI0c.caps_complete L (d a) ->
         AI0c.AI0c.caps_fit L R (d a) c ->
         exists c' : AI0c.AI0c.conf R,
           AI0c.AI0c.Until R endP
             (fun x : AI0c.AI0c.conf R =>
              AI0c.AI0c.hist_ok L R x /\ AI0c.AI0c.caps_within R (d a) c x) c c' /\
           AI0c.AI0c.hist_ok L R c' /\
           AI0c.AI0c.caps_end R (d a) c c' /\ AI0c.AI0c.k_gamma K (AI0c.AI0c.k_apply K a w) c'
     | AI0c.AI0c.Ends rc pdf err w =>
         exists st : PS.Values.state,
           AI0c.AI0c.HaltsBefore R endP (fun _wc1 : AI0c.AI0c.conf R => True) c rc st /\
           AI0c.AI0c.ob_pdf O st = pdf /\
           AI0c.AI0c.ob_err O st = err /\
           AI0c.AI0c.k_gamma_files K (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))
             (AI0c.AI0c.ob_files O st)
     | AI0c.AI0c.EndsRc rc0 w =>
         exists (rc : Z) (st : PS.Values.state),
           AI0c.AI0c.HaltsBefore R endP (fun _wc2 : AI0c.AI0c.conf R => True) c rc st /\
           (rc =? 0)%Z = rc0 /\
           AI0c.AI0c.k_gamma_files K (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))
             (AI0c.AI0c.ob_files O st)
     | AI0c.AI0c.EndsAlt alts =>
         exists (rc : Z) (st : PS.Values.state),
           AI0c.AI0c.HaltsBefore R endP (fun _wc3 : AI0c.AI0c.conf R => True) c rc st /\
           (exists al : AI0c.AI0c.Alt (AI0c.AI0c.kWr K),
              In al alts /\
              AI0c.AI0c.AltHolds L R K
                (AI0c.AI0c.alt_map
                   (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)) al)
                rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) 
                (AI0c.AI0c.ob_files O st))
     | AI0c.AI0c.Branches b bs =>
         Forall (AI0c.AI0c.BrCaps L R K a c) (b :: bs) ->
         exists br : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K),
           In br (b :: bs) /\ AI0c.AI0c.BrHolds O L R K endP a c br
     | AI0c.AI0c.Hole i j w_h k =>
         exists
           (arg : AI0c.AI0c.Arg) (c_h : AI0c.AI0c.conf R) (lv : AI0c.AI0c.LevelView) 
         (d : nat),
           nth_error (AI0c.AI0c.sg_args u) i = Some arg /\
           AI0c.AI0c.NthAfter R (AI0c.AI0c.PushOf L R (AI0c.AI0c.arg_toks arg))
             (fun x : AI0c.AI0c.conf R => AI0c.AI0c.hist_ok L R x /\ ~ endP x) j c c_h /\
           AI0c.AI0c.lev R c_h = Some (AI0c.AI0c.EvPush lv d) /\
           AI0c.AI0c.k_gamma K (AI0c.AI0c.k_apply K a w_h) c_h /\
           (forall c_after : AI0c.AI0c.conf R,
            AI0c.AI0c.Until R (AI0c.AI0c.HoleEnd R d) (fun _wc4 : AI0c.AI0c.conf R => True) c_h
              c_after ->
            forall a_after : AI0c.AI0c.kA K,
            AI0c.AI0c.k_gamma K a_after c_after ->
            SoundRes endP u a_after c_after (k a_after))
     end)
  := fun O L R K => eq_refl.
Definition Summary_eq : forall G Wr A : Type,
  @AI0c.AI0c.Summary G Wr A =
  (list (G * AI0c.AI0c.Res Wr A))
  := fun G Wr A => eq_refl.
Definition TokScan_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (endP : AI0c.AI0c.conf R -> Prop) (toks : list AI0c.AI0c.ktok)
         (c c_s : AI0c.AI0c.conf R),
  @AI0c.AI0c.TokScan L R endP toks c c_s =
  (exists (n : nat) (p : Z) (ts : list Z),
     AI0c.AI0c.NthAfter R (AI0c.AI0c.is_scan R) (fun x : AI0c.AI0c.conf R => ~ endP x) n c c_s /\
     AI0c.AI0c.scan R c_s = Some (p, ts, true) /\
     AI0c.AI0c.decode L (AI0c.AI0c.store R c_s) ts = Some toks)
  := fun L R endP toks c c_s => eq_refl.
Definition TokScansHold_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (endP : AI0c.AI0c.conf R -> Prop) (arg : AI0c.AI0c.Arg) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.TokScansHold L R endP arg c =
  (forall c_s : AI0c.AI0c.conf R,
   AI0c.AI0c.TokScan L R endP (AI0c.AI0c.arg_toks arg) c c_s ->
   AI0c.AI0c.env_holds L R (AI0c.AI0c.arg_env arg) c_s)
  := fun L R endP arg c => eq_refl.
Definition a0_sound_stmt_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.a0_sound_stmt W L R K =
  (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) 
     (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (a : AI0c.AI0c.kA K),
   AI0c.AI0c.k_parse K d = Some (cfg, B) ->
   AI0c.AI0c.k_gamma_files K f fs ->
   AI0c.AI0c.k_a0 K cfg f = Some a ->
   exists c : AI0c.AI0c.conf R,
     AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B) (fun _wc1 : AI0c.AI0c.conf R => True)
       (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
     AI0c.AI0c.AtBoundary L R c /\ AI0c.AI0c.hist_ok L R c /\ AI0c.AI0c.k_gamma K a c)
  := fun W L R K => eq_refl.
Definition ai7_agrees_stmt_eq : forall (E : AI0c.AI0c.Engine) (R : AI0c.AI0c.Resumable),
  @AI0c.AI0c.ai7_agrees_stmt E R =
  (forall x : PS.Values.io,
   AI0c.AI0c.store R (AI0c.AI0c.start R x) = AI0c.AI0c.e_init E x /\
   (forall (code : Z) (st : PS.Values.state),
    (exists fuel : nat, AI0c.AI0c.job E fuel x = PS.Interp.EHalt code st) <->
    AI0c.AI0c.HaltsBefore R (fun _wc1 : AI0c.AI0c.conf R => False)
      (fun _wc2 : AI0c.AI0c.conf R => True) (AI0c.AI0c.start R x) code st) /\
   (forall (s : PS.Values.stuck) (st : PS.Values.state),
    (exists fuel : nat,
       AI0c.AI0c.job E fuel x = PS.Interp.EStk s st /\ AI0c.AI0c.stuck_is_fuel s = false) <->
    AI0c.AI0c.StuckFrom R (AI0c.AI0c.start R x) s st))
  := fun E R => eq_refl.
Definition args_scanned_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.args_scanned_stmt L R K =
  (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
     (c : AI0c.AI0c.conf R) (a : AI0c.AI0c.kA K),
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.AtBoundary L R c ->
   AI0c.AI0c.k_occurs K B u c ->
   forall (i : nat) (arg : AI0c.AI0c.Arg),
   nth_error (AI0c.AI0c.sg_args u) i = Some arg ->
   let endP := AI0c.AI0c.SegEnd L R K (AI0c.AI0c.k_open K a) B u c in
   match AI0c.AI0c.arg_scan arg with
   | Some n =>
       (exists c_s : AI0c.AI0c.conf R, AI0c.AI0c.ArgScanned L R endP n arg c c_s) /\
       AI0c.AI0c.TokScansHold L R endP arg c
   | None => AI0c.AI0c.NoTokScan L R endP arg c
   end)
  := fun L R K => eq_refl.
Definition av_local_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.av_local_stmt L R K =
  (forall (av : AI0c.AI0c.kAV K) (l : AI0c.AI0c.obsloc) (s1 s2 : PS.Values.state),
   AI0c.AI0c.obs_agree l s1 s2 ->
   AI0c.AI0c.k_av_gamma K av l s1 <-> AI0c.AI0c.k_av_gamma K av l s2)
  := fun L R K => eq_refl.
Definition begin_cs_eq :
  @AI0c.AI0c.begin_cs =
  ([92%Z; 98%Z; 101%Z; 103%Z; 105%Z; 110%Z])
  := eq_refl.
Definition begin_document_eq :
  @AI0c.AI0c.begin_document =
  ([92%Z; 98%Z; 101%Z; 103%Z; 105%Z; 110%Z; 123%Z; 100%Z; 111%Z; 99%Z; 117%Z;
    109%Z; 101%Z; 110%Z; 116%Z; 125%Z])
  := eq_refl.
Definition begin_sp_doc_eq :
  @AI0c.AI0c.begin_sp_doc =
  (AI0c.AI0c.begin_cs ++ [32%Z] ++ AI0c.AI0c.env_document)
  := eq_refl.
Definition begin_sp_env_eq :
  @AI0c.AI0c.begin_sp_env =
  ([92%Z; 98%Z; 101%Z; 103%Z; 105%Z; 110%Z; 123%Z; 32%Z; 100%Z; 111%Z; 99%Z;
    117%Z; 109%Z; 101%Z; 110%Z; 116%Z; 125%Z])
  := eq_refl.
Definition body_pos_eq : forall main : list Z,
  @AI0c.AI0c.body_pos main =
  (if (AI0c.AI0c.pct_amp_line main || AI0c.AI0c.other_begin main)%bool
   then None
   else
    match AI0c.AI0c.locate AI0c.AI0c.begin_document main 1 0 [] with
    | Some (l, c, pre, rest) =>
        if (AI0c.AI0c.has_pair (92%Z :: pre) || existsb (Z.eqb 37) pre)%bool
        then None
        else
         match AI0c.AI0c.locate AI0c.AI0c.begin_document rest l (c + 16) [] with
         | Some _wc1 => None
         | None => Some (l, (c + 16)%Z)
         end
    | None => None
    end)
  := fun main => eq_refl.
Definition cache_sound_stmt_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.cache_sound_stmt O L R K =
  (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
     (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
   In (key, cs) (AI0c.AI0c.k_cache K) -> AI0c.AI0c.SoundEntry O L R K key cs)
  := fun O L R K => eq_refl.
Definition cap_ok_sound_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.cap_ok_sound_stmt L R K =
  (forall (a : AI0c.AI0c.kA K) (d : AI0c.AI0c.Delta) (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_cap_ok K a d = true ->
   AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.caps_complete L d /\ AI0c.AI0c.caps_fit L R d c)
  := fun L R K => eq_refl.
Definition cap_val_eq : forall (st : PS.Values.state) (g : Z),
  @AI0c.AI0c.cap_val st g =
  (match PS.Values.cell_at st g 0 with
   | Some PS.Values.KUndef => None
   | Some (PS.Values.KInt z) => Some z
   | Some (PS.Values.KDbl _wc1) => None
   | Some (PS.Values.KPtr _wc2 _wc3) => None
   | Some PS.Values.KNull => None
   | Some (PS.Values.KWord _wc4 _wc5) => None
   | Some (PS.Values.KFile _wc6) => None
   | Some (PS.Values.KLoc _wc7) => None
   | None => None
   end)
  := fun st g => eq_refl.
Definition caps_complete_eq : forall (L : AI0c.AI0c.Layout) (d : AI0c.AI0c.Delta),
  @AI0c.AI0c.caps_complete L d =
  (forall g lim : Z,
   In (g, lim) (AI0c.AI0c.l_caps L) -> exists pk en : Z, In (g, (pk, en)) d)
  := fun L d => eq_refl.
Definition caps_end_eq : forall (R : AI0c.AI0c.Resumable) (d : AI0c.AI0c.Delta)
         (c0 c : AI0c.AI0c.conf R),
  @AI0c.AI0c.caps_end R d c0 c =
  (forall g pk en : Z,
   In (g, (pk, en)) d ->
   exists v0 v : Z,
     AI0c.AI0c.cap_val (AI0c.AI0c.store R c0) g = Some v0 /\
     AI0c.AI0c.cap_val (AI0c.AI0c.store R c) g = Some v /\ v = (v0 + en)%Z)
  := fun R d c0 c => eq_refl.
Definition caps_fit_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (d : AI0c.AI0c.Delta) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.caps_fit L R d c =
  (forall g pk en : Z,
   In (g, (pk, en)) d ->
   exists v lim : Z,
     AI0c.AI0c.cap_val (AI0c.AI0c.store R c) g = Some v /\
     In (g, lim) (AI0c.AI0c.l_caps L) /\ (v + pk <= lim)%Z)
  := fun L R d c => eq_refl.
Definition caps_within_eq : forall (R : AI0c.AI0c.Resumable) (d : AI0c.AI0c.Delta)
         (c0 c : AI0c.AI0c.conf R),
  @AI0c.AI0c.caps_within R d c0 c =
  (forall g pk en : Z,
   In (g, (pk, en)) d ->
   exists v0 v : Z,
     AI0c.AI0c.cap_val (AI0c.AI0c.store R c0) g = Some v0 /\
     AI0c.AI0c.cap_val (AI0c.AI0c.store R c) g = Some v /\ (v <= v0 + pk)%Z)
  := fun R d c0 c => eq_refl.
Definition cut_sound_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.cut_sound_stmt L R K =
  (forall (B : AI0c.AI0c.kBody K) (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.AtBoundary L R c ->
   match AI0c.AI0c.k_cut K B a with
   | AI0c.AI0c.CutSeg u => AI0c.AI0c.k_occurs K B u c
   | AI0c.AI0c.CutBodyEnd => True
   | AI0c.AI0c.CutStuck => True
   end)
  := fun L R K => eq_refl.
Definition decode_eq :
  @AI0c.AI0c.decode =
  (fix decode (L : AI0c.AI0c.Layout) (st : PS.Values.state) (ts : list Z) {struct ts} :
       option (list AI0c.AI0c.ktok) :=
     match ts with
     | [] => Some []
     | t :: ts' =>
         match AI0c.AI0c.l_tok L st t with
         | Some k =>
             match decode L st ts' with
             | Some ks => Some (k :: ks)
             | None => None
             end
         | None => None
         end
     end)
  := eq_refl.
Definition def_foo_A_eq :
  @AI0c.AI0c.def_foo_A =
  ([92%Z; 100%Z; 101%Z; 102%Z; 92%Z; 102%Z; 111%Z; 111%Z; 123%Z; 92%Z; 65%Z; 125%Z])
  := eq_refl.
Definition def_foo_hat_eq :
  @AI0c.AI0c.def_foo_hat =
  ([92%Z; 100%Z; 101%Z; 102%Z; 92%Z; 102%Z; 111%Z; 111%Z; 123%Z; 92%Z; 94%Z; 94%Z;
    52%Z; 49%Z; 125%Z])
  := eq_refl.
Definition def_x_A_eq :
  @AI0c.AI0c.def_x_A =
  ([92%Z; 100%Z; 101%Z; 102%Z; 92%Z; 120%Z; 123%Z; 92%Z; 65%Z; 125%Z])
  := eq_refl.
Definition def_x_hat_eq :
  @AI0c.AI0c.def_x_hat =
  ([92%Z; 100%Z; 101%Z; 102%Z; 92%Z; 120%Z; 123%Z; 92%Z; 94%Z; 94%Z; 52%Z; 49%Z;
    125%Z])
  := eq_refl.
Definition depth_sound_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.depth_sound_stmt L R K =
  (forall (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_gamma K a c ->
   exists lvs : list AI0c.AI0c.LevelView,
     AI0c.AI0c.l_stack L (AI0c.AI0c.store R c) = Some lvs /\
     length lvs = S (AI0c.AI0c.k_depth K a))
  := fun L R K => eq_refl.
Definition disp_shape_eq : forall o : option (option (Z * Z * Z)),
  @AI0c.AI0c.disp_shape o =
  (option_map (option_map (fun p : Z * Z * Z => fst (fst p))) o)
  := fun o => eq_refl.
Definition end_document_eq :
  @AI0c.AI0c.end_document =
  ([92%Z; 101%Z; 110%Z; 100%Z; 123%Z; 100%Z; 111%Z; 99%Z; 117%Z; 109%Z; 101%Z;
    110%Z; 116%Z; 125%Z])
  := eq_refl.
Definition env_document_eq :
  @AI0c.AI0c.env_document =
  ([123%Z; 100%Z; 111%Z; 99%Z; 117%Z; 109%Z; 101%Z; 110%Z; 116%Z; 125%Z])
  := eq_refl.
Definition env_holds_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (env : AI0c.AI0c.TokEnv) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.env_holds L R env c =
  (length (AI0c.AI0c.te_cat env) = 256 /\
   (forall b : Z,
    (0 <= b < 256)%Z ->
    AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b =
    Some (nth (Z.to_nat b) (AI0c.AI0c.te_cat env) 0%Z)) /\
   AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) = Some (AI0c.AI0c.te_endlinechar env))
  := fun L R env c => eq_refl.
Definition ev_shape_eq : forall e : option AI0c.AI0c.LevelEvent,
  @AI0c.AI0c.ev_shape e =
  (match e with
   | Some (AI0c.AI0c.EvPush _wc1 d) => Some (true, d)
   | Some (AI0c.AI0c.EvPop _wc2 d) => Some (false, d)
   | None => None
   end)
  := fun e => eq_refl.
Definition first_line_eq :
  @AI0c.AI0c.first_line =
  (fix first_line (t : list Z) : list Z :=
     match t with
     | [] => []
     | b :: t' =>
         if ((b =? 10)%Z || (b =? 13)%Z)%bool
         then []
         else if (b =? 0)%Z then first_line t' else b :: first_line t'
     end)
  := eq_refl.
Definition flatten_eq :
  @AI0c.AI0c.flatten =
  (fix flatten (cv : AI0c.AI0c.CopyVal) : list AI0c.AI0c.ktok :=
     match cv with
     | [] => []
     | AI0c.AI0c.CLit t :: cv' => t :: flatten cv'
     | AI0c.AI0c.CArgCopy a :: cv' => AI0c.AI0c.arg_toks a ++ flatten cv'
     end)
  := eq_refl.
Definition fold_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.fold L R K =
  (fix fold
     (n : nat) (B : AI0c.AI0c.kBody K) (wl : list (AI0c.AI0c.Item L R K))
     (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) {struct n} :
       AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match wl with
     | [] => AI0c.AI0c.pass_of_leaves acc
     | (fr, a) :: wl' =>
         match n with
         | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
         | S n' =>
             match AI0c.AI0c.k_popped K a with
             | Some d =>
                 match fr with
                 | [] => AI0c.AI0c.POutside AI0c.AI0c.WHole
                 | (d', k) :: fr' =>
                     if d =? d'
                     then res n' B wl' acc fr' a (k a)
                     else AI0c.AI0c.POutside AI0c.AI0c.WHole
                 end
             | None =>
                 if negb (AI0c.AI0c.nat_list_eqb (AI0c.AI0c.k_open K a) (map fst fr))
                 then AI0c.AI0c.POutside AI0c.AI0c.WHole
                 else
                  match AI0c.AI0c.k_cut K B a with
                  | AI0c.AI0c.CutSeg u =>
                      match AI0c.AI0c.lookup L R K (AI0c.AI0c.sg_kind u) a with
                      | Some cs =>
                          if AI0c.AI0c.K_cases <? length cs
                          then AI0c.AI0c.POutside AI0c.AI0c.WTooManyCases
                          else
                           match AI0c.AI0c.select L R K a u cs with
                           | AI0c.AI0c.SelOk _ r => res n' B wl' acc fr a r
                           | AI0c.AI0c.SelNone _ => AI0c.AI0c.POutside AI0c.AI0c.WNoCase
                           | AI0c.AI0c.SelUndecided _ => AI0c.AI0c.POutside AI0c.AI0c.WUndecided
                           end
                      | None => AI0c.AI0c.POutside AI0c.AI0c.WNoSummary
                      end
                  | AI0c.AI0c.CutBodyEnd => AI0c.AI0c.POutside AI0c.AI0c.WNoEnd
                  | AI0c.AI0c.CutStuck => AI0c.AI0c.POutside AI0c.AI0c.WCut
                  end
             end
         end
     end
   with res
     (n : nat) (B : AI0c.AI0c.kBody K) (wl : list (AI0c.AI0c.Item L R K))
     (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr : list (AI0c.AI0c.Frame L R K))
     (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) {struct n} :
       AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match n with
     | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
     | S n' =>
         match r with
         | AI0c.AI0c.Post w d =>
             if AI0c.AI0c.k_cap_ok K a (d a)
             then fold n' B ((fr, AI0c.AI0c.k_apply K a w) :: wl) acc
             else AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Ends rc pdf err w =>
             fold n' B wl
               (acc ++
                [AI0c.AI0c.PEnded rc pdf err (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))])
         | AI0c.AI0c.EndsRc rc0 w =>
             fold n' B wl
               (acc ++ [AI0c.AI0c.PEndedRc rc0 (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))])
         | AI0c.AI0c.EndsAlt alts =>
             fold n' B wl
               (acc ++
                [AI0c.AI0c.PEndedAlt
                   (map
                      (AI0c.AI0c.alt_map
                         (fun w : AI0c.AI0c.kWr K =>
                          AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))) alts)])
         | AI0c.AI0c.Branches b bs =>
             if AI0c.AI0c.br_caps_ok L R K a (b :: bs)
             then
              fold n' B (AI0c.AI0c.br_items L R K fr a (b :: bs) ++ wl)
                (acc ++ AI0c.AI0c.br_leaves L R K a (b :: bs))
             else AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Hole _wc1 _wc2 w_h k =>
             let a_h := AI0c.AI0c.k_apply K a w_h in
             fold n' B (((AI0c.AI0c.k_depth K a_h, k) :: fr, a_h) :: wl) acc
         end
     end
   for
   fold)
  := fun L R K => eq_refl.
Definition fs_exact_eq :
  @AI0c.AI0c.fs_exact =
  ({| AI0c.AI0c.fs_case_fold := false; AI0c.AI0c.fs_normalise := false |})
  := eq_refl.
Definition fsnap_eq :
  @AI0c.AI0c.fsnap =
  (list (list Z * list Z))
  := eq_refl.
Definition fuel_monotone_stmt_eq : forall E : AI0c.AI0c.Engine,
  @AI0c.AI0c.fuel_monotone_stmt E =
  (forall (x : PS.Values.io) (f1 f2 : nat),
   f1 <= f2 ->
   AI0c.AI0c.out_of_fuel (AI0c.AI0c.job E f1 x) = false -> AI0c.AI0c.job E f2 x = AI0c.AI0c.job E f1 x)
  := fun E => eq_refl.
Definition gamma_copies_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.gamma_copies_stmt L R K =
  (forall (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_gamma K a c ->
   forall (cid : AI0c.AI0c.kCopyId K) (cv : AI0c.AI0c.CopyVal),
   In (cid, cv) (AI0c.AI0c.k_copies K a) ->
   exists (p : Z) (ts : list Z),
     AI0c.AI0c.k_copy_ptr K c cid = Some p /\
     AI0c.AI0c.l_toklist L (AI0c.AI0c.store R c) p = Some ts /\
     AI0c.AI0c.decode L (AI0c.AI0c.store R c) ts = Some (AI0c.AI0c.flatten cv))
  := fun L R K => eq_refl.
Definition guard_sound_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.guard_sound_stmt L R K =
  (forall (g : AI0c.AI0c.kG K) (a : AI0c.AI0c.kA K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
     (b : bool) (B : AI0c.AI0c.kBody K),
   AI0c.AI0c.k_geval K g a u = Some b ->
   forall c : AI0c.AI0c.conf R,
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.AtBoundary L R c ->
   AI0c.AI0c.k_occurs K B u c -> AI0c.AI0c.k_gmean K g c u <-> b = true)
  := fun L R K => eq_refl.
Definition has_pair_eq :
  @AI0c.AI0c.has_pair =
  (fix has_pair (t : list Z) : bool :=
     match t with
     | [] => false
     | [a] => false
     | a :: (b :: _wc1) as t' => ((a =? b)%Z || has_pair t')%bool
     end)
  := eq_refl.
Definition hat0_text_eq :
  @AI0c.AI0c.hat0_text =
  (AI0c.AI0c.hat_head ++ AI0c.AI0c.def_foo_A ++ AI0c.AI0c.begin_document ++ AI0c.AI0c.hat_tail)
  := eq_refl.
Definition hat0x_text_eq :
  @AI0c.AI0c.hat0x_text =
  (AI0c.AI0c.hat_head ++ AI0c.AI0c.def_x_A ++ AI0c.AI0c.begin_document ++ AI0c.AI0c.hat_tail)
  := eq_refl.
Definition hat1_text_eq :
  @AI0c.AI0c.hat1_text =
  (AI0c.AI0c.hat_head ++ AI0c.AI0c.def_foo_hat ++ AI0c.AI0c.begin_document ++ AI0c.AI0c.hat_tail)
  := eq_refl.
Definition hat1x_text_eq :
  @AI0c.AI0c.hat1x_text =
  (AI0c.AI0c.hat_head ++ AI0c.AI0c.def_x_hat ++ AI0c.AI0c.begin_document ++ AI0c.AI0c.hat_tail)
  := eq_refl.
Definition hat_head_eq :
  @AI0c.AI0c.hat_head =
  ([92%Z; 100%Z; 111%Z; 99%Z; 117%Z; 109%Z; 101%Z; 110%Z; 116%Z; 99%Z; 108%Z;
    97%Z; 115%Z; 115%Z; 123%Z; 97%Z; 114%Z; 116%Z; 105%Z; 99%Z; 108%Z; 101%Z;
    125%Z; 10%Z; 92%Z; 65%Z; 100%Z; 100%Z; 84%Z; 111%Z; 72%Z; 111%Z; 111%Z; 107%Z;
    123%Z; 101%Z; 110%Z; 118%Z; 47%Z; 100%Z; 111%Z; 99%Z; 117%Z; 109%Z; 101%Z;
    110%Z; 116%Z; 47%Z; 98%Z; 101%Z; 102%Z; 111%Z; 114%Z; 101%Z; 125%Z; 123%Z;
    92%Z; 101%Z; 114%Z; 114%Z; 109%Z; 101%Z; 115%Z; 115%Z; 97%Z; 103%Z; 101%Z;
    123%Z; 66%Z; 69%Z; 70%Z; 79%Z; 82%Z; 69%Z; 125%Z; 125%Z; 10%Z; 92%Z; 65%Z;
    116%Z; 66%Z; 101%Z; 103%Z; 105%Z; 110%Z; 68%Z; 111%Z; 99%Z; 117%Z; 109%Z;
    101%Z; 110%Z; 116%Z; 123%Z; 92%Z; 101%Z; 114%Z; 114%Z; 109%Z; 101%Z; 115%Z;
    115%Z; 97%Z; 103%Z; 101%Z; 123%Z; 72%Z; 79%Z; 79%Z; 75%Z; 125%Z; 125%Z; 10%Z])
  := eq_refl.
Definition hat_tail_eq :
  @AI0c.AI0c.hat_tail =
  ([10%Z; 120%Z; 10%Z; 92%Z; 101%Z; 110%Z; 100%Z; 123%Z; 100%Z; 111%Z; 99%Z;
    117%Z; 109%Z; 101%Z; 110%Z; 116%Z; 125%Z; 10%Z])
  := eq_refl.
Definition init_files_sound_stmt_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.init_files_sound_stmt W L R K =
  (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
   AI0c.AI0c.k_parse K d = Some (cfg, B) ->
   AI0c.AI0c.k_gamma_files K (AI0c.AI0c.k_init_files K cfg)
     (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)))
  := fun W L R K => eq_refl.
Definition io_agree_eq : forall (f : AI0c.AI0c.iofield) (x y : PS.Values.io),
  @AI0c.AI0c.io_agree f x y =
  (match f with
   | AI0c.AI0c.FOut => PS.Values.io_out x = PS.Values.io_out y
   | AI0c.AI0c.FStdin => PS.Values.io_stdin x = PS.Values.io_stdin y
   | AI0c.AI0c.FArgv => PS.Values.io_argv x = PS.Values.io_argv y
   | AI0c.AI0c.FCharSigned => PS.Values.io_char_signed x = PS.Values.io_char_signed y
   | AI0c.AI0c.FFiles => PS.Values.io_files x = PS.Values.io_files y
   | AI0c.AI0c.FNextHandle => PS.Values.io_next_handle x = PS.Values.io_next_handle y
   | AI0c.AI0c.FFs => PS.Values.io_fs x = PS.Values.io_fs y
   | AI0c.AI0c.FEnv => PS.Values.io_env x = PS.Values.io_env y
   | AI0c.AI0c.FKpse => PS.Values.io_kpse x = PS.Values.io_kpse y
   | AI0c.AI0c.FKpsefind => PS.Values.io_kpsefind x = PS.Values.io_kpsefind y
   | AI0c.AI0c.FIn => PS.Values.io_in x = PS.Values.io_in y
   | AI0c.AI0c.FGz => PS.Values.io_gz x = PS.Values.io_gz y
   | AI0c.AI0c.FClock => PS.Values.io_clock x = PS.Values.io_clock y
   | AI0c.AI0c.FCstate => PS.Values.io_cstate x = PS.Values.io_cstate y
   end)
  := fun f x y => eq_refl.
Definition is_blank_eq : forall b : Z,
  @AI0c.AI0c.is_blank b =
  (((b =? 32)%Z || (b =? 9)%Z || (b =? 13)%Z || (b =? 10)%Z)%bool)
  := fun b => eq_refl.
Definition is_prefix_eq :
  @AI0c.AI0c.is_prefix =
  (fix is_prefix (p t : list Z) {struct p} : bool :=
     match p with
     | [] => true
     | b :: p' =>
         match t with
         | [] => false
         | b' :: t' => ((b =? b')%Z && is_prefix p' t')%bool
         end
     end)
  := eq_refl.
Definition is_scan_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.is_scan R c =
  (exists (p : Z) (ts : list Z) (b : bool), AI0c.AI0c.scan R c = Some (p, ts, b))
  := fun R c => eq_refl.
Definition job_eq : forall (E : AI0c.AI0c.Engine) (fuel : nat) (x : PS.Values.io),
  @AI0c.AI0c.job E fuel x =
  (PS.Interp.callp (AI0c.AI0c.e_procs E) (AI0c.AI0c.e_strings_base E) 
     (AI0c.AI0c.e_ext E) fuel (AI0c.AI0c.e_main E) [] (AI0c.AI0c.e_init E x))
  := fun E fuel x => eq_refl.
Definition key_agrees_sound_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.key_agrees_sound_stmt L R K =
  (forall (a : AI0c.AI0c.kA K) (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
     (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_key_agrees K a key = true ->
   AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.KeyHolds L R K key c)
  := fun L R K => eq_refl.
Definition kpass_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K),
  @AI0c.AI0c.kpass L R K cfg B f =
  (match AI0c.AI0c.k_a0 K cfg f with
   | Some a => AI0c.AI0c.fold L R K (AI0c.AI0c.k_fuel K) B [([], a)] []
   | None => AI0c.AI0c.POutside AI0c.AI0c.WPreamble
   end)
  := fun L R K cfg B f => eq_refl.
Definition lev_coherent_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
  @AI0c.AI0c.lev_coherent_stmt L R =
  (forall (x : PS.Values.io) (c c1 : AI0c.AI0c.conf R),
   AI0c.AI0c.Reach R (AI0c.AI0c.start R x) c ->
   AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1)
  := fun L R => eq_refl.
Definition locate_eq :
  @AI0c.AI0c.locate =
  (fix locate (p t : list Z) (line col : Z) (pre : list Z) {struct t} :
       option (Z * Z * list Z * list Z) :=
     if AI0c.AI0c.is_prefix p t
     then Some (line, col, pre, skipn (length p) t)
     else
      match t with
      | [] => None
      | b :: t' =>
          if (b =? 13)%Z
          then
           match t' with
           | [] => None
           | b2 :: t'' =>
               if (b2 =? 10)%Z
               then locate p t'' (line + 1)%Z 0%Z []
               else locate p t' (line + 1)%Z 0%Z []
           end
          else
           if (b =? 10)%Z
           then locate p t' (line + 1)%Z 0%Z []
           else locate p t' line (col + 1)%Z (b :: pre)
      end)
  := eq_refl.
Definition lookup_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (sk : AI0c.AI0c.kSK K) (a : AI0c.AI0c.kA K),
  @AI0c.AI0c.lookup L R K sk a =
  (match
     find
       (fun
          e : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K) *
              AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K) =>
        (AI0c.AI0c.k_sk_eqb K (AI0c.AI0c.key_kind (fst e)) sk &&
         AI0c.AI0c.k_key_agrees K a (fst e))%bool) (AI0c.AI0c.k_cache K)
   with
   | Some e => Some (snd e)
   | None => None
   end)
  := fun L R K sk a => eq_refl.
Definition loop_rel_agrees_stmt_eq :
  @AI0c.AI0c.loop_rel_agrees_stmt =
  (forall (Fx : Type) (p : Fx -> AI0c.AI0c.PassRes Fx) (f0 : Fx),
   (forall f : Fx, AI0c.AI0c.StatesTriple (p f)) ->
   (AI0c.AI0c.protocol_loop p f0 = AI0c.AI0c.KReady <->
    (exists e : option AI0c.AI0c.ErrInfo,
       AI0c.AI0c.LoopRel (AI0c.AI0c.rel_of p) 0 f0 AI0c.AI0c.VCompiles e)) /\
   (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
    AI0c.AI0c.protocol_loop p f0 = AI0c.AI0c.KNotReady rc pdf err <->
    AI0c.AI0c.LoopRel (AI0c.AI0c.rel_of p) 0 f0 (AI0c.AI0c.VFails rc pdf) err))
  := eq_refl.
Definition lv_shape_eq : forall lv : AI0c.AI0c.LevelView,
  @AI0c.AI0c.lv_shape lv =
  (match lv with
   | AI0c.AI0c.LvTerminal => AI0c.AI0c.ShTerminal
   | AI0c.AI0c.LvFile _wc1 _wc2 _wc3 _wc4 => AI0c.AI0c.ShFile
   | AI0c.AI0c.LvToks ty _wc5 _wc6 => AI0c.AI0c.ShToks ty
   end)
  := fun lv => eq_refl.
Definition max_passes_eq :
  @AI0c.AI0c.max_passes =
  (3)
  := eq_refl.
Definition nat_list_eqb_eq :
  @AI0c.AI0c.nat_list_eqb =
  (fix nat_list_eqb (xs ys : list nat) {struct xs} : bool :=
     match xs with
     | [] => match ys with
             | [] => true
             | _wc1 :: _wc2 => false
             end
     | x :: xs' =>
         match ys with
         | [] => false
         | y :: ys' => ((x =? y) && nat_list_eqb xs' ys')%bool
         end
     end)
  := eq_refl.
Definition obs_agree_eq : forall (l : AI0c.AI0c.obsloc) (s1 s2 : PS.Values.state),
  @AI0c.AI0c.obs_agree l s1 s2 =
  (match l with
   | AI0c.AI0c.OCell b o => PS.Values.cell_at s1 b o = PS.Values.cell_at s2 b o
   | AI0c.AI0c.OHp => PS.Values.hp s1 = PS.Values.hp s2
   | AI0c.AI0c.OFp => PS.Values.fp s1 = PS.Values.fp s2
   | AI0c.AI0c.OFsp => PS.Values.fsp s1 = PS.Values.fsp s2
   | AI0c.AI0c.OBsize b =>
       PS.Values.bsize (PS.Values.hget s1 b) = PS.Values.bsize (PS.Values.hget s2 b)
   | AI0c.AI0c.OIo f => AI0c.AI0c.io_agree f (PS.Values.st_io s1) (PS.Values.st_io s2)
   end)
  := fun l s1 s2 => eq_refl.
Definition other_begin_eq :
  @AI0c.AI0c.other_begin =
  (fix other_begin (t : list Z) : bool :=
     match t with
     | [] => false
     | _wc1 :: t' =>
         (AI0c.AI0c.is_prefix AI0c.AI0c.begin_cs t &&
          match skipn (length AI0c.AI0c.begin_cs) t with
          | [] => false
          | b :: u =>
              (AI0c.AI0c.is_blank b || (b =? 37)%Z) &&
              AI0c.AI0c.seps_then_document (b =? 37)%Z u
          end || other_begin t')%bool
     end)
  := eq_refl.
Definition out_of_fuel_eq : forall r : PS.Interp.eres,
  @AI0c.AI0c.out_of_fuel r =
  (match r with
   | PS.Interp.EOk _wc1 _wc2 => false
   | PS.Interp.EHalt _wc3 _wc4 => false
   | PS.Interp.EStk s _wc5 => AI0c.AI0c.stuck_is_fuel s
   end)
  := fun r => eq_refl.
Definition page_segments_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.page_segments_stmt L R K =
  ((forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (c c' : AI0c.AI0c.conf R),
    AI0c.AI0c.PageStart R c -> AI0c.AI0c.k_segend K B u c c' <-> AI0c.AI0c.PageEnd R c') /\
   (forall (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
    AI0c.AI0c.k_gamma K a c ->
    AI0c.AI0c.PageStart R c -> AI0c.AI0c.k_open K a = [] /\ AI0c.AI0c.k_popped K a = None))
  := fun L R K => eq_refl.
Definition parse_installed_stmt_eq : forall (E : AI0c.AI0c.Engine) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.parse_installed_stmt E W L R K =
  (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
   AI0c.AI0c.k_parse K d = Some (cfg, B) -> AI0c.AI0c.Installed E W (AI0c.AI0c.k_inst K cfg) d)
  := fun E W L R K => eq_refl.
Definition pct_amp_line_eq : forall t : list Z,
  @AI0c.AI0c.pct_amp_line t =
  (AI0c.AI0c.is_prefix [37%Z; 38%Z] (AI0c.AI0c.first_line t))
  := fun t => eq_refl.
Definition popped_exact_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.popped_exact_stmt L R K =
  (forall (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_gamma K a c ->
   (forall d : nat, AI0c.AI0c.k_popped K a = Some d -> AI0c.AI0c.HoleEnd R d c) /\
   (forall d : nat,
    In d (AI0c.AI0c.k_open K a) -> AI0c.AI0c.HoleEnd R d c -> AI0c.AI0c.k_popped K a = Some d))
  := fun L R K => eq_refl.
Definition protocol_functional_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World),
  @AI0c.AI0c.protocol_functional_stmt E O W =
  (forall (d : AI0c.AI0c.Doc) (v1 : AI0c.AI0c.Verdict) (e1 : option AI0c.AI0c.ErrInfo)
     (v2 : AI0c.AI0c.Verdict) (e2 : option AI0c.AI0c.ErrInfo),
   AI0c.AI0c.Protocol E O W d v1 e1 ->
   AI0c.AI0c.Protocol E O W d v2 e2 -> v1 = v2 /\ e1 = e2)
  := fun E O W => eq_refl.
Definition protocol_loop_eq : forall (Fx : Type) (pass : Fx -> AI0c.AI0c.PassRes Fx) (f0 : Fx),
  @AI0c.AI0c.protocol_loop Fx pass f0 =
  (AI0c.AI0c.retry pass AI0c.AI0c.max_passes f0)
  := fun Fx pass f0 => eq_refl.
Definition rel_of_eq : forall (Fx : Type) (p : Fx -> AI0c.AI0c.PassRes Fx) (s : Fx)
         (o : AI0c.AI0c.PassOut Fx),
  @AI0c.AI0c.rel_of Fx p s o =
  (match p s with
   | AI0c.AI0c.POutside _wc1 => False
   | AI0c.AI0c.PEnded rc pdf err s' =>
       match o with
       | AI0c.AI0c.PO rc' pdf' err' s'' =>
           rc = rc' /\ pdf = pdf' /\ err = err' /\ s' = s''
       end
   | AI0c.AI0c.PEndedRc _wc2 _wc3 => False
   | AI0c.AI0c.PEndedAlt _wc4 => False
   end)
  := fun Fx p s o => eq_refl.
Definition retry_eq : forall (Fx : Type) (pass : Fx -> AI0c.AI0c.PassRes Fx) (left : nat)
         (f : Fx),
  @AI0c.AI0c.retry Fx pass left f =
  (AI0c.AI0c.dec_kverdict (AI0c.AI0c.loop_dec pass left f))
  := fun Fx pass left f => eq_refl.
Definition segend_boundary_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.segend_boundary_stmt L R K =
  (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (c c' : AI0c.AI0c.conf R),
   AI0c.AI0c.k_segend K B u c c' -> AI0c.AI0c.AtBoundary L R c')
  := fun L R K => eq_refl.
Definition select_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.select L R K =
  (fix select
     (a : AI0c.AI0c.kA K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
     (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) {struct cs} :
       AI0c.AI0c.Sel (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) :=
     match cs with
     | [] => AI0c.AI0c.SelNone (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
     | (g, r) :: cs' =>
         match AI0c.AI0c.k_geval K g a u with
         | Some true => AI0c.AI0c.SelOk (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) r
         | Some false => select a u cs'
         | None => AI0c.AI0c.SelUndecided (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         end
     end)
  := fun L R K => eq_refl.
Definition seps_then_document_eq :
  @AI0c.AI0c.seps_then_document =
  (fix seps_then_document (inc : bool) (t : list Z) {struct t} : bool :=
     match t with
     | [] => false
     | b :: t' =>
         if inc
         then seps_then_document (negb ((b =? 10)%Z || (b =? 13)%Z)) t'
         else
          if AI0c.AI0c.is_prefix AI0c.AI0c.env_document t
          then true
          else
           if AI0c.AI0c.is_blank b
           then seps_then_document false t'
           else if (b =? 37)%Z then seps_then_document true t' else false
     end)
  := eq_refl.
Definition stuck_is_fuel_eq :
  @AI0c.AI0c.stuck_is_fuel =
  (fix stuck_is_fuel (s : PS.Values.stuck) : bool :=
     match s with
     | PS.Values.StOverflow => false
     | PS.Values.StDivZero => false
     | PS.Values.StConv _wc1 => false
     | PS.Values.StUninit => false
     | PS.Values.StBounds _wc2 => false
     | PS.Values.StType _wc3 => false
     | PS.Values.StExternal _wc4 => false
     | PS.Values.StFuel => true
     | PS.Values.StGoto _wc5 => false
     | PS.Values.StCharSign => false
     | PS.Values.StNaNBits => false
     | PS.Values.StOther _wc6 => false
     | PS.Values.StIn _wc7 s' => stuck_is_fuel s'
     end)
  := eq_refl.
Definition tt_backed_up_eq :
  @AI0c.AI0c.tt_backed_up =
  (3%Z)
  := eq_refl.
Definition tt_parameter_eq :
  @AI0c.AI0c.tt_parameter =
  (0%Z)
  := eq_refl.
Definition usepackage_hyperref_eq :
  @AI0c.AI0c.usepackage_hyperref =
  ([92%Z; 117%Z; 115%Z; 101%Z; 112%Z; 97%Z; 99%Z; 107%Z; 97%Z; 103%Z; 101%Z;
    123%Z; 104%Z; 121%Z; 112%Z; 101%Z; 114%Z; 114%Z; 101%Z; 102%Z; 125%Z])
  := eq_refl.
Definition verdict_of_eq : forall (rc : Z) (pdf : bool),
  @AI0c.AI0c.verdict_of rc pdf =
  (if ((rc =? 0)%Z && pdf)%bool then AI0c.AI0c.VCompiles else AI0c.AI0c.VFails rc pdf)
  := fun rc pdf => eq_refl.
Definition warning_issued_eq :
  @AI0c.AI0c.warning_issued =
  (1%Z)
  := eq_refl.
Definition world_clears_stmt_eq : forall W : AI0c.AI0c.World,
  @AI0c.AI0c.world_clears_stmt W =
  (forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
   PS.Values.io_fs (AI0c.AI0c.pass_io W d fs) = AI0c.AI0c.w_clear W d fs)
  := fun W => eq_refl.
Definition Holes_CN_eq :
  @AI0c.Holes.CN =
  (AI0c.AI0c.LvToks 5 32 [])
  := eq_refl.
Definition Holes_EOFL_eq :
  @AI0c.Holes.EOFL =
  (AI0c.AI0c.LvToks AI0c.Holes.tt_every_eof 40 [])
  := eq_refl.
Definition Holes_F_eq :
  @AI0c.Holes.F =
  (AI0c.AI0c.LvFile 1 1 0 0)
  := eq_refl.
Definition Holes_G2_eq :
  @AI0c.Holes.G2 =
  (AI0c.AI0c.LvFile 2 1 0 0)
  := eq_refl.
Definition Holes_K_dodge_eq :
  @AI0c.Holes.K_dodge =
  (AI0c.Holes.Ktr AI0c.Holes.tr_dodge (fun x : nat => x = 10))
  := eq_refl.
Definition Holes_K_emph_eq :
  @AI0c.Holes.K_emph =
  (AI0c.Holes.Ktr AI0c.Holes.tr_emph (fun x : nat => x = 21))
  := eq_refl.
Definition Holes_K_eof_eq :
  @AI0c.Holes.K_eof =
  (AI0c.Holes.Ktr AI0c.Holes.tr_eof (fun x : nat => x = 6))
  := eq_refl.
Definition Holes_K_foo_eq :
  @AI0c.Holes.K_foo =
  (AI0c.Holes.Ktr AI0c.Holes.tr_foo (fun x : nat => x = 9))
  := eq_refl.
Definition Holes_K_page_eq :
  @AI0c.Holes.K_page =
  (AI0c.Holes.Ktr AI0c.Holes.tr_page (fun x : nat => x = 28))
  := eq_refl.
Definition Holes_K_pb_eq :
  @AI0c.Holes.K_pb =
  (AI0c.Holes.Ktr AI0c.Holes.tr_pb (fun x : nat => x = 4))
  := eq_refl.
Definition Holes_K_s_eq : forall arg : AI0c.AI0c.Arg,
  @AI0c.Holes.K_s arg =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := unit;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := fun _wc1 : AI0c.AI0c.Doc => None;
     AI0c.AI0c.k_init_files := fun _wc2 : unit => tt;
     AI0c.AI0c.k_a0 := fun _wc3 _wc4 : unit => None;
     AI0c.AI0c.k_apply := fun _wc5 w : nat => w;
     AI0c.AI0c.k_files := fun _wc6 : nat => tt;
     AI0c.AI0c.k_cut := fun (_wc7 : unit) (_wc8 : nat) => AI0c.AI0c.CutStuck;
     AI0c.AI0c.k_cache := [];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : nat) (_wc10 : AI0c.AI0c.Key unit unit) => false;
     AI0c.AI0c.k_sk_eqb := fun _wc11 _wc12 : unit => true;
     AI0c.AI0c.k_geval := fun (_wc13 : unit) (_wc14 : nat) (_wc15 : AI0c.AI0c.Seg unit) => None;
     AI0c.AI0c.k_cap_ok := fun (_wc16 : nat) (_wc17 : AI0c.AI0c.Delta) => true;
     AI0c.AI0c.k_depth := fun _wc18 : nat => 0;
     AI0c.AI0c.k_open := fun _wc19 : nat => [];
     AI0c.AI0c.k_popped := fun _wc20 : nat => None;
     AI0c.AI0c.k_copies := fun _wc21 : nat => [];
     AI0c.AI0c.k_fuel := 0;
     AI0c.AI0c.k_gamma := fun (a : nat) (c : AI0c.AI0c.conf (AI0c.Holes.Rtr AI0c.Holes.tr_s)) => a = c;
     AI0c.AI0c.k_gamma_files := fun (_wc22 : unit) (_wc23 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.obsloc) (_wc26 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc27 : unit) (_wc28 : AI0c.AI0c.conf (AI0c.Holes.Rtr AI0c.Holes.tr_s)) (_wc29 : AI0c.AI0c.Seg unit)
       => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc30 : unit) (u : AI0c.AI0c.Seg unit) (c : AI0c.AI0c.conf (AI0c.Holes.Rtr AI0c.Holes.tr_s))
       => u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [arg] |} /\ c = 1;
     AI0c.AI0c.k_segend :=
       fun (_wc31 : unit) (_wc32 : AI0c.AI0c.Seg unit)
         (_wc33 c' : AI0c.AI0c.conf (AI0c.Holes.Rtr AI0c.Holes.tr_s)) => c' = 8;
     AI0c.AI0c.k_body_start :=
       fun (_wc34 _wc35 : unit) (_wc36 : AI0c.AI0c.conf (AI0c.Holes.Rtr AI0c.Holes.tr_s)) => False;
     AI0c.AI0c.k_inst :=
       fun _wc37 : unit =>
       {|
         AI0c.AI0c.inst_rev := [];
         AI0c.AI0c.inst_char_signed := true;
         AI0c.AI0c.inst_tree := [];
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr :=
       fun (_wc38 : AI0c.AI0c.conf (AI0c.Holes.Rtr AI0c.Holes.tr_s)) (_wc39 : unit) => None
   |})
  := fun arg => eq_refl.
Definition Holes_Ktr_eq : forall (tr : list AI0c.Holes.TC) (ends : nat -> Prop),
  @AI0c.Holes.Ktr tr ends =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := unit;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := fun _wc1 : AI0c.AI0c.Doc => None;
     AI0c.AI0c.k_init_files := fun _wc2 : unit => tt;
     AI0c.AI0c.k_a0 := fun _wc3 _wc4 : unit => None;
     AI0c.AI0c.k_apply := fun _wc5 w : nat => w;
     AI0c.AI0c.k_files := fun _wc6 : nat => tt;
     AI0c.AI0c.k_cut := fun (_wc7 : unit) (_wc8 : nat) => AI0c.AI0c.CutStuck;
     AI0c.AI0c.k_cache := [];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : nat) (_wc10 : AI0c.AI0c.Key unit unit) => false;
     AI0c.AI0c.k_sk_eqb := fun _wc11 _wc12 : unit => true;
     AI0c.AI0c.k_geval := fun (_wc13 : unit) (_wc14 : nat) (_wc15 : AI0c.AI0c.Seg unit) => None;
     AI0c.AI0c.k_cap_ok := fun (_wc16 : nat) (_wc17 : AI0c.AI0c.Delta) => true;
     AI0c.AI0c.k_depth := fun _wc18 : nat => 0;
     AI0c.AI0c.k_open := fun _wc19 : nat => [];
     AI0c.AI0c.k_popped := fun _wc20 : nat => None;
     AI0c.AI0c.k_copies := fun _wc21 : nat => [];
     AI0c.AI0c.k_fuel := 0;
     AI0c.AI0c.k_gamma := fun (a : nat) (c : AI0c.AI0c.conf (AI0c.Holes.Rtr tr)) => a = c;
     AI0c.AI0c.k_gamma_files := fun (_wc22 : unit) (_wc23 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.obsloc) (_wc26 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc27 : unit) (_wc28 : AI0c.AI0c.conf (AI0c.Holes.Rtr tr)) (_wc29 : AI0c.AI0c.Seg unit) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc30 : unit) (_wc31 : AI0c.AI0c.Seg unit) (_wc32 : AI0c.AI0c.conf (AI0c.Holes.Rtr tr)) => True;
     AI0c.AI0c.k_segend :=
       fun (_wc33 : unit) (_wc34 : AI0c.AI0c.Seg unit) (_wc35 c' : AI0c.AI0c.conf (AI0c.Holes.Rtr tr)) =>
       ends c';
     AI0c.AI0c.k_body_start := fun (_wc36 _wc37 : unit) (_wc38 : AI0c.AI0c.conf (AI0c.Holes.Rtr tr)) => False;
     AI0c.AI0c.k_inst :=
       fun _wc39 : unit =>
       {|
         AI0c.AI0c.inst_rev := [];
         AI0c.AI0c.inst_char_signed := true;
         AI0c.AI0c.inst_tree := [];
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc40 : AI0c.AI0c.conf (AI0c.Holes.Rtr tr)) (_wc41 : unit) => None
   |})
  := fun tr ends => eq_refl.
Definition Holes_Ltr_eq : forall tr : list AI0c.Holes.TC,
  @AI0c.Holes.Ltr tr =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some (AI0c.Holes.tc_stack (AI0c.Holes.at_ tr (Z.to_nat (PS.Values.fsp st))));
     AI0c.AI0c.l_tok := AI0c.Holes.ltok;
     AI0c.AI0c.l_toklist := AI0c.Holes.ltoklist;
     AI0c.AI0c.l_cat := fun (_wc1 : PS.Values.state) (_wc2 : Z) => Some 0%Z;
     AI0c.AI0c.l_endlinechar := fun _wc3 : PS.Values.state => Some 13%Z;
     AI0c.AI0c.l_history := fun _wc4 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := fun tr => eq_refl.
Definition Holes_M_eq :
  @AI0c.Holes.M =
  (AI0c.AI0c.LvToks 5 30 [])
  := eq_refl.
Definition Holes_P10_eq :
  @AI0c.Holes.P10 =
  (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 10 [7%Z])
  := eq_refl.
Definition Holes_P11_eq :
  @AI0c.Holes.P11 =
  (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 11 [7%Z])
  := eq_refl.
Definition Holes_P12_eq :
  @AI0c.Holes.P12 =
  (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 12 [8%Z])
  := eq_refl.
Definition Holes_P13_eq :
  @AI0c.Holes.P13 =
  (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 13 [7%Z])
  := eq_refl.
Definition Holes_Rtr_eq : forall tr : list AI0c.Holes.TC,
  @AI0c.Holes.Rtr tr =
  ({|
     AI0c.AI0c.conf := nat;
     AI0c.AI0c.store := AI0c.Holes.st_at;
     AI0c.AI0c.start := fun _wc1 : PS.Values.io => 0;
     AI0c.AI0c.step :=
       fun n : nat =>
       if S n <? length tr
       then AI0c.AI0c.SNext (S n)
       else AI0c.AI0c.SHalted 0 (AI0c.Holes.st_at n);
     AI0c.AI0c.dispatch := fun _wc2 : nat => None;
     AI0c.AI0c.lev := fun n : nat => AI0c.Holes.tc_lev (AI0c.Holes.at_ tr n);
     AI0c.AI0c.scan := fun n : nat => AI0c.Holes.tc_scan (AI0c.Holes.at_ tr n);
     AI0c.AI0c.pb := fun n : nat => AI0c.Holes.tc_pb (AI0c.Holes.at_ tr n);
     AI0c.AI0c.dret := fun _wc3 : nat => None;
     AI0c.AI0c.dcall := fun _wc4 : nat => None;
     AI0c.AI0c.dout := fun (_wc5 : AI0c.AI0c.Legality) (_wc6 : nat) (_wc7 : AI0c.AI0c.DOut nat) => False;
     AI0c.AI0c.dstuck := fun (_wc8 : AI0c.AI0c.Legality) (_wc9 : nat) => False
   |})
  := fun tr => eq_refl.
Definition Holes_T_eq :
  @AI0c.Holes.T =
  (AI0c.AI0c.LvTerminal)
  := eq_refl.
Definition Holes_X_eq :
  @AI0c.Holes.X =
  (AI0c.AI0c.LvToks 5 31 [])
  := eq_refl.
Definition Holes_arg_x_eq : forall s : option nat,
  @AI0c.Holes.arg_x s =
  ({|
     AI0c.AI0c.arg_toks := [AI0c.AI0c.KChar 11 120];
     AI0c.AI0c.arg_env := AI0c.Holes.env0;
     AI0c.AI0c.arg_scan := s
   |})
  := fun s => eq_refl.
Definition Holes_arg_xw_eq : forall s : option nat,
  @AI0c.Holes.arg_xw s =
  ({|
     AI0c.AI0c.arg_toks := [AI0c.AI0c.KChar 11 120];
     AI0c.AI0c.arg_env := AI0c.Holes.env_wrong;
     AI0c.AI0c.arg_scan := s
   |})
  := fun s => eq_refl.
Definition Holes_arg_y_eq : forall s : option nat,
  @AI0c.Holes.arg_y s =
  ({|
     AI0c.AI0c.arg_toks := [AI0c.AI0c.KChar 11 121];
     AI0c.AI0c.arg_env := AI0c.Holes.env0;
     AI0c.AI0c.arg_scan := s
   |})
  := fun s => eq_refl.
Definition Holes_at__eq : forall (tr : list AI0c.Holes.TC) (n : nat),
  @AI0c.Holes.at_ tr n =
  (nth n tr AI0c.Holes.tc0)
  := fun tr n => eq_refl.
Definition Holes_end_dodge_eq :
  @AI0c.Holes.end_dodge =
  (AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_dodge) (AI0c.Holes.Rtr AI0c.Holes.tr_dodge) AI0c.Holes.K_dodge
     [] tt AI0c.Holes.u_dodge 0)
  := eq_refl.
Definition Holes_end_emph_eq :
  @AI0c.Holes.end_emph =
  (AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_emph) (AI0c.Holes.Rtr AI0c.Holes.tr_emph) AI0c.Holes.K_emph []
     tt AI0c.Holes.u_emph 1)
  := eq_refl.
Definition Holes_end_eof_eq :
  @AI0c.Holes.end_eof =
  (AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_eof) (AI0c.Holes.Rtr AI0c.Holes.tr_eof) AI0c.Holes.K_eof [] tt
     AI0c.Holes.u_eof 0)
  := eq_refl.
Definition Holes_end_page_eq : forall (u : AI0c.AI0c.Seg unit) (c : nat),
  @AI0c.Holes.end_page u c =
  (AI0c.AI0c.SegEnd (AI0c.Holes.Ltr AI0c.Holes.tr_page) (AI0c.Holes.Rtr AI0c.Holes.tr_page) AI0c.Holes.K_page []
     tt u c)
  := fun u c => eq_refl.
Definition Holes_env0_eq :
  @AI0c.Holes.env0 =
  ({| AI0c.AI0c.te_cat := repeat 0%Z 256; AI0c.AI0c.te_endlinechar := 13 |})
  := eq_refl.
Definition Holes_env_wrong_eq :
  @AI0c.Holes.env_wrong =
  ({| AI0c.AI0c.te_cat := repeat 12%Z 256; AI0c.AI0c.te_endlinechar := 99 |})
  := eq_refl.
Definition Holes_ev_eq : forall (s : list AI0c.AI0c.LevelView) (e : option AI0c.AI0c.LevelEvent),
  @AI0c.Holes.ev s e =
  ({|
     AI0c.Holes.tc_stack := s;
     AI0c.Holes.tc_lev := e;
     AI0c.Holes.tc_scan := None;
     AI0c.Holes.tc_pb := None
   |})
  := fun s e => eq_refl.
Definition Holes_io0_eq :
  @AI0c.Holes.io0 =
  ({|
     PS.Values.io_out := [];
     PS.Values.io_stdin := [];
     PS.Values.io_argv := [];
     PS.Values.io_char_signed := true;
     PS.Values.io_files := [];
     PS.Values.io_next_handle := 0;
     PS.Values.io_fs := [];
     PS.Values.io_env := [];
     PS.Values.io_kpse := [];
     PS.Values.io_kpsefind := [];
     PS.Values.io_in := [];
     PS.Values.io_gz := [];
     PS.Values.io_clock := [];
     PS.Values.io_cstate := []
   |})
  := eq_refl.
Definition Holes_ltok_eq : forall (_wc1 : PS.Values.state) (t : Z),
  @AI0c.Holes.ltok _wc1 t =
  (if (t =? 7)%Z
   then Some (AI0c.AI0c.KChar 11 120)
   else if (t =? 8)%Z then Some (AI0c.AI0c.KChar 11 121) else None)
  := fun _wc1 t => eq_refl.
Definition Holes_ltoklist_eq : forall (_wc1 : PS.Values.state) (p : Z),
  @AI0c.Holes.ltoklist _wc1 p =
  (if ((p =? 10)%Z || (p =? 11)%Z || (p =? 13)%Z)%bool
   then Some [7%Z]
   else if (p =? 12)%Z then Some [8%Z] else None)
  := fun _wc1 p => eq_refl.
Definition Holes_pbe_eq : forall (s : list AI0c.AI0c.LevelView) (b : bool),
  @AI0c.Holes.pbe s b =
  ({|
     AI0c.Holes.tc_stack := s;
     AI0c.Holes.tc_lev := None;
     AI0c.Holes.tc_scan := None;
     AI0c.Holes.tc_pb := Some b
   |})
  := fun s b => eq_refl.
Definition Holes_st_at_eq : forall n : nat,
  @AI0c.Holes.st_at n =
  ({|
     PS.Values.heap := PArray.make 1 PS.Values.empty_block;
     PS.Values.hp := 0;
     PS.Values.fp := 0;
     PS.Values.fsp := Z.of_nat n;
     PS.Values.st_io := AI0c.Holes.io0
   |})
  := fun n => eq_refl.
Definition Holes_tc0_eq :
  @AI0c.Holes.tc0 =
  ({|
     AI0c.Holes.tc_stack := [];
     AI0c.Holes.tc_lev := None;
     AI0c.Holes.tc_scan := None;
     AI0c.Holes.tc_pb := None
   |})
  := eq_refl.
Definition Holes_tok_x_eq :
  @AI0c.Holes.tok_x =
  ([AI0c.AI0c.KChar 11 120])
  := eq_refl.
Definition Holes_tr_dodge_eq :
  @AI0c.Holes.tr_dodge =
  ([AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.M 2));
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (11%Z, [7%Z], true);
      AI0c.Holes.tc_pb := None
    |}; AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.X 2));
    AI0c.Holes.ev [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P11 3));
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P11 3));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.X 2));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None])
  := eq_refl.
Definition Holes_tr_emph_eq :
  @AI0c.Holes.tr_emph =
  ([AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (11%Z, [7%Z], false);
      AI0c.Holes.tc_pb := None
    |};
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.X 3));
    AI0c.Holes.ev [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P11 4));
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P11 4));
    AI0c.Holes.ev [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P11 4));
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (13%Z, [7%Z], false);
      AI0c.Holes.tc_pb := None
    |};
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P11 4));
    AI0c.Holes.ev [AI0c.Holes.CN; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.CN 4));
    AI0c.Holes.ev [AI0c.Holes.P13; AI0c.Holes.CN; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P13 5));
    AI0c.Holes.ev [AI0c.Holes.CN; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPop AI0c.Holes.P13 5));
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.CN 4));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.X 3));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None])
  := eq_refl.
Definition Holes_tr_eof_eq :
  @AI0c.Holes.tr_eof =
  ([AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.Holes.G2; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.G2 2));
    AI0c.Holes.ev [AI0c.Holes.EOFL; AI0c.Holes.G2; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.EOFL 3));
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.EOFL; AI0c.Holes.G2; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (11%Z, [7%Z], true);
      AI0c.Holes.tc_pb := None
    |}; AI0c.Holes.ev [AI0c.Holes.G2; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.EOFL 3));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.G2 2));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None])
  := eq_refl.
Definition Holes_tr_foo_eq :
  @AI0c.Holes.tr_foo =
  ([AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None;
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (10%Z, [7%Z], true);
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (12%Z, [8%Z], true);
      AI0c.Holes.tc_pb := None
    |}; AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.P12; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P12 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P12 3));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None])
  := eq_refl.
Definition Holes_tr_page_eq :
  @AI0c.Holes.tr_page =
  ([AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None;
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (10%Z, [7%Z], true);
      AI0c.Holes.tc_pb := None
    |}; AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    AI0c.Holes.pbe [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] true;
    AI0c.Holes.pbe [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] false;
    AI0c.Holes.pbe [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] true;
    AI0c.Holes.pbe [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] false;
    AI0c.Holes.pbe [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] true;
    AI0c.Holes.pbe [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] false;
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (11%Z, [7%Z], false);
      AI0c.Holes.tc_pb := None
    |};
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.X 3));
    AI0c.Holes.ev [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P11 4));
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P11 4));
    AI0c.Holes.ev [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P11 4));
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (13%Z, [7%Z], false);
      AI0c.Holes.tc_pb := None
    |};
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P11 4));
    AI0c.Holes.ev [AI0c.Holes.CN; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.CN 4));
    AI0c.Holes.ev [AI0c.Holes.P13; AI0c.Holes.CN; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P13 5));
    AI0c.Holes.ev [AI0c.Holes.CN; AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPop AI0c.Holes.P13 5));
    AI0c.Holes.ev [AI0c.Holes.X; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.CN 4));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.X 3));
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T]
      (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.M; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 3));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.M 2));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None])
  := eq_refl.
Definition Holes_tr_pb_eq :
  @AI0c.Holes.tr_pb =
  ([AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] None; AI0c.Holes.pbe [AI0c.Holes.F; AI0c.Holes.T] true;
    AI0c.Holes.ev [AI0c.Holes.P10; AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush AI0c.Holes.P10 2));
    AI0c.Holes.ev [AI0c.Holes.F; AI0c.Holes.T] (Some (AI0c.AI0c.EvPop AI0c.Holes.P10 2));
    AI0c.Holes.pbe [AI0c.Holes.F; AI0c.Holes.T] false])
  := eq_refl.
Definition Holes_tr_s_eq :
  @AI0c.Holes.tr_s =
  ([{|
      AI0c.Holes.tc_stack := [AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := Some (AI0c.AI0c.EvPush AI0c.Holes.F 1);
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (11%Z, [7%Z], true);
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := Some (AI0c.AI0c.EvPush AI0c.Holes.X 2);
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := Some (AI0c.AI0c.EvPush AI0c.Holes.P11 3);
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.P11; AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := Some (13%Z, [7%Z], false);
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.X; AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := Some (AI0c.AI0c.EvPop AI0c.Holes.P11 3);
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := Some (AI0c.AI0c.EvPop AI0c.Holes.X 2);
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |};
    {|
      AI0c.Holes.tc_stack := [AI0c.Holes.F; AI0c.Holes.T];
      AI0c.Holes.tc_lev := None;
      AI0c.Holes.tc_scan := None;
      AI0c.Holes.tc_pb := None
    |}])
  := eq_refl.
Definition Holes_tr_window_eq :
  @AI0c.Holes.tr_window =
  ([AI0c.Holes.ev [AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.Holes.T; AI0c.Holes.T] (Some (AI0c.AI0c.EvPush (AI0c.AI0c.LvFile 0 0 0 0) 1));
    AI0c.Holes.ev [AI0c.AI0c.LvFile 0 0 0 0; AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.AI0c.LvFile 42 1 0 0; AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.Holes.T; AI0c.Holes.T] None;
    AI0c.Holes.ev [AI0c.AI0c.LvFile 42 1 0 0; AI0c.Holes.T] None])
  := eq_refl.
Definition Holes_tt_every_eof_eq :
  @AI0c.Holes.tt_every_eof =
  (19%Z)
  := eq_refl.
Definition Holes_u_dodge_eq :
  @AI0c.Holes.u_dodge =
  ({| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [AI0c.Holes.arg_x None] |})
  := eq_refl.
Definition Holes_u_emph_eq :
  @AI0c.Holes.u_emph =
  ({| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [AI0c.Holes.arg_x None] |})
  := eq_refl.
Definition Holes_u_eof_eq :
  @AI0c.Holes.u_eof =
  ({| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [AI0c.Holes.arg_x None] |})
  := eq_refl.
Definition Holes_u_foo_eq :
  @AI0c.Holes.u_foo =
  ({|
     AI0c.AI0c.sg_kind := tt;
     AI0c.AI0c.sg_args := [AI0c.Holes.arg_x (Some 0); AI0c.Holes.arg_y (Some 1)]
   |})
  := eq_refl.
Definition Holes_u_page_after_eq :
  @AI0c.Holes.u_page_after =
  ({| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [AI0c.Holes.arg_x None] |})
  := eq_refl.
Definition Holes_u_page_before_eq :
  @AI0c.Holes.u_page_before =
  ({| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [AI0c.Holes.arg_x (Some 0)] |})
  := eq_refl.
Definition Holes_u_pb_eq :
  @AI0c.Holes.u_pb =
  ({| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [AI0c.Holes.arg_x None] |})
  := eq_refl.
Definition LoopTable_agrees_eq : forall (v : AI0c.AI0c.KVerdict) (e : AI0c.LoopTable.Expect),
  @AI0c.LoopTable.agrees v e =
  (match v with
   | AI0c.AI0c.KReady =>
       match e with
       | AI0c.LoopTable.EReady => true
       | AI0c.LoopTable.ENot _wc1 _wc2 _wc3 => false
       | AI0c.LoopTable.EOut => false
       end
   | AI0c.AI0c.KNotReady rc pdf (Some {| AI0c.AI0c.er_msg := [] |}) => false
   | AI0c.AI0c.KNotReady rc pdf
     (Some
      {| AI0c.AI0c.er_msg := [t]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := Some _wc4 |}) =>
       false
   | AI0c.AI0c.KNotReady rc pdf
     (Some {| AI0c.AI0c.er_msg := [t]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := None |}) =>
       match e with
       | AI0c.LoopTable.EReady => false
       | AI0c.LoopTable.ENot rc' pdf' t' =>
           ((rc =? rc')%Z && Bool.eqb pdf pdf' && (t =? t')%Z)%bool
       | AI0c.LoopTable.EOut => false
       end
   | AI0c.AI0c.KNotReady rc pdf
     (Some {| AI0c.AI0c.er_msg := [t]; AI0c.AI0c.er_context := _wc5 :: _wc6 |}) => false
   | AI0c.AI0c.KNotReady rc pdf (Some {| AI0c.AI0c.er_msg := t :: _wc7 :: _wc8 |}) => false
   | AI0c.AI0c.KNotReady rc pdf None => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WFuel => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WCut => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WNoEnd => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WHole => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WNoSummary => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WTooManyCases => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WNoCase => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WUndecided =>
       match e with
       | AI0c.LoopTable.EReady => false
       | AI0c.LoopTable.ENot _wc9 _wc10 _wc11 => false
       | AI0c.LoopTable.EOut => true
       end
   | AI0c.AI0c.KOutside AI0c.AI0c.WCapacity => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WPreamble => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WParse => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WUngraded => false
   | AI0c.AI0c.KOutside AI0c.AI0c.WAlternatives => false
   end)
  := fun v e => eq_refl.
Definition LoopTable_loop_table_eq :
  @AI0c.LoopTable.loop_table =
  ([([(true, true)], AI0c.LoopTable.EOut); ([(true, false)], AI0c.LoopTable.EOut);
    ([(false, true)], AI0c.LoopTable.EOut); ([(false, false)], AI0c.LoopTable.EOut);
    ([(true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, false)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (false, true)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, false)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (true, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, false)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (false, true)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, false)], AI0c.LoopTable.ENot 2 false 1);
    ([(false, true); (true, true)], AI0c.LoopTable.EOut);
    ([(false, true); (true, false)], AI0c.LoopTable.EOut);
    ([(false, true); (false, true)], AI0c.LoopTable.EOut);
    ([(false, true); (false, false)], AI0c.LoopTable.EOut);
    ([(false, false); (true, true)], AI0c.LoopTable.EOut);
    ([(false, false); (true, false)], AI0c.LoopTable.EOut);
    ([(false, false); (false, true)], AI0c.LoopTable.EOut);
    ([(false, false); (false, false)], AI0c.LoopTable.EOut);
    ([(true, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, false); (true, true)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, false)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, true)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, false)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (false, true); (true, true)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, false)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, true)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, false)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, false); (true, true)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, false)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, true)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, false)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, false)], AI0c.LoopTable.EReady);
    ([(true, false); (true, false); (true, true)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, false)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, true)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, false)], AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (false, true); (true, true)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, false)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, true)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, false)], AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, false); (true, true)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, false)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, true)], AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, false)], AI0c.LoopTable.ENot 2 false 1);
    ([(false, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (true, true); (true, false)], AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, true); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, true); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, false); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (true, false); (true, false)], AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, false); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, false); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, true); (true, true)], AI0c.LoopTable.EOut);
    ([(false, true); (false, true); (true, false)], AI0c.LoopTable.EOut);
    ([(false, true); (false, true); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, true); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, false); (true, true)], AI0c.LoopTable.EOut);
    ([(false, true); (false, false); (true, false)], AI0c.LoopTable.EOut);
    ([(false, true); (false, false); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, false); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, false); (true, true); (true, false)], AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, true); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, true); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, false); (true, true)], AI0c.LoopTable.EReady);
    ([(false, false); (true, false); (true, false)], AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, false); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, false); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, true); (true, true)], AI0c.LoopTable.EOut);
    ([(false, false); (false, true); (true, false)], AI0c.LoopTable.EOut);
    ([(false, false); (false, true); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, true); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, false); (true, true)], AI0c.LoopTable.EOut);
    ([(false, false); (false, false); (true, false)], AI0c.LoopTable.EOut);
    ([(false, false); (false, false); (false, true)], AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, false); (false, false)], AI0c.LoopTable.ENot 3 false 2);
    ([(true, true); (true, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, true); (false, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, false); (true, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, false); (true, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, false); (false, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (true, false); (false, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, true); (true, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, true); (false, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, true); (false, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, false); (true, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, false); (true, false)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, false); (false, true)], AI0c.LoopTable.EReady);
    ([(true, true); (true, true); (false, false); (false, false)],
     AI0c.LoopTable.EReady);
    ([(true, true); (true, false); (true, true); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, true); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, true); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (true, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, true); (false, true); (true, true); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, true); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, true); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, true); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, false); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, false); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, false); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (true, false); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, true); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, true); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, true); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, true); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, false); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, false); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, false); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, true); (false, false); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, true); (false, false); (true, true); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, true); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, true); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, true); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, false); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, true); (false, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (true, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, true); (false, false)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, false); (true, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, false); (true, false)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, false); (false, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (true, false); (false, false)],
     AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, true); (true, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, true); (true, false)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, true); (false, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, true); (false, false)],
     AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, false); (true, true)], AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, false); (true, false)],
     AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, false); (false, true)],
     AI0c.LoopTable.EReady);
    ([(true, false); (true, true); (false, false); (false, false)],
     AI0c.LoopTable.EReady);
    ([(true, false); (true, false); (true, true); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, true); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, true); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (true, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 1);
    ([(true, false); (false, true); (true, true); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, true); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, true); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, true); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, false); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, false); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, false); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (true, false); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, true); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, true); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, true); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, true); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, false); (true, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, false); (true, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, false); (false, true)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, true); (false, false); (false, false)],
     AI0c.LoopTable.ENot 2 true 1);
    ([(true, false); (false, false); (true, true); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, true); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, true); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, true); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, false); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(true, false); (false, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 2 false 1);
    ([(false, true); (true, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (true, true); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(false, true); (true, true); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(false, true); (true, true); (true, true); (false, false)], AI0c.LoopTable.EReady);
    ([(false, true); (true, true); (true, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, true); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, true); (true, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, true); (true, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, true); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, true); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, true); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, true); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, true); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, true); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, true); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, true); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, false); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (true, false); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(false, true); (true, false); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(false, true); (true, false); (true, true); (false, false)],
     AI0c.LoopTable.EReady);
    ([(false, true); (true, false); (true, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, true); (true, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (true, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (true, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (false, true); (true, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, true); (false, true); (true, true); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, true); (false, true); (true, true); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, true); (false, true); (true, false); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (false, true); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, true); (false, true); (true, false); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, true); (false, true); (true, false); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, true); (false, true); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, true); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, true); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, true); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, true); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, true); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, true); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, true); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, false); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, true); (false, false); (true, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, true); (false, false); (true, true); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, true); (false, false); (true, true); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, true); (false, false); (true, false); (true, true)],
     AI0c.LoopTable.EReady);
    ([(false, true); (false, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, true); (false, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, true); (false, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, true); (false, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, true); (false, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, true); (false, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, false); (true, true); (true, true); (true, false)], AI0c.LoopTable.EReady);
    ([(false, false); (true, true); (true, true); (false, true)], AI0c.LoopTable.EReady);
    ([(false, false); (true, true); (true, true); (false, false)],
     AI0c.LoopTable.EReady);
    ([(false, false); (true, true); (true, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, true); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, true); (true, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, true); (true, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, true); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, true); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, true); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, true); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, true); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, true); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, true); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, true); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, false); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, false); (true, false); (true, true); (true, false)],
     AI0c.LoopTable.EReady);
    ([(false, false); (true, false); (true, true); (false, true)],
     AI0c.LoopTable.EReady);
    ([(false, false); (true, false); (true, true); (false, false)],
     AI0c.LoopTable.EReady);
    ([(false, false); (true, false); (true, false); (true, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 0 false 2);
    ([(false, false); (true, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (true, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (true, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, true); (true, true); (true, true)], AI0c.LoopTable.EReady);
    ([(false, false); (false, true); (true, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, false); (false, true); (true, true); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, false); (false, true); (true, true); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, false); (false, true); (true, false); (true, true)],
     AI0c.LoopTable.EReady);
    ([(false, false); (false, true); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, false); (false, true); (true, false); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, false); (false, true); (true, false); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, false); (false, true); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, true); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, true); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, true); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, true); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, true); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, true); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, true); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, false); (true, true); (true, true)],
     AI0c.LoopTable.EReady);
    ([(false, false); (false, false); (true, true); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, false); (false, false); (true, true); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, false); (false, false); (true, true); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, false); (false, false); (true, false); (true, true)],
     AI0c.LoopTable.EReady);
    ([(false, false); (false, false); (true, false); (true, false)],
     AI0c.LoopTable.ENot 0 false 3);
    ([(false, false); (false, false); (true, false); (false, true)],
     AI0c.LoopTable.ENot 4 true 3);
    ([(false, false); (false, false); (true, false); (false, false)],
     AI0c.LoopTable.ENot 4 false 3);
    ([(false, false); (false, false); (false, true); (true, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, false); (false, true); (true, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, false); (false, true); (false, true)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, false); (false, true); (false, false)],
     AI0c.LoopTable.ENot 3 true 2);
    ([(false, false); (false, false); (false, false); (true, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, false); (false, false); (true, false)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, false); (false, false); (false, true)],
     AI0c.LoopTable.ENot 3 false 2);
    ([(false, false); (false, false); (false, false); (false, false)],
     AI0c.LoopTable.ENot 3 false 2)])
  := eq_refl.
Definition LoopTable_table_failures_eq :
  @AI0c.LoopTable.table_failures =
  (filter
     (fun r : list (bool * bool) * AI0c.LoopTable.Expect =>
      negb
        (AI0c.LoopTable.agrees (AI0c.AI0c.protocol_loop (AI0c.LoopTable.toy_seq (fst r)) 0)
           (snd r))) AI0c.LoopTable.loop_table)
  := eq_refl.
Definition LoopTable_toy_seq_eq : forall (outs : list (bool * bool)) (f : nat),
  @AI0c.LoopTable.toy_seq outs f =
  (match nth_error outs f with
   | Some (z, p) =>
       AI0c.AI0c.PEnded (if z then 0%Z else (Z.of_nat f + 1)%Z) p
         (Some
            {|
              AI0c.AI0c.er_msg := [Z.of_nat f];
              AI0c.AI0c.er_context := [];
              AI0c.AI0c.er_line := None
            |}) (S f)
   | None => AI0c.AI0c.POutside AI0c.AI0c.WUndecided
   end)
  := fun outs f => eq_refl.
Definition Sentinels_Est_eq :
  @AI0c.Sentinels.Est =
  ({|
     AI0c.AI0c.e_procs := PArray.make 1 AI0c.Toy.toy_proc;
     AI0c.AI0c.e_strings_base := 0;
     AI0c.AI0c.e_ext :=
       fun (_wc1 : Z -> list PS.Values.cell -> PS.Values.state -> PS.Interp.eres) 
         (_wc2 : Z) (_wc3 : list PS.Interp.xarg) (st : PS.Values.state) =>
       if AI0c.Split.pre_bit (PS.Values.io_stdin (PS.Values.st_io st))
       then PS.Interp.EHalt 0 (AI0c.Split.halt_st (PS.Values.st_io st))
       else PS.Interp.EStk PS.Values.StCharSign (AI0c.Split.halt_st (PS.Values.st_io st));
     AI0c.AI0c.e_main := 0;
     AI0c.AI0c.e_init :=
       fun x : PS.Values.io =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := 0;
         PS.Values.fp := 0;
         PS.Values.fsp := 0;
         PS.Values.st_io := x
       |};
     AI0c.AI0c.e_rev := []
   |})
  := eq_refl.
Definition Sentinels_I2_eq :
  @AI0c.Sentinels.I2 =
  (AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Toy.Rtoy)
  := eq_refl.
Definition Sentinels_Il_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.Il c =
  (exists c0 c1 : AI0c.AI0c.conf AI0c.Sentinels.Rl,
     AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Sentinels.Rl c0 /\
     (c1 = c0 \/ AI0c.AI0c.twin13 AI0c.Sentinels.Rl AI0c.AI0c.LegalAll c0 c1) /\
     AI0c.AI0c.Reach AI0c.Sentinels.Rl c1 c)
  := fun c => eq_refl.
Definition Sentinels_Iloose_eq : forall _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rb,
  @AI0c.Sentinels.Iloose _wc1 =
  (True)
  := fun _wc1 => eq_refl.
Definition Sentinels_Ir_eq : forall lg : AI0c.AI0c.Legality,
  @AI0c.Sentinels.Ir lg =
  (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rr lg)
  := fun lg => eq_refl.
Definition Sentinels_Ist_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.Ist c =
  (exists c0 c1 : AI0c.AI0c.conf AI0c.Sentinels.Rst,
     AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Sentinels.Rst c0 /\
     (c1 = c0 \/ AI0c.AI0c.twin13 AI0c.Sentinels.Rst AI0c.AI0c.LegalAll c0 c1) /\
     AI0c.AI0c.Reach AI0c.Sentinels.Rst c1 c)
  := fun c => eq_refl.
Definition Sentinels_K0b_eq :
  @AI0c.Sentinels.K0b =
  ({|
     AI0c.AI0c.kA := unit;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Toy.toy_parse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some tt;
     AI0c.AI0c.k_apply := fun _wc4 _wc5 : unit => tt;
     AI0c.AI0c.k_files := fun _wc6 : unit => tt;
     AI0c.AI0c.k_cut :=
       fun _wc7 _wc8 : unit => AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : unit) (_wc10 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc11 _wc12 : unit => true;
     AI0c.AI0c.k_geval := fun (_wc13 _wc14 : unit) (_wc15 : AI0c.AI0c.Seg unit) => Some true;
     AI0c.AI0c.k_cap_ok := fun (_wc16 : unit) (_wc17 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc18 : unit => 1;
     AI0c.AI0c.k_open := fun _wc19 : unit => [];
     AI0c.AI0c.k_popped := fun _wc20 : unit => None;
     AI0c.AI0c.k_copies := fun _wc21 : unit => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma := fun (_wc22 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rb) => snd c = true;
     AI0c.AI0c.k_gamma_files := fun (_wc23 : unit) (_wc24 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc25 : unit) (_wc26 : AI0c.AI0c.obsloc) (_wc27 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc28 : unit) (_wc29 : AI0c.AI0c.conf AI0c.Sentinels.Rb) (_wc30 : AI0c.AI0c.Seg unit) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc31 : unit) (u : AI0c.AI0c.Seg unit) (_wc32 : AI0c.AI0c.conf AI0c.Sentinels.Rb) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc33 : unit) (_wc34 : AI0c.AI0c.Seg unit) (_wc35 _wc36 : AI0c.AI0c.conf AI0c.Sentinels.Rb) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc37 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rb) =>
       AI0c.AI0c.BodyStart AI0c.Toy.Ltoy AI0c.Sentinels.Rb d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Toy.Etoy;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc38 : AI0c.AI0c.conf AI0c.Sentinels.Rb) (_wc39 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_K0s_eq :
  @AI0c.Sentinels.K0s =
  ({|
     AI0c.AI0c.kA := bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) =>
       if AI0c.Split.pre_bit (AI0c.AI0c.d_main d) then Some true else None;
     AI0c.AI0c.k_apply := fun (a : bool) (_wc3 : unit) => a;
     AI0c.AI0c.k_files := fun _wc4 : bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc5 : unit) (_wc6 : bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : bool) (_wc8 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc9 _wc10 : unit => true;
     AI0c.AI0c.k_geval := fun (g a : bool) (_wc11 : AI0c.AI0c.Seg unit) => Some (Bool.eqb g a);
     AI0c.AI0c.k_cap_ok := fun (_wc12 : bool) (_wc13 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc14 : bool => 1;
     AI0c.AI0c.k_open := fun _wc15 : bool => [];
     AI0c.AI0c.k_popped := fun _wc16 : bool => None;
     AI0c.AI0c.k_copies := fun _wc17 : bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rst) =>
       AI0c.Split.sc_pc c = 1 /\ AI0c.Split.sc_bit c = true /\ a = true;
     AI0c.AI0c.k_gamma_files := fun (_wc18 : unit) (_wc19 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc20 : unit) (_wc21 : AI0c.AI0c.obsloc) (_wc22 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rst) (_wc23 : AI0c.AI0c.Seg unit) =>
       AI0c.Split.sc_bit c = g;
     AI0c.AI0c.k_occurs :=
       fun (_wc24 : unit) (u : AI0c.AI0c.Seg unit) (_wc25 : AI0c.AI0c.conf AI0c.Sentinels.Rst) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc26 : unit) (_wc27 : AI0c.AI0c.Seg unit) (_wc28 _wc29 : AI0c.AI0c.conf AI0c.Sentinels.Rst) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc30 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rst) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rst d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Est;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc31 : AI0c.AI0c.conf AI0c.Sentinels.Rst) (_wc32 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_K2_eq :
  @AI0c.Sentinels.K2 =
  ({|
     AI0c.AI0c.kA := bool;
     AI0c.AI0c.kF := bool;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Toy.toy_parse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => false;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : bool) => Some f;
     AI0c.AI0c.k_apply := fun (_wc3 : bool) (_wc4 : unit) => true;
     AI0c.AI0c.k_files := fun a : bool => a;
     AI0c.AI0c.k_cut :=
       fun (_wc5 : unit) (_wc6 : bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : bool) (_wc8 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc9 _wc10 : unit => true;
     AI0c.AI0c.k_geval := fun (_wc11 : unit) (_wc12 : bool) (_wc13 : AI0c.AI0c.Seg unit) => Some true;
     AI0c.AI0c.k_cap_ok := fun (_wc14 : bool) (_wc15 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc16 : bool => 1;
     AI0c.AI0c.k_open := fun _wc17 : bool => [];
     AI0c.AI0c.k_popped := fun _wc18 : bool => None;
     AI0c.AI0c.k_copies := fun _wc19 : bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma := fun (_wc20 : bool) (_wc21 : AI0c.AI0c.conf AI0c.Toy.Rtoy) => True;
     AI0c.AI0c.k_gamma_files :=
       fun (f : bool) (fs : AI0c.AI0c.fsnap) => fs = (if f then AI0c.Sentinels.fs1 else []);
     AI0c.AI0c.k_av_gamma :=
       fun (_wc22 : unit) (_wc23 : AI0c.AI0c.obsloc) (_wc24 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc25 : unit) (_wc26 : AI0c.AI0c.conf AI0c.Toy.Rtoy) (_wc27 : AI0c.AI0c.Seg unit) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc28 : unit) (u : AI0c.AI0c.Seg unit) (_wc29 : AI0c.AI0c.conf AI0c.Toy.Rtoy) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc30 : unit) (_wc31 : AI0c.AI0c.Seg unit) (_wc32 _wc33 : AI0c.AI0c.conf AI0c.Toy.Rtoy) => False;
     AI0c.AI0c.k_body_start :=
       fun (_wc34 : AI0c.AI0c.Doc) (_wc35 : unit) (c : AI0c.AI0c.conf AI0c.Toy.Rtoy) => snd c = 1;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Toy.Etoy;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc36 : AI0c.AI0c.conf AI0c.Toy.Rtoy) (_wc37 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Kl_eq :
  @AI0c.Sentinels.Kl =
  ({|
     AI0c.AI0c.kA := bool;
     AI0c.AI0c.kF := bool;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => false;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (f : bool) =>
       if AI0c.Split.pre_bit (AI0c.AI0c.d_main d) then Some f else None;
     AI0c.AI0c.k_apply := fun (_wc2 : bool) (_wc3 : unit) => true;
     AI0c.AI0c.k_files := fun a : bool => a;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (_wc5 : bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc6 : bool) (_wc7 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc8 _wc9 : unit => true;
     AI0c.AI0c.k_geval := fun (_wc10 : unit) (_wc11 : bool) (_wc12 : AI0c.AI0c.Seg unit) => Some true;
     AI0c.AI0c.k_cap_ok := fun (_wc13 : bool) (_wc14 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc15 : bool => 1;
     AI0c.AI0c.k_open := fun _wc16 : bool => [];
     AI0c.AI0c.k_popped := fun _wc17 : bool => None;
     AI0c.AI0c.k_copies := fun _wc18 : bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (_wc19 : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rl) =>
       AI0c.Split.sc_pc c = 1 /\
       AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = true /\
       (AI0c.Split.sc_bit c = false \/ PS.Values.io_fs (AI0c.Split.sc_io c) = []);
     AI0c.AI0c.k_gamma_files :=
       fun (f : bool) (fs : AI0c.AI0c.fsnap) => fs = (if f then AI0c.Sentinels.fs1 else []);
     AI0c.AI0c.k_av_gamma :=
       fun (_wc20 : unit) (_wc21 : AI0c.AI0c.obsloc) (_wc22 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc23 : unit) (_wc24 : AI0c.AI0c.conf AI0c.Sentinels.Rl) (_wc25 : AI0c.AI0c.Seg unit) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc26 : unit) (u : AI0c.AI0c.Seg unit) (_wc27 : AI0c.AI0c.conf AI0c.Sentinels.Rl) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc28 : unit) (_wc29 : AI0c.AI0c.Seg unit) (_wc30 _wc31 : AI0c.AI0c.conf AI0c.Sentinels.Rl) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc32 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rl) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rl d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc33 : AI0c.AI0c.conf AI0c.Sentinels.Rl) (_wc34 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_L2_eq :
  @AI0c.Sentinels.L2 =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some
         [AI0c.AI0c.LvFile 0 (fst (AI0c.Sentinels.pos2 st)) (snd (AI0c.Sentinels.pos2 st)) 0;
          AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc8 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_O2_eq :
  @AI0c.Sentinels.O2 =
  ({|
     AI0c.AI0c.ob_pdf := fun _wc1 : PS.Values.state => true;
     AI0c.AI0c.ob_err := fun _wc2 : PS.Values.state => None;
     AI0c.AI0c.ob_files := fun _wc3 : PS.Values.state => AI0c.Sentinels.fs1
   |})
  := eq_refl.
Definition Sentinels_Rb_eq :
  @AI0c.Sentinels.Rb =
  ({|
     AI0c.AI0c.conf := AI0c.Sentinels.bconf;
     AI0c.AI0c.store := AI0c.Sentinels.bstore;
     AI0c.AI0c.start := fun x : PS.Values.io => (x, 0, true);
     AI0c.AI0c.step := AI0c.Sentinels.bstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Sentinels.bconf => if snd (fst c) =? 0 then None else Some None;
     AI0c.AI0c.lev := fun _wc1 : AI0c.Sentinels.bconf => None;
     AI0c.AI0c.scan := fun _wc2 : AI0c.Sentinels.bconf => None;
     AI0c.AI0c.pb := fun _wc3 : AI0c.Sentinels.bconf => None;
     AI0c.AI0c.dret := fun _wc4 : AI0c.Sentinels.bconf => None;
     AI0c.AI0c.dcall := fun _wc5 : AI0c.Sentinels.bconf => None;
     AI0c.AI0c.dout :=
       fun (_wc6 : AI0c.AI0c.Legality) (c : AI0c.Sentinels.bconf)
         (o : AI0c.AI0c.DOut AI0c.Sentinels.bconf) =>
       match o with
       | AI0c.AI0c.DRet c' => c = c'
       | AI0c.AI0c.DHalt _wc7 _wc8 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc9 : AI0c.AI0c.Legality) (_wc10 : AI0c.Sentinels.bconf) => False
   |})
  := eq_refl.
Definition Sentinels_Rl_eq :
  @AI0c.Sentinels.Rl =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.lstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret := fun _wc5 : AI0c.Split.SC => None;
     AI0c.AI0c.dcall := fun _wc6 : AI0c.Split.SC => None;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Split.bit_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_Rr_eq :
  @AI0c.Sentinels.Rr =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.rstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some AI0c.AI0c.DLine
       | S (S _wc5) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some AI0c.AI0c.DLine
       | S (S _wc6) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Split.bit_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_Rst_eq :
  @AI0c.Sentinels.Rst =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.ststep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret := fun _wc5 : AI0c.Split.SC => None;
     AI0c.AI0c.dcall := fun _wc6 : AI0c.Split.SC => None;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Split.bit_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_b1_eq :
  @AI0c.Sentinels.b1 =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 AI0c.Sentinels.fs1
   |})
  := eq_refl.
Definition Sentinels_bconf_eq :
  @AI0c.Sentinels.bconf =
  ((PS.Values.io * nat * bool)%type)
  := eq_refl.
Definition Sentinels_bstep_eq : forall c : AI0c.Sentinels.bconf,
  @AI0c.Sentinels.bstep c =
  (let (p, b) := c in
   let (x, n) := p in
   if b
   then
    if n <? 3
    then AI0c.AI0c.SNext (x, S n, true)
    else AI0c.AI0c.SHalted 0 (AI0c.Toy.toy_halt_state x)
   else AI0c.AI0c.SHalted 1 (AI0c.AI0c.e_init AI0c.Toy.Etoy x))
  := fun c => eq_refl.
Definition Sentinels_bstore_eq : forall c : AI0c.Sentinels.bconf,
  @AI0c.Sentinels.bstore c =
  (match snd (fst c) with
   | 0 => AI0c.AI0c.e_init AI0c.Toy.Etoy (fst (fst c))
   | S _wc1 => AI0c.Toy.past (AI0c.AI0c.e_init AI0c.Toy.Etoy (fst (fst c)))
   end)
  := fun c => eq_refl.
Definition Sentinels_d2_eq :
  @AI0c.Sentinels.d2 =
  ({| AI0c.AI0c.d_files := []; AI0c.AI0c.d_main := AI0c.AI0c.begin_document |})
  := eq_refl.
Definition Sentinels_fs1_eq :
  @AI0c.Sentinels.fs1 =
  ([([97%Z], [])])
  := eq_refl.
Definition Sentinels_lstep_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.lstep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S _wc1 =>
       if AI0c.Split.sc_bit c
       then
        match PS.Values.io_fs (AI0c.Split.sc_io c) with
        | [] =>
            AI0c.AI0c.SHalted
              (AI0c.Split.code_of (AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c))))
              (AI0c.Split.halt_st (AI0c.Split.sc_io c))
        | _wc2 :: _wc3 =>
            AI0c.AI0c.SStuck (PS.Values.StIn 0 PS.Values.StCharSign)
              (AI0c.Split.halt_st (AI0c.Split.sc_io c))
        end
       else
        AI0c.AI0c.SHalted
          (AI0c.Split.code_of (AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c))))
          (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Sentinels_obs_wide_eq : forall c c' : AI0c.Split.SC,
  @AI0c.Sentinels.obs_wide c c' =
  (AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
   AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\ AI0c.Split.sc_col c = AI0c.Split.sc_col c')
  := fun c c' => eq_refl.
Definition Sentinels_pos2_eq : forall st : PS.Values.state,
  @AI0c.Sentinels.pos2 st =
  (if (PS.Values.fsp st =? 0)%Z
   then (0%Z, 0%Z)
   else
    match PS.Values.io_fs (PS.Values.st_io st) with
    | [] =>
        match AI0c.AI0c.body_pos (PS.Values.io_stdin (PS.Values.st_io st)) with
        | Some p => p
        | None => (0%Z, 0%Z)
        end
    | _wc1 :: _wc2 => (0%Z, 0%Z)
    end)
  := fun st => eq_refl.
Definition Sentinels_rstep_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.rstep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S _wc1 =>
       AI0c.AI0c.SHalted
         (AI0c.Split.code_of (AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c))))
         (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Sentinels_same_obs_b_eq : forall c c' : AI0c.AI0c.conf AI0c.Sentinels.Rb,
  @AI0c.Sentinels.same_obs_b c c' =
  (fst c = fst c')
  := fun c c' => eq_refl.
Definition Sentinels_ststep_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.ststep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S _wc1 =>
       if AI0c.Split.sc_bit c
       then AI0c.AI0c.SHalted 0 (AI0c.Split.halt_st (AI0c.Split.sc_io c))
       else
        AI0c.AI0c.SStuck (PS.Values.StIn 0 PS.Values.StCharSign)
          (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Sentinels_t1_eq :
  @AI0c.Sentinels.t1 =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := true;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 AI0c.Sentinels.fs1
   |})
  := eq_refl.
Definition Split_Esplit_eq :
  @AI0c.Split.Esplit =
  ({|
     AI0c.AI0c.e_procs := PArray.make 1 AI0c.Toy.toy_proc;
     AI0c.AI0c.e_strings_base := 0;
     AI0c.AI0c.e_ext :=
       fun (_wc1 : Z -> list PS.Values.cell -> PS.Values.state -> PS.Interp.eres) 
         (_wc2 : Z) (_wc3 : list PS.Interp.xarg) (st : PS.Values.state) =>
       PS.Interp.EHalt
         (AI0c.Split.code_of (AI0c.Split.pre_bit (PS.Values.io_stdin (PS.Values.st_io st))))
         (AI0c.Split.halt_st (PS.Values.st_io st));
     AI0c.AI0c.e_main := 0;
     AI0c.AI0c.e_init :=
       fun x : PS.Values.io =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := 0;
         PS.Values.fp := 0;
         PS.Values.fsp := 0;
         PS.Values.st_io := x
       |};
     AI0c.AI0c.e_rev := []
   |})
  := eq_refl.
Definition Split_Isplit_eq : forall lg : AI0c.AI0c.Legality,
  @AI0c.Split.Isplit lg =
  (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg)
  := fun lg => eq_refl.
Definition Split_K0_eq :
  @AI0c.Split.K0 =
  ({|
     AI0c.AI0c.kA := bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : bool) (_wc3 : unit) => a;
     AI0c.AI0c.k_files := fun _wc4 : bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc5 : unit) (_wc6 : bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None tt); (false, AI0c.AI0c.Ends 1 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : bool) (_wc8 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc9 _wc10 : unit => true;
     AI0c.AI0c.k_geval := fun (g a : bool) (_wc11 : AI0c.AI0c.Seg unit) => Some (Bool.eqb g a);
     AI0c.AI0c.k_cap_ok := fun (_wc12 : bool) (_wc13 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc14 : bool => 1;
     AI0c.AI0c.k_open := fun _wc15 : bool => [];
     AI0c.AI0c.k_popped := fun _wc16 : bool => None;
     AI0c.AI0c.k_copies := fun _wc17 : bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool) (c : AI0c.AI0c.conf AI0c.Split.Rsplit) =>
       AI0c.Split.sc_pc c = 1 /\ AI0c.Split.sc_bit c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc18 : unit) (_wc19 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc20 : unit) (_wc21 : AI0c.AI0c.obsloc) (_wc22 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf AI0c.Split.Rsplit) (_wc23 : AI0c.AI0c.Seg unit) =>
       AI0c.Split.sc_bit c = g;
     AI0c.AI0c.k_occurs :=
       fun (_wc24 : unit) (u : AI0c.AI0c.Seg unit) (_wc25 : AI0c.AI0c.conf AI0c.Split.Rsplit) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc26 : unit) (_wc27 : AI0c.AI0c.Seg unit) (_wc28 _wc29 : AI0c.AI0c.conf AI0c.Split.Rsplit) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc30 : unit) (c : AI0c.AI0c.conf AI0c.Split.Rsplit) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Split.Rsplit d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc31 : AI0c.AI0c.conf AI0c.Split.Rsplit) (_wc32 : unit) => None
   |})
  := eq_refl.
Definition Split_Lsplit_eq :
  @AI0c.Split.Lsplit =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc8 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Split_Osplit_eq :
  @AI0c.Split.Osplit =
  ({|
     AI0c.AI0c.ob_pdf := fun _wc1 : PS.Values.state => true;
     AI0c.AI0c.ob_err := fun _wc2 : PS.Values.state => None;
     AI0c.AI0c.ob_files := fun _wc3 : PS.Values.state => []
   |})
  := eq_refl.
Definition Split_Rsplit_eq :
  @AI0c.Split.Rsplit =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Split.sstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some AI0c.AI0c.DLine
       | S (S _wc5) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some AI0c.AI0c.DLine
       | S (S _wc6) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Split.bit_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Split_bit_twin_eq : forall c c' : AI0c.Split.SC,
  @AI0c.Split.bit_twin c c' =
  (AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
   AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
   AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c')
  := fun c c' => eq_refl.
Definition Split_body0_eq :
  @AI0c.Split.body0 =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := true;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Split_c1_of_eq : forall x : PS.Values.io,
  @AI0c.Split.c1_of x =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin x);
     AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin x));
     AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin x));
     AI0c.Split.sc_io := x
   |})
  := fun x => eq_refl.
Definition Split_code_of_eq : forall b : bool,
  @AI0c.Split.code_of b =
  (if b then 0%Z else 1%Z)
  := fun b => eq_refl.
Definition Split_d0_eq :
  @AI0c.Split.d0 =
  ({| AI0c.AI0c.d_files := []; AI0c.AI0c.d_main := [90%Z] ++ AI0c.AI0c.begin_document |})
  := eq_refl.
Definition Split_halt_st_eq : forall x : PS.Values.io,
  @AI0c.Split.halt_st x =
  ({|
     PS.Values.heap := PArray.make 4 PS.Values.empty_block;
     PS.Values.hp := 0;
     PS.Values.fp := 0;
     PS.Values.fsp := 0;
     PS.Values.st_io := x
   |})
  := fun x => eq_refl.
Definition Split_kparse_eq : forall d : AI0c.AI0c.Doc,
  @AI0c.Split.kparse d =
  (match AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) with
   | Some _wc1 => Some (d, tt)
   | None => None
   end)
  := fun d => eq_refl.
Definition Split_obs_split_eq : forall c c' : AI0c.Split.SC,
  @AI0c.Split.obs_split c c' =
  (AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
   AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
   AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c')
  := fun c c' => eq_refl.
Definition Split_pos_of_eq : forall t : list Z,
  @AI0c.Split.pos_of t =
  (match AI0c.AI0c.body_pos t with
   | Some p => p
   | None => (0%Z, 0%Z)
   end)
  := fun t => eq_refl.
Definition Split_pre_bit_eq : forall t : list Z,
  @AI0c.Split.pre_bit t =
  (match t with
                     | [] => false
                     | b :: _wc1 => (b =? 90)%Z
                     end)
  := fun t => eq_refl.
Definition Split_sstep_eq : forall c : AI0c.Split.SC,
  @AI0c.Split.sstep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S _wc1 =>
       AI0c.AI0c.SHalted (AI0c.Split.code_of (AI0c.Split.sc_bit c))
         (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Split_twin0_eq :
  @AI0c.Split.twin0 =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Split_x0_eq :
  @AI0c.Split.x0 =
  (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Split.d0)))
  := eq_refl.
Definition Toy_Etoy_eq :
  @AI0c.Toy.Etoy =
  ({|
     AI0c.AI0c.e_procs := PArray.make 1 AI0c.Toy.toy_proc;
     AI0c.AI0c.e_strings_base := 0;
     AI0c.AI0c.e_ext :=
       fun (_wc1 : Z -> list PS.Values.cell -> PS.Values.state -> PS.Interp.eres) 
         (_wc2 : Z) (_wc3 : list PS.Interp.xarg) (st : PS.Values.state) => 
       PS.Interp.EHalt 0 st;
     AI0c.AI0c.e_main := 0;
     AI0c.AI0c.e_init :=
       fun x : PS.Values.io =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := 0;
         PS.Values.fp := 0;
         PS.Values.fsp := 0;
         PS.Values.st_io := x
       |};
     AI0c.AI0c.e_rev := []
   |})
  := eq_refl.
Definition Toy_Itoy_eq :
  @AI0c.Toy.Itoy =
  (AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Toy.Rtoy)
  := eq_refl.
Definition Toy_Ktoy_eq :
  @AI0c.Toy.Ktoy =
  ({|
     AI0c.AI0c.kA := unit;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Toy.toy_parse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some tt;
     AI0c.AI0c.k_apply := fun _wc4 _wc5 : unit => tt;
     AI0c.AI0c.k_files := fun _wc6 : unit => tt;
     AI0c.AI0c.k_cut :=
       fun _wc7 _wc8 : unit => AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : unit) (_wc10 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc11 _wc12 : unit => true;
     AI0c.AI0c.k_geval := fun (_wc13 _wc14 : unit) (_wc15 : AI0c.AI0c.Seg unit) => Some true;
     AI0c.AI0c.k_cap_ok := fun (_wc16 : unit) (_wc17 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc18 : unit => 1;
     AI0c.AI0c.k_open := fun _wc19 : unit => [];
     AI0c.AI0c.k_popped := fun _wc20 : unit => None;
     AI0c.AI0c.k_copies := fun _wc21 : unit => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma := fun (_wc22 : unit) (_wc23 : AI0c.AI0c.conf AI0c.Toy.Rtoy) => True;
     AI0c.AI0c.k_gamma_files := fun (_wc24 : unit) (_wc25 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc26 : unit) (_wc27 : AI0c.AI0c.obsloc) (_wc28 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc29 : unit) (_wc30 : AI0c.AI0c.conf AI0c.Toy.Rtoy) (_wc31 : AI0c.AI0c.Seg unit) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc32 : unit) (u : AI0c.AI0c.Seg unit) (_wc33 : AI0c.AI0c.conf AI0c.Toy.Rtoy) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc34 : unit) (_wc35 : AI0c.AI0c.Seg unit) (_wc36 _wc37 : AI0c.AI0c.conf AI0c.Toy.Rtoy) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc38 : unit) (c : AI0c.AI0c.conf AI0c.Toy.Rtoy) =>
       AI0c.AI0c.BodyStart AI0c.Toy.Ltoy AI0c.Toy.Rtoy d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Toy.Etoy;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc39 : AI0c.AI0c.conf AI0c.Toy.Rtoy) (_wc40 : unit) => None
   |})
  := eq_refl.
Definition Toy_Ltoy_eq :
  @AI0c.Toy.Ltoy =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some
         [AI0c.AI0c.LvFile 0 (fst (AI0c.Toy.toy_pos st)) (snd (AI0c.Toy.toy_pos st)) 0;
          AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc8 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Toy_Otoy_eq :
  @AI0c.Toy.Otoy =
  ({|
     AI0c.AI0c.ob_pdf := fun _wc1 : PS.Values.state => true;
     AI0c.AI0c.ob_err := fun _wc2 : PS.Values.state => None;
     AI0c.AI0c.ob_files := fun _wc3 : PS.Values.state => []
   |})
  := eq_refl.
Definition Toy_Rdeep_eq : forall E : AI0c.AI0c.Engine,
  @AI0c.Toy.Rdeep E =
  ({|
     AI0c.AI0c.conf := AI0c.Toy.dconf;
     AI0c.AI0c.store := AI0c.Toy.dstore E;
     AI0c.AI0c.start := fun x : PS.Values.io => (x, 0);
     AI0c.AI0c.step := AI0c.Toy.dstep E;
     AI0c.AI0c.dispatch := fun c : AI0c.Toy.dconf => if snd c =? 0 then None else Some None;
     AI0c.AI0c.lev := fun _wc1 : AI0c.Toy.dconf => None;
     AI0c.AI0c.scan := fun _wc2 : AI0c.Toy.dconf => None;
     AI0c.AI0c.pb := fun _wc3 : AI0c.Toy.dconf => None;
     AI0c.AI0c.dret := fun _wc4 : AI0c.Toy.dconf => None;
     AI0c.AI0c.dcall := fun _wc5 : AI0c.Toy.dconf => None;
     AI0c.AI0c.dout :=
       fun (_wc6 : AI0c.AI0c.Legality) (_wc7 : AI0c.Toy.dconf) (_wc8 : AI0c.AI0c.DOut AI0c.Toy.dconf) => False;
     AI0c.AI0c.dstuck := fun (_wc9 : AI0c.AI0c.Legality) (_wc10 : AI0c.Toy.dconf) => False
   |})
  := fun E => eq_refl.
Definition Toy_Rtoy_eq :
  @AI0c.Toy.Rtoy =
  (AI0c.Toy.Rdeep AI0c.Toy.Etoy)
  := eq_refl.
Definition Toy_Wtoy_eq :
  @AI0c.Toy.Wtoy =
  ({|
     AI0c.AI0c.w_doc_io := AI0c.Toy.doc_io;
     AI0c.AI0c.w_next_pass := AI0c.Toy.with_fs;
     AI0c.AI0c.w_clear := fun (_wc1 : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) => fs;
     AI0c.AI0c.w_tree_digest := fun _wc2 : PS.Values.io => []
   |})
  := eq_refl.
Definition Toy_dconf_eq :
  @AI0c.Toy.dconf =
  ((PS.Values.io * nat)%type)
  := eq_refl.
Definition Toy_doc_io_eq : forall d : AI0c.AI0c.Doc,
  @AI0c.Toy.doc_io d =
  ({|
     PS.Values.io_out := [];
     PS.Values.io_stdin := AI0c.AI0c.d_main d;
     PS.Values.io_argv := [];
     PS.Values.io_char_signed := true;
     PS.Values.io_files := [];
     PS.Values.io_next_handle := 0;
     PS.Values.io_fs := [];
     PS.Values.io_env := [];
     PS.Values.io_kpse := [];
     PS.Values.io_kpsefind := [];
     PS.Values.io_in := [];
     PS.Values.io_gz := [];
     PS.Values.io_clock := [];
     PS.Values.io_cstate := []
   |})
  := fun d => eq_refl.
Definition Toy_dstep_eq : forall (E : AI0c.AI0c.Engine) (c : AI0c.Toy.dconf),
  @AI0c.Toy.dstep E c =
  (match AI0c.AI0c.job E (snd c) (fst c) with
   | PS.Interp.EOk _wc1 _wc2 => AI0c.AI0c.SNext (fst c, S (snd c))
   | PS.Interp.EHalt code st => AI0c.AI0c.SHalted code st
   | PS.Interp.EStk s st =>
       if AI0c.AI0c.stuck_is_fuel s
       then AI0c.AI0c.SNext (fst c, S (snd c))
       else AI0c.AI0c.SStuck s st
   end)
  := fun E c => eq_refl.
Definition Toy_dstore_eq : forall (E : AI0c.AI0c.Engine) (c : AI0c.Toy.dconf),
  @AI0c.Toy.dstore E c =
  (match snd c with
   | 0 => AI0c.AI0c.e_init E (fst c)
   | S _wc1 => AI0c.Toy.past (AI0c.AI0c.e_init E (fst c))
   end)
  := fun E c => eq_refl.
Definition Toy_graded_eq : forall battery : list AI0c.AI0c.Witness,
  @AI0c.Toy.graded battery =
  (forall w : AI0c.AI0c.Witness,
   In w battery ->
   forall v : AI0c.AI0c.Verdict,
   AI0c.AI0c.w_grade w = AI0c.AI0c.OVerdict v ->
   exists e : option AI0c.AI0c.ErrInfo,
     AI0c.AI0c.Protocol AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy (AI0c.AI0c.w_doc w) v e)
  := fun battery => eq_refl.
Definition Toy_obs_toy_eq : forall c c' : AI0c.AI0c.conf AI0c.Toy.Rtoy,
  @AI0c.Toy.obs_toy c c' =
  (snd c = 0 <-> snd c' = 0)
  := fun c c' => eq_refl.
Definition Toy_past_eq : forall st : PS.Values.state,
  @AI0c.Toy.past st =
  ({|
     PS.Values.heap := PS.Values.heap st;
     PS.Values.hp := PS.Values.hp st;
     PS.Values.fp := PS.Values.fp st;
     PS.Values.fsp := 1;
     PS.Values.st_io := PS.Values.st_io st
   |})
  := fun st => eq_refl.
Definition Toy_toy_halt_state_eq : forall x : PS.Values.io,
  @AI0c.Toy.toy_halt_state x =
  (match AI0c.AI0c.job AI0c.Toy.Etoy 3 x with
   | PS.Interp.EOk _wc1 _wc2 => AI0c.AI0c.e_init AI0c.Toy.Etoy x
   | PS.Interp.EHalt _wc3 st => st
   | PS.Interp.EStk _wc4 _wc5 => AI0c.AI0c.e_init AI0c.Toy.Etoy x
   end)
  := fun x => eq_refl.
Definition Toy_toy_parse_eq : forall d : AI0c.AI0c.Doc,
  @AI0c.Toy.toy_parse d =
  (match AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) with
   | Some _wc1 => Some (d, tt)
   | None => None
   end)
  := fun d => eq_refl.
Definition Toy_toy_pos_eq : forall st : PS.Values.state,
  @AI0c.Toy.toy_pos st =
  (if (PS.Values.fsp st =? 0)%Z
   then (0%Z, 0%Z)
   else
    match AI0c.AI0c.body_pos (PS.Values.io_stdin (PS.Values.st_io st)) with
    | Some p => p
    | None => (0%Z, 0%Z)
    end)
  := fun st => eq_refl.
Definition Toy_toy_proc_eq :
  @AI0c.Toy.toy_proc =
  ({|
     PS.Syntax.p_params := [];
     PS.Syntax.p_frame := 1;
     PS.Syntax.p_result := None;
     PS.Syntax.p_body := PS.Syntax.SExt 0 []
   |})
  := eq_refl.
Definition Toy_with_fs_eq : forall (x : PS.Values.io) (fs : AI0c.AI0c.fsnap),
  @AI0c.Toy.with_fs x fs =
  ({|
     PS.Values.io_out := PS.Values.io_out x;
     PS.Values.io_stdin := PS.Values.io_stdin x;
     PS.Values.io_argv := PS.Values.io_argv x;
     PS.Values.io_char_signed := PS.Values.io_char_signed x;
     PS.Values.io_files := PS.Values.io_files x;
     PS.Values.io_next_handle := PS.Values.io_next_handle x;
     PS.Values.io_fs := fs;
     PS.Values.io_env := PS.Values.io_env x;
     PS.Values.io_kpse := PS.Values.io_kpse x;
     PS.Values.io_kpsefind := PS.Values.io_kpsefind x;
     PS.Values.io_in := PS.Values.io_in x;
     PS.Values.io_gz := PS.Values.io_gz x;
     PS.Values.io_clock := PS.Values.io_clock x;
     PS.Values.io_cstate := PS.Values.io_cstate x
   |})
  := fun x fs => eq_refl.

(* The DEFINITIONAL EQUATIONS of version 11 (review 10, R10F-3): what the version 11
   statements reach and nothing pinned before (gen11.py, version 10's gen10.py unchanged) *)
Definition PageSplit_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.PageSplit E O W L R Inv same_obs d =
  (exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c_b c_s : AI0c.AI0c.conf R),
     AI0c.AI0c.RunsAs E O W d ro fs /\
     AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c_b /\
     AI0c.AI0c.BodyStart L R d c_b /\
     AI0c.AI0c.Reach R c_b c_s /\
     AI0c.AI0c.PageStart R c_s /\
     (exists c' : AI0c.AI0c.conf R,
        Inv c' /\
        same_obs c_s c' /\
        (exists
           (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) 
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.GradedIn E O W R d ro c_s v e /\
           AI0c.AI0c.GradedIn E O W R d ro c' v' e' /\ ~ (v = v' /\ e = e'))))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition Sentinels_Lp_eq :
  @AI0c.Sentinels.Lp =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       if ((PS.Values.fsp st =? 2)%Z || (PS.Values.fsp st =? 3)%Z)%bool
       then
        Some
          [AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 [];
           AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal]
       else Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => Some [];
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc8 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_Rp_eq :
  @AI0c.Sentinels.Rp =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.pstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some (AI0c.AI0c.EvPush (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 []) 2)
       | 3 => None
       | 4 => Some (AI0c.AI0c.EvPop (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 []) 2)
       | S (S (S (S (S _wc2)))) => None
       end;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some true
       | S (S (S (S _wc4))) => None
       end;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DPage
       | S (S (S (S _wc5))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DPage
       | S (S (S (S _wc6))) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Sentinels.pg_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_c0p_eq :
  @AI0c.Sentinels.c0p =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_pg_twin_eq : forall c c' : AI0c.Split.SC,
  @AI0c.Sentinels.pg_twin c c' =
  (AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
   AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
   AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\
   AI0c.Split.sc_io c = AI0c.Split.sc_io c' /\
   (AI0c.Split.sc_pc c < 3 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c'))
  := fun c c' => eq_refl.
Definition Sentinels_pstep_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.pstep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := AI0c.Split.sc_bit c;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 2 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 3;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 3 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 4;
           AI0c.Split.sc_bit := AI0c.Split.sc_bit c;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S (S (S (S _wc1))) =>
       AI0c.AI0c.SHalted (AI0c.Split.code_of (AI0c.Split.sc_bit c))
         (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.

(* The DEFINITIONAL EQUATIONS and ELIMINATORS of version 12 (review 11, R11F-1): what the
   version 12 statements reach and nothing pinned before: the graded outcome (RunsAs,
   GradedIn, LoopAfter, PassRole, LoopPass) and Sentinels.v §H's toys (gen12.py, version
   11's gen11.py unchanged) *)
Definition RunsAs_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole)
         (fs : AI0c.AI0c.fsnap),
  @AI0c.AI0c.RunsAs E O W d ro fs =
  (match ro with
   | AI0c.AI0c.RLoop k => AI0c.AI0c.LoopPass E O W d k fs
   | AI0c.AI0c.RConfirm =>
       exists
         (k : nat) (fs0 : AI0c.AI0c.fsnap) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopPass E O W d k fs0 /\
         AI0c.AI0c.Pass E O W d fs0 (AI0c.AI0c.PO 0 pdf err fs)
   end)
  := fun E O W d ro fs => eq_refl.
Definition GradedIn_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable) (d : AI0c.AI0c.Doc)
         (ro : AI0c.AI0c.PassRole) (c : AI0c.AI0c.conf R) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
  @AI0c.AI0c.GradedIn E O W R d ro c v e =
  (exists (rc : Z) (st : PS.Values.state),
     AI0c.AI0c.HaltsBefore R (fun _wc1 : AI0c.AI0c.conf R => False)
       (fun _wc2 : AI0c.AI0c.conf R => True) c rc st /\
     match ro with
     | AI0c.AI0c.RLoop k =>
         AI0c.AI0c.LoopAfter (AI0c.AI0c.Pass E O W d) k
           (AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st))
           v e
     | AI0c.AI0c.RConfirm =>
         v = AI0c.AI0c.verdict_of rc (AI0c.AI0c.ob_pdf O st) /\ e = AI0c.AI0c.ob_err O st
     end)
  := fun E O W R d ro c v e => eq_refl.
Definition AI0c_LoopAfter_ind :
         forall (St : Type) (P : St -> AI0c.AI0c.PassOut St -> Prop)
         (k : nat)
         (P0 : AI0c.AI0c.PassOut St -> AI0c.AI0c.Verdict -> option AI0c.AI0c.ErrInfo -> Prop),
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (s' : St),
         rc <> 0%Z ->
         S k = AI0c.AI0c.max_passes ->
         P0 (AI0c.AI0c.PO rc pdf err s') (AI0c.AI0c.VFails rc pdf) err) ->
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (s' : St) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         rc <> 0%Z ->
         S k < AI0c.AI0c.max_passes ->
         AI0c.AI0c.LoopRel P (S k) s' v e -> P0 (AI0c.AI0c.PO rc pdf err s') v e) ->
         (forall (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (s' : St) (rc2 : Z) (pdf2 : bool) (err2 : option AI0c.AI0c.ErrInfo)
         (s'' : St),
         P s' (AI0c.AI0c.PO rc2 pdf2 err2 s'') ->
         P0 (AI0c.AI0c.PO 0 pdf err s') (AI0c.AI0c.verdict_of rc2 pdf2) err2) ->
         forall (p : AI0c.AI0c.PassOut St) (v : AI0c.AI0c.Verdict)
         (o : option AI0c.AI0c.ErrInfo), AI0c.AI0c.LoopAfter P k p v o -> P0 p v o
  := @AI0c.AI0c.LoopAfter_ind.
Definition AI0c_PassRole_ind :
         forall P : AI0c.AI0c.PassRole -> Prop,
         (forall k : nat, P (AI0c.AI0c.RLoop k)) ->
         P AI0c.AI0c.RConfirm -> forall p : AI0c.AI0c.PassRole, P p
  := @AI0c.AI0c.PassRole_ind.
Definition AI0c_LoopPass_ind :
         forall (E : AI0c.AI0c.Engine) (O0 : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (d : AI0c.AI0c.Doc) (P : nat -> AI0c.AI0c.fsnap -> Prop),
         P 0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)) ->
         (forall (k : nat) (fs : AI0c.AI0c.fsnap) (rc : Z)
         (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (fs' : AI0c.AI0c.fsnap),
         AI0c.AI0c.LoopPass E O0 W d k fs ->
         P k fs ->
         AI0c.AI0c.Pass E O0 W d fs (AI0c.AI0c.PO rc pdf err fs') ->
         rc <> 0%Z -> S k < AI0c.AI0c.max_passes -> P (S k) fs') ->
         forall (n : nat) (f : AI0c.AI0c.fsnap), AI0c.AI0c.LoopPass E O0 W d n f -> P n f
  := @AI0c.AI0c.LoopPass_ind.
Definition Sentinels_hst_eq : forall (e : Z) (pdf : bool) (fs : AI0c.AI0c.fsnap)
         (x : PS.Values.io),
  @AI0c.Sentinels.hst e pdf fs x =
  ({|
     PS.Values.heap := PArray.make 4 PS.Values.empty_block;
     PS.Values.hp := e;
     PS.Values.fp := if pdf then 1%Z else 0%Z;
     PS.Values.fsp := 0;
     PS.Values.st_io := AI0c.Toy.with_fs x fs
   |})
  := fun e pdf fs x => eq_refl.
Definition Sentinels_Oh_eq :
  @AI0c.Sentinels.Oh =
  ({|
     AI0c.AI0c.ob_pdf := fun st : PS.Values.state => (PS.Values.fp st =? 1)%Z;
     AI0c.AI0c.ob_err :=
       fun st : PS.Values.state =>
       if (PS.Values.hp st =? 0)%Z
       then None
       else
        Some
          {|
            AI0c.AI0c.er_msg := [PS.Values.hp st];
            AI0c.AI0c.er_context := [];
            AI0c.AI0c.er_line := None
          |};
     AI0c.AI0c.ob_files := fun st : PS.Values.state => PS.Values.io_fs (PS.Values.st_io st)
   |})
  := eq_refl.
Definition Sentinels_Eh_eq : forall out : bool -> PS.Values.io -> Z * PS.Values.state,
  @AI0c.Sentinels.Eh out =
  ({|
     AI0c.AI0c.e_procs := PArray.make 1 AI0c.Toy.toy_proc;
     AI0c.AI0c.e_strings_base := 0;
     AI0c.AI0c.e_ext :=
       fun (_wc1 : Z -> list PS.Values.cell -> PS.Values.state -> PS.Interp.eres) 
         (_wc2 : Z) (_wc3 : list PS.Interp.xarg) (st : PS.Values.state) =>
       PS.Interp.EHalt
         (fst
            (out (AI0c.Split.pre_bit (PS.Values.io_stdin (PS.Values.st_io st)))
               (PS.Values.st_io st)))
         (snd
            (out (AI0c.Split.pre_bit (PS.Values.io_stdin (PS.Values.st_io st)))
               (PS.Values.st_io st)));
     AI0c.AI0c.e_main := 0;
     AI0c.AI0c.e_init :=
       fun x : PS.Values.io =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := 0;
         PS.Values.fp := 0;
         PS.Values.fsp := 0;
         PS.Values.st_io := x
       |};
     AI0c.AI0c.e_rev := []
   |})
  := fun out => eq_refl.
Definition Sentinels_hstep_eq : forall (out : bool -> PS.Values.io -> Z * PS.Values.state)
         (c : AI0c.Split.SC),
  @AI0c.Sentinels.hstep out c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S (S _wc1) =>
       AI0c.AI0c.SHalted (fst (out (AI0c.Split.sc_bit c) (AI0c.Split.sc_io c)))
         (snd (out (AI0c.Split.sc_bit c) (AI0c.Split.sc_io c)))
   end)
  := fun out c => eq_refl.
Definition Sentinels_hg_twin_eq : forall c c' : AI0c.Split.SC,
  @AI0c.Sentinels.hg_twin c c' =
  (AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
   AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
   AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\
   AI0c.Split.sc_io c = AI0c.Split.sc_io c' /\
   (AI0c.Split.sc_pc c < 2 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c'))
  := fun c c' => eq_refl.
Definition Sentinels_Rh_eq : forall out : bool -> PS.Values.io -> Z * PS.Values.state,
  @AI0c.Sentinels.Rh out =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.hstep out;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some true
       | S (S (S _wc4)) => None
       end;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DPage
       | S (S (S _wc5)) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DPage
       | S (S (S _wc6)) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Sentinels.hg_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := fun out => eq_refl.
Definition Sentinels_PageSplit11_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.Sentinels.PageSplit11 O W L R Inv same_obs d =
  (exists c_b c_s : AI0c.AI0c.conf R,
     AI0c.AI0c.Reach R
       (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)))) c_b /\
     AI0c.AI0c.BodyStart L R d c_b /\
     AI0c.AI0c.Reach R c_b c_s /\
     AI0c.AI0c.PageStart R c_s /\
     (exists c' : AI0c.AI0c.conf R,
        Inv c' /\
        same_obs c_s c' /\
        (exists
           (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) 
         (rc' : Z) (pdf' : bool) (err' : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.RunEnds O R c_s rc pdf err /\
           AI0c.AI0c.RunEnds O R c' rc' pdf' err' /\
           ~ (rc = rc' /\ pdf = pdf' /\ err = err'))))
  := fun O W L R Inv same_obs d => eq_refl.
Definition Sentinels_aux1_eq :
  @AI0c.Sentinels.aux1 =
  (([97%Z], [1%Z]))
  := eq_refl.
Definition Sentinels_out_lo_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.out_lo b x =
  (match PS.Values.io_fs x with
   | [] => (1%Z, AI0c.Sentinels.hst (if b then 1%Z else 2%Z) false [AI0c.Sentinels.aux1] x)
   | _wc1 :: _wc2 => (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x)
   end)
  := fun b x => eq_refl.
Definition Sentinels_files_lo_eq : forall h : bool,
  @AI0c.Sentinels.files_lo h =
  (if h then [AI0c.Sentinels.aux1] else [])
  := fun h => eq_refl.
Definition Sentinels_Klo_eq :
  @AI0c.Sentinels.Klo =
  ({|
     AI0c.AI0c.kA := bool * bool;
     AI0c.AI0c.kF := bool;
     AI0c.AI0c.kWr := bool * option bool;
     AI0c.AI0c.kSK := bool;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => false;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : bool) => Some (false, f);
     AI0c.AI0c.k_apply :=
       fun (a : bool * bool) (w : bool * option bool) =>
       (fst w, match snd w with
               | Some h => h
               | None => snd a
               end);
     AI0c.AI0c.k_files := fun a : bool * bool => snd a;
     AI0c.AI0c.k_cut :=
       fun (_wc3 : unit) (a : bool * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := false; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Post (true, None) (fun _wc4 : bool * bool => []));
          (false, AI0c.AI0c.Post (true, None) (fun _wc5 : bool * bool => []))]);
        ({| AI0c.AI0c.key_kind := true; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None (true, Some true));
          (false, AI0c.AI0c.EndsRc false (true, Some true))])];
     AI0c.AI0c.k_key_agrees := fun (_wc6 : bool * bool) (_wc7 : AI0c.AI0c.Key bool unit) => true;
     AI0c.AI0c.k_sk_eqb := Bool.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : bool) (a : bool * bool) (_wc8 : AI0c.AI0c.Seg bool) =>
       Some (Bool.eqb g (snd a));
     AI0c.AI0c.k_cap_ok :=
       fun (_wc9 : bool * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc10 :: _wc11 => false
       end;
     AI0c.AI0c.k_depth := fun _wc12 : bool * bool => 1;
     AI0c.AI0c.k_open := fun _wc13 : bool * bool => [];
     AI0c.AI0c.k_popped := fun _wc14 : bool * bool => None;
     AI0c.AI0c.k_copies := fun _wc15 : bool * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool * bool) (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)) =>
       (if fst a then AI0c.Split.sc_pc c = 2 else AI0c.Split.sc_pc c = 1) /\
       PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo (snd a);
     AI0c.AI0c.k_gamma_files :=
       fun (f : bool) (fs : AI0c.AI0c.fsnap) => fs = AI0c.Sentinels.files_lo f;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc16 : unit) (_wc17 : AI0c.AI0c.obsloc) (_wc18 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo))
         (_wc19 : AI0c.AI0c.Seg bool) =>
       PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo g;
     AI0c.AI0c.k_occurs :=
       fun (_wc20 : unit) (u : AI0c.AI0c.Seg bool)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)) =>
       AI0c.AI0c.sg_args u = [] /\
       (if AI0c.AI0c.sg_kind u then AI0c.Split.sc_pc c = 2 else AI0c.Split.sc_pc c = 1);
     AI0c.AI0c.k_segend :=
       fun (_wc21 : unit) (_wc22 : AI0c.AI0c.Seg bool)
         (c c' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)) =>
       AI0c.AI0c.PageStart (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) c /\
       AI0c.AI0c.PageEnd (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) c';
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc23 : unit)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo);
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr :=
       fun (_wc24 : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)) (_wc25 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_auxb_eq : forall b : bool,
  @AI0c.Sentinels.auxb b =
  (([97%Z], [if b then 1%Z else 0%Z]))
  := fun b => eq_refl.
Definition Sentinels_aux_ok_eq : forall e : list Z * list Z,
  @AI0c.Sentinels.aux_ok e =
  (match snd e with
   | [] => false
   | v :: _wc1 => (v =? 1)%Z
   end)
  := fun e => eq_refl.
Definition Sentinels_out_fw_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.out_fw b x =
  (match PS.Values.io_fs x with
   | [] => (1%Z, AI0c.Sentinels.hst 0 false [AI0c.Sentinels.auxb b] x)
   | e :: _wc1 =>
       if AI0c.Sentinels.aux_ok e
       then (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x)
       else (1%Z, AI0c.Sentinels.hst 0 false (PS.Values.io_fs x) x)
   end)
  := fun b x => eq_refl.
(* Version 12, part 2 (review 11, R11F-2, R11X-1): the bounds over twinK, the twins that keep
   what same_obs must keep (Keeps); adm_keeps along every chain of them, an admissible
   same_obs wherever Inv meets its own bounds, review 11's premise unsatisfiable
   (Proofs.v); review 11's CatConflict.v under version 11's bounds, and the cq0-shaped toy
   (Sentinels.v §I); and the objects they reach first. Generated by
   ~/.cache/lp-ai0c/v12/p2/gen/gen12.py (part 1's, unchanged) from spec_new.txt; the
   nineteen bindings above whose objects changed were reprinted from spec_changed.txt. *)
Definition Proofs_keeps_chain :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (c c' : AI0c.AI0c.conf R),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinK L R) c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.Proofs.keeps_chain.
Definition Proofs_keeps_admissible :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop),
         (forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         (forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c -> AI0c.AI0c.twinK L R c c' -> Inv c') ->
         (forall c : AI0c.AI0c.conf R,
         Inv c ->
         exists c0 c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c0 /\
         (c1 = c0 \/ AI0c.AI0c.twinK L R c0 c1) /\ AI0c.AI0c.Reach R c1 c) ->
         AI0c.AI0c.ObsAdmissible12 W L R Inv
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R) (AI0c.AI0c.twinK L R))
  := @AI0c.Proofs.keeps_admissible.
Definition Proofs_cat_conflict_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.twinK L R c c' ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         False
  := @AI0c.Proofs.cat_conflict_unsat.
Definition Proofs_endline_conflict_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinK L R c c' ->
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) <>
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c') -> False
  := @AI0c.Proofs.endline_conflict_unsat.
Definition Sentinels_cat_conflict11 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.Reached W R c ->
         AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll c c' ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         forall (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         ~ AI0c.Sentinels.ObsAdmissible11 W L R Inv same_obs
  := @AI0c.Sentinels.cat_conflict11.
Definition Sentinels_cat_conflict11_no_pass_no_kill :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.Reached W R c ->
         AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll c c' ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         forall (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         ~ AI0c.Sentinels.ai0c_pass_stmt11 E O W L R Inv same_obs battery members) /\
         (forall d : AI0c.AI0c.Doc,
         ~ AI0c.Sentinels.ai0c_kill_stmt11 E O W L R Inv same_obs d)
  := @AI0c.Sentinels.cat_conflict11_no_pass_no_kill.
Definition Sentinels_cq_no_admissible11 :
         AI0c.AI0c.twin13 AI0c.Sentinels.Rq AI0c.AI0c.LegalAll AI0c.Sentinels.q4 AI0c.Sentinels.q4b /\
         AI0c.AI0c.l_cat AI0c.Sentinels.Lq (AI0c.AI0c.store AI0c.Sentinels.Rq AI0c.Sentinels.q4) 64 <>
         AI0c.AI0c.l_cat AI0c.Sentinels.Lq (AI0c.AI0c.store AI0c.Sentinels.Rq AI0c.Sentinels.q4b) 64 /\
         (forall (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rq -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rq -> AI0c.AI0c.conf AI0c.Sentinels.Rq -> Prop),
         ~
         AI0c.Sentinels.ObsAdmissible11 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq Inv
         same_obs)
  := @AI0c.Sentinels.cq_no_admissible11.
Definition Sentinels_cq_no_pass_no_kill11 :
         forall (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rq -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rq -> AI0c.AI0c.conf AI0c.Sentinels.Rq -> Prop),
         (forall (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         ~
         AI0c.Sentinels.ai0c_pass_stmt11 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy
         AI0c.Sentinels.Lq AI0c.Sentinels.Rq Inv same_obs battery members) /\
         (forall d : AI0c.AI0c.Doc,
         ~
         AI0c.Sentinels.ai0c_kill_stmt11 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy
         AI0c.Sentinels.Lq AI0c.Sentinels.Rq Inv same_obs d)
  := @AI0c.Sentinels.cq_no_pass_no_kill11.
Definition Sentinels_cq_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg))
  := @AI0c.Sentinels.cq_admissible.
Definition Sentinels_cq_no_twin_after :
         forall (lg : AI0c.AI0c.Legality) (c' : AI0c.AI0c.conf AI0c.Sentinels.Rq),
         ~ AI0c.AI0c.twinD13 AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg AI0c.Sentinels.q4 c'
  := @AI0c.Sentinels.cq_no_twin_after.
Definition Sentinels_cq_twin_before :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.twinD13 AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg AI0c.Sentinels.q3 AI0c.Sentinels.q3b /\
         AI0c.Sentinels.q3b <> AI0c.Sentinels.q3 /\
         AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg AI0c.Sentinels.q3b
  := @AI0c.Sentinels.cq_twin_before.
Definition Sentinels_cq_page_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lq
         AI0c.Sentinels.Rq lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lq
         AI0c.Sentinels.Rq lg AI0c.Split.d0
  := @AI0c.Sentinels.cq_page_split.
Definition Sentinels_cq_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lq
         AI0c.Sentinels.Rq lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)) AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill13_v_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lq
         AI0c.Sentinels.Rq lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)) AI0c.Split.d0 /\
         (forall (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lq
         AI0c.Sentinels.Rq lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lq AI0c.Sentinels.Rq lg)) battery members)
  := @AI0c.Sentinels.cq_kill.
Definition Keeps_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.Keeps L R c c' =
  (AI0c.AI0c.disp_shape (AI0c.AI0c.dispatch R c) = AI0c.AI0c.disp_shape (AI0c.AI0c.dispatch R c') /\
   AI0c.AI0c.ev_shape (AI0c.AI0c.lev R c) = AI0c.AI0c.ev_shape (AI0c.AI0c.lev R c') /\
   AI0c.AI0c.pb R c = AI0c.AI0c.pb R c' /\
   option_map (map AI0c.AI0c.lv_shape) (AI0c.AI0c.l_stack L (AI0c.AI0c.store R c)) =
   option_map (map AI0c.AI0c.lv_shape) (AI0c.AI0c.l_stack L (AI0c.AI0c.store R c')) /\
   (AI0c.AI0c.hist_ok L R c <-> AI0c.AI0c.hist_ok L R c') /\
   (forall b : Z,
    AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b = AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b) /\
   AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) = AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c') /\
   AI0c.AI0c.dret R c = AI0c.AI0c.dret R c' /\ AI0c.AI0c.dcall R c = AI0c.AI0c.dcall R c')
  := fun L R c c' => eq_refl.
Definition twinK_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.twinK L R c c' =
  (AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll c c' /\ AI0c.AI0c.Keeps L R c c')
  := fun L R c c' => eq_refl.
Definition Sentinels_ObsAdmissible11_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
  @AI0c.Sentinels.ObsAdmissible11 W L R Inv same_obs =
  ((forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
    Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) /\
   (forall c c1 : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) /\
   (forall c c1 : AI0c.AI0c.conf R,
    Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) /\
   (forall c c' : AI0c.AI0c.conf R,
    AI0c.AI0c.Reached W R c -> AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll c c' -> Inv c') /\
   (forall c : AI0c.AI0c.conf R,
    Inv c ->
    exists c0 c1 : AI0c.AI0c.conf R,
      AI0c.AI0c.Reached W R c0 /\
      (c1 = c0 \/ AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll c0 c1) /\ AI0c.AI0c.Reach R c1 c) /\
   (forall c : AI0c.AI0c.conf R, same_obs c c) /\
   (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c) /\
   (forall c1 c2 c3 : AI0c.AI0c.conf R,
    same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3) /\
   (forall c c' : AI0c.AI0c.conf R,
    Inv c -> Inv c' -> AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll c c' -> same_obs c c') /\
   (forall c c' : AI0c.AI0c.conf R,
    Inv c ->
    Inv c' ->
    same_obs c c' ->
    Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
      (AI0c.AI0c.twin13 R AI0c.AI0c.LegalAll) c c') /\
   (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c'))
  := fun W L R Inv same_obs => eq_refl.
Definition Sentinels_ai0c_pass_stmt11_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
  @AI0c.Sentinels.ai0c_pass_stmt11 E O W L R Inv same_obs battery members =
  (AI0c.Sentinels.ObsAdmissible11 W L R Inv same_obs /\
   (exists K : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Treatment12 E O W L R Inv same_obs K /\
      AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery /\
      Forall
        (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.ReachesBody W L R K d /\
         AI0c.AI0c.TwinsHalt W L R Inv same_obs K d /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false) members))
  := fun E O W L R Inv same_obs battery members => eq_refl.
Definition Sentinels_ai0c_kill_stmt11_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.Sentinels.ai0c_kill_stmt11 E O W L R Inv same_obs d =
  (AI0c.Sentinels.ObsAdmissible11 W L R Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements13 W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition Sentinels_cq_store_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.cq_store c =
  ({|
     PS.Values.heap := PArray.make 4 PS.Values.empty_block;
     PS.Values.hp := AI0c.Split.sc_line c;
     PS.Values.fp := AI0c.Split.sc_col c;
     PS.Values.fsp :=
       Z.of_nat (AI0c.Split.sc_pc c) +
       (if ((AI0c.Split.sc_pc c =? 4) && AI0c.Split.sc_bit c)%bool then 10%Z else 0%Z);
     PS.Values.st_io := AI0c.Split.sc_io c
   |})
  := fun c => eq_refl.
Definition Sentinels_Rq_eq :
  @AI0c.Sentinels.Rq =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store := AI0c.Sentinels.cq_store;
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.pstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some (AI0c.AI0c.EvPush (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 []) 2)
       | 3 => None
       | 4 => Some (AI0c.AI0c.EvPop (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 []) 2)
       | S (S (S (S (S _wc2)))) => None
       end;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some true
       | S (S (S (S _wc4))) => None
       end;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DPage
       | S (S (S (S _wc5))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DPage
       | S (S (S (S _wc6))) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Sentinels.pg_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_Lq_eq :
  @AI0c.Sentinels.Lq =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       if ((PS.Values.fsp st =? 2)%Z || (PS.Values.fsp st =? 3)%Z)%bool
       then
        Some
          [AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 [];
           AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal]
       else Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => Some [];
     AI0c.AI0c.l_cat :=
       fun (st : PS.Values.state) (b : Z) =>
       if ((b =? 64)%Z && (PS.Values.fsp st =? 14)%Z)%bool
       then Some 11%Z
       else Some 12%Z;
     AI0c.AI0c.l_endlinechar := fun _wc5 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc6 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_q3_eq :
  @AI0c.Sentinels.q3 =
  ({|
     AI0c.Split.sc_pc := 3;
     AI0c.Split.sc_bit := true;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_q3b_eq :
  @AI0c.Sentinels.q3b =
  ({|
     AI0c.Split.sc_pc := 3;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_q4_eq :
  @AI0c.Sentinels.q4 =
  ({|
     AI0c.Split.sc_pc := 4;
     AI0c.Split.sc_bit := true;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_q4b_eq :
  @AI0c.Sentinels.q4b =
  ({|
     AI0c.Split.sc_pc := 4;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
(* Version 13, part 1 (review 12, R12K-1, R12K-2): the alternative-outcome kernel class (Alt,
   EndsAlt, PEndedAlt, Decision, agree, over_alts, loop_dec, retry as loop_dec's verdict,
   AltHolds, StatesTriple, one_alt) and its tests; the KILL with its split as a conjunct and
   the verdict-only strength (BodySplitV, PageSplitV, ai0c_kill_v_stmt) with their theorems;
   the one-alternative cases (loop_one_alt, sound_one_alt, res_one_alt); and Sentinels.v §H
   (c), review 12's Rc.v ported. Generated by ~/.cache/lp-ai0c/v13/p1/gen/gen12.py (version
   12's, unchanged) from spec_new.txt; the thirteen bindings above whose objects changed were
   reprinted from spec_changed2.txt (and Sentinels_kill68_refuted, whose statement wrote the
   KILL out, and LoopTable_agrees_eq, whose match lists Why's constructors), kverdict_of_eq was
   dropped with kverdict_of, and res, q0 and q0', which the new statements reach, are pinned
   after them (spec_new2.txt), then loop_dec_S and over_alts_iff, with cont and graded_k
   (spec_new3.txt), and the test alt_files_agree with its toy (spec_new4.txt). *)
Definition AI0c_Alt_ind :
         forall (X : Type) (P : AI0c.AI0c.Alt X -> Prop),
         (forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (x : X),
         P (AI0c.AI0c.AExact rc pdf err x)) ->
         (forall (rc0 : bool) (x : X), P (AI0c.AI0c.ARc rc0 x)) ->
         forall a : AI0c.AI0c.Alt X, P a
  := @AI0c.AI0c.Alt_ind.
Definition alt_map_eq : forall (X Y : Type) (g : X -> Y) (al : AI0c.AI0c.Alt X),
  @AI0c.AI0c.alt_map X Y g al =
  (match al with
   | AI0c.AI0c.AExact rc pdf err x => AI0c.AI0c.AExact rc pdf err (g x)
   | AI0c.AI0c.ARc rc0 x => AI0c.AI0c.ARc rc0 (g x)
   end)
  := fun X Y g al => eq_refl.
Definition AI0c_Decision_ind :
         forall P : AI0c.AI0c.Decision -> Prop,
         (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         P (AI0c.AI0c.DDecided v e)) ->
         (forall w : AI0c.AI0c.Why, P (AI0c.AI0c.DOutside w)) ->
         forall d : AI0c.AI0c.Decision, P d
  := @AI0c.AI0c.Decision_ind.
Definition dec_kverdict_eq : forall dc : AI0c.AI0c.Decision,
  @AI0c.AI0c.dec_kverdict dc =
  (match dc with
   | AI0c.AI0c.DDecided AI0c.AI0c.VCompiles _wc1 => AI0c.AI0c.KReady
   | AI0c.AI0c.DDecided (AI0c.AI0c.VFails rc pdf) e => AI0c.AI0c.KNotReady rc pdf e
   | AI0c.AI0c.DOutside w => AI0c.AI0c.KOutside w
   end)
  := fun dc => eq_refl.
Definition zs_eqb_eq :
  @AI0c.AI0c.zs_eqb =
  (fix zs_eqb (x y : list Z) {struct x} : bool :=
     match x with
     | [] => match y with
             | [] => true
             | _wc1 :: _wc2 => false
             end
     | a :: x' =>
         match y with
         | [] => false
         | b :: y' => ((a =? b)%Z && zs_eqb x' y')%bool
         end
     end)
  := eq_refl.
Definition zss_eqb_eq :
  @AI0c.AI0c.zss_eqb =
  (fix zss_eqb (x y : list (list Z)) {struct x} : bool :=
     match x with
     | [] => match y with
             | [] => true
             | _wc1 :: _wc2 => false
             end
     | a :: x' =>
         match y with
         | [] => false
         | b :: y' => (AI0c.AI0c.zs_eqb a b && zss_eqb x' y')%bool
         end
     end)
  := eq_refl.
Definition err_eqb_eq : forall x y : option AI0c.AI0c.ErrInfo,
  @AI0c.AI0c.err_eqb x y =
  (match x with
   | Some e1 =>
       match y with
       | Some e2 =>
           (AI0c.AI0c.zs_eqb (AI0c.AI0c.er_msg e1) (AI0c.AI0c.er_msg e2) &&
            AI0c.AI0c.zss_eqb (AI0c.AI0c.er_context e1) (AI0c.AI0c.er_context e2) &&
            match AI0c.AI0c.er_line e1 with
            | Some l1 =>
                match AI0c.AI0c.er_line e2 with
                | Some l2 => (l1 =? l2)%Z
                | None => false
                end
            | None =>
                match AI0c.AI0c.er_line e2 with
                | Some _wc1 => false
                | None => true
                end
            end)%bool
       | None => false
       end
   | None => match y with
             | Some _wc2 => false
             | None => true
             end
   end)
  := fun x y => eq_refl.
Definition verdict_eqb_eq : forall v1 v2 : AI0c.AI0c.Verdict,
  @AI0c.AI0c.verdict_eqb v1 v2 =
  (match v1 with
   | AI0c.AI0c.VCompiles =>
       match v2 with
       | AI0c.AI0c.VCompiles => true
       | AI0c.AI0c.VFails _wc1 _wc2 => false
       end
   | AI0c.AI0c.VFails rc1 pdf1 =>
       match v2 with
       | AI0c.AI0c.VCompiles => false
       | AI0c.AI0c.VFails rc2 pdf2 => ((rc1 =? rc2)%Z && Bool.eqb pdf1 pdf2)%bool
       end
   end)
  := fun v1 v2 => eq_refl.
Definition dec_eqb_eq : forall d1 d2 : AI0c.AI0c.Decision,
  @AI0c.AI0c.dec_eqb d1 d2 =
  (match d1 with
   | AI0c.AI0c.DDecided v1 e1 =>
       match d2 with
       | AI0c.AI0c.DDecided v2 e2 =>
           (AI0c.AI0c.verdict_eqb v1 v2 && AI0c.AI0c.err_eqb e1 e2)%bool
       | AI0c.AI0c.DOutside _wc1 => false
       end
   | AI0c.AI0c.DOutside _wc2 => false
   end)
  := fun d1 d2 => eq_refl.
Definition agree_eq :
  @AI0c.AI0c.agree =
  (fix agree (ds : list AI0c.AI0c.Decision) : AI0c.AI0c.Decision :=
     match ds with
     | [] => AI0c.AI0c.DOutside AI0c.AI0c.WAlternatives
     | [d] => d
     | d :: (_wc1 :: _wc2) as ds' =>
         match d with
         | AI0c.AI0c.DDecided _wc3 _wc4 =>
             match agree ds' with
             | AI0c.AI0c.DDecided v0 e0 =>
                 if AI0c.AI0c.dec_eqb d (AI0c.AI0c.DDecided v0 e0)
                 then d
                 else AI0c.AI0c.DOutside AI0c.AI0c.WAlternatives
             | AI0c.AI0c.DOutside w => AI0c.AI0c.DOutside w
             end
         | AI0c.AI0c.DOutside w => AI0c.AI0c.DOutside w
         end
     end)
  := eq_refl.
Definition over_alts_eq : forall (Fx : Type) (r : AI0c.AI0c.PassRes Fx)
         (k : AI0c.AI0c.Alt Fx -> AI0c.AI0c.Decision),
  @AI0c.AI0c.over_alts Fx r k =
  (match r with
   | AI0c.AI0c.POutside w => AI0c.AI0c.DOutside w
   | AI0c.AI0c.PEnded rc pdf err f => k (AI0c.AI0c.AExact rc pdf err f)
   | AI0c.AI0c.PEndedRc rc0 f => k (AI0c.AI0c.ARc rc0 f)
   | AI0c.AI0c.PEndedAlt alts => AI0c.AI0c.agree (map k alts)
   end)
  := fun Fx r k => eq_refl.
Definition loop_dec_eq :
  @AI0c.AI0c.loop_dec =
  (fix loop_dec
     (Fx : Type) (pass : Fx -> AI0c.AI0c.PassRes Fx) (left : nat) 
     (f : Fx) {struct left} : AI0c.AI0c.Decision :=
     match left with
     | 0 => AI0c.AI0c.DOutside AI0c.AI0c.WFuel
     | S left' =>
         AI0c.AI0c.over_alts (pass f)
           (fun al : AI0c.AI0c.Alt Fx =>
            match al with
            | AI0c.AI0c.AExact rc pdf err f' =>
                if (rc =? 0)%Z
                then
                 AI0c.AI0c.over_alts (pass f')
                   (fun al2 : AI0c.AI0c.Alt Fx =>
                    match al2 with
                    | AI0c.AI0c.AExact rc2 pdf2 err2 _wc1 =>
                        AI0c.AI0c.DDecided (AI0c.AI0c.verdict_of rc2 pdf2) err2
                    | AI0c.AI0c.ARc _wc2 _wc3 => AI0c.AI0c.DOutside AI0c.AI0c.WUngraded
                    end)
                else
                 match left' with
                 | 0 => AI0c.AI0c.DDecided (AI0c.AI0c.VFails rc pdf) err
                 | S _wc4 => loop_dec Fx pass left' f'
                 end
            | AI0c.AI0c.ARc true f' =>
                AI0c.AI0c.over_alts (pass f')
                  (fun al2 : AI0c.AI0c.Alt Fx =>
                   match al2 with
                   | AI0c.AI0c.AExact rc2 pdf2 err2 _wc5 =>
                       AI0c.AI0c.DDecided (AI0c.AI0c.verdict_of rc2 pdf2) err2
                   | AI0c.AI0c.ARc _wc6 _wc7 => AI0c.AI0c.DOutside AI0c.AI0c.WUngraded
                   end)
            | AI0c.AI0c.ARc false f' =>
                match left' with
                | 0 => AI0c.AI0c.DOutside AI0c.AI0c.WUngraded
                | S _wc8 => loop_dec Fx pass left' f'
                end
            end)
     end)
  := eq_refl.
Definition one_alt_eq : forall (Fx : Type) (r : AI0c.AI0c.PassRes Fx),
  @AI0c.AI0c.one_alt Fx r =
  (match r with
   | AI0c.AI0c.POutside w => AI0c.AI0c.POutside w
   | AI0c.AI0c.PEnded rc pdf err f => AI0c.AI0c.PEndedAlt [AI0c.AI0c.AExact rc pdf err f]
   | AI0c.AI0c.PEndedRc rc0 f => AI0c.AI0c.PEndedAlt [AI0c.AI0c.ARc rc0 f]
   | AI0c.AI0c.PEndedAlt alts => AI0c.AI0c.PEndedAlt alts
   end)
  := fun Fx r => eq_refl.
Definition AltHolds_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (al : AI0c.AI0c.Alt (AI0c.AI0c.kF K)) (rc : Z) (pdf : bool)
         (err : option AI0c.AI0c.ErrInfo) (fs : AI0c.AI0c.fsnap),
  @AI0c.AI0c.AltHolds L R K al rc pdf err fs =
  (match al with
   | AI0c.AI0c.AExact rc' pdf' err' f =>
       rc = rc' /\ pdf = pdf' /\ err = err' /\ AI0c.AI0c.k_gamma_files K f fs
   | AI0c.AI0c.ARc rc0 f => (rc =? 0)%Z = rc0 /\ AI0c.AI0c.k_gamma_files K f fs
   end)
  := fun L R K al rc pdf err fs => eq_refl.
Definition StatesTriple_eq : forall (Fx : Type) (r : AI0c.AI0c.PassRes Fx),
  @AI0c.AI0c.StatesTriple Fx r =
  (match r with
   | AI0c.AI0c.POutside _wc1 => True
   | AI0c.AI0c.PEnded _wc2 _wc3 _wc4 _wc5 => True
   | AI0c.AI0c.PEndedRc _wc6 _wc7 => False
   | AI0c.AI0c.PEndedAlt _wc8 => False
   end)
  := fun Fx r => eq_refl.
Definition BodySplitV_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.BodySplitV E O W L R Inv same_obs d =
  (exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
     AI0c.AI0c.RunsAs E O W d ro fs /\
     (forall c : AI0c.AI0c.conf R,
      AI0c.AI0c.NotLate L R d (AI0c.AI0c.pass_io W d fs) c ->
      AI0c.AI0c.AtBoundary L R c ->
      exists c' : AI0c.AI0c.conf R,
        Inv c' /\
        same_obs c c' /\
        (exists
           (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) 
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.GradedIn E O W R d ro c v e /\
           AI0c.AI0c.GradedIn E O W R d ro c' v' e' /\ v <> v')))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition PageSplitV_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.PageSplitV E O W L R Inv same_obs d =
  (exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c_b c_s : AI0c.AI0c.conf R),
     AI0c.AI0c.RunsAs E O W d ro fs /\
     AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c_b /\
     AI0c.AI0c.BodyStart L R d c_b /\
     AI0c.AI0c.Reach R c_b c_s /\
     AI0c.AI0c.PageStart R c_s /\
     (exists c' : AI0c.AI0c.conf R,
        Inv c' /\
        same_obs c_s c' /\
        (exists
           (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) 
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
           AI0c.AI0c.GradedIn E O W R d ro c_s v e /\
           AI0c.AI0c.GradedIn E O W R d ro c' v' e' /\ v <> v')))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition ai0c_kill_v_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_kill_v_stmt E O W L R lg Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   AI0c.AI0c.DecisionSplitV E O W L R lg d /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R lg Inv same_obs d => eq_refl.
Definition toy_alt_eq : forall f : nat,
  @AI0c.AI0c.toy_alt f =
  (match f with
   | 0 => AI0c.AI0c.PEndedAlt [AI0c.AI0c.ARc true 1; AI0c.AI0c.ARc false 1]
   | S _wc1 => AI0c.AI0c.PEnded 0 true None (S f)
   end)
  := fun f => eq_refl.
Definition toy_alt_exact_eq : forall f : nat,
  @AI0c.AI0c.toy_alt_exact f =
  (match f with
   | 0 =>
       AI0c.AI0c.PEndedAlt
         [AI0c.AI0c.AExact 0 true None 1;
          AI0c.AI0c.AExact 1 false
            (Some
               {|
                 AI0c.AI0c.er_msg := [1%Z]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := None
               |}) 1]
   | S _wc1 => AI0c.AI0c.PEnded 0 true None (S f)
   end)
  := fun f => eq_refl.
Definition toy_alt_split_eq : forall f : nat,
  @AI0c.AI0c.toy_alt_split f =
  (match f with
   | 0 => AI0c.AI0c.PEndedAlt [AI0c.AI0c.ARc true 1; AI0c.AI0c.ARc false 1]
   | 1 => AI0c.AI0c.PEnded 1 false None 2
   | S (S _wc1) => AI0c.AI0c.PEnded 0 true None (S f)
   end)
  := fun f => eq_refl.
Definition toy_alt_cause_eq : forall f : nat,
  @AI0c.AI0c.toy_alt_cause f =
  (match f with
   | 0 => AI0c.AI0c.PEnded 0 true None 1
   | S _wc1 =>
       AI0c.AI0c.PEndedAlt
         [AI0c.AI0c.AExact 0 true None (S f);
          AI0c.AI0c.AExact 0 true
            (Some
               {|
                 AI0c.AI0c.er_msg := [5%Z]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := None
               |}) (S f)]
   end)
  := fun f => eq_refl.
Definition toy_alt_empty_eq : forall _wc1 : nat,
  @AI0c.AI0c.toy_alt_empty _wc1 =
  (AI0c.AI0c.PEndedAlt [])
  := fun _wc1 => eq_refl.
Definition toy_alt_last_eq : forall f : nat,
  @AI0c.AI0c.toy_alt_last f =
  (AI0c.AI0c.PEndedAlt [AI0c.AI0c.ARc false (S f); AI0c.AI0c.AExact 1 false None (S f)])
  := fun f => eq_refl.
Definition toy_alt_one_eq : forall f : nat,
  @AI0c.AI0c.toy_alt_one f =
  (AI0c.AI0c.PEndedAlt
     [AI0c.AI0c.AExact (Z.of_nat f + 1) false
        (Some
           {|
             AI0c.AI0c.er_msg := [Z.of_nat f];
             AI0c.AI0c.er_context := [];
             AI0c.AI0c.er_line := None
           |}) (S f)])
  := fun f => eq_refl.
Definition AI0c_alt_agree :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt 0 = AI0c.AI0c.KReady
  := @AI0c.AI0c.alt_agree.
Definition AI0c_alt_exact_agree :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_exact 0 = AI0c.AI0c.KReady
  := @AI0c.AI0c.alt_exact_agree.
Definition AI0c_alt_split :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_split 0 =
         AI0c.AI0c.KOutside AI0c.AI0c.WAlternatives
  := @AI0c.AI0c.alt_split.
Definition AI0c_alt_cause :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_cause 0 =
         AI0c.AI0c.KOutside AI0c.AI0c.WAlternatives
  := @AI0c.AI0c.alt_cause.
Definition AI0c_alt_empty :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_empty 0 =
         AI0c.AI0c.KOutside AI0c.AI0c.WAlternatives
  := @AI0c.AI0c.alt_empty.
Definition AI0c_alt_ungraded_last :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_last 0 = AI0c.AI0c.KOutside AI0c.AI0c.WUngraded
  := @AI0c.AI0c.alt_ungraded_last.
Definition AI0c_alt_one :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_one 0 =
         AI0c.AI0c.KNotReady 3 false
         (Some
         {|
         AI0c.AI0c.er_msg := [2%Z]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := None
         |})
  := @AI0c.AI0c.alt_one.
Definition Proofs_kill_of_splits :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) ->
         AI0c.AI0c.BodySplit E O W L R Inv same_obs d \/
         AI0c.AI0c.PageSplit E O W L R Inv same_obs d ->
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_of_splits.
Definition Proofs_kill_iff_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d <->
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         (AI0c.AI0c.BodySplit E O W L R Inv same_obs d \/
         AI0c.AI0c.PageSplit E O W L R Inv same_obs d)
  := @AI0c.Proofs.kill_iff_split.
Definition Proofs_kill_v12 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d ->
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         (forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true)
  := @AI0c.Proofs.kill_v12.
Definition Proofs_body_split_of_v :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.BodySplitV E O W L R Inv same_obs d ->
         AI0c.AI0c.BodySplit E O W L R Inv same_obs d
  := @AI0c.Proofs.body_split_of_v.
Definition Proofs_page_split_of_v :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.PageSplitV E O W L R Inv same_obs d ->
         AI0c.AI0c.PageSplit E O W L R Inv same_obs d
  := @AI0c.Proofs.page_split_of_v.
Definition Proofs_kill_v_of_splits :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) ->
         AI0c.AI0c.BodySplitV E O W L R Inv same_obs d \/
         AI0c.AI0c.PageSplitV E O W L R Inv same_obs d ->
         AI0c.AI0c.ai0c_kill12_v_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_v_of_splits.
Definition Proofs_kill_v_iff_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill12_v_stmt E O W L R Inv same_obs d <->
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         (AI0c.AI0c.BodySplitV E O W L R Inv same_obs d \/
         AI0c.AI0c.PageSplitV E O W L R Inv same_obs d)
  := @AI0c.Proofs.kill_v_iff_split.
Definition Proofs_kill_v_kill :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill12_v_stmt E O W L R Inv same_obs d ->
         AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d
  := @AI0c.Proofs.kill_v_kill.
Definition Proofs_loop_one_alt :
         forall (Fx : Type) (p : Fx -> AI0c.AI0c.PassRes Fx) (n : nat) (f : Fx),
         AI0c.AI0c.loop_dec (fun x : Fx => AI0c.AI0c.one_alt (p x)) n f =
         AI0c.AI0c.loop_dec p n f /\
         AI0c.AI0c.retry (fun x : Fx => AI0c.AI0c.one_alt (p x)) n f = AI0c.AI0c.retry p n f
  := @AI0c.Proofs.loop_one_alt.
Definition Proofs_sound_one_alt :
         forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R)
         (endP : AI0c.AI0c.conf R -> Prop) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R) (rc : Z)
         (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (w : AI0c.AI0c.kWr K)
         (rc0 : bool) (w' : AI0c.AI0c.kWr K),
         (AI0c.AI0c.SoundRes O L R K endP u a c (AI0c.AI0c.Ends rc pdf err w) <->
         AI0c.AI0c.SoundRes O L R K endP u a c
         (AI0c.AI0c.EndsAlt [AI0c.AI0c.AExact rc pdf err w])) /\
         (AI0c.AI0c.SoundRes O L R K endP u a c (AI0c.AI0c.EndsRc rc0 w') <->
         AI0c.AI0c.SoundRes O L R K endP u a c (AI0c.AI0c.EndsAlt [AI0c.AI0c.ARc rc0 w']))
  := @AI0c.Proofs.sound_one_alt.
Definition Proofs_res_one_alt :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (w : AI0c.AI0c.kWr K) (rc0 : bool) (w' : AI0c.AI0c.kWr K),
         AI0c.AI0c.res L R K n B [] [] fr a (AI0c.AI0c.EndsAlt [AI0c.AI0c.AExact rc pdf err w]) =
         AI0c.AI0c.one_alt (AI0c.AI0c.res L R K n B [] [] fr a (AI0c.AI0c.Ends rc pdf err w)) /\
         AI0c.AI0c.res L R K n B [] [] fr a (AI0c.AI0c.EndsAlt [AI0c.AI0c.ARc rc0 w']) =
         AI0c.AI0c.one_alt (AI0c.AI0c.res L R K n B [] [] fr a (AI0c.AI0c.EndsRc rc0 w'))
  := @AI0c.Proofs.res_one_alt.
Definition Sentinels_out_rc_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.out_rc b x =
  (match PS.Values.io_fs x with
   | [] =>
       if b
       then (0%Z, AI0c.Sentinels.hst 0 true [AI0c.Sentinels.aux1] x)
       else (1%Z, AI0c.Sentinels.hst 1 false [AI0c.Sentinels.aux1] x)
   | _wc1 :: _wc2 => (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x)
   end)
  := fun b x => eq_refl.
Definition Sentinels_Krc_eq :
  @AI0c.Sentinels.Krc =
  ({|
     AI0c.AI0c.kA := bool * bool;
     AI0c.AI0c.kF := bool;
     AI0c.AI0c.kWr := bool * option bool;
     AI0c.AI0c.kSK := bool;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => false;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : bool) => Some (false, f);
     AI0c.AI0c.k_apply :=
       fun (a : bool * bool) (w : bool * option bool) =>
       (fst w, match snd w with
               | Some h => h
               | None => snd a
               end);
     AI0c.AI0c.k_files := fun a : bool * bool => snd a;
     AI0c.AI0c.k_cut :=
       fun (_wc3 : unit) (a : bool * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := false; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Post (true, None) (fun _wc4 : bool * bool => []));
          (false, AI0c.AI0c.Post (true, None) (fun _wc5 : bool * bool => []))]);
        ({| AI0c.AI0c.key_kind := true; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None (true, Some true));
          (false,
           AI0c.AI0c.EndsAlt
             [AI0c.AI0c.AExact 0 true None (true, Some true);
              AI0c.AI0c.AExact 1 false
                (Some
                   {|
                     AI0c.AI0c.er_msg := [1%Z];
                     AI0c.AI0c.er_context := [];
                     AI0c.AI0c.er_line := None
                   |}) (true, Some true)])])];
     AI0c.AI0c.k_key_agrees := fun (_wc6 : bool * bool) (_wc7 : AI0c.AI0c.Key bool unit) => true;
     AI0c.AI0c.k_sk_eqb := Bool.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : bool) (a : bool * bool) (_wc8 : AI0c.AI0c.Seg bool) =>
       Some (Bool.eqb g (snd a));
     AI0c.AI0c.k_cap_ok :=
       fun (_wc9 : bool * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc10 :: _wc11 => false
       end;
     AI0c.AI0c.k_depth := fun _wc12 : bool * bool => 1;
     AI0c.AI0c.k_open := fun _wc13 : bool * bool => [];
     AI0c.AI0c.k_popped := fun _wc14 : bool * bool => None;
     AI0c.AI0c.k_copies := fun _wc15 : bool * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool * bool) (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)) =>
       (if fst a then AI0c.Split.sc_pc c = 2 else AI0c.Split.sc_pc c = 1) /\
       PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo (snd a);
     AI0c.AI0c.k_gamma_files :=
       fun (f : bool) (fs : AI0c.AI0c.fsnap) => fs = AI0c.Sentinels.files_lo f;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc16 : unit) (_wc17 : AI0c.AI0c.obsloc) (_wc18 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc))
         (_wc19 : AI0c.AI0c.Seg bool) =>
       PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo g;
     AI0c.AI0c.k_occurs :=
       fun (_wc20 : unit) (u : AI0c.AI0c.Seg bool)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)) =>
       AI0c.AI0c.sg_args u = [] /\
       (if AI0c.AI0c.sg_kind u then AI0c.Split.sc_pc c = 2 else AI0c.Split.sc_pc c = 1);
     AI0c.AI0c.k_segend :=
       fun (_wc21 : unit) (_wc22 : AI0c.AI0c.Seg bool)
         (c c' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)) =>
       AI0c.AI0c.PageStart (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) c /\
       AI0c.AI0c.PageEnd (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) c';
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc23 : unit)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc);
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr :=
       fun (_wc24 : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)) (_wc25 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_rc_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg))
         AI0c.Sentinels.Krc /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)
         AI0c.Sentinels.Krc AI0c.Split.d0) = false /\
         ~
         (forall (cfg : AI0c.AI0c.kCfg AI0c.Sentinels.Krc) (B : AI0c.AI0c.kBody AI0c.Sentinels.Krc)
         (f : AI0c.AI0c.kF AI0c.Sentinels.Krc)
         (alts : list (AI0c.AI0c.Alt (AI0c.AI0c.kF AI0c.Sentinels.Krc))),
         AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) AI0c.Sentinels.Krc
         cfg B f <> AI0c.AI0c.PEndedAlt alts)
  := @AI0c.Sentinels.rc_treatment.
Definition Sentinels_rc_no_kill :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg AI0c.Split.d0 /\
         (forall (Inv' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) -> Prop)
         (same_obs' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) ->
         AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) -> Prop),
         ~
         AI0c.AI0c.ai0c_kill13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg Inv'
         same_obs' AI0c.Split.d0)
  := @AI0c.Sentinels.rc_no_kill.
Definition Sentinels_rc_pass :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) []
         [AI0c.Split.d0]
  := @AI0c.Sentinels.rc_pass.
Definition Sentinels_rc_v12_outside :
         forall (lg : AI0c.AI0c.Legality)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)),
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (alts : list (AI0c.AI0c.Alt (AI0c.AI0c.kF K))),
         AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K cfg B f <>
         AI0c.AI0c.PEndedAlt alts) ->
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K
         AI0c.Split.d0) = true
  := @AI0c.Sentinels.rc_v12_outside.
Definition Sentinels_rc_kill12 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc),
         AI0c.AI0c.Obligations (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0 /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0
         AI0c.Split.d0) = false) /\
         (forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc),
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (alts : list (AI0c.AI0c.Alt (AI0c.AI0c.kF K))),
         AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K cfg B f <>
         AI0c.AI0c.PEndedAlt alts) ->
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K
         AI0c.Split.d0) = true)
  := @AI0c.Sentinels.rc_kill12.
Definition Sentinels_rc_twins_grade_alike :
         AI0c.AI0c.GradedIn (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) AI0c.Split.d0 (AI0c.AI0c.RLoop 0) AI0c.Sentinels.q0
         AI0c.AI0c.VCompiles None /\
         AI0c.AI0c.GradedIn (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) AI0c.Split.d0 (AI0c.AI0c.RLoop 0) AI0c.Sentinels.q0'
         AI0c.AI0c.VCompiles None /\
         AI0c.AI0c.Protocol (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.d0 AI0c.AI0c.VCompiles None
  := @AI0c.Sentinels.rc_twins_grade_alike.
Definition Sentinels_rc_summary :
         forall lg : AI0c.AI0c.Legality,
         (AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc),
         AI0c.AI0c.Obligations (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0 /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K0
         AI0c.Split.d0) = false) /\
         (forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc),
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (alts : list (AI0c.AI0c.Alt (AI0c.AI0c.kF K))),
         AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K cfg B f <>
         AI0c.AI0c.PEndedAlt alts) ->
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) K
         AI0c.Split.d0) = true)) /\
         ~
         AI0c.AI0c.DecisionSplit13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg AI0c.Split.d0 /\
         (forall (Inv' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) -> Prop)
         (same_obs' : AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) ->
         AI0c.AI0c.conf (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) -> Prop),
         ~
         AI0c.AI0c.ai0c_kill13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg Inv'
         same_obs' AI0c.Split.d0) /\
         AI0c.AI0c.ai0c_pass13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_rc) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_rc) lg)) []
         [AI0c.Split.d0]
  := @AI0c.Sentinels.rc_summary.
Definition res_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.res L R K =
  (fix fold
     (n : nat) (B : AI0c.AI0c.kBody K) (wl : list (AI0c.AI0c.Item L R K))
     (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) {struct n} :
       AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match wl with
     | [] => AI0c.AI0c.pass_of_leaves acc
     | (fr, a) :: wl' =>
         match n with
         | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
         | S n' =>
             match AI0c.AI0c.k_popped K a with
             | Some d =>
                 match fr with
                 | [] => AI0c.AI0c.POutside AI0c.AI0c.WHole
                 | (d', k) :: fr' =>
                     if d =? d'
                     then res n' B wl' acc fr' a (k a)
                     else AI0c.AI0c.POutside AI0c.AI0c.WHole
                 end
             | None =>
                 if negb (AI0c.AI0c.nat_list_eqb (AI0c.AI0c.k_open K a) (map fst fr))
                 then AI0c.AI0c.POutside AI0c.AI0c.WHole
                 else
                  match AI0c.AI0c.k_cut K B a with
                  | AI0c.AI0c.CutSeg u =>
                      match AI0c.AI0c.lookup L R K (AI0c.AI0c.sg_kind u) a with
                      | Some cs =>
                          if AI0c.AI0c.K_cases <? length cs
                          then AI0c.AI0c.POutside AI0c.AI0c.WTooManyCases
                          else
                           match AI0c.AI0c.select L R K a u cs with
                           | AI0c.AI0c.SelOk _ r => res n' B wl' acc fr a r
                           | AI0c.AI0c.SelNone _ => AI0c.AI0c.POutside AI0c.AI0c.WNoCase
                           | AI0c.AI0c.SelUndecided _ => AI0c.AI0c.POutside AI0c.AI0c.WUndecided
                           end
                      | None => AI0c.AI0c.POutside AI0c.AI0c.WNoSummary
                      end
                  | AI0c.AI0c.CutBodyEnd => AI0c.AI0c.POutside AI0c.AI0c.WNoEnd
                  | AI0c.AI0c.CutStuck => AI0c.AI0c.POutside AI0c.AI0c.WCut
                  end
             end
         end
     end
   with res
     (n : nat) (B : AI0c.AI0c.kBody K) (wl : list (AI0c.AI0c.Item L R K))
     (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr : list (AI0c.AI0c.Frame L R K))
     (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) {struct n} :
       AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match n with
     | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
     | S n' =>
         match r with
         | AI0c.AI0c.Post w d =>
             if AI0c.AI0c.k_cap_ok K a (d a)
             then fold n' B ((fr, AI0c.AI0c.k_apply K a w) :: wl) acc
             else AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Ends rc pdf err w =>
             fold n' B wl
               (acc ++
                [AI0c.AI0c.PEnded rc pdf err (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))])
         | AI0c.AI0c.EndsRc rc0 w =>
             fold n' B wl
               (acc ++ [AI0c.AI0c.PEndedRc rc0 (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))])
         | AI0c.AI0c.EndsAlt alts =>
             fold n' B wl
               (acc ++
                [AI0c.AI0c.PEndedAlt
                   (map
                      (AI0c.AI0c.alt_map
                         (fun w : AI0c.AI0c.kWr K =>
                          AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))) alts)])
         | AI0c.AI0c.Branches b bs =>
             if AI0c.AI0c.br_caps_ok L R K a (b :: bs)
             then
              fold n' B (AI0c.AI0c.br_items L R K fr a (b :: bs) ++ wl)
                (acc ++ AI0c.AI0c.br_leaves L R K a (b :: bs))
             else AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Hole _wc1 _wc2 w_h k =>
             let a_h := AI0c.AI0c.k_apply K a w_h in
             fold n' B (((AI0c.AI0c.k_depth K a_h, k) :: fr, a_h) :: wl) acc
         end
     end
   for
   res)
  := fun L R K => eq_refl.
Definition Sentinels_q0_eq :
  @AI0c.Sentinels.q0 =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := true;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_q0'_eq :
  @AI0c.Sentinels.q0' =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Proofs_loop_dec_S :
         forall (Fx : Type) (pass : Fx -> AI0c.AI0c.PassRes Fx) (n : nat) (f : Fx),
         AI0c.AI0c.loop_dec pass (S n) f =
         AI0c.AI0c.over_alts (pass f) (AI0c.Proofs.cont pass n)
  := @AI0c.Proofs.loop_dec_S.
Definition Proofs_over_alts_iff :
         forall (Fx : Type) (alts : list (AI0c.AI0c.Alt Fx))
         (k : AI0c.AI0c.Alt Fx -> AI0c.AI0c.Decision) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.over_alts (AI0c.AI0c.PEndedAlt alts) k = AI0c.AI0c.DDecided v e <->
         alts <> [] /\
         (forall al : AI0c.AI0c.Alt Fx, In al alts -> k al = AI0c.AI0c.DDecided v e)
  := @AI0c.Proofs.over_alts_iff.
Definition Proofs_cont_eq : forall (Fx : Type) (pass : Fx -> AI0c.AI0c.PassRes Fx) (left' : nat)
         (al : AI0c.AI0c.Alt Fx),
  @AI0c.Proofs.cont Fx pass left' al =
  (match al with
   | AI0c.AI0c.AExact rc pdf err f' =>
       if (rc =? 0)%Z
       then AI0c.AI0c.over_alts (pass f') AI0c.Proofs.graded_k
       else
        match left' with
        | 0 => AI0c.AI0c.DDecided (AI0c.AI0c.VFails rc pdf) err
        | S _wc1 => AI0c.AI0c.loop_dec pass left' f'
        end
   | AI0c.AI0c.ARc true f' => AI0c.AI0c.over_alts (pass f') AI0c.Proofs.graded_k
   | AI0c.AI0c.ARc false f' =>
       match left' with
       | 0 => AI0c.AI0c.DOutside AI0c.AI0c.WUngraded
       | S _wc2 => AI0c.AI0c.loop_dec pass left' f'
       end
   end)
  := fun Fx pass left' al => eq_refl.
Definition Proofs_graded_k_eq : forall (Fx : Type) (al : AI0c.AI0c.Alt Fx),
  @AI0c.Proofs.graded_k Fx al =
  (match al with
   | AI0c.AI0c.AExact rc2 pdf2 err2 _wc1 => AI0c.AI0c.DDecided (AI0c.AI0c.verdict_of rc2 pdf2) err2
   | AI0c.AI0c.ARc _wc2 _wc3 => AI0c.AI0c.DOutside AI0c.AI0c.WUngraded
   end)
  := fun Fx al => eq_refl.
Definition toy_alt_files_eq : forall f : nat,
  @AI0c.AI0c.toy_alt_files f =
  (match f with
   | 0 => AI0c.AI0c.PEndedAlt [AI0c.AI0c.ARc true 1; AI0c.AI0c.ARc false 2]
   | S _wc1 => AI0c.AI0c.PEnded 0 true None (S f)
   end)
  := fun f => eq_refl.
Definition AI0c_alt_files_agree :
         AI0c.AI0c.protocol_loop AI0c.AI0c.toy_alt_files 0 = AI0c.AI0c.KReady
  := @AI0c.AI0c.alt_files_agree.

(* Version 13, part 2a (review 12, R12C-1 = R12W-1, R12W-2..6, R12C-3, R12T-2; brief §2): the
   decision kinds and the legality parameter (DKind, Legality), the Resumable's dret, DecRet,
   dec_segments_stmt, twinD, pdfTeX_L (LStep, LReach, LHalts, LReached), version 13's bounds,
   closure, treatment, PASS and KILL (ObsAdmissible, ObsClosed, DecAfterBody, Treatment,
   LTwinsHalt, ai0c_pass_stmt, LPass, LProtocol, LLoopPass, LRunsAs, graded_as,
   pass_meaning_stmt, DecisionSplit, DecisionSplitV, ai0c_kill_stmt, ai0c_kill_v_stmt, whose
   bindings above were reprinted in place), version 12's statements under their *12 names
   (ObsAdmissible12 and its fields, ObsClosed12, Treatment12, ai0c_pass12_stmt,
   ai0c_kill12_stmt, ai0c_kill12_v_stmt), and Proofs.v's version 13 theorems: the trace at
   decision returns (main_trace_at, dec_trace, dec_fold_state, and the pins of FrameAt, FramesIncl,
   FramesExcl, HAt, Clear, EndsAs and alts_of, which they reach), pdfTeX_L's run lemmas (LPath and its lemmas,
   lpath_reroot, the nodec_ lemmas), admissibility under pdfTeX_L (inv_determinedL,
   lreached_admissible, keepsD_admissible, catD_conflict_unsat, same_obs_off_dec), the
   retirement of BodySplit and PageSplit (page_split_needs_dec, body_split_needs_dec), the
   PASS meaning (lmain, lpass_exact, lloop_sound, pass_meaning, ai0c_pass_meaning) and the KILL
   (graded_lprotocol, split_runs, kill_of_decision_split, kill_iff_decision_split and the
   verdict-only forms), with both instances of the legality, and Toy.v's toy_pass_meaning.
   Generated by ~/.cache/lp-ai0c/v13/p2a/gen12.py (version 12's, with binder wildcards in a
   theorem's type renamed as they are in an equation's) from spec_new.txt; the bindings above
   whose objects changed were reprinted by ~/.cache/lp-ai0c/v13/p2a/fixloop.py. *)
Definition DecRet_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.DecRet R c =
  (exists k : AI0c.AI0c.DKind, AI0c.AI0c.dret R c = Some k)
  := fun R c => eq_refl.
Definition dec_segments_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.dec_segments_stmt L R K =
  (forall (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.DecRet R c \/ AI0c.AI0c.DecCall R c ->
   AI0c.AI0c.k_open K a = [] /\ AI0c.AI0c.k_popped K a = None)
  := fun L R K => eq_refl.
Definition twinD_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.twinD L R lg c c' =
  (AI0c.AI0c.twin L R lg c c' /\
   (exists k : AI0c.AI0c.DKind, AI0c.AI0c.dret R c = Some k /\ AI0c.AI0c.dret R c' = Some k) /\
   AI0c.AI0c.Keeps L R c c')
  := fun L R lg c c' => eq_refl.
Definition LStep_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.LStep L R lg c c' =
  (AI0c.AI0c.step R c = AI0c.AI0c.SNext c' \/
   AI0c.AI0c.dcall R c <> None /\ AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c'))
  := fun L R lg c c' => eq_refl.
Definition LReach_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
  @AI0c.AI0c.LReach L R lg =
  (Coq.Relations.Relation_Operators.clos_refl_trans (AI0c.AI0c.conf R) (AI0c.AI0c.LStep L R lg))
  := fun L R lg => eq_refl.
Definition LHalts_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.LHalts L R lg c =
  (exists (c_e : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
     AI0c.AI0c.LReach L R lg c c_e /\ AI0c.AI0c.LEnds L R lg c_e code st)
  := fun L R lg c => eq_refl.
Definition ObsClosed12_eq : forall (R : AI0c.AI0c.Resumable) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
  @AI0c.AI0c.ObsClosed12 R Inv same_obs P =
  (forall c c' : AI0c.AI0c.conf R,
   Inv c -> Inv c' -> same_obs c c' -> AI0c.AI0c.Halts R c' -> P c -> P c')
  := fun R Inv same_obs P => eq_refl.
Definition Treatment12_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.Treatment12 E O W L R Inv same_obs K =
  (AI0c.AI0c.Obligations E O W L R K /\
   AI0c.AI0c.DesignRequirements13 W L R K /\
   AI0c.AI0c.Pinned W L R K /\
   (forall a : AI0c.AI0c.kA K, AI0c.AI0c.ObsClosed12 R Inv same_obs (AI0c.AI0c.k_gamma K a)) /\
   (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
    AI0c.AI0c.ObsClosed12 R Inv same_obs (AI0c.AI0c.k_occurs K B u)) /\
   (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
      (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
    In (key, cs) (AI0c.AI0c.k_cache K) ->
    AI0c.AI0c.ObsClosed12 R Inv same_obs (AI0c.AI0c.KeyHolds L R K key)))
  := fun E O W L R Inv same_obs K => eq_refl.
Definition ai0c_pass12_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_pass12_stmt E O W L R Inv same_obs battery members =
  (AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs /\
   (exists K : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Treatment12 E O W L R Inv same_obs K /\
      AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery /\
      Forall
        (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.ReachesBody W L R K d /\
         AI0c.AI0c.TwinsHalt W L R Inv same_obs K d /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false) members))
  := fun E O W L R Inv same_obs battery members => eq_refl.
Definition ai0c_kill12_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_kill12_stmt E O W L R Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements13 W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   (AI0c.AI0c.BodySplit E O W L R Inv same_obs d \/
    AI0c.AI0c.PageSplit E O W L R Inv same_obs d) /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition ai0c_kill12_v_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_kill12_v_stmt E O W L R Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements13 W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   (AI0c.AI0c.BodySplitV E O W L R Inv same_obs d \/
    AI0c.AI0c.PageSplitV E O W L R Inv same_obs d) /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment12 E O W L R Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R Inv same_obs d => eq_refl.
Definition LReached_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.LReached W L R lg c =
  (exists (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
     AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c)
  := fun W L R lg c => eq_refl.
Definition DecAfterBody_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.DecAfterBody W L R K =
  (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) 
     (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (a : AI0c.AI0c.kA K) 
     (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_parse K d = Some (cfg, B) ->
   AI0c.AI0c.k_gamma_files K f fs ->
   AI0c.AI0c.k_a0 K cfg f = Some a ->
   AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B) (fun _wc1 : AI0c.AI0c.conf R => True)
     (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
   AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B)
     (fun y : AI0c.AI0c.conf R => ~ AI0c.AI0c.DecCall R y)
     (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c)
  := fun W L R K => eq_refl.
Definition LTwinsHalt_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (K : AI0c.AI0c.Kernel L R)
         (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.LTwinsHalt W L R lg K d =
  (forall fs : AI0c.AI0c.fsnap,
   AI0c.AI0c.KPass L R K d fs ->
   forall c : AI0c.AI0c.conf R,
   AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
   AI0c.AI0c.Halts R c /\ ~ AI0c.AI0c.dstuck R lg c)
  := fun W L R lg K d => eq_refl.
Definition LPass_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
  @AI0c.AI0c.LPass O W L R lg d fs po =
  (exists (c_e : AI0c.AI0c.conf R) (rc : Z) (st : PS.Values.state),
     AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c_e /\
     AI0c.AI0c.LEnds L R lg c_e rc st /\
     po = AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st))
  := fun O W L R lg d fs po => eq_refl.
Definition LProtocol_eq : forall (O0 : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
  @AI0c.AI0c.LProtocol O0 W L R lg d v e =
  (AI0c.AI0c.LoopRel (AI0c.AI0c.LPass O0 W L R lg d) 0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)) v
     e)
  := fun O0 W L R lg d v e => eq_refl.
Definition LRunsAs_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
  @AI0c.AI0c.LRunsAs O W L R lg d ro fs =
  (match ro with
   | AI0c.AI0c.RLoop k => AI0c.AI0c.LLoopPass O W L R lg d k fs
   | AI0c.AI0c.RConfirm =>
       exists
         (k : nat) (fs0 : AI0c.AI0c.fsnap) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LLoopPass O W L R lg d k fs0 /\
         AI0c.AI0c.LPass O W L R lg d fs0 (AI0c.AI0c.PO 0 pdf err fs)
   end)
  := fun O W L R lg d ro fs => eq_refl.
Definition graded_as_eq : forall (kv : AI0c.AI0c.KVerdict) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
  @AI0c.AI0c.graded_as kv v e =
  (match kv with
   | AI0c.AI0c.KReady => v = AI0c.AI0c.VCompiles
   | AI0c.AI0c.KNotReady rc pdf err => v = AI0c.AI0c.VFails rc pdf /\ e = err
   | AI0c.AI0c.KOutside _wc1 => False
   end)
  := fun kv v e => eq_refl.
Definition pass_meaning_stmt_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.pass_meaning_stmt O W L R lg K d =
  (AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
   (exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
      AI0c.AI0c.LProtocol O W L R lg d v e) /\
   (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
    AI0c.AI0c.LProtocol O W L R lg d v e ->
    AI0c.AI0c.graded_as (AI0c.AI0c.decide_doc L R K d) v e) /\
   (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) 
      (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
    AI0c.AI0c.LProtocol O W L R lg d v e ->
    AI0c.AI0c.LProtocol O W L R lg d v' e' -> v = v' /\ e = e'))
  := fun O W L R lg K d => eq_refl.
Definition DecisionSplit_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.DecisionSplit E O W L R lg d =
  (exists
     (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf R) 
   (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
     AI0c.AI0c.LRunsAs O W L R lg d ro fs /\
     AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
     AI0c.AI0c.COut L R lg c o /\
     AI0c.AI0c.COut L R lg c o' /\
     (exists
        (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) (v' : AI0c.AI0c.Verdict) 
      (e' : option AI0c.AI0c.ErrInfo),
        AI0c.AI0c.GradedOut E O W R d ro o v e /\
        AI0c.AI0c.GradedOut E O W R d ro o' v' e' /\
        ~ (v = v' /\ e = e') /\ AI0c.AI0c.NoCapOut O R o /\ AI0c.AI0c.NoCapOut O R o'))
  := fun E O W L R lg d => eq_refl.
Definition DecisionSplitV_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.DecisionSplitV E O W L R lg d =
  (exists
     (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf R) 
   (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
     AI0c.AI0c.LRunsAs O W L R lg d ro fs /\
     AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
     AI0c.AI0c.COut L R lg c o /\
     AI0c.AI0c.COut L R lg c o' /\
     (exists
        (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) (v' : AI0c.AI0c.Verdict) 
      (e' : option AI0c.AI0c.ErrInfo),
        AI0c.AI0c.GradedOut E O W R d ro o v e /\
        AI0c.AI0c.GradedOut E O W R d ro o' v' e' /\
        v <> v' /\ AI0c.AI0c.NoCapOut O R o /\ AI0c.AI0c.NoCapOut O R o'))
  := fun E O W L R lg d => eq_refl.
Definition AI0c_DKind_ind :
         forall P : AI0c.AI0c.DKind -> Prop,
         P AI0c.AI0c.DLine ->
         P AI0c.AI0c.DPage -> P AI0c.AI0c.DSplit -> forall d : AI0c.AI0c.DKind, P d
  := @AI0c.AI0c.DKind_ind.
Definition AI0c_Legality_ind :
         forall P : AI0c.AI0c.Legality -> Prop,
         P AI0c.AI0c.LegalAll -> P AI0c.AI0c.LegalChosen -> forall l : AI0c.AI0c.Legality, P l
  := @AI0c.AI0c.Legality_ind.
Definition AI0c_ObsAdmissible12_ind :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : Prop),
         ((forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         (forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c -> AI0c.AI0c.twinK L R c c' -> Inv c') ->
         (forall c : AI0c.AI0c.conf R,
         Inv c ->
         exists c0 c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c0 /\
         (c1 = c0 \/ AI0c.AI0c.twinK L R c0 c1) /\ AI0c.AI0c.Reach R c1 c) ->
         (forall c : AI0c.AI0c.conf R, same_obs c c) ->
         (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c) ->
         (forall c1 c2 c3 : AI0c.AI0c.conf R,
         same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> AI0c.AI0c.twinK L R c c' -> same_obs c c') ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinK L R) c c') ->
         (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c') -> P) ->
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs -> P
  := @AI0c.AI0c.ObsAdmissible12_ind.
Definition AI0c_LLoopPass_ind :
         forall (O0 : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (P : nat -> AI0c.AI0c.fsnap -> Prop),
         P 0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)) ->
         (forall (k : nat) (fs : AI0c.AI0c.fsnap) (rc : Z)
         (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (fs' : AI0c.AI0c.fsnap),
         AI0c.AI0c.LLoopPass O0 W L R lg d k fs ->
         P k fs ->
         AI0c.AI0c.LPass O0 W L R lg d fs (AI0c.AI0c.PO rc pdf err fs') ->
         rc <> 0%Z -> S k < AI0c.AI0c.max_passes -> P (S k) fs') ->
         forall (n : nat) (f : AI0c.AI0c.fsnap),
         AI0c.AI0c.LLoopPass O0 W L R lg d n f -> P n f
  := @AI0c.AI0c.LLoopPass_ind.
Definition Proofs_LPath_ind :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (P : nat -> AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall c x : AI0c.AI0c.conf R, AI0c.AI0c.Reach R c x -> P 0 c x) ->
         (forall (n : nat) (c y y' x : AI0c.AI0c.conf R),
         AI0c.AI0c.Reach R c y ->
         AI0c.AI0c.doutD L R lg y (AI0c.AI0c.DRet y') ->
         AI0c.Proofs.LPath L R lg n y' x -> P n y' x -> P (S n) c x) ->
         forall (n : nat) (c c0 : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg n c c0 -> P n c c0
  := @AI0c.Proofs.LPath_ind.
Definition AI0c_adm12_start :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))
  := @AI0c.AI0c.adm12_start.
Definition AI0c_adm12_step :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1
  := @AI0c.AI0c.adm12_step.
Definition AI0c_adm12_height :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1
  := @AI0c.AI0c.adm12_height.
Definition AI0c_adm12_inv_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c -> AI0c.AI0c.twinK L R c c' -> Inv c'
  := @AI0c.AI0c.adm12_inv_lower.
Definition AI0c_adm12_inv_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c : AI0c.AI0c.conf R,
         Inv c ->
         exists c0 c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.Reached W R c0 /\
         (c1 = c0 \/ AI0c.AI0c.twinK L R c0 c1) /\ AI0c.AI0c.Reach R c1 c
  := @AI0c.AI0c.adm12_inv_upper.
Definition AI0c_adm12_refl :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c : AI0c.AI0c.conf R, same_obs c c
  := @AI0c.AI0c.adm12_refl.
Definition AI0c_adm12_sym :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c
  := @AI0c.AI0c.adm12_sym.
Definition AI0c_adm12_trans :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c1 c2 c3 : AI0c.AI0c.conf R,
         same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3
  := @AI0c.AI0c.adm12_trans.
Definition AI0c_adm12_obs_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> AI0c.AI0c.twinK L R c c' -> same_obs c c'
  := @AI0c.AI0c.adm12_obs_lower.
Definition AI0c_adm12_obs_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinK L R) c c'
  := @AI0c.AI0c.adm12_obs_upper.
Definition AI0c_adm12_keeps :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible12 W L R Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.AI0c.adm12_keeps.
Definition AI0c_dret :
         forall r : AI0c.AI0c.Resumable, AI0c.AI0c.conf r -> option AI0c.AI0c.DKind
  := @AI0c.AI0c.dret.
Definition AI0c_dcall :
         forall r : AI0c.AI0c.Resumable, AI0c.AI0c.conf r -> option AI0c.AI0c.DKind
  := @AI0c.AI0c.dcall.
Definition Proofs_keeps_boundary :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.Keeps L R c c' -> AI0c.AI0c.AtBoundary L R c -> AI0c.AI0c.AtBoundary L R c'
  := @AI0c.Proofs.keeps_boundary.
Definition Proofs_main_trace_at :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R, G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> G c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.Obligations E O W L R K ->
         forall P : AI0c.AI0c.conf R -> Prop,
         (forall (opens : list nat) (B0 : AI0c.AI0c.kBody K)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (c0 c : AI0c.AI0c.conf R),
         P c -> AI0c.AI0c.SegEnd L R K opens B0 u c0 c) ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         (forall (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (c : AI0c.AI0c.conf R),
         In (fr, a) wl ->
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.Proofs.FramesExcl O L R K G fr c ->
         AI0c.AI0c.fold L R K n B wl acc = r ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c c_s ->
         P c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr a r0 = r ->
         (forall (fr1 : list (AI0c.AI0c.Frame L R K)) (a1 : AI0c.AI0c.kA K)
         (c1 : AI0c.AI0c.conf R),
         In (fr1, a1) wl ->
         G c1 ->
         AI0c.AI0c.k_gamma K a1 c1 ->
         AI0c.AI0c.AtBoundary L R c1 ->
         AI0c.Proofs.FramesExcl O L R K G fr1 c1 ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c1 c_s ->
         P c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (B0 : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c0 c : AI0c.AI0c.conf R),
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.Proofs.FramesIncl O L R K G fr c ->
         AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (map fst fr) B0 u c0) u a c
         r0 ->
         forall x c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c x ->
         AI0c.AI0c.step R x = AI0c.AI0c.SNext c_s ->
         P c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r))
  := @AI0c.Proofs.main_trace_at.
Definition Proofs_dec_trace :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R, G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> G c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.Obligations E O W L R K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         (forall (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (c : AI0c.AI0c.conf R),
         In (fr, a) wl ->
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.Proofs.FramesExcl O L R K G fr c ->
         AI0c.AI0c.fold L R K n B wl acc = r ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c c_s ->
         AI0c.AI0c.DecRet R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr a r0 = r ->
         (forall (fr1 : list (AI0c.AI0c.Frame L R K)) (a1 : AI0c.AI0c.kA K)
         (c1 : AI0c.AI0c.conf R),
         In (fr1, a1) wl ->
         G c1 ->
         AI0c.AI0c.k_gamma K a1 c1 ->
         AI0c.AI0c.AtBoundary L R c1 ->
         AI0c.Proofs.FramesExcl O L R K G fr1 c1 ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c1 c_s ->
         AI0c.AI0c.DecRet R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (B0 : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c0 c : AI0c.AI0c.conf R),
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.Proofs.FramesIncl O L R K G fr c ->
         AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (map fst fr) B0 u c0) u a c
         r0 ->
         forall x c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c x ->
         AI0c.AI0c.step R x = AI0c.AI0c.SNext c_s ->
         AI0c.AI0c.DecRet R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r))
  := @AI0c.Proofs.dec_trace.
Definition Proofs_lpath_pre :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (n : nat) (c1 x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg n c1 x ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.Reach R c c1 -> AI0c.Proofs.LPath L R lg n c x
  := @AI0c.Proofs.lpath_pre.
Definition Proofs_lpath_app :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (n : nat) (c y : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg n c y ->
         forall (m : nat) (x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg m y x -> AI0c.Proofs.LPath L R lg (n + m) c x
  := @AI0c.Proofs.lpath_app.
Definition Proofs_lreach_lpath :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c x : AI0c.AI0c.conf R),
         AI0c.AI0c.LReach L R lg c x -> exists n : nat, AI0c.Proofs.LPath L R lg n c x
  := @AI0c.Proofs.lreach_lpath.
Definition Proofs_reach_lreach :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c x : AI0c.AI0c.conf R),
         AI0c.AI0c.Reach R c x -> AI0c.AI0c.LReach L R lg c x
  := @AI0c.Proofs.reach_lreach.
Definition Proofs_lpath_lreach :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (n : nat) (c x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg n c x -> AI0c.AI0c.LReach L R lg c x
  := @AI0c.Proofs.lpath_lreach.
Definition Proofs_twinD_dec_l :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD L R lg c c' -> AI0c.AI0c.DecRet R c
  := @AI0c.Proofs.twinD_dec_l.
Definition Proofs_twinD_dec_r :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD L R lg c c' -> AI0c.AI0c.DecRet R c'
  := @AI0c.Proofs.twinD_dec_r.
Definition Proofs_twinD_keeps :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD L R lg c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.Proofs.twinD_keeps.
Definition Proofs_reach_halt_after :
         forall (R : AI0c.AI0c.Resumable) (a b : AI0c.AI0c.conf R),
         AI0c.AI0c.Reach R a b ->
         forall (x : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         AI0c.AI0c.Reach R a x ->
         AI0c.AI0c.step R x = AI0c.AI0c.SHalted code st -> AI0c.AI0c.Reach R b x
  := @AI0c.Proofs.reach_halt_after.
Definition Proofs_reach_hb :
         forall (R : AI0c.AI0c.Resumable) (c x : AI0c.AI0c.conf R)
         (code : Z) (st : PS.Values.state),
         AI0c.AI0c.Reach R c x ->
         AI0c.AI0c.step R x = AI0c.AI0c.SHalted code st ->
         AI0c.AI0c.HaltsBefore R (fun _wc1 : AI0c.AI0c.conf R => False)
         (fun _wc2 : AI0c.AI0c.conf R => True) c code st
  := @AI0c.Proofs.reach_hb.
Definition Proofs_hb_reach :
         forall (R : AI0c.AI0c.Resumable) (P Q : AI0c.AI0c.conf R -> Prop)
         (c : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         AI0c.AI0c.HaltsBefore R P Q c code st ->
         exists x : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c x /\ AI0c.AI0c.step R x = AI0c.AI0c.SHalted code st
  := @AI0c.Proofs.hb_reach.
Definition Proofs_until_before :
         forall (R : AI0c.AI0c.Resumable) (P Q : AI0c.AI0c.conf R -> Prop)
         (a b : AI0c.AI0c.conf R),
         AI0c.AI0c.Until R P Q a b ->
         forall y : AI0c.AI0c.conf R, AI0c.AI0c.Reach R a y -> AI0c.AI0c.Reach R b y \/ Q y
  := @AI0c.Proofs.until_before.
Definition Proofs_lpath_reroot :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (P : AI0c.AI0c.conf R -> Prop)
         (n : nat) (a x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg n a x ->
         forall (c0 : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         AI0c.AI0c.LEnds L R lg x code st ->
         AI0c.AI0c.Until R P (fun y : AI0c.AI0c.conf R => ~ AI0c.AI0c.DecCall R y) a c0 ->
         AI0c.Proofs.LPath L R lg n c0 x
  := @AI0c.Proofs.lpath_reroot.
Definition Proofs_twinD_boundary :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD L R lg c c' -> AI0c.AI0c.AtBoundary L R c'
  := @AI0c.Proofs.twinD_boundary.
Definition Proofs_until_q :
         forall (R : AI0c.AI0c.Resumable) (P Q Q' : AI0c.AI0c.conf R -> Prop),
         (forall y : AI0c.AI0c.conf R, Q' y) ->
         forall a b : AI0c.AI0c.conf R, AI0c.AI0c.Until R P Q a b -> AI0c.AI0c.Until R P Q' a b
  := @AI0c.Proofs.until_q.
Definition Proofs_inv_lreach :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall a b : AI0c.AI0c.conf R, AI0c.AI0c.LReach L R lg a b -> Inv a -> Inv b
  := @AI0c.Proofs.inv_lreach.
Definition Proofs_lreached_inv :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.LReached W L R lg c -> Inv c
  := @AI0c.Proofs.lreached_inv.
Definition Proofs_inv_determinedL :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, Inv c <-> AI0c.AI0c.LReached W L R lg c
  := @AI0c.Proofs.inv_determinedL.
Definition Proofs_rst_twinD_dec :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R lg) c c' ->
         c = c' \/ AI0c.AI0c.DecRet R c /\ AI0c.AI0c.DecRet R c'
  := @AI0c.Proofs.rst_twinD_dec.
Definition Proofs_same_obs_off_dec :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> same_obs c c' -> ~ AI0c.AI0c.DecRet R c -> c = c'
  := @AI0c.Proofs.same_obs_off_dec.
Definition Proofs_obs_closed_of_halts :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsClosed L R lg Inv same_obs P ->
         AI0c.AI0c.ObsClosed12 R Inv same_obs P
  := @AI0c.Proofs.obs_closed_of_halts.
Definition Proofs_keepsD_chain :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R lg) c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.Proofs.keepsD_chain.
Definition Proofs_keepsD_admissible :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop),
         (forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         (forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached W L R lg c ->
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') -> Inv c') ->
         (forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached W L R lg c) ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R lg))
  := @AI0c.Proofs.keepsD_admissible.
Definition Proofs_lreached_admissible :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         (forall c c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached W L R lg c ->
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.ObsAdmissible W L R lg (AI0c.AI0c.LReached W L R lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R lg))
  := @AI0c.Proofs.lreached_admissible.
Definition Proofs_catD_conflict_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.twinD L R lg c c' ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         False
  := @AI0c.Proofs.catD_conflict_unsat.
Definition Proofs_endlineD_conflict_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD L R lg c c' ->
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) <>
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c') -> False
  := @AI0c.Proofs.endlineD_conflict_unsat.
Definition Proofs_eq_not_admissibleL :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.LReached W L R lg c ->
         AI0c.AI0c.LReached W L R lg c' ->
         AI0c.AI0c.twinD L R lg c c' ->
         c' <> c ->
         forall Inv : AI0c.AI0c.conf R -> Prop, ~ AI0c.AI0c.ObsAdmissible W L R lg Inv eq
  := @AI0c.Proofs.eq_not_admissibleL.
Definition Proofs_reached_not_admissibleL :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.LReached W L R lg c ->
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') ->
         ~ AI0c.AI0c.Reached W R c' ->
         forall same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop,
         ~ AI0c.AI0c.ObsAdmissible W L R lg (AI0c.AI0c.Reached W R) same_obs
  := @AI0c.Proofs.reached_not_admissibleL.
Definition Proofs_inv_reachL :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         forall a b : AI0c.AI0c.conf R, Inv a -> AI0c.AI0c.Reach R a b -> Inv b
  := @AI0c.Proofs.inv_reachL.
Definition Proofs_lmain :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.CallsCovered O L R lg Inv K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         forall (n : nat) (c x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath L R lg n c x ->
         forall (code : Z) (st : PS.Values.state),
         AI0c.AI0c.LEnds L R lg x code st ->
         forall (n0 : nat) (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (a : AI0c.AI0c.kA K),
         Inv c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         In ([], a) wl ->
         AI0c.AI0c.fold L R K n0 B wl acc = r ->
         AI0c.Proofs.EndsAs L R K r code (AI0c.AI0c.ob_pdf O st)
         (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)
  := @AI0c.Proofs.lmain.
Definition Proofs_lpass_exact :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody W L R K ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.CallsCovered O L R lg Inv K ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         (forall w : AI0c.AI0c.Why, AI0c.AI0c.kpass L R K cfg B f <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.k_gamma_files K f fs ->
         AI0c.AI0c.LPass O W L R lg d fs po ->
         exists
         (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (fs' : AI0c.AI0c.fsnap),
         po = AI0c.AI0c.PO rc pdf err fs' /\
         AI0c.Proofs.EndsAs L R K (AI0c.AI0c.kpass L R K cfg B f) rc pdf err fs'
  := @AI0c.Proofs.lpass_exact.
Definition Proofs_lloop_sound :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody W L R K ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.CallsCovered O L R lg Inv K ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         forall (k : nat) (fs : AI0c.AI0c.fsnap) (v' : AI0c.AI0c.Verdict)
         (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel (AI0c.AI0c.LPass O W L R lg d) k fs v' e' ->
         forall (f : AI0c.AI0c.kF K) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.k_gamma_files K f fs ->
         k < AI0c.AI0c.max_passes ->
         AI0c.AI0c.loop_dec (AI0c.AI0c.kpass L R K cfg B) (AI0c.AI0c.max_passes - k) f =
         AI0c.AI0c.DDecided v e -> v' = v /\ e' = e
  := @AI0c.Proofs.lloop_sound.
Definition Proofs_pass_lpass :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.Pass E O W d fs po -> AI0c.AI0c.LPass O W L R lg d fs po
  := @AI0c.Proofs.pass_lpass.
Definition Proofs_looprel_mono :
         forall (St : Type) (P P' : St -> AI0c.AI0c.PassOut St -> Prop),
         (forall (s : St) (po : AI0c.AI0c.PassOut St), P s po -> P' s po) ->
         forall (k : nat) (s : St) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel P k s v e -> AI0c.AI0c.LoopRel P' k s v e
  := @AI0c.Proofs.looprel_mono.
Definition Proofs_loopafter_mono :
         forall (St : Type) (P P' : St -> AI0c.AI0c.PassOut St -> Prop),
         (forall (s : St) (po : AI0c.AI0c.PassOut St), P s po -> P' s po) ->
         forall (k : nat) (po : AI0c.AI0c.PassOut St) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopAfter P k po v e -> AI0c.AI0c.LoopAfter P' k po v e
  := @AI0c.Proofs.loopafter_mono.
Definition Proofs_protocol_lprotocol :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e -> AI0c.AI0c.LProtocol O W L R lg d v e
  := @AI0c.Proofs.protocol_lprotocol.
Definition Proofs_llooppass_lift :
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (k : nat) (fs : AI0c.AI0c.fsnap)
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LLoopPass O W L R lg d k fs ->
         AI0c.AI0c.LoopRel (AI0c.AI0c.LPass O W L R lg d) k fs v e ->
         AI0c.AI0c.LProtocol O W L R lg d v e
  := @AI0c.Proofs.llooppass_lift.
Definition Proofs_graded_lprotocol :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf R) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LRunsAs O W L R lg d ro fs ->
         AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.GradedIn E O W R d ro c v e -> AI0c.AI0c.LProtocol O W L R lg d v e
  := @AI0c.Proofs.graded_lprotocol.
Definition Proofs_split_runs :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.DecisionSplit E O W L R lg d ->
         exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol O W L R lg d v e /\
         AI0c.AI0c.LProtocol O W L R lg d v' e' /\ ~ (v = v' /\ e = e')
  := @AI0c.Proofs.split_runs.
Definition Proofs_pass_meaning :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
         AI0c.AI0c.pass_meaning_stmt O W L R lg K d
  := @AI0c.Proofs.pass_meaning.
Definition Proofs_ai0c_pass_meaning :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members ->
         exists K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K /\
         Forall
         (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false /\
         AI0c.AI0c.pass_meaning_stmt O W L R lg K d) members
  := @AI0c.Proofs.ai0c_pass_meaning.
Definition Proofs_kill_of_decision_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.DecisionSplit E O W L R lg d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_of_decision_split.
Definition Proofs_kill_iff_decision_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv same_obs d <->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         AI0c.AI0c.DecisionSplit E O W L R lg d
  := @AI0c.Proofs.kill_iff_decision_split.
Definition Proofs_decision_split_of_v :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.DecisionSplitV E O W L R lg d -> AI0c.AI0c.DecisionSplit E O W L R lg d
  := @AI0c.Proofs.decision_split_of_v.
Definition Proofs_kill_v_iff_decision_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill_v_stmt E O W L R lg Inv same_obs d <->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         AI0c.AI0c.DecisionSplitV E O W L R lg d
  := @AI0c.Proofs.kill_v_iff_decision_split.
Definition Proofs_kill_v_killL :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill_v_stmt E O W L R lg Inv same_obs d ->
         AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv same_obs d
  := @AI0c.Proofs.kill_v_killL.
Definition Proofs_pass_kill_exclusiveL :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members ->
         In d members -> ~ AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv same_obs d
  := @AI0c.Proofs.pass_kill_exclusiveL.
Definition Proofs_kill_has_verdictL :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv same_obs d ->
         exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e
  := @AI0c.Proofs.kill_has_verdictL.
Definition Proofs_pass_member_has_verdictL :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members ->
         Forall
         (fun d : AI0c.AI0c.Doc =>
         exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e) members
  := @AI0c.Proofs.pass_member_has_verdictL.
Definition Proofs_pass_meaning_all :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.pass_meaning_stmt O W L R AI0c.AI0c.LegalAll K d
  := @AI0c.Proofs.pass_meaning_all.
Definition Proofs_pass_meaning_chosen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalChosen Inv same_obs K ->
         AI0c.AI0c.pass_meaning_stmt O W L R AI0c.AI0c.LegalChosen K d
  := @AI0c.Proofs.pass_meaning_chosen.
Definition Proofs_kill_of_decision_split_all :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.DecisionSplit E O W L R AI0c.AI0c.LegalAll d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_of_decision_split_all.
Definition Proofs_kill_of_decision_split_chosen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         AI0c.AI0c.DecisionSplit E O W L R AI0c.AI0c.LegalChosen d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalChosen Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_of_decision_split_chosen.
Definition Toy_toy_pass_meaning :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.pass_meaning_stmt AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Toy.Rtoy lg AI0c.Toy.Ktoy d
  := @AI0c.Toy.toy_pass_meaning.
Definition Proofs_FrameAt_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop)
         (d : nat) (k : AI0c.AI0c.kA K -> AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (below : list nat) (c_h : AI0c.AI0c.conf R),
  @AI0c.Proofs.FrameAt O L R K G d k below c_h =
  (exists
     (lv : AI0c.AI0c.LevelView) (B0 : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
   (c0 : AI0c.AI0c.conf R),
     AI0c.AI0c.lev R c_h = Some (AI0c.AI0c.EvPush lv d) /\
     AI0c.Proofs.HAt L R d c_h /\
     G c_h /\
     Forall (fun d' : nat => d' < d) below /\
     (forall c_after : AI0c.AI0c.conf R,
      AI0c.AI0c.Until R (AI0c.AI0c.HoleEnd R d) (fun _wc1 : AI0c.AI0c.conf R => True) c_h c_after ->
      forall a_after : AI0c.AI0c.kA K,
      AI0c.AI0c.k_gamma K a_after c_after ->
      AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K below B0 u c0) u a_after c_after
        (k a_after)))
  := fun O L R K G d k below c_h => eq_refl.
Definition Proofs_FramesIncl_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
  @AI0c.Proofs.FramesIncl O L R K G =
  (fix FramesIncl (fr : list (AI0c.AI0c.Frame L R K)) (c : AI0c.AI0c.conf R) {struct fr} :
       Prop :=
     match fr with
     | [] => True
     | (d, k) :: fr' =>
         (exists c_h : AI0c.AI0c.conf R,
            AI0c.Proofs.FrameAt O L R K G d k (map fst fr') c_h /\
            AI0c.Proofs.Clear R (fun z : AI0c.AI0c.conf R => ~ AI0c.AI0c.HoleEnd R d z) c_h c) /\
         FramesIncl fr' c
     end)
  := fun O L R K G => eq_refl.
Definition Proofs_FramesExcl_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
  @AI0c.Proofs.FramesExcl O L R K G =
  (fix FramesExcl (fr : list (AI0c.AI0c.Frame L R K)) (c : AI0c.AI0c.conf R) {struct fr} :
       Prop :=
     match fr with
     | [] => True
     | (d, k) :: fr' =>
         (exists c_h : AI0c.AI0c.conf R,
            AI0c.Proofs.FrameAt O L R K G d k (map fst fr') c_h /\
            (c_h = c \/
             (exists x : AI0c.AI0c.conf R,
                AI0c.Proofs.Clear R (fun z : AI0c.AI0c.conf R => ~ AI0c.AI0c.HoleEnd R d z) c_h x /\
                AI0c.AI0c.step R x = AI0c.AI0c.SNext c))) /\ FramesExcl fr' c
     end)
  := fun O L R K G => eq_refl.
Definition Proofs_HAt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (d : nat)
         (x : AI0c.AI0c.conf R),
  @AI0c.Proofs.HAt L R d x =
  (exists lvs : list AI0c.AI0c.LevelView,
     AI0c.AI0c.l_stack L (AI0c.AI0c.store R x) = Some lvs /\ d < length lvs)
  := fun L R d x => eq_refl.
Definition Proofs_EndsAs_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (rc : Z)
         (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (fs : AI0c.AI0c.fsnap),
  @AI0c.Proofs.EndsAs L R K r rc pdf err fs =
  (exists al : AI0c.AI0c.Alt (AI0c.AI0c.kF K),
     In al (AI0c.AI0c.alts_of r) /\ AI0c.AI0c.AltHolds L R K al rc pdf err fs)
  := fun L R K r rc pdf err fs => eq_refl.
Definition alts_of_eq : forall (Fx : Type) (r : AI0c.AI0c.PassRes Fx),
  @AI0c.AI0c.alts_of Fx r =
  (match r with
   | AI0c.AI0c.POutside _wc1 => []
   | AI0c.AI0c.PEnded rc pdf err f => [AI0c.AI0c.AExact rc pdf err f]
   | AI0c.AI0c.PEndedRc rc0 f => [AI0c.AI0c.ARc rc0 f]
   | AI0c.AI0c.PEndedAlt alts => alts
   end)
  := fun Fx r => eq_refl.
Definition Proofs_Clear_ind :
         forall (R : AI0c.AI0c.Resumable) (P : AI0c.AI0c.conf R -> Prop)
         (P0 : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall c : AI0c.AI0c.conf R, P0 c c) ->
         (forall c c1 c' : AI0c.AI0c.conf R,
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 ->
         P c1 -> AI0c.Proofs.Clear R P c1 c' -> P0 c1 c' -> P0 c c') ->
         forall c c0 : AI0c.AI0c.conf R, AI0c.Proofs.Clear R P c c0 -> P0 c c0
  := @AI0c.Proofs.Clear_ind.
Definition Proofs_dec_fold_state :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody W L R K ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         AI0c.AI0c.kpass L R K cfg B f = r ->
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.k_gamma_files K f fs ->
         forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.DecCall R c ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c /\ AI0c.AI0c.fold L R K n' B (([], a') :: wl') acc' = r
  := @AI0c.Proofs.dec_fold_state.

(* Version 13, part 2b (review 12, R12C-1 = R12W-1, R12K-3; brief §2, the sentinels): what the
   sentinels use from Proofs.v (obs_closed_of_twinD, no_split_of_decided, no_pass_of_split,
   pass_excludes_kill: a PASS member is a KILL under no pair; outside_if_first_rc_differs and
   outside_if_first_triple_differs: version 12's and version 11's kernel classes as premises),
   Split.v and Sentinels.v C, D, F, G, H (a)-(c) and I under pdfTeX_L (twinD, DecisionSplit),
   the pass meaning sentinel (reloc_meaning), §J (review 12's EscapeK.v and the cp0/cp1 shape:
   version 13's KILL, and under version 12's fold points, SegEndW to ai0c_killW_stmt, a PASS that
   pass_meaning refutes) and §K (DecAfterBody). *)
Definition Proofs_pass_excludes_kill :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members ->
         In d members -> ~ AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv' same_obs' d
  := @AI0c.Proofs.pass_excludes_kill.
Definition Proofs_no_pass_of_split :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         In d members ->
         AI0c.AI0c.DecisionSplit E O W L R lg d ->
         ~ AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members
  := @AI0c.Proofs.no_pass_of_split.
Definition Proofs_no_split_of_decided :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
         ~ AI0c.AI0c.DecisionSplit E O W L R lg d
  := @AI0c.Proofs.no_split_of_decided.
Definition Split_split_decision :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg AI0c.Split.d0
  := @AI0c.Split.split_decision.
Definition Split_split_no_pass :
         forall (lg : AI0c.AI0c.Legality) (battery : list AI0c.AI0c.Witness)
         (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) AI0c.Split.obs_split battery members
  := @AI0c.Split.split_no_pass.
Definition Split_k0_treatment_eq :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.Split.Isplit lg) eq AI0c.Split.K0
  := @AI0c.Split.k0_treatment_eq.
Definition Sentinels_kill68_no_split :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.DecisionSplit13 AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg
         d
  := @AI0c.Sentinels.kill68_no_split.
Definition Sentinels_r_nontrivial_twin12 :
         AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Sentinels.Rr AI0c.Split.body0 /\
         AI0c.AI0c.twin13 AI0c.Sentinels.Rr AI0c.AI0c.LegalAll AI0c.Split.body0 AI0c.Split.twin0 /\
         AI0c.Split.twin0 <> AI0c.Split.body0 /\
         AI0c.Sentinels.Ir12 AI0c.Split.twin0 /\
         AI0c.Split.obs_split AI0c.Split.body0 AI0c.Split.twin0 /\
         AI0c.AI0c.Halts AI0c.Sentinels.Rr AI0c.Split.twin0
  := @AI0c.Sentinels.r_nontrivial_twin12.
Definition Sentinels_reloc_pass12 :
         AI0c.AI0c.ai0c_pass12_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr AI0c.Sentinels.Ir12 AI0c.Split.obs_split [] [AI0c.Split.d0]
  := @AI0c.Sentinels.reloc_pass12.
Definition Sentinels_reloc_no_kill12 :
         ~
         AI0c.AI0c.ai0c_kill12_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr AI0c.Sentinels.Ir12 AI0c.Split.obs_split AI0c.Split.d0
  := @AI0c.Sentinels.reloc_no_kill12.
Definition Sentinels_kr_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg (AI0c.Sentinels.Ir lg) AI0c.Split.obs_split AI0c.Sentinels.Kr
  := @AI0c.Sentinels.kr_treatment.
Definition Sentinels_reloc_meaning :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LReach13 AI0c.Split.Lsplit AI0c.Sentinels.Rr lg
         (AI0c.AI0c.start AI0c.Sentinels.Rr AI0c.Split.x0) AI0c.Split.body0 /\
         AI0c.AI0c.LReach13 AI0c.Split.Lsplit AI0c.Sentinels.Rr lg
         (AI0c.AI0c.start AI0c.Sentinels.Rr AI0c.Split.x0) AI0c.Split.twin0 /\
         AI0c.Split.twin0 <> AI0c.Split.body0 /\
         ~ AI0c.AI0c.Reach AI0c.Sentinels.Rr (AI0c.AI0c.start AI0c.Sentinels.Rr AI0c.Split.x0) AI0c.Split.twin0 /\
         AI0c.AI0c.step AI0c.Sentinels.Rr AI0c.Split.body0 =
         AI0c.AI0c.SHalted 0 (AI0c.Split.halt_st AI0c.Split.x0) /\
         AI0c.AI0c.step AI0c.Sentinels.Rr AI0c.Split.twin0 =
         AI0c.AI0c.SHalted 0 (AI0c.Split.halt_st AI0c.Split.x0) /\
         AI0c.AI0c.pass_meaning13_stmt AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rr
         lg AI0c.Sentinels.Kr AI0c.Split.d0 /\
         (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol13 AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rr lg
         AI0c.Split.d0 v e -> v = AI0c.AI0c.VCompiles /\ e = None)
  := @AI0c.Sentinels.reloc_meaning.
Definition Sentinels_wide_reloc_upper_fails12 :
         ~
         (forall c c' : AI0c.Split.SC,
         AI0c.Sentinels.Ir12 c ->
         AI0c.Sentinels.Ir12 c' ->
         AI0c.Sentinels.obs_wide c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinK AI0c.Split.Lsplit AI0c.Sentinels.Rr) c c')
  := @AI0c.Sentinels.wide_reloc_upper_fails12.
Definition Sentinels_wide_reloc_refuted12 :
         ~
         AI0c.AI0c.ai0c_kill12_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr AI0c.Sentinels.Ir12 AI0c.Sentinels.obs_wide AI0c.Split.d0
  := @AI0c.Sentinels.wide_reloc_refuted12.
Definition Sentinels_wide_reloc_flip12 :
         AI0c.AI0c.ai0c_pass12_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr AI0c.Sentinels.Ir12 AI0c.Split.obs_split [] [AI0c.Split.d0] /\
         ((forall c c' : AI0c.Split.SC,
         AI0c.Sentinels.Ir12 c ->
         AI0c.Sentinels.Ir12 c' ->
         AI0c.Sentinels.obs_wide c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinK AI0c.Split.Lsplit AI0c.Sentinels.Rr) c c') ->
         AI0c.AI0c.ai0c_kill12_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr AI0c.Sentinels.Ir12 AI0c.Sentinels.obs_wide AI0c.Split.d0) /\
         ~
         AI0c.AI0c.ai0c_kill12_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr AI0c.Sentinels.Ir12 AI0c.Sentinels.obs_wide AI0c.Split.d0
  := @AI0c.Sentinels.wide_reloc_flip12.
Definition Sentinels_wide_reloc_no_flip :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg (AI0c.Sentinels.Ir lg) AI0c.Split.obs_split [] [AI0c.Split.d0] /\
         ~
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg AI0c.Split.d0 /\
         (forall (Inv' : AI0c.AI0c.conf AI0c.Sentinels.Rr -> Prop)
         (same_obs' : AI0c.AI0c.conf AI0c.Sentinels.Rr -> AI0c.AI0c.conf AI0c.Sentinels.Rr -> Prop),
         ~
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rr lg Inv' same_obs' AI0c.Split.d0)
  := @AI0c.Sentinels.wide_reloc_no_flip.
Definition Sentinels_page_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
  := @AI0c.Sentinels.page_admissible.
Definition Sentinels_page_dec_kill_refuted :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall K : AI0c.AI0c.Kernel AI0c.Sentinels.Lp AI0c.Sentinels.Rp,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp
         AI0c.Sentinels.Rp K /\
         AI0c.AI0c.av_local_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp K /\
         AI0c.AI0c.args_scanned_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp K /\
         AI0c.AI0c.gamma_copies_stmt AI0c.Sentinels.Lp AI0c.Sentinels.Rp K /\
         (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rp),
         AI0c.AI0c.PageStart AI0c.Sentinels.Rp c ->
         AI0c.AI0c.k_segend K B u c c' <-> AI0c.AI0c.PageEnd AI0c.Sentinels.Rp c') /\
         AI0c.AI0c.world_clears_stmt AI0c.Toy.Wtoy /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp K /\
         (forall a : AI0c.AI0c.kA K,
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
         (AI0c.AI0c.k_gamma K a)) /\
         (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
         (AI0c.AI0c.k_occurs K B u)) /\
         (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         In (key, cs) (AI0c.AI0c.k_cache K) ->
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Lp AI0c.Sentinels.Rp lg))
         (AI0c.AI0c.KeyHolds AI0c.Sentinels.Lp AI0c.Sentinels.Rp K key)) /\
         AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Sentinels.Lp AI0c.Sentinels.Rp K AI0c.Split.d0) =
         true) /\
         ~
         AI0c.AI0c.pass_meaning13_stmt AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Lp AI0c.Sentinels.Rp
         lg AI0c.Sentinels.K1p AI0c.Split.d0
  := @AI0c.Sentinels.page_dec_kill_refuted.
Definition Sentinels_lo_pass :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass13_stmt (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg)) []
         [AI0c.Split.d0]
  := @AI0c.Sentinels.lo_pass.
Definition Sentinels_lo_v11_outside :
         forall (lg : AI0c.AI0c.Legality)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)),
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo)
         lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg)) K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K),
         AI0c.AI0c.StatesTriple
         (AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K cfg B f)) ->
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K
         AI0c.Split.d0) = true
  := @AI0c.Sentinels.lo_v11_outside.
Definition Sentinels_lo_v11_no_pass :
         forall lg : AI0c.AI0c.Legality,
         ~
         (exists K : AI0c.AI0c.Kernel AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo),
         AI0c.AI0c.Treatment13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_lo) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) lg))
         K /\
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K),
         AI0c.AI0c.StatesTriple
         (AI0c.AI0c.kpass AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K cfg B f)) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_lo) K
         AI0c.Split.d0) = false)
  := @AI0c.Sentinels.lo_v11_no_pass.
Definition Sentinels_fw_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_fw) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV13 (AI0c.Sentinels.Eh AI0c.Sentinels.out_fw) AI0c.Sentinels.Oh
         AI0c.Toy.Wtoy AI0c.Split.Lsplit (AI0c.Sentinels.Rh AI0c.Sentinels.out_fw) lg AI0c.Split.d0
  := @AI0c.Sentinels.fw_split.
Definition Sentinels_cat_conflictD_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.twinD13 L R lg c c' ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         False
  := @AI0c.Sentinels.cat_conflictD_unsat.
Definition Sentinels_e_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg))
  := @AI0c.Sentinels.e_admissible.
Definition Sentinels_e_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg AI0c.Split.d0
  := @AI0c.Sentinels.e_split.
Definition Sentinels_e_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg)) AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill13_v_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg)) AI0c.Split.d0
  := @AI0c.Sentinels.e_kill.
Definition Sentinels_e_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Re -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Re -> AI0c.AI0c.conf AI0c.Sentinels.Re -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg Inv same_obs battery members
  := @AI0c.Sentinels.e_no_pass.
Definition Sentinels_ke_not_sound :
         ~
         AI0c.AI0c.cache_sound_stmt AI0c.Split.Osplit AI0c.Sentinels.Le AI0c.Sentinels.Re
         AI0c.Sentinels.Ke
  := @AI0c.Sentinels.ke_not_sound.
Definition Sentinels_ke_treatment_W :
         forall lg : AI0c.AI0c.Legality,
         AI0c.Sentinels.TreatmentW AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg)) AI0c.Sentinels.Ke
  := @AI0c.Sentinels.ke_treatment_W.
Definition Sentinels_e_pass_W :
         forall lg : AI0c.AI0c.Legality,
         AI0c.Sentinels.ai0c_passW_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy
         AI0c.Sentinels.Le AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg)) [] [AI0c.Split.d0]
  := @AI0c.Sentinels.e_pass_W.
Definition Sentinels_e_no_kill_W :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.Sentinels.ai0c_killW_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy
         AI0c.Sentinels.Le AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg)) AI0c.Split.d0
  := @AI0c.Sentinels.e_no_kill_W.
Definition Sentinels_e_meaning_fails_W :
         forall lg : AI0c.AI0c.Legality,
         AI0c.Sentinels.TreatmentW AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg)) AI0c.Sentinels.Ke /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Sentinels.Le AI0c.Sentinels.Re AI0c.Sentinels.Ke AI0c.Split.d0) =
         false /\
         ~
         AI0c.AI0c.pass_meaning13_stmt AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re
         lg AI0c.Sentinels.Ke AI0c.Split.d0
  := @AI0c.Sentinels.e_meaning_fails_W.
Definition Sentinels_e_meaning_needs_closed :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le
         AI0c.Sentinels.Re AI0c.Sentinels.K0e /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re
         AI0c.Sentinels.K0e /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re AI0c.Sentinels.K0e /\
         AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re AI0c.Sentinels.K0e /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Sentinels.Le AI0c.Sentinels.Re AI0c.Sentinels.K0e AI0c.Split.d0) =
         false /\
         ~
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.K0e,
         AI0c.AI0c.ObsClosed13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Sentinels.Le AI0c.Sentinels.Re lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.K0e a)) /\
         ~
         AI0c.AI0c.pass_meaning13_stmt AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re
         lg AI0c.Sentinels.K0e AI0c.Split.d0
  := @AI0c.Sentinels.e_meaning_needs_closed.
Definition Sentinels_e_v11 :
         forall (Inv : AI0c.AI0c.conf AI0c.Sentinels.Re -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Re -> AI0c.AI0c.conf AI0c.Sentinels.Re -> Prop),
         ~
         AI0c.Sentinels.ObsAdmissible11 AI0c.Toy.Wtoy AI0c.Sentinels.Le AI0c.Sentinels.Re Inv
         same_obs
  := @AI0c.Sentinels.e_v11.
Definition Sentinels_k_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg))
  := @AI0c.Sentinels.k_admissible.
Definition Sentinels_k_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rk lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV13 AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rk lg AI0c.Split.d0
  := @AI0c.Sentinels.k_split.
Definition Sentinels_k_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill13_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rk lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg)) AI0c.Split.d0
  := @AI0c.Sentinels.k_kill.
Definition Sentinels_k_weak_rest :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rk AI0c.Sentinels.Kk /\
         AI0c.AI0c.DesignRequirements13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk
         AI0c.Sentinels.Kk /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk AI0c.Sentinels.Kk /\
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.Kk,
         AI0c.AI0c.ObsClosed13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.Kk a)) /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.Kk)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.Kk)),
         AI0c.AI0c.ObsClosed13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg))
         (AI0c.AI0c.k_occurs AI0c.Sentinels.Kk B u)) /\
         (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK AI0c.Sentinels.Kk) (AI0c.AI0c.kAV AI0c.Sentinels.Kk))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG AI0c.Sentinels.Kk)
         (AI0c.AI0c.kWr AI0c.Sentinels.Kk) (AI0c.AI0c.kA AI0c.Sentinels.Kk)),
         In (key, cs) (AI0c.AI0c.k_cache AI0c.Sentinels.Kk) ->
         AI0c.AI0c.ObsClosed13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rk lg))
         (AI0c.AI0c.KeyHolds AI0c.Split.Lsplit AI0c.Sentinels.Rk AI0c.Sentinels.Kk key)) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rk AI0c.Sentinels.Kk AI0c.Split.d0) =
         false /\
         ~ AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk AI0c.Sentinels.Kk
  := @AI0c.Sentinels.k_weak_rest.
Definition Sentinels_k_meaning_fails :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.pass_meaning13_stmt AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rk
         lg AI0c.Sentinels.Kk AI0c.Split.d0
  := @AI0c.Sentinels.k_meaning_fails.
Definition Sentinels_DesignRequirementsW_eq : forall (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.Sentinels.DesignRequirementsW W L R K =
  (AI0c.AI0c.av_local_stmt L R K /\
   AI0c.Sentinels.args_scannedW_stmt L R K /\
   AI0c.AI0c.gamma_copies_stmt L R K /\
   AI0c.AI0c.page_segments_stmt L R K /\ AI0c.AI0c.world_clears_stmt W)
  := fun W L R K => eq_refl.
Definition Sentinels_Ir12_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.Ir12 c =
  (exists c0 c1 : AI0c.AI0c.conf AI0c.Sentinels.Rr,
     AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Sentinels.Rr c0 /\
     (c1 = c0 \/ AI0c.AI0c.twin13 AI0c.Sentinels.Rr AI0c.AI0c.LegalAll c0 c1) /\
     AI0c.AI0c.Reach AI0c.Sentinels.Rr c1 c)
  := fun c => eq_refl.
Definition Sentinels_K0e_eq :
  @AI0c.Sentinels.K0e =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (0, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : nat * bool) (w : nat) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : nat * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 0; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Post 1 (fun _wc5 : nat * bool => []));
          (false, AI0c.AI0c.Post 1 (fun _wc6 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Post 2 (fun _wc7 : nat * bool => []));
          (false, AI0c.AI0c.Post 2 (fun _wc8 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None 2); (false, AI0c.AI0c.Ends 1 true None 2)])];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : nat * bool) (_wc10 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : bool) (a : nat * bool) (_wc11 : AI0c.AI0c.Seg nat) =>
       Some (Bool.eqb g (snd a));
     AI0c.AI0c.k_cap_ok :=
       fun (_wc12 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc13 :: _wc14 => false
       end;
     AI0c.AI0c.k_depth :=
       fun a : nat * bool => match fst a with
                             | 0 => 1
                             | S _wc15 => 2
                             end;
     AI0c.AI0c.k_open := fun _wc16 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc17 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc18 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.Split.sc_pc c = S (fst a) /\
       fst a <= 2 /\
       match fst a with
       | 0 => AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a
       | S _wc19 => AI0c.Split.sc_bit c = snd a
       end;
     AI0c.AI0c.k_gamma_files := fun (_wc20 : unit) (_wc21 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc22 : unit) (_wc23 : AI0c.AI0c.obsloc) (_wc24 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) (u : AI0c.AI0c.Seg nat) =>
       match AI0c.AI0c.sg_kind u with
       | 0 => AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = g
       | S _wc25 => AI0c.Split.sc_bit c = g
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc26 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.AI0c.sg_args u = [] /\
       AI0c.Split.sc_pc c = S (AI0c.AI0c.sg_kind u) /\ AI0c.AI0c.sg_kind u <= 2;
     AI0c.AI0c.k_segend :=
       fun (_wc27 : unit) (_wc28 : AI0c.AI0c.Seg nat) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.AI0c.PageStart AI0c.Sentinels.Re c /\ AI0c.AI0c.PageEnd AI0c.Sentinels.Re c';
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc29 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.AI0c.BodyStart AI0c.Sentinels.Le AI0c.Sentinels.Re d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc30 : AI0c.AI0c.conf AI0c.Sentinels.Re) (_wc31 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_K1p_eq :
  @AI0c.Sentinels.K1p =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (0, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : nat * bool) (w : nat) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : nat * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       match fst a with
       | 0 =>
           AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := 0; AI0c.AI0c.sg_args := [AI0c.Sentinels.parg] |}
       | 1 => AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := 1; AI0c.AI0c.sg_args := [] |}
       | 2 => AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := 2; AI0c.AI0c.sg_args := [] |}
       | S (S (S _wc5)) => AI0c.AI0c.CutStuck
       end;
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 0; AI0c.AI0c.key_reads := [] |},
         [(tt,
           AI0c.AI0c.Hole 0 0 1
             (fun a : nat * bool => AI0c.AI0c.Ends (AI0c.Split.code_of (snd a)) true None 3))]);
        ({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 2 (fun _wc6 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 3 (fun _wc7 : nat * bool => []))])];
     AI0c.AI0c.k_key_agrees := fun (_wc8 : nat * bool) (_wc9 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (_wc10 : unit) (_wc11 : nat * bool) (_wc12 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc13 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc14 :: _wc15 => false
       end;
     AI0c.AI0c.k_depth :=
       fun a : nat * bool =>
       match fst a with
       | 0 => 1
       | 1 => 2
       | 2 => 2
       | S (S (S _wc16)) => 1
       end;
     AI0c.AI0c.k_open :=
       fun a : nat * bool =>
       match fst a with
       | 0 => []
       | 1 => [2]
       | 2 => [2]
       | S (S (S _wc17)) => []
       end;
     AI0c.AI0c.k_popped :=
       fun a : nat * bool =>
       match fst a with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some 2
       | S (S (S (S _wc18))) => None
       end;
     AI0c.AI0c.k_copies := fun _wc19 : nat * bool => [];
     AI0c.AI0c.k_fuel := 20;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rp) =>
       AI0c.Split.sc_pc c = S (fst a) /\
       fst a <= 3 /\ AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a;
     AI0c.AI0c.k_gamma_files := fun (_wc20 : unit) (_wc21 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc22 : unit) (_wc23 : AI0c.AI0c.obsloc) (_wc24 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc25 : unit) (_wc26 : AI0c.AI0c.conf AI0c.Sentinels.Rp) (_wc27 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc28 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rp) =>
       AI0c.AI0c.sg_kind u = 0 /\
       AI0c.AI0c.sg_args u = [AI0c.Sentinels.parg] /\ AI0c.Split.sc_pc c = 1 \/
       AI0c.AI0c.sg_kind u = 1 /\ AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = 2 \/
       AI0c.AI0c.sg_kind u = 2 /\ AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = 3;
     AI0c.AI0c.k_segend :=
       fun (_wc29 : unit) (_wc30 : AI0c.AI0c.Seg nat) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rp) =>
       AI0c.AI0c.PageStart AI0c.Sentinels.Rp c /\ AI0c.AI0c.PageEnd AI0c.Sentinels.Rp c';
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc31 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rp) =>
       AI0c.AI0c.BodyStart AI0c.Sentinels.Lp AI0c.Sentinels.Rp d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc32 : AI0c.AI0c.conf AI0c.Sentinels.Rp) (_wc33 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Ke_eq :
  @AI0c.Sentinels.Ke =
  ({|
     AI0c.AI0c.kA := bool * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := bool;
     AI0c.AI0c.kSK := bool;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) =>
       Some (false, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : bool * bool) (w : bool) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : bool * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : bool * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := false; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Post true (fun _wc5 : bool * bool => []));
          (false, AI0c.AI0c.Post true (fun _wc6 : bool * bool => []))]);
        ({| AI0c.AI0c.key_kind := true; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None true); (false, AI0c.AI0c.Ends 1 true None true)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : bool * bool) (_wc8 : AI0c.AI0c.Key bool unit) => true;
     AI0c.AI0c.k_sk_eqb := Bool.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : bool) (a : bool * bool) (_wc9 : AI0c.AI0c.Seg bool) =>
       Some (Bool.eqb g (snd a));
     AI0c.AI0c.k_cap_ok :=
       fun (_wc10 : bool * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc11 :: _wc12 => false
       end;
     AI0c.AI0c.k_depth := fun a : bool * bool => if fst a then 2 else 1;
     AI0c.AI0c.k_open := fun _wc13 : bool * bool => [];
     AI0c.AI0c.k_popped := fun _wc14 : bool * bool => None;
     AI0c.AI0c.k_copies := fun _wc15 : bool * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       if fst a
       then AI0c.Split.sc_pc c = 3 /\ AI0c.Split.sc_bit c = snd a
       else
        AI0c.Split.sc_pc c = 1 /\
        AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a;
     AI0c.AI0c.k_gamma_files := fun (_wc16 : unit) (_wc17 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc18 : unit) (_wc19 : AI0c.AI0c.obsloc) (_wc20 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) (u : AI0c.AI0c.Seg bool) =>
       if AI0c.AI0c.sg_kind u
       then AI0c.Split.sc_bit c = g
       else AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = g;
     AI0c.AI0c.k_occurs :=
       fun (_wc21 : unit) (u : AI0c.AI0c.Seg bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.AI0c.sg_args u = [] /\
       (if AI0c.AI0c.sg_kind u then AI0c.Split.sc_pc c = 3 else AI0c.Split.sc_pc c = 1);
     AI0c.AI0c.k_segend :=
       fun (_wc22 : unit) (_wc23 : AI0c.AI0c.Seg bool) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.AI0c.PageStart AI0c.Sentinels.Re c /\ AI0c.AI0c.PageEnd AI0c.Sentinels.Re c';
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc24 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Re) =>
       AI0c.AI0c.BodyStart AI0c.Sentinels.Le AI0c.Sentinels.Re d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc25 : AI0c.AI0c.conf AI0c.Sentinels.Re) (_wc26 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Kk_eq :
  @AI0c.Sentinels.Kk =
  ({|
     AI0c.AI0c.kA := bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : bool) (_wc3 : unit) => a;
     AI0c.AI0c.k_files := fun _wc4 : bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc5 : unit) (_wc6 : bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None tt); (false, AI0c.AI0c.Ends 1 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : bool) (_wc8 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc9 _wc10 : unit => true;
     AI0c.AI0c.k_geval := fun (g a : bool) (_wc11 : AI0c.AI0c.Seg unit) => Some (Bool.eqb g a);
     AI0c.AI0c.k_cap_ok := fun (_wc12 : bool) (_wc13 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc14 : bool => 1;
     AI0c.AI0c.k_open := fun _wc15 : bool => [];
     AI0c.AI0c.k_popped := fun _wc16 : bool => None;
     AI0c.AI0c.k_copies := fun _wc17 : bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rk) =>
       AI0c.Split.sc_pc c = 2 /\ AI0c.Split.sc_bit c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc18 : unit) (_wc19 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc20 : unit) (_wc21 : AI0c.AI0c.obsloc) (_wc22 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rk) (_wc23 : AI0c.AI0c.Seg unit) =>
       AI0c.Split.sc_bit c = g;
     AI0c.AI0c.k_occurs :=
       fun (_wc24 : unit) (u : AI0c.AI0c.Seg unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rk) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |} /\ AI0c.Split.sc_pc c = 2;
     AI0c.AI0c.k_segend :=
       fun (_wc25 : unit) (_wc26 : AI0c.AI0c.Seg unit) (_wc27 _wc28 : AI0c.AI0c.conf AI0c.Sentinels.Rk) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc29 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rk) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rk d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc30 : AI0c.AI0c.conf AI0c.Sentinels.Rk) (_wc31 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Kr_eq :
  @AI0c.Sentinels.Kr =
  ({|
     AI0c.AI0c.kA := bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := unit;
     AI0c.AI0c.kSK := unit;
     AI0c.AI0c.kG := bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : bool) (_wc3 : unit) => a;
     AI0c.AI0c.k_files := fun _wc4 : bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc5 : unit) (_wc6 : bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := tt; AI0c.AI0c.key_reads := [] |},
         [(true, AI0c.AI0c.Ends 0 true None tt); (false, AI0c.AI0c.Ends 1 true None tt)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : bool) (_wc8 : AI0c.AI0c.Key unit unit) => true;
     AI0c.AI0c.k_sk_eqb := fun _wc9 _wc10 : unit => true;
     AI0c.AI0c.k_geval := fun (g a : bool) (_wc11 : AI0c.AI0c.Seg unit) => Some (Bool.eqb g a);
     AI0c.AI0c.k_cap_ok := fun (_wc12 : bool) (_wc13 : AI0c.AI0c.Delta) => false;
     AI0c.AI0c.k_depth := fun _wc14 : bool => 1;
     AI0c.AI0c.k_open := fun _wc15 : bool => [];
     AI0c.AI0c.k_popped := fun _wc16 : bool => None;
     AI0c.AI0c.k_copies := fun _wc17 : bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rr) =>
       AI0c.Split.sc_pc c = 1 /\ AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = a;
     AI0c.AI0c.k_gamma_files := fun (_wc18 : unit) (_wc19 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc20 : unit) (_wc21 : AI0c.AI0c.obsloc) (_wc22 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rr) (_wc23 : AI0c.AI0c.Seg unit) =>
       AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = g;
     AI0c.AI0c.k_occurs :=
       fun (_wc24 : unit) (u : AI0c.AI0c.Seg unit) (_wc25 : AI0c.AI0c.conf AI0c.Sentinels.Rr) =>
       u = {| AI0c.AI0c.sg_kind := tt; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_segend :=
       fun (_wc26 : unit) (_wc27 : AI0c.AI0c.Seg unit) (_wc28 _wc29 : AI0c.AI0c.conf AI0c.Sentinels.Rr) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc30 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rr) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rr d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Split.Esplit;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc31 : AI0c.AI0c.conf AI0c.Sentinels.Rr) (_wc32 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Le_eq :
  @AI0c.Sentinels.Le =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       if
        ((PS.Values.fsp st =? 2)%Z || (PS.Values.fsp st =? 3)%Z
         || (PS.Values.fsp st =? 13)%Z)%bool
       then
        Some
          [AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 [];
           AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal]
       else Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => Some [];
     AI0c.AI0c.l_cat :=
       fun (st : PS.Values.state) (b : Z) =>
       if
        ((b =? 64)%Z && ((PS.Values.fsp st =? 13)%Z || (PS.Values.fsp st =? 14)%Z))%bool
       then Some 11%Z
       else Some 12%Z;
     AI0c.AI0c.l_endlinechar := fun _wc5 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc6 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_ObligationsW_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.Sentinels.ObligationsW E O W L R K =
  (AI0c.AI0c.fuel_monotone_stmt E /\
   AI0c.AI0c.ai7_agrees_stmt E R /\
   AI0c.AI0c.lev_coherent_stmt L R /\
   AI0c.Sentinels.cache_soundW_stmt O L R K /\
   AI0c.AI0c.key_agrees_sound_stmt L R K /\
   AI0c.AI0c.guard_sound_stmt L R K /\
   AI0c.AI0c.cut_sound_stmt L R K /\
   AI0c.AI0c.popped_exact_stmt L R K /\
   AI0c.AI0c.segend_boundary_stmt L R K /\
   AI0c.AI0c.depth_sound_stmt L R K /\
   AI0c.AI0c.cap_ok_sound_stmt L R K /\
   AI0c.AI0c.a0_sound_stmt W L R K /\
   AI0c.AI0c.init_files_sound_stmt W L R K /\ AI0c.AI0c.parse_installed_stmt E W L R K)
  := fun E O W L R K => eq_refl.
Definition Sentinels_Re_eq :
  @AI0c.Sentinels.Re =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store := AI0c.Sentinels.e_store;
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.estep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some (AI0c.AI0c.EvPush (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 []) 2)
       | 3 => None
       | 4 => Some (AI0c.AI0c.EvPop (AI0c.AI0c.LvToks AI0c.AI0c.tt_parameter 0 []) 2)
       | S (S (S (S (S _wc2)))) => None
       end;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some true
       | S (S (S (S _wc4))) => None
       end;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | S (S (S _wc5)) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | S (S (S _wc6)) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Sentinels.e_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_Rk_eq :
  @AI0c.Sentinels.Rk =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.kstep;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some None
       | S (S (S _wc1)) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some AI0c.AI0c.DLine
       | S (S _wc5) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some AI0c.AI0c.DLine
       | S (S _wc6) => None
       end;
     AI0c.AI0c.dout :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC) =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.Split.bit_twin c c'
       | AI0c.AI0c.DHalt _wc8 _wc9 => False
       end;
     AI0c.AI0c.dstuck := fun (_wc10 : AI0c.AI0c.Legality) (_wc11 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_SegEndW_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (opens : list nat) (B : AI0c.AI0c.kBody K)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (c c' : AI0c.AI0c.conf R),
  @AI0c.Sentinels.SegEndW L R K opens B u c c' =
  (AI0c.AI0c.k_segend K B u c c' \/
   AI0c.AI0c.PageStart R c' \/ (exists d : nat, In d opens /\ AI0c.AI0c.HoleEnd R d c'))
  := fun L R K opens B u c c' => eq_refl.
Definition Sentinels_TreatmentW_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (K : AI0c.AI0c.Kernel L R),
  @AI0c.Sentinels.TreatmentW E O W L R lg Inv same_obs K =
  (AI0c.Sentinels.ObligationsW E O W L R K /\
   AI0c.Sentinels.DesignRequirementsW W L R K /\
   AI0c.AI0c.Pinned W L R K /\
   (forall a : AI0c.AI0c.kA K, AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_gamma K a)) /\
   (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
    AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_occurs K B u)) /\
   (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
      (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
    In (key, cs) (AI0c.AI0c.k_cache K) ->
    AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.KeyHolds L R K key)) /\
   AI0c.AI0c.DecAfterBody13 W L R K)
  := fun E O W L R lg Inv same_obs K => eq_refl.
Definition Sentinels_ai0c_killW_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.Sentinels.ai0c_killW_stmt E O W L R lg Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.Sentinels.ObligationsW E O W L R K0 /\
      AI0c.Sentinels.DesignRequirementsW W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   AI0c.AI0c.DecisionSplit13 E O W L R lg d /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.Sentinels.TreatmentW E O W L R lg Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R lg Inv same_obs d => eq_refl.
Definition Sentinels_ai0c_passW_stmt_eq : forall (E : AI0c.AI0c.Engine)
         (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
  @AI0c.Sentinels.ai0c_passW_stmt E O W L R lg Inv same_obs battery members =
  (AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
   (exists K : AI0c.AI0c.Kernel L R,
      AI0c.Sentinels.TreatmentW E O W L R lg Inv same_obs K /\
      AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery /\
      Forall
        (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.ReachesBody W L R K d /\
         AI0c.AI0c.LTwinsHalt13 W L R lg K d /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false) members))
  := fun E O W L R lg Inv same_obs battery members => eq_refl.
Definition Sentinels_args_scannedW_stmt_eq : forall (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.Sentinels.args_scannedW_stmt L R K =
  (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
     (c : AI0c.AI0c.conf R) (a : AI0c.AI0c.kA K),
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.AtBoundary L R c ->
   AI0c.AI0c.k_occurs K B u c ->
   forall (i : nat) (arg : AI0c.AI0c.Arg),
   nth_error (AI0c.AI0c.sg_args u) i = Some arg ->
   match AI0c.AI0c.arg_scan arg with
   | Some n =>
       (exists c_s : AI0c.AI0c.conf R,
          AI0c.AI0c.ArgScanned L R (AI0c.Sentinels.SegEndW L R K (AI0c.AI0c.k_open K a) B u c) n
            arg c c_s) /\
       AI0c.AI0c.TokScansHold L R (AI0c.Sentinels.SegEndW L R K (AI0c.AI0c.k_open K a) B u c) arg
         c
   | None =>
       AI0c.AI0c.NoTokScan L R (AI0c.Sentinels.SegEndW L R K (AI0c.AI0c.k_open K a) B u c) arg c
   end)
  := fun L R K => eq_refl.
Definition Sentinels_cache_soundW_stmt_eq : forall (O : AI0c.AI0c.Observation)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.Sentinels.cache_soundW_stmt O L R K =
  (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
     (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
   In (key, cs) (AI0c.AI0c.k_cache K) ->
   forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) 
     (c : AI0c.AI0c.conf R) (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
   AI0c.AI0c.k_sk_eqb K (AI0c.AI0c.key_kind key) (AI0c.AI0c.sg_kind u) = true ->
   AI0c.AI0c.KeyHolds L R K key c ->
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.AtBoundary L R c ->
   AI0c.AI0c.k_occurs K B u c ->
   AI0c.AI0c.FirstCase L R K c u cs r ->
   AI0c.AI0c.SoundRes O L R K (AI0c.Sentinels.SegEndW L R K (AI0c.AI0c.k_open K a) B u c) u a c r)
  := fun O L R K => eq_refl.
Definition Sentinels_e_store_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.e_store c =
  ({|
     PS.Values.heap := PArray.make 4 PS.Values.empty_block;
     PS.Values.hp := AI0c.Split.sc_line c;
     PS.Values.fp := AI0c.Split.sc_col c;
     PS.Values.fsp :=
       Z.of_nat (AI0c.Split.sc_pc c) +
       (if (((AI0c.Split.sc_pc c =? 3) || (AI0c.Split.sc_pc c =? 4)) && AI0c.Split.sc_bit c)%bool
        then 10%Z
        else 0%Z);
     PS.Values.st_io := AI0c.Split.sc_io c
   |})
  := fun c => eq_refl.
Definition Sentinels_e_twin_eq : forall c c' : AI0c.Split.SC,
  @AI0c.Sentinels.e_twin c c' =
  (AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
   AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
   AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\
   AI0c.Split.sc_io c = AI0c.Split.sc_io c' /\
   (AI0c.Split.sc_pc c < 2 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c'))
  := fun c c' => eq_refl.
Definition Sentinels_estep_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.estep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 2 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 3;
           AI0c.Split.sc_bit := AI0c.Split.sc_bit c;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 3 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 4;
           AI0c.Split.sc_bit := AI0c.Split.sc_bit c;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S (S (S (S _wc1))) =>
       AI0c.AI0c.SHalted (AI0c.Split.code_of (AI0c.Split.sc_bit c))
         (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Sentinels_kstep_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.kstep c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := 0;
           AI0c.Split.sc_col := 0;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := AI0c.Split.sc_bit c;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | S (S _wc1) =>
       AI0c.AI0c.SHalted (AI0c.Split.code_of (AI0c.Split.sc_bit c))
         (AI0c.Split.halt_st (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Sentinels_parg_eq :
  @AI0c.Sentinels.parg =
  ({|
     AI0c.AI0c.arg_toks := [];
     AI0c.AI0c.arg_env := {| AI0c.AI0c.te_cat := []; AI0c.AI0c.te_endlinechar := 0 |};
     AI0c.AI0c.arg_scan := None
   |})
  := eq_refl.

(* Version 14, part 1 (review 13, R13K-1; brief §1): the BRANCHING class. Res's Branches over
   Branch (BPost, BEnd) and br_ends; the worklist fold (Item, br_caps_ok, br_items, br_leaves,
   pass_of_leaves); SoundRes's Branches case (BrHolds, BrCaps); main and main_trace over the
   worklist (Goal, alts_of_leaves, fold_nil, res_branches_S, fold_head, acc_incl, br_caps_sound,
   br_items_in, br_ends_in, br_leaves_in, fold_no_frames, kpass_exact_gen); the one-branch and
   one-path cases (alts_of_one_alt, one_alt_leaves, fold_leaves_one_alt, res_one_alt_gen,
   sound_one_branch, br_ends_map, br_caps_ends, br_items_ends, res_one_branch, select_in,
   NoBranches, fold13, res13, kpass13, CacheNoBranches, fold_one_path, kpass_one_path,
   decide_one_path). Generated by ~/.cache/lp-ai0c/v14/p1/gen/gen12.py (version 13's, unchanged)
   from spec_new.txt; the eleven bindings above whose objects changed (Res_ind, SoundRes, fold,
   res, kpass, res_one_alt, main_trace_at, dec_trace, dec_no_frames, lmain, dec_fold_state) were
   reprinted by fixloop.py. *)
Definition AI0c_Branch_ind :
         forall (Wr A : Type) (P : AI0c.AI0c.Branch Wr A -> Prop),
         (forall (w : Wr) (d : A -> AI0c.AI0c.Delta), P (AI0c.AI0c.BPost w d)) ->
         (forall al : AI0c.AI0c.Alt Wr, P (AI0c.AI0c.BEnd al)) ->
         forall b : AI0c.AI0c.Branch Wr A, P b
  := @AI0c.AI0c.Branch_ind.
Definition br_ends_eq :
  @AI0c.AI0c.br_ends =
  (fix br_ends (Wr A : Type) (bs : list (AI0c.AI0c.Branch Wr A)) {struct bs} :
       list (AI0c.AI0c.Alt Wr) :=
     match bs with
     | [] => []
     | AI0c.AI0c.BPost _wc1 _wc2 :: bs' => br_ends Wr A bs'
     | AI0c.AI0c.BEnd al :: bs' => al :: br_ends Wr A bs'
     end)
  := eq_refl.
Definition pass_of_leaves_eq : forall (Fx : Type) (ls : list (AI0c.AI0c.PassRes Fx)),
  @AI0c.AI0c.pass_of_leaves Fx ls =
  (match ls with
   | [] => AI0c.AI0c.PEndedAlt (concat (map AI0c.AI0c.alts_of ls))
   | [l] => l
   | l :: _wc1 :: _wc2 => AI0c.AI0c.PEndedAlt (concat (map AI0c.AI0c.alts_of ls))
   end)
  := fun Fx ls => eq_refl.
Definition Item_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.Item L R K =
  ((list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K)%type)
  := fun L R K => eq_refl.
Definition br_caps_ok_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K)
         (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))),
  @AI0c.AI0c.br_caps_ok L R K a bs =
  (forallb
     (fun b : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K) =>
      match b with
      | AI0c.AI0c.BPost _wc1 d => AI0c.AI0c.k_cap_ok K a (d a)
      | AI0c.AI0c.BEnd _wc2 => true
      end) bs)
  := fun L R K a bs => eq_refl.
Definition br_items_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.br_items L R K =
  (fix br_items
     (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
     (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))) {struct bs} :
       list (AI0c.AI0c.Item L R K) :=
     match bs with
     | [] => []
     | AI0c.AI0c.BPost w _wc1 :: bs' => (fr, AI0c.AI0c.k_apply K a w) :: br_items fr a bs'
     | AI0c.AI0c.BEnd _wc2 :: bs' => br_items fr a bs'
     end)
  := fun L R K => eq_refl.
Definition br_leaves_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K)
         (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))),
  @AI0c.AI0c.br_leaves L R K a bs =
  (match AI0c.AI0c.br_ends bs with
   | [] => []
   | al :: als =>
       [AI0c.AI0c.PEndedAlt
          (map
             (AI0c.AI0c.alt_map
                (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)))
             (al :: als))]
   end)
  := fun L R K a bs => eq_refl.
Definition BrHolds_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (endP : AI0c.AI0c.conf R -> Prop)
         (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R)
         (br : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
  @AI0c.AI0c.BrHolds O L R K endP a c br =
  (match br with
   | AI0c.AI0c.BPost w d =>
       exists c' : AI0c.AI0c.conf R,
         AI0c.AI0c.Until R endP
           (fun x : AI0c.AI0c.conf R =>
            AI0c.AI0c.hist_ok L R x /\ AI0c.AI0c.caps_within R (d a) c x) c c' /\
         AI0c.AI0c.hist_ok L R c' /\
         AI0c.AI0c.caps_end R (d a) c c' /\ AI0c.AI0c.k_gamma K (AI0c.AI0c.k_apply K a w) c'
   | AI0c.AI0c.BEnd al =>
       exists (rc : Z) (st : PS.Values.state),
         AI0c.AI0c.HaltsBefore R endP (fun _wc1 : AI0c.AI0c.conf R => True) c rc st /\
         AI0c.AI0c.AltHolds L R K
           (AI0c.AI0c.alt_map
              (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)) al) rc
           (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)
   end)
  := fun O L R K endP a c br => eq_refl.
Definition BrCaps_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R)
         (br : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
  @AI0c.AI0c.BrCaps L R K a c br =
  (match br with
   | AI0c.AI0c.BPost _wc1 d => AI0c.AI0c.caps_complete L (d a) /\ AI0c.AI0c.caps_fit L R (d a) c
   | AI0c.AI0c.BEnd _wc2 => True
   end)
  := fun L R K a c br => eq_refl.
Definition Proofs_Goal_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R)
         (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (c : AI0c.AI0c.conf R),
  @AI0c.Proofs.Goal O L R K r c =
  (exists (rc : Z) (st : PS.Values.state),
     AI0c.AI0c.HaltsBefore R (fun _wc1 : AI0c.AI0c.conf R => False)
       (fun _wc2 : AI0c.AI0c.conf R => True) c rc st /\
     AI0c.Proofs.EndsAs L R K r rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st)
       (AI0c.AI0c.ob_files O st))
  := fun O L R K r c => eq_refl.
Definition Proofs_NoBranches_eq :
  @AI0c.Proofs.NoBranches =
  (fix NoBranches (Wr A : Type) (r : AI0c.AI0c.Res Wr A) {struct r} : Prop :=
     match r with
     | AI0c.AI0c.Post _wc1 _wc2 => True
     | AI0c.AI0c.Ends _wc3 _wc4 _wc5 _wc6 => True
     | AI0c.AI0c.EndsRc _wc7 _wc8 => True
     | AI0c.AI0c.EndsAlt _wc9 => True
     | AI0c.AI0c.Branches _wc10 _wc11 => False
     | AI0c.AI0c.Hole _wc12 _wc13 _wc14 k => forall a : A, NoBranches Wr A (k a)
     end)
  := eq_refl.
Definition Proofs_fold13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.Proofs.fold13 L R K =
  (fix fold13
     (n : nat) (B : AI0c.AI0c.kBody K) (fr : list (AI0c.AI0c.Frame L R K)) 
     (a : AI0c.AI0c.kA K) {struct n} : AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match n with
     | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
     | S n' =>
         match AI0c.AI0c.k_popped K a with
         | Some d =>
             match fr with
             | [] => AI0c.AI0c.POutside AI0c.AI0c.WHole
             | (d', k) :: fr' =>
                 if d =? d'
                 then res13 n' B fr' a (k a)
                 else AI0c.AI0c.POutside AI0c.AI0c.WHole
             end
         | None =>
             if negb (AI0c.AI0c.nat_list_eqb (AI0c.AI0c.k_open K a) (map fst fr))
             then AI0c.AI0c.POutside AI0c.AI0c.WHole
             else
              match AI0c.AI0c.k_cut K B a with
              | AI0c.AI0c.CutSeg u =>
                  match AI0c.AI0c.lookup L R K (AI0c.AI0c.sg_kind u) a with
                  | Some cs =>
                      if AI0c.AI0c.K_cases <? length cs
                      then AI0c.AI0c.POutside AI0c.AI0c.WTooManyCases
                      else
                       match AI0c.AI0c.select L R K a u cs with
                       | AI0c.AI0c.SelOk _ r => res13 n' B fr a r
                       | AI0c.AI0c.SelNone _ => AI0c.AI0c.POutside AI0c.AI0c.WNoCase
                       | AI0c.AI0c.SelUndecided _ => AI0c.AI0c.POutside AI0c.AI0c.WUndecided
                       end
                  | None => AI0c.AI0c.POutside AI0c.AI0c.WNoSummary
                  end
              | AI0c.AI0c.CutBodyEnd => AI0c.AI0c.POutside AI0c.AI0c.WNoEnd
              | AI0c.AI0c.CutStuck => AI0c.AI0c.POutside AI0c.AI0c.WCut
              end
         end
     end
   with res13
     (n : nat) (B : AI0c.AI0c.kBody K) (fr : list (AI0c.AI0c.Frame L R K)) 
     (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) {struct n} :
       AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match n with
     | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
     | S n' =>
         match r with
         | AI0c.AI0c.Post w d =>
             if AI0c.AI0c.k_cap_ok K a (d a)
             then fold13 n' B fr (AI0c.AI0c.k_apply K a w)
             else AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Ends rc pdf err w =>
             AI0c.AI0c.PEnded rc pdf err (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))
         | AI0c.AI0c.EndsRc rc0 w =>
             AI0c.AI0c.PEndedRc rc0 (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))
         | AI0c.AI0c.EndsAlt alts =>
             AI0c.AI0c.PEndedAlt
               (map
                  (AI0c.AI0c.alt_map
                     (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)))
                  alts)
         | AI0c.AI0c.Branches _wc1 _wc2 => AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Hole _wc3 _wc4 w_h k =>
             let a_h := AI0c.AI0c.k_apply K a w_h in
             fold13 n' B ((AI0c.AI0c.k_depth K a_h, k) :: fr) a_h
         end
     end
   for
   fold13)
  := fun L R K => eq_refl.
Definition Proofs_res13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.Proofs.res13 L R K =
  (fix fold13
     (n : nat) (B : AI0c.AI0c.kBody K) (fr : list (AI0c.AI0c.Frame L R K)) 
     (a : AI0c.AI0c.kA K) {struct n} : AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match n with
     | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
     | S n' =>
         match AI0c.AI0c.k_popped K a with
         | Some d =>
             match fr with
             | [] => AI0c.AI0c.POutside AI0c.AI0c.WHole
             | (d', k) :: fr' =>
                 if d =? d'
                 then res13 n' B fr' a (k a)
                 else AI0c.AI0c.POutside AI0c.AI0c.WHole
             end
         | None =>
             if negb (AI0c.AI0c.nat_list_eqb (AI0c.AI0c.k_open K a) (map fst fr))
             then AI0c.AI0c.POutside AI0c.AI0c.WHole
             else
              match AI0c.AI0c.k_cut K B a with
              | AI0c.AI0c.CutSeg u =>
                  match AI0c.AI0c.lookup L R K (AI0c.AI0c.sg_kind u) a with
                  | Some cs =>
                      if AI0c.AI0c.K_cases <? length cs
                      then AI0c.AI0c.POutside AI0c.AI0c.WTooManyCases
                      else
                       match AI0c.AI0c.select L R K a u cs with
                       | AI0c.AI0c.SelOk _ r => res13 n' B fr a r
                       | AI0c.AI0c.SelNone _ => AI0c.AI0c.POutside AI0c.AI0c.WNoCase
                       | AI0c.AI0c.SelUndecided _ => AI0c.AI0c.POutside AI0c.AI0c.WUndecided
                       end
                  | None => AI0c.AI0c.POutside AI0c.AI0c.WNoSummary
                  end
              | AI0c.AI0c.CutBodyEnd => AI0c.AI0c.POutside AI0c.AI0c.WNoEnd
              | AI0c.AI0c.CutStuck => AI0c.AI0c.POutside AI0c.AI0c.WCut
              end
         end
     end
   with res13
     (n : nat) (B : AI0c.AI0c.kBody K) (fr : list (AI0c.AI0c.Frame L R K)) 
     (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) {struct n} :
       AI0c.AI0c.PassRes (AI0c.AI0c.kF K) :=
     match n with
     | 0 => AI0c.AI0c.POutside AI0c.AI0c.WFuel
     | S n' =>
         match r with
         | AI0c.AI0c.Post w d =>
             if AI0c.AI0c.k_cap_ok K a (d a)
             then fold13 n' B fr (AI0c.AI0c.k_apply K a w)
             else AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Ends rc pdf err w =>
             AI0c.AI0c.PEnded rc pdf err (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))
         | AI0c.AI0c.EndsRc rc0 w =>
             AI0c.AI0c.PEndedRc rc0 (AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w))
         | AI0c.AI0c.EndsAlt alts =>
             AI0c.AI0c.PEndedAlt
               (map
                  (AI0c.AI0c.alt_map
                     (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)))
                  alts)
         | AI0c.AI0c.Branches _wc1 _wc2 => AI0c.AI0c.POutside AI0c.AI0c.WCapacity
         | AI0c.AI0c.Hole _wc3 _wc4 w_h k =>
             let a_h := AI0c.AI0c.k_apply K a w_h in
             fold13 n' B ((AI0c.AI0c.k_depth K a_h, k) :: fr) a_h
         end
     end
   for
   res13)
  := fun L R K => eq_refl.
Definition Proofs_kpass13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K),
  @AI0c.Proofs.kpass13 L R K cfg B f =
  (match AI0c.AI0c.k_a0 K cfg f with
   | Some a => AI0c.Proofs.fold13 L R K (AI0c.AI0c.k_fuel K) B [] a
   | None => AI0c.AI0c.POutside AI0c.AI0c.WPreamble
   end)
  := fun L R K cfg B f => eq_refl.
Definition Proofs_CacheNoBranches_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.Proofs.CacheNoBranches L R K =
  (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
     (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) 
     (g : AI0c.AI0c.kG K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
   In (key, cs) (AI0c.AI0c.k_cache K) -> In (g, r) cs -> AI0c.Proofs.NoBranches r)
  := fun L R K => eq_refl.
Definition Proofs_alts_of_leaves :
         forall (Fx : Type) (ls : list (AI0c.AI0c.PassRes Fx)),
         AI0c.AI0c.alts_of (AI0c.AI0c.pass_of_leaves ls) = concat (map AI0c.AI0c.alts_of ls)
  := @AI0c.Proofs.alts_of_leaves.
Definition Proofs_fold_nil :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))),
         AI0c.AI0c.fold L R K n B [] acc = AI0c.AI0c.pass_of_leaves acc
  := @AI0c.Proofs.fold_nil.
Definition Proofs_res_branches_S :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (wl : list (AI0c.AI0c.Item L R K)) (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (b : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))),
         AI0c.AI0c.res L R K (S n) B wl acc fr a (AI0c.AI0c.Branches b bs) =
         (if AI0c.AI0c.br_caps_ok L R K a (b :: bs)
         then
         AI0c.AI0c.fold L R K n B (AI0c.AI0c.br_items L R K fr a (b :: bs) ++ wl)
         (acc ++ AI0c.AI0c.br_leaves L R K a (b :: bs))
         else AI0c.AI0c.POutside AI0c.AI0c.WCapacity)
  := @AI0c.Proofs.res_branches_S.
Definition Proofs_fold_head :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.fold L R K (S n) B ((fr, a) :: wl) acc = r ->
         exists
         (fr1 : list (AI0c.AI0c.Frame L R K)) (r1 : AI0c.AI0c.Res
         (AI0c.AI0c.kWr K)
         (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr1 a r1 = r
  := @AI0c.Proofs.fold_head.
Definition Proofs_acc_incl :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (B : AI0c.AI0c.kBody K)
         (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))),
         AI0c.AI0c.fold L R K n B wl acc = r ->
         forall (l : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (al : AI0c.AI0c.Alt (AI0c.AI0c.kF K)),
         In l acc -> In al (AI0c.AI0c.alts_of l) -> In al (AI0c.AI0c.alts_of r)) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr a r0 = r ->
         forall (l : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (al : AI0c.AI0c.Alt (AI0c.AI0c.kF K)),
         In l acc -> In al (AI0c.AI0c.alts_of l) -> In al (AI0c.AI0c.alts_of r))
  := @AI0c.Proofs.acc_incl.
Definition Proofs_br_caps_sound :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         forall (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R)
         (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))),
         AI0c.AI0c.br_caps_ok L R K a bs = true ->
         AI0c.AI0c.k_gamma K a c -> Forall (AI0c.AI0c.BrCaps L R K a c) bs
  := @AI0c.Proofs.br_caps_sound.
Definition Proofs_br_items_in :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (fr : list (AI0c.AI0c.Frame L R K))
         (a : AI0c.AI0c.kA K) (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)))
         (w : AI0c.AI0c.kWr K) (d : AI0c.AI0c.kA K -> AI0c.AI0c.Delta),
         In (AI0c.AI0c.BPost w d) bs ->
         In (fr, AI0c.AI0c.k_apply K a w) (AI0c.AI0c.br_items L R K fr a bs)
  := @AI0c.Proofs.br_items_in.
Definition Proofs_br_ends_in :
         forall (Wr A : Type) (bs : list (AI0c.AI0c.Branch Wr A)) (al : AI0c.AI0c.Alt Wr),
         In (AI0c.AI0c.BEnd al) bs -> In al (AI0c.AI0c.br_ends bs)
  := @AI0c.Proofs.br_ends_in.
Definition Proofs_br_leaves_in :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K)
         (bs : list (AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)))
         (al : AI0c.AI0c.Alt (AI0c.AI0c.kWr K)),
         In (AI0c.AI0c.BEnd al) bs ->
         exists l : AI0c.AI0c.PassRes (AI0c.AI0c.kF K),
         In l (AI0c.AI0c.br_leaves L R K a bs) /\
         In
         (AI0c.AI0c.alt_map
         (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)) al)
         (AI0c.AI0c.alts_of l)
  := @AI0c.Proofs.br_leaves_in.
Definition Proofs_main :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R, G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> G c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.Obligations E O W L R K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         (forall (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (c : AI0c.AI0c.conf R),
         In (fr, a) wl ->
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.Proofs.FramesExcl O L R K G fr c ->
         AI0c.AI0c.fold L R K n B wl acc = r -> AI0c.Proofs.Goal O L R K r c) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr a r0 = r ->
         (forall (fr1 : list (AI0c.AI0c.Frame L R K)) (a1 : AI0c.AI0c.kA K)
         (c1 : AI0c.AI0c.conf R),
         In (fr1, a1) wl ->
         G c1 ->
         AI0c.AI0c.k_gamma K a1 c1 ->
         AI0c.AI0c.AtBoundary L R c1 ->
         AI0c.Proofs.FramesExcl O L R K G fr1 c1 -> AI0c.Proofs.Goal O L R K r c1) /\
         (forall (B0 : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c0 c : AI0c.AI0c.conf R),
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.Proofs.FramesIncl O L R K G fr c ->
         AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (map fst fr) B0 u c0) u a c
         r0 -> AI0c.Proofs.Goal O L R K r c))
  := @AI0c.Proofs.main.
Definition Proofs_main_trace :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R, G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> G c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.Obligations E O W L R K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         (forall (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (c : AI0c.AI0c.conf R),
         In (fr, a) wl ->
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.Proofs.FramesExcl O L R K G fr c ->
         AI0c.AI0c.fold L R K n B wl acc = r ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c c_s ->
         AI0c.AI0c.PageStart R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr a r0 = r ->
         (forall (fr1 : list (AI0c.AI0c.Frame L R K)) (a1 : AI0c.AI0c.kA K)
         (c1 : AI0c.AI0c.conf R),
         In (fr1, a1) wl ->
         G c1 ->
         AI0c.AI0c.k_gamma K a1 c1 ->
         AI0c.AI0c.AtBoundary L R c1 ->
         AI0c.Proofs.FramesExcl O L R K G fr1 c1 ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c1 c_s ->
         AI0c.AI0c.PageStart R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (B0 : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c0 c : AI0c.AI0c.conf R),
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.Proofs.FramesIncl O L R K G fr c ->
         AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (map fst fr) B0 u c0) u a c
         r0 ->
         forall x c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c x ->
         AI0c.AI0c.step R x = AI0c.AI0c.SNext c_s ->
         AI0c.AI0c.PageStart R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r))
  := @AI0c.Proofs.main_trace.
Definition Proofs_fold_no_frames :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (B : AI0c.AI0c.kBody K)
         (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat)
         (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr : list (AI0c.AI0c.Frame L R K))
         (a : AI0c.AI0c.kA K),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.fold L R K n B ((fr, a) :: wl) acc = r ->
         AI0c.AI0c.k_open K a = [] -> AI0c.AI0c.k_popped K a = None -> fr = []
  := @AI0c.Proofs.fold_no_frames.
Definition Proofs_kpass_exact_gen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K))
         (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         AI0c.AI0c.kpass L R K cfg B f = r ->
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.k_gamma_files K f fs ->
         exists
         (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (fs' : AI0c.AI0c.fsnap),
         AI0c.AI0c.Pass E O W d fs (AI0c.AI0c.PO rc pdf err fs') /\
         AI0c.Proofs.EndsAs L R K r rc pdf err fs'
  := @AI0c.Proofs.kpass_exact_gen.
Definition Proofs_alts_of_one_alt :
         forall (Fx : Type) (r : AI0c.AI0c.PassRes Fx),
         AI0c.AI0c.alts_of (AI0c.AI0c.one_alt r) = AI0c.AI0c.alts_of r
  := @AI0c.Proofs.alts_of_one_alt.
Definition Proofs_one_alt_leaves :
         forall (Fx : Type) (ls1 ls2 : list (AI0c.AI0c.PassRes Fx)),
         map AI0c.AI0c.one_alt ls1 = map AI0c.AI0c.one_alt ls2 ->
         AI0c.AI0c.one_alt (AI0c.AI0c.pass_of_leaves ls1) =
         AI0c.AI0c.one_alt (AI0c.AI0c.pass_of_leaves ls2)
  := @AI0c.Proofs.one_alt_leaves.
Definition Proofs_fold_leaves_one_alt :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (B : AI0c.AI0c.kBody K) (n : nat),
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc1 acc2 : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))),
         map AI0c.AI0c.one_alt acc1 = map AI0c.AI0c.one_alt acc2 ->
         AI0c.AI0c.one_alt (AI0c.AI0c.fold L R K n B wl acc1) =
         AI0c.AI0c.one_alt (AI0c.AI0c.fold L R K n B wl acc2)) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc1 acc2 : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         map AI0c.AI0c.one_alt acc1 = map AI0c.AI0c.one_alt acc2 ->
         AI0c.AI0c.one_alt (AI0c.AI0c.res L R K n B wl acc1 fr a r0) =
         AI0c.AI0c.one_alt (AI0c.AI0c.res L R K n B wl acc2 fr a r0))
  := @AI0c.Proofs.fold_leaves_one_alt.
Definition Proofs_res_one_alt_gen :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (wl : list (AI0c.AI0c.Item L R K)) (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (w : AI0c.AI0c.kWr K) (rc0 : bool) (w' : AI0c.AI0c.kWr K),
         AI0c.AI0c.one_alt
         (AI0c.AI0c.res L R K n B wl acc fr a
         (AI0c.AI0c.EndsAlt [AI0c.AI0c.AExact rc pdf err w])) =
         AI0c.AI0c.one_alt (AI0c.AI0c.res L R K n B wl acc fr a (AI0c.AI0c.Ends rc pdf err w)) /\
         AI0c.AI0c.one_alt
         (AI0c.AI0c.res L R K n B wl acc fr a (AI0c.AI0c.EndsAlt [AI0c.AI0c.ARc rc0 w'])) =
         AI0c.AI0c.one_alt (AI0c.AI0c.res L R K n B wl acc fr a (AI0c.AI0c.EndsRc rc0 w'))
  := @AI0c.Proofs.res_one_alt_gen.
Definition Proofs_sound_one_branch :
         forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R)
         (endP : AI0c.AI0c.conf R -> Prop) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R) (w : AI0c.AI0c.kWr K)
         (d : AI0c.AI0c.kA K -> AI0c.AI0c.Delta) (al : AI0c.AI0c.Alt (AI0c.AI0c.kWr K))
         (als : list (AI0c.AI0c.Alt (AI0c.AI0c.kWr K))),
         (AI0c.AI0c.SoundRes O L R K endP u a c (AI0c.AI0c.Post w d) <->
         AI0c.AI0c.SoundRes O L R K endP u a c (AI0c.AI0c.Branches (AI0c.AI0c.BPost w d) [])) /\
         (AI0c.AI0c.SoundRes O L R K endP u a c (AI0c.AI0c.EndsAlt (al :: als)) <->
         AI0c.AI0c.SoundRes O L R K endP u a c
         (AI0c.AI0c.Branches (AI0c.AI0c.BEnd al) (map AI0c.AI0c.BEnd als)))
  := @AI0c.Proofs.sound_one_branch.
Definition Proofs_br_ends_map :
         forall (Wr A : Type) (als : list (AI0c.AI0c.Alt Wr))
         (bs : list (AI0c.AI0c.Branch Wr A)),
         bs = map AI0c.AI0c.BEnd als -> AI0c.AI0c.br_ends bs = als
  := @AI0c.Proofs.br_ends_map.
Definition Proofs_br_caps_ends :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K)
         (als : list (AI0c.AI0c.Alt (AI0c.AI0c.kWr K))),
         AI0c.AI0c.br_caps_ok L R K a (map AI0c.AI0c.BEnd als) = true
  := @AI0c.Proofs.br_caps_ends.
Definition Proofs_br_items_ends :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (fr : list (AI0c.AI0c.Frame L R K))
         (a : AI0c.AI0c.kA K) (als : list (AI0c.AI0c.Alt (AI0c.AI0c.kWr K))),
         AI0c.AI0c.br_items L R K fr a (map AI0c.AI0c.BEnd als) = []
  := @AI0c.Proofs.br_items_ends.
Definition Proofs_res_one_branch :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (wl : list (AI0c.AI0c.Item L R K)) (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (w : AI0c.AI0c.kWr K) (d : AI0c.AI0c.kA K -> AI0c.AI0c.Delta)
         (al : AI0c.AI0c.Alt (AI0c.AI0c.kWr K)) (als : list (AI0c.AI0c.Alt (AI0c.AI0c.kWr K))),
         AI0c.AI0c.res L R K n B wl acc fr a (AI0c.AI0c.Branches (AI0c.AI0c.BPost w d) []) =
         AI0c.AI0c.res L R K n B wl acc fr a (AI0c.AI0c.Post w d) /\
         AI0c.AI0c.res L R K n B wl acc fr a
         (AI0c.AI0c.Branches (AI0c.AI0c.BEnd al) (map AI0c.AI0c.BEnd als)) =
         AI0c.AI0c.res L R K n B wl acc fr a (AI0c.AI0c.EndsAlt (al :: als))
  := @AI0c.Proofs.res_one_branch.
Definition Proofs_select_in :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.select L R K a u cs =
         AI0c.AI0c.SelOk (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) r ->
         exists g : AI0c.AI0c.kG K, In (g, r) cs
  := @AI0c.Proofs.select_in.
Definition Proofs_fold_one_path :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.Proofs.CacheNoBranches L R K ->
         forall (B : AI0c.AI0c.kBody K) (n : nat),
         (forall
         (fr : list (nat * (AI0c.AI0c.kA K -> AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))))
         (a : AI0c.AI0c.kA K),
         Forall
         (fun f : nat * (AI0c.AI0c.kA K -> AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) =>
         forall a' : AI0c.AI0c.kA K, AI0c.Proofs.NoBranches (snd f a')) fr ->
         AI0c.AI0c.fold L R K n B [(fr, a)] [] = AI0c.Proofs.fold13 L R K n B fr a) /\
         (forall
         (fr : list (nat * (AI0c.AI0c.kA K -> AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))))
         (a : AI0c.AI0c.kA K) (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         Forall
         (fun f : nat * (AI0c.AI0c.kA K -> AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) =>
         forall a' : AI0c.AI0c.kA K, AI0c.Proofs.NoBranches (snd f a')) fr ->
         AI0c.Proofs.NoBranches r ->
         AI0c.AI0c.res L R K n B [] [] fr a r = AI0c.Proofs.res13 L R K n B fr a r)
  := @AI0c.Proofs.fold_one_path.
Definition Proofs_kpass_one_path :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.Proofs.CacheNoBranches L R K ->
         forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K),
         AI0c.AI0c.kpass L R K cfg B f = AI0c.Proofs.kpass13 L R K cfg B f
  := @AI0c.Proofs.kpass_one_path.
Definition Proofs_decide_one_path :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.Proofs.CacheNoBranches L R K ->
         forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
         AI0c.AI0c.decide L R K cfg B =
         AI0c.AI0c.protocol_loop (AI0c.Proofs.kpass13 L R K cfg B)
         (AI0c.AI0c.k_init_files K cfg)
  := @AI0c.Proofs.decide_one_path.

(* Version 14, part 2a (review 13, R13P-1, R13T-2, R13P-2, R13P-3; brief §2): DECISION CALLS.
   AI0c.v's DOut, dcall and dout (Resumable_ind, reprinted), DecCall, AtBoundary, SegEnd and
   dec_segments_stmt over calls, call_segments_stmt (DesignRequirements' dr_call) and version 13's
   DesignRequirements13, Keeps with dcall, KeepsCall, doutD, OwnOut, COut, twin and twinD as
   definitions, LStep from calls, LEnds, version 14's ObsAdmissible, ObsClosed, DecAfterBody at
   calls, OutHolds, res_branches, CallsCovered, Treatment, LPass, GradedOut, DecisionSplit and
   DecisionSplitV over call outcomes; version 13's statements kept as *13 records (twin13,
   twinD13, LStep13, LReach13, LHalts13, LReached13, ObsAdmissible13, ObsClosed13,
   DecAfterBody13, Treatment13, LTwinsHalt13, ai0c_pass13_stmt, LPass13, LProtocol13,
   LLoopPass13, LRunsAs13, pass_meaning13_stmt, DecisionSplit13, DecisionSplitV13,
   ai0c_kill13_stmt, ai0c_kill13_v_stmt) with version 13's Proofs.v block renamed *13; Proofs.v's
   version 14 block (call_trace, the run lemmas over calls, nocall_*, call_segend, call_case,
   res_branch_cover, lmain, lpass_exact, lloop_sound, dec_fold_state at calls, graded_out_lprotocol,
   split_runs, pass_meaning, kill_of_decision_split at both strengths and both legalities,
   kill_needs_two_outcomes, admissibility). Generated by ~/.cache/lp-ai0c/v14/p2a/gen/gen12.py
   (version 13's, unchanged) from spec_new.txt; the bindings above whose objects changed were
   reprinted by fixloop.py, and thirteen bindings of names gone from Proofs.v were dropped
   (nodec_twinD, nodec_lreach, nodec_dec_segments, nodec_after_body, nodec_lhalts,
   page_split_needs_dec, body_split_needs_dec, dec_no_frames, kill_needs_twinD,
   kill_never_under_eqL, outside_if_first_triple_differs, outside_if_first_rc_differs,
   obs_closed_of_twinD: each is bound below under its *13 name). *)
Definition twinD13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.twinD13 L R lg c c' =
  (AI0c.AI0c.twin13 R lg c c' /\
   (exists k : AI0c.AI0c.DKind, AI0c.AI0c.dret R c = Some k /\ AI0c.AI0c.dret R c' = Some k) /\
   AI0c.AI0c.Keeps L R c c')
  := fun L R lg c c' => eq_refl.
Definition LStep13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.LStep13 L R lg c c' =
  (AI0c.AI0c.step R c = AI0c.AI0c.SNext c' \/ AI0c.AI0c.twinD13 L R lg c c')
  := fun L R lg c c' => eq_refl.
Definition LReach13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
  @AI0c.AI0c.LReach13 L R lg =
  (Coq.Relations.Relation_Operators.clos_refl_trans (AI0c.AI0c.conf R) (AI0c.AI0c.LStep13 L R lg))
  := fun L R lg => eq_refl.
Definition LHalts13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.LHalts13 L R lg c =
  (exists (c_e : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
     AI0c.AI0c.LReach13 L R lg c c_e /\ AI0c.AI0c.step R c_e = AI0c.AI0c.SHalted code st)
  := fun L R lg c => eq_refl.
Definition LReached13_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.LReached13 W L R lg c =
  (exists (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
     AI0c.AI0c.LReach13 L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c)
  := fun W L R lg c => eq_refl.
Definition AI0c_ObsAdmissible13_ind :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : Prop),
         ((forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         (forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached13 W L R lg c -> AI0c.AI0c.twinD13 L R lg c c' -> Inv c') ->
         (forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached13 W L R lg c) ->
         (forall c : AI0c.AI0c.conf R, same_obs c c) ->
         (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c) ->
         (forall c1 c2 c3 : AI0c.AI0c.conf R,
         same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> AI0c.AI0c.twinD13 L R lg c c' -> same_obs c c') ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD13 L R lg) c c') ->
         (forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c') -> P) ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs -> P
  := @AI0c.AI0c.ObsAdmissible13_ind.
Definition ObsClosed13_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
  @AI0c.AI0c.ObsClosed13 L R lg Inv same_obs P =
  (forall c c' : AI0c.AI0c.conf R,
   Inv c -> Inv c' -> same_obs c c' -> AI0c.AI0c.LHalts13 L R lg c' -> P c -> P c')
  := fun L R lg Inv same_obs P => eq_refl.
Definition DecAfterBody13_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.DecAfterBody13 W L R K =
  (forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) 
     (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (a : AI0c.AI0c.kA K) 
     (c : AI0c.AI0c.conf R),
   AI0c.AI0c.k_parse K d = Some (cfg, B) ->
   AI0c.AI0c.k_gamma_files K f fs ->
   AI0c.AI0c.k_a0 K cfg f = Some a ->
   AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B) (fun _wc1 : AI0c.AI0c.conf R => True)
     (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
   AI0c.AI0c.Until R (AI0c.AI0c.k_body_start K cfg B)
     (fun y : AI0c.AI0c.conf R => ~ AI0c.AI0c.DecRet R y)
     (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c)
  := fun W L R K => eq_refl.
Definition Treatment13_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K =
  (AI0c.AI0c.Obligations E O W L R K /\
   AI0c.AI0c.DesignRequirements13 W L R K /\
   AI0c.AI0c.Pinned W L R K /\
   (forall a : AI0c.AI0c.kA K, AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_gamma K a)) /\
   (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)),
    AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_occurs K B u)) /\
   (forall (key : AI0c.AI0c.Key (AI0c.AI0c.kSK K) (AI0c.AI0c.kAV K))
      (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
    In (key, cs) (AI0c.AI0c.k_cache K) ->
    AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.KeyHolds L R K key)) /\
   AI0c.AI0c.DecAfterBody13 W L R K)
  := fun E O W L R lg Inv same_obs K => eq_refl.
Definition LTwinsHalt13_eq : forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (K : AI0c.AI0c.Kernel L R)
         (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.LTwinsHalt13 W L R lg K d =
  (forall fs : AI0c.AI0c.fsnap,
   AI0c.AI0c.KPass L R K d fs ->
   forall c : AI0c.AI0c.conf R,
   AI0c.AI0c.LReach13 L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c -> AI0c.AI0c.Halts R c)
  := fun W L R lg K d => eq_refl.
Definition LPass13_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
  @AI0c.AI0c.LPass13 O W L R lg d fs po =
  (exists (c_e : AI0c.AI0c.conf R) (rc : Z) (st : PS.Values.state),
     AI0c.AI0c.LReach13 L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c_e /\
     AI0c.AI0c.step R c_e = AI0c.AI0c.SHalted rc st /\
     po = AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st))
  := fun O W L R lg d fs po => eq_refl.
Definition LProtocol13_eq : forall (O0 : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
  @AI0c.AI0c.LProtocol13 O0 W L R lg d v e =
  (AI0c.AI0c.LoopRel (AI0c.AI0c.LPass13 O0 W L R lg d) 0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
     v e)
  := fun O0 W L R lg d v e => eq_refl.
Definition AI0c_LLoopPass13_ind :
         forall (O0 : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (P : nat -> AI0c.AI0c.fsnap -> Prop),
         P 0 (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d)) ->
         (forall (k : nat) (fs : AI0c.AI0c.fsnap) (rc : Z)
         (pdf : bool) (err : option AI0c.AI0c.ErrInfo) (fs' : AI0c.AI0c.fsnap),
         AI0c.AI0c.LLoopPass13 O0 W L R lg d k fs ->
         P k fs ->
         AI0c.AI0c.LPass13 O0 W L R lg d fs (AI0c.AI0c.PO rc pdf err fs') ->
         rc <> 0%Z -> S k < AI0c.AI0c.max_passes -> P (S k) fs') ->
         forall (n : nat) (f : AI0c.AI0c.fsnap),
         AI0c.AI0c.LLoopPass13 O0 W L R lg d n f -> P n f
  := @AI0c.AI0c.LLoopPass13_ind.
Definition LRunsAs13_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
  @AI0c.AI0c.LRunsAs13 O W L R lg d ro fs =
  (match ro with
   | AI0c.AI0c.RLoop k => AI0c.AI0c.LLoopPass13 O W L R lg d k fs
   | AI0c.AI0c.RConfirm =>
       exists
         (k : nat) (fs0 : AI0c.AI0c.fsnap) (pdf : bool) (err : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LLoopPass13 O W L R lg d k fs0 /\
         AI0c.AI0c.LPass13 O W L R lg d fs0 (AI0c.AI0c.PO 0 pdf err fs)
   end)
  := fun O W L R lg d ro fs => eq_refl.
Definition DecisionSplit13_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.DecisionSplit13 E O W L R lg d =
  (exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c c' : AI0c.AI0c.conf R),
     AI0c.AI0c.LRunsAs13 O W L R lg d ro fs /\
     AI0c.AI0c.LReach13 L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
     AI0c.AI0c.twinD13 L R lg c c' /\
     (exists
        (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) (v' : AI0c.AI0c.Verdict) 
      (e' : option AI0c.AI0c.ErrInfo),
        AI0c.AI0c.GradedIn E O W R d ro c v e /\
        AI0c.AI0c.GradedIn E O W R d ro c' v' e' /\ ~ (v = v' /\ e = e')))
  := fun E O W L R lg d => eq_refl.
Definition DecisionSplitV13_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.DecisionSplitV13 E O W L R lg d =
  (exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c c' : AI0c.AI0c.conf R),
     AI0c.AI0c.LRunsAs13 O W L R lg d ro fs /\
     AI0c.AI0c.LReach13 L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c /\
     AI0c.AI0c.twinD13 L R lg c c' /\
     (exists
        (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) (v' : AI0c.AI0c.Verdict) 
      (e' : option AI0c.AI0c.ErrInfo),
        AI0c.AI0c.GradedIn E O W R d ro c v e /\
        AI0c.AI0c.GradedIn E O W R d ro c' v' e' /\ v <> v'))
  := fun E O W L R lg d => eq_refl.
Definition ai0c_pass13_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_pass13_stmt E O W L R lg Inv same_obs battery members =
  (AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
   (exists K : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K /\
      AI0c.AI0c.ai0c_no_contradiction_stmt L R K battery /\
      Forall
        (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.ReachesBody W L R K d /\
         AI0c.AI0c.LTwinsHalt13 W L R lg K d /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false) members))
  := fun E O W L R lg Inv same_obs battery members => eq_refl.
Definition pass_meaning13_stmt_eq : forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.pass_meaning13_stmt O W L R lg K d =
  (AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
   (exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
      AI0c.AI0c.LProtocol13 O W L R lg d v e) /\
   (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
    AI0c.AI0c.LProtocol13 O W L R lg d v e ->
    AI0c.AI0c.graded_as (AI0c.AI0c.decide_doc L R K d) v e) /\
   (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo) 
      (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
    AI0c.AI0c.LProtocol13 O W L R lg d v e ->
    AI0c.AI0c.LProtocol13 O W L R lg d v' e' -> v = v' /\ e = e'))
  := fun O W L R lg K d => eq_refl.
Definition ai0c_kill13_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements13 W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   AI0c.AI0c.DecisionSplit13 E O W L R lg d /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R lg Inv same_obs d => eq_refl.
Definition ai0c_kill13_v_stmt_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop) (d : AI0c.AI0c.Doc),
  @AI0c.AI0c.ai0c_kill13_v_stmt E O W L R lg Inv same_obs d =
  (AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
   (exists K0 : AI0c.AI0c.Kernel L R,
      AI0c.AI0c.Obligations E O W L R K0 /\
      AI0c.AI0c.DesignRequirements13 W L R K0 /\
      AI0c.AI0c.Pinned W L R K0 /\ AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
   AI0c.AI0c.DecisionSplitV13 E O W L R lg d /\
   (forall K : AI0c.AI0c.Kernel L R,
    AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
    AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true))
  := fun E O W L R lg Inv same_obs d => eq_refl.
Definition AI0c_adm13_start :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))
  := @AI0c.AI0c.adm13_start.
Definition AI0c_adm13_step :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1
  := @AI0c.AI0c.adm13_step.
Definition AI0c_adm13_height :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1
  := @AI0c.AI0c.adm13_height.
Definition AI0c_adm13_inv_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached13 W L R lg c -> AI0c.AI0c.twinD13 L R lg c c' -> Inv c'
  := @AI0c.AI0c.adm13_inv_lower.
Definition AI0c_adm13_inv_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached13 W L R lg c
  := @AI0c.AI0c.adm13_inv_upper.
Definition AI0c_adm13_refl :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, same_obs c c
  := @AI0c.AI0c.adm13_refl.
Definition AI0c_adm13_sym :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> same_obs c' c
  := @AI0c.AI0c.adm13_sym.
Definition AI0c_adm13_trans :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c1 c2 c3 : AI0c.AI0c.conf R,
         same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3
  := @AI0c.AI0c.adm13_trans.
Definition AI0c_adm13_obs_lower :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> AI0c.AI0c.twinD13 L R lg c c' -> same_obs c c'
  := @AI0c.AI0c.adm13_obs_lower.
Definition AI0c_adm13_obs_upper :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD13 L R lg) c c'
  := @AI0c.AI0c.adm13_obs_upper.
Definition AI0c_adm13_keeps :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R, same_obs c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.AI0c.adm13_keeps.
Definition Proofs_LPath13_ind :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (P : nat -> AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         (forall c x : AI0c.AI0c.conf R, AI0c.AI0c.Reach R c x -> P 0 c x) ->
         (forall (n : nat) (c y y' x : AI0c.AI0c.conf R),
         AI0c.AI0c.Reach R c y ->
         AI0c.AI0c.twinD13 L R lg y y' ->
         AI0c.Proofs.LPath13 L R lg n y' x -> P n y' x -> P (S n) c x) ->
         forall (n : nat) (c c0 : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg n c c0 -> P n c c0
  := @AI0c.Proofs.LPath13_ind.
Definition Proofs_lpath_pre13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (n : nat) (c1 x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg n c1 x ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.Reach R c c1 -> AI0c.Proofs.LPath13 L R lg n c x
  := @AI0c.Proofs.lpath_pre13.
Definition Proofs_lpath_app13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (n : nat) (c y : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg n c y ->
         forall (m : nat) (x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg m y x -> AI0c.Proofs.LPath13 L R lg (n + m) c x
  := @AI0c.Proofs.lpath_app13.
Definition Proofs_lreach_lpath13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c x : AI0c.AI0c.conf R),
         AI0c.AI0c.LReach13 L R lg c x -> exists n : nat, AI0c.Proofs.LPath13 L R lg n c x
  := @AI0c.Proofs.lreach_lpath13.
Definition Proofs_reach_lreach13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c x : AI0c.AI0c.conf R),
         AI0c.AI0c.Reach R c x -> AI0c.AI0c.LReach13 L R lg c x
  := @AI0c.Proofs.reach_lreach13.
Definition Proofs_lpath_lreach13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (n : nat) (c x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg n c x -> AI0c.AI0c.LReach13 L R lg c x
  := @AI0c.Proofs.lpath_lreach13.
Definition Proofs_twinD_dec_l13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD13 L R lg c c' -> AI0c.AI0c.DecRet R c
  := @AI0c.Proofs.twinD_dec_l13.
Definition Proofs_twinD_dec_r13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD13 L R lg c c' -> AI0c.AI0c.DecRet R c'
  := @AI0c.Proofs.twinD_dec_r13.
Definition Proofs_twinD_keeps13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD13 L R lg c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.Proofs.twinD_keeps13.
Definition Proofs_lpath_reroot13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (P : AI0c.AI0c.conf R -> Prop)
         (n : nat) (a x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg n a x ->
         forall (c0 : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         AI0c.AI0c.step R x = AI0c.AI0c.SHalted code st ->
         AI0c.AI0c.Until R P (fun y : AI0c.AI0c.conf R => ~ AI0c.AI0c.DecRet R y) a c0 ->
         AI0c.Proofs.LPath13 L R lg n c0 x
  := @AI0c.Proofs.lpath_reroot13.
Definition Proofs_twinD_boundary13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD13 L R lg c c' -> AI0c.AI0c.AtBoundary L R c'
  := @AI0c.Proofs.twinD_boundary13.
Definition Proofs_nodec_twinD13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dret R c = None) ->
         forall c c' : AI0c.AI0c.conf R, ~ AI0c.AI0c.twinD13 L R lg c c'
  := @AI0c.Proofs.nodec_twinD13.
Definition Proofs_nodec_lreach13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dret R c = None) ->
         forall c x : AI0c.AI0c.conf R, AI0c.AI0c.LReach13 L R lg c x -> AI0c.AI0c.Reach R c x
  := @AI0c.Proofs.nodec_lreach13.
Definition Proofs_nodec_dec_segments13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dret R c = None) ->
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         AI0c.AI0c.dec_segments_stmt L R K
  := @AI0c.Proofs.nodec_dec_segments13.
Definition Proofs_nodec_after_body13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dret R c = None) ->
         AI0c.AI0c.DecAfterBody13 W L R K
  := @AI0c.Proofs.nodec_after_body13.
Definition Proofs_nodec_lhalts13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dret R c = None) ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.LHalts13 L R lg c -> AI0c.AI0c.Halts R c
  := @AI0c.Proofs.nodec_lhalts13.
Definition Proofs_inv_lreach13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall a b : AI0c.AI0c.conf R, AI0c.AI0c.LReach13 L R lg a b -> Inv a -> Inv b
  := @AI0c.Proofs.inv_lreach13.
Definition Proofs_lreached_inv13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.LReached13 W L R lg c -> Inv c
  := @AI0c.Proofs.lreached_inv13.
Definition Proofs_inv_determinedL13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c : AI0c.AI0c.conf R, Inv c <-> AI0c.AI0c.LReached13 W L R lg c
  := @AI0c.Proofs.inv_determinedL13.
Definition Proofs_rst_twinD_dec13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD13 L R lg) c c' ->
         c = c' \/ AI0c.AI0c.DecRet R c /\ AI0c.AI0c.DecRet R c'
  := @AI0c.Proofs.rst_twinD_dec13.
Definition Proofs_same_obs_off_dec13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         Inv c -> Inv c' -> same_obs c c' -> ~ AI0c.AI0c.DecRet R c -> c = c'
  := @AI0c.Proofs.same_obs_off_dec13.
Definition Proofs_page_split_needs_dec13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.fuel_monotone_stmt E ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.PageSplit E O W L R Inv same_obs d ->
         exists c_s : AI0c.AI0c.conf R, AI0c.AI0c.PageStart R c_s /\ AI0c.AI0c.DecRet R c_s
  := @AI0c.Proofs.page_split_needs_dec13.
Definition Proofs_body_split_needs_dec13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.fuel_monotone_stmt E ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.BodySplit E O W L R Inv same_obs d ->
         exists (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.RunsAs E O W d ro fs /\
         (forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.NotLate L R d (AI0c.AI0c.pass_io W d fs) c ->
         AI0c.AI0c.AtBoundary L R c -> AI0c.AI0c.DecRet R c)
  := @AI0c.Proofs.body_split_needs_dec13.
Definition Proofs_obs_closed_of_halts13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsClosed13 L R lg Inv same_obs P ->
         AI0c.AI0c.ObsClosed12 R Inv same_obs P
  := @AI0c.Proofs.obs_closed_of_halts13.
Definition Proofs_keepsD_chain13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD13 L R lg) c c' -> AI0c.AI0c.Keeps L R c c'
  := @AI0c.Proofs.keepsD_chain13.
Definition Proofs_keepsD_admissible13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop),
         (forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap),
         Inv (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs))) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> Inv c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         Inv c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         (forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached13 W L R lg c -> AI0c.AI0c.twinD13 L R lg c c' -> Inv c') ->
         (forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached13 W L R lg c) ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD13 L R lg))
  := @AI0c.Proofs.keepsD_admissible13.
Definition Proofs_lreached_admissible13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         (forall c c1 : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached13 W L R lg c ->
         AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.ObsAdmissible13 W L R lg (AI0c.AI0c.LReached13 W L R lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD13 L R lg))
  := @AI0c.Proofs.lreached_admissible13.
Definition Proofs_catD_conflict_unsat13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.twinD13 L R lg c c' ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         False
  := @AI0c.Proofs.catD_conflict_unsat13.
Definition Proofs_endlineD_conflict_unsat13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.twinD13 L R lg c c' ->
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) <>
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c') -> False
  := @AI0c.Proofs.endlineD_conflict_unsat13.
Definition Proofs_eq_not_admissibleL13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.LReached13 W L R lg c ->
         AI0c.AI0c.twinD13 L R lg c c' ->
         c' <> c ->
         forall Inv : AI0c.AI0c.conf R -> Prop, ~ AI0c.AI0c.ObsAdmissible13 W L R lg Inv eq
  := @AI0c.Proofs.eq_not_admissibleL13.
Definition Proofs_reached_not_admissibleL13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.LReached13 W L R lg c ->
         AI0c.AI0c.twinD13 L R lg c c' ->
         ~ AI0c.AI0c.Reached W R c' ->
         forall same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop,
         ~ AI0c.AI0c.ObsAdmissible13 W L R lg (AI0c.AI0c.Reached W R) same_obs
  := @AI0c.Proofs.reached_not_admissibleL13.
Definition Proofs_inv_reachL13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         forall a b : AI0c.AI0c.conf R, Inv a -> AI0c.AI0c.Reach R a b -> Inv b
  := @AI0c.Proofs.inv_reachL13.
Definition Proofs_dec_no_frames13 :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.dec_segments_stmt L R K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K))
         (n : nat) (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr : list (AI0c.AI0c.Frame L R K))
         (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.fold L R K n B ((fr, a) :: wl) acc = r ->
         AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.DecRet R c -> fr = []
  := @AI0c.Proofs.dec_no_frames13.
Definition Proofs_lmain13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         (forall a : AI0c.AI0c.kA K,
         AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_gamma K a)) ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         forall (n : nat) (c x : AI0c.AI0c.conf R),
         AI0c.Proofs.LPath13 L R lg n c x ->
         forall (code : Z) (st : PS.Values.state),
         AI0c.AI0c.step R x = AI0c.AI0c.SHalted code st ->
         forall (n0 : nat) (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (a : AI0c.AI0c.kA K),
         Inv c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.AI0c.fold L R K n0 B (([], a) :: wl) acc = r ->
         AI0c.Proofs.EndsAs L R K r code (AI0c.AI0c.ob_pdf O st)
         (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)
  := @AI0c.Proofs.lmain13.
Definition Proofs_lpass_exact13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody13 W L R K ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         (forall a : AI0c.AI0c.kA K,
         AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_gamma K a)) ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         (forall w : AI0c.AI0c.Why, AI0c.AI0c.kpass L R K cfg B f <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.k_gamma_files K f fs ->
         AI0c.AI0c.LPass13 O W L R lg d fs po ->
         exists
         (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (fs' : AI0c.AI0c.fsnap),
         po = AI0c.AI0c.PO rc pdf err fs' /\
         AI0c.Proofs.EndsAs L R K (AI0c.AI0c.kpass L R K cfg B f) rc pdf err fs'
  := @AI0c.Proofs.lpass_exact13.
Definition Proofs_lloop_sound13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody13 W L R K ->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         (forall a : AI0c.AI0c.kA K,
         AI0c.AI0c.ObsClosed13 L R lg Inv same_obs (AI0c.AI0c.k_gamma K a)) ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         forall (k : nat) (fs : AI0c.AI0c.fsnap) (v' : AI0c.AI0c.Verdict)
         (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel (AI0c.AI0c.LPass13 O W L R lg d) k fs v' e' ->
         forall (f : AI0c.AI0c.kF K) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.k_gamma_files K f fs ->
         k < AI0c.AI0c.max_passes ->
         AI0c.AI0c.loop_dec (AI0c.AI0c.kpass L R K cfg B) (AI0c.AI0c.max_passes - k) f =
         AI0c.AI0c.DDecided v e -> v' = v /\ e' = e
  := @AI0c.Proofs.lloop_sound13.
Definition Proofs_dec_fold_state13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody13 W L R K ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (fs : AI0c.AI0c.fsnap) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         AI0c.AI0c.kpass L R K cfg B f = r ->
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.k_gamma_files K f fs ->
         forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.DecRet R c ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c /\ AI0c.AI0c.fold L R K n' B (([], a') :: wl') acc' = r
  := @AI0c.Proofs.dec_fold_state13.
Definition Proofs_pass_lpass13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.Pass E O W d fs po -> AI0c.AI0c.LPass13 O W L R lg d fs po
  := @AI0c.Proofs.pass_lpass13.
Definition Proofs_protocol_lprotocol13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e -> AI0c.AI0c.LProtocol13 O W L R lg d v e
  := @AI0c.Proofs.protocol_lprotocol13.
Definition Proofs_llooppass_lift13 :
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (k : nat) (fs : AI0c.AI0c.fsnap)
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LLoopPass13 O W L R lg d k fs ->
         AI0c.AI0c.LoopRel (AI0c.AI0c.LPass13 O W L R lg d) k fs v e ->
         AI0c.AI0c.LProtocol13 O W L R lg d v e
  := @AI0c.Proofs.llooppass_lift13.
Definition Proofs_graded_lprotocol13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf R) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LRunsAs13 O W L R lg d ro fs ->
         AI0c.AI0c.LReach13 L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.GradedIn E O W R d ro c v e -> AI0c.AI0c.LProtocol13 O W L R lg d v e
  := @AI0c.Proofs.graded_lprotocol13.
Definition Proofs_split_runs13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.DecisionSplit13 E O W L R lg d ->
         exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol13 O W L R lg d v e /\
         AI0c.AI0c.LProtocol13 O W L R lg d v' e' /\ ~ (v = v' /\ e = e')
  := @AI0c.Proofs.split_runs13.
Definition Proofs_pass_meaning13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
         AI0c.AI0c.pass_meaning13_stmt O W L R lg K d
  := @AI0c.Proofs.pass_meaning13.
Definition Proofs_ai0c_pass_meaning13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass13_stmt E O W L R lg Inv same_obs battery members ->
         exists K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K /\
         Forall
         (fun d : AI0c.AI0c.Doc =>
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false /\
         AI0c.AI0c.pass_meaning13_stmt O W L R lg K d) members
  := @AI0c.Proofs.ai0c_pass_meaning13.
Definition Proofs_kill_of_decision_split13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         AI0c.AI0c.DecisionSplit13 E O W L R lg d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_of_decision_split13.
Definition Proofs_kill_iff_decision_split13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv same_obs d <->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         AI0c.AI0c.DecisionSplit13 E O W L R lg d
  := @AI0c.Proofs.kill_iff_decision_split13.
Definition Proofs_decision_split_of_v13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.DecisionSplitV13 E O W L R lg d ->
         AI0c.AI0c.DecisionSplit13 E O W L R lg d
  := @AI0c.Proofs.decision_split_of_v13.
Definition Proofs_kill_v_iff_decision_split13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill13_v_stmt E O W L R lg Inv same_obs d <->
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs /\
         (exists K0 : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Obligations E O W L R K0 /\
         AI0c.AI0c.DesignRequirements13 W L R K0 /\
         AI0c.AI0c.Pinned W L R K0 /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K0 d) = false) /\
         AI0c.AI0c.DecisionSplitV13 E O W L R lg d
  := @AI0c.Proofs.kill_v_iff_decision_split13.
Definition Proofs_kill_v_killL13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill13_v_stmt E O W L R lg Inv same_obs d ->
         AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv same_obs d
  := @AI0c.Proofs.kill_v_killL13.
Definition Proofs_pass_kill_exclusiveL13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass13_stmt E O W L R lg Inv same_obs battery members ->
         In d members -> ~ AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv same_obs d
  := @AI0c.Proofs.pass_kill_exclusiveL13.
Definition Proofs_kill_needs_twinD13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         (forall c c' : AI0c.AI0c.conf R, AI0c.AI0c.twinD13 L R lg c c' -> c = c') ->
         ~ AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv same_obs d
  := @AI0c.Proofs.kill_needs_twinD13.
Definition Proofs_kill_never_under_eqL13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc), ~ AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv eq d
  := @AI0c.Proofs.kill_never_under_eqL13.
Definition Proofs_kill_has_verdictL13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv same_obs d ->
         exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e
  := @AI0c.Proofs.kill_has_verdictL13.
Definition Proofs_pass_member_has_verdictL13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass13_stmt E O W L R lg Inv same_obs battery members ->
         Forall
         (fun d : AI0c.AI0c.Doc =>
         exists (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.Protocol E O W d v e) members
  := @AI0c.Proofs.pass_member_has_verdictL13.
Definition Proofs_pass_meaning_all13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.Treatment13 E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.pass_meaning13_stmt O W L R AI0c.AI0c.LegalAll K d
  := @AI0c.Proofs.pass_meaning_all13.
Definition Proofs_pass_meaning_chosen13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         AI0c.AI0c.Treatment13 E O W L R AI0c.AI0c.LegalChosen Inv same_obs K ->
         AI0c.AI0c.pass_meaning13_stmt O W L R AI0c.AI0c.LegalChosen K d
  := @AI0c.Proofs.pass_meaning_chosen13.
Definition Proofs_kill_of_decision_split_all13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.DecisionSplit13 E O W L R AI0c.AI0c.LegalAll d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment13 E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_of_decision_split_all13.
Definition Proofs_kill_of_decision_split_chosen13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         AI0c.AI0c.DecisionSplit13 E O W L R AI0c.AI0c.LegalChosen d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment13 E O W L R AI0c.AI0c.LegalChosen Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_of_decision_split_chosen13.
Definition Proofs_obs_closed_of_twinD13 :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         (forall c c' : AI0c.AI0c.conf R, AI0c.AI0c.twinD13 L R lg c c' -> P c <-> P c') ->
         AI0c.AI0c.ObsClosed13 L R lg Inv same_obs P
  := @AI0c.Proofs.obs_closed_of_twinD13.
Definition Proofs_no_split_of_decided13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
         ~ AI0c.AI0c.DecisionSplit13 E O W L R lg d
  := @AI0c.Proofs.no_split_of_decided13.
Definition Proofs_no_pass_of_split13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         In d members ->
         AI0c.AI0c.DecisionSplit13 E O W L R lg d ->
         ~ AI0c.AI0c.ai0c_pass13_stmt E O W L R lg Inv same_obs battery members
  := @AI0c.Proofs.no_pass_of_split13.
Definition Proofs_pass_excludes_kill13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ai0c_pass13_stmt E O W L R lg Inv same_obs battery members ->
         In d members ->
         ~ AI0c.AI0c.DecisionSplit13 E O W L R lg d /\
         (forall (Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         ~ AI0c.AI0c.ai0c_kill13_stmt E O W L R lg Inv' same_obs' d)
  := @AI0c.Proofs.pass_excludes_kill13.
Definition Proofs_outside_if_first_rc_differs13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K)
         (f : AI0c.AI0c.kF K) (alts : list (AI0c.AI0c.Alt (AI0c.AI0c.kF K))),
         AI0c.AI0c.kpass L R K cfg B f <> AI0c.AI0c.PEndedAlt alts) ->
         forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (fs : AI0c.AI0c.fsnap) (rc' : Z) (pdf' : bool) (err' : option AI0c.AI0c.ErrInfo)
         (fs' : AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass13 O W L R lg d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
         (AI0c.AI0c.PO rc pdf err fs) ->
         AI0c.AI0c.LPass13 O W L R lg d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
         (AI0c.AI0c.PO rc' pdf' err' fs') ->
         (rc =? 0)%Z <> (rc' =? 0)%Z ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.outside_if_first_rc_differs13.
Definition Proofs_outside_if_first_triple_differs13 :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible13 W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment13 E O W L R lg Inv same_obs K ->
         (forall (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K) (f : AI0c.AI0c.kF K),
         AI0c.AI0c.StatesTriple (AI0c.AI0c.kpass L R K cfg B f)) ->
         forall (rc : Z) (pdf : bool) (err : option AI0c.AI0c.ErrInfo)
         (fs : AI0c.AI0c.fsnap) (rc' : Z) (pdf' : bool) (err' : option AI0c.AI0c.ErrInfo)
         (fs' : AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass13 O W L R lg d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
         (AI0c.AI0c.PO rc pdf err fs) ->
         AI0c.AI0c.LPass13 O W L R lg d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))
         (AI0c.AI0c.PO rc' pdf' err' fs') ->
         ~ (rc = rc' /\ pdf = pdf' /\ err = err') ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.outside_if_first_triple_differs13.
Definition res_branches_eq : forall (Wr A : Type) (r : AI0c.AI0c.Res Wr A),
  @AI0c.AI0c.res_branches Wr A r =
  (match r with
   | AI0c.AI0c.Post w d => [AI0c.AI0c.BPost w d]
   | AI0c.AI0c.Ends rc pdf err w => [AI0c.AI0c.BEnd (AI0c.AI0c.AExact rc pdf err w)]
   | AI0c.AI0c.EndsRc rc0 w => [AI0c.AI0c.BEnd (AI0c.AI0c.ARc rc0 w)]
   | AI0c.AI0c.EndsAlt alts => map AI0c.AI0c.BEnd alts
   | AI0c.AI0c.Branches b bs => b :: bs
   | AI0c.AI0c.Hole _wc1 _wc2 _wc3 _wc4 => []
   end)
  := fun Wr A r => eq_refl.
Definition DecCall_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R),
  @AI0c.AI0c.DecCall R c =
  (exists k : AI0c.AI0c.DKind, AI0c.AI0c.dcall R c = Some k)
  := fun R c => eq_refl.
Definition call_segments_stmt_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.call_segments_stmt L R K =
  (forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (c c' : AI0c.AI0c.conf R),
   AI0c.AI0c.DecCall R c -> AI0c.AI0c.k_segend K B u c c' -> AI0c.AI0c.DecRet R c')
  := fun L R K => eq_refl.
Definition KeepsCall_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.KeepsCall L R c c' =
  (AI0c.AI0c.disp_shape (AI0c.AI0c.dispatch R c) = AI0c.AI0c.disp_shape (AI0c.AI0c.dispatch R c') /\
   AI0c.AI0c.ev_shape (AI0c.AI0c.lev R c) = AI0c.AI0c.ev_shape (AI0c.AI0c.lev R c') /\
   AI0c.AI0c.pb R c = AI0c.AI0c.pb R c' /\
   option_map (map AI0c.AI0c.lv_shape) (AI0c.AI0c.l_stack L (AI0c.AI0c.store R c)) =
   option_map (map AI0c.AI0c.lv_shape) (AI0c.AI0c.l_stack L (AI0c.AI0c.store R c')) /\
   (AI0c.AI0c.hist_ok L R c <-> AI0c.AI0c.hist_ok L R c') /\
   (forall b : Z,
    AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b = AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b) /\
   AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) = AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c'))
  := fun L R c c' => eq_refl.
Definition doutD_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
  @AI0c.AI0c.doutD L R lg c o =
  (AI0c.AI0c.dout R lg c o /\
   (exists k : AI0c.AI0c.DKind,
      AI0c.AI0c.dcall R c = Some k /\
      match o with
      | AI0c.AI0c.DRet c' => AI0c.AI0c.dret R c' = Some k /\ AI0c.AI0c.KeepsCall L R c c'
      | AI0c.AI0c.DHalt _wc1 _wc2 => True
      end))
  := fun L R lg c o => eq_refl.
Definition OwnOut_eq : forall (R : AI0c.AI0c.Resumable) (c : AI0c.AI0c.conf R)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
  @AI0c.AI0c.OwnOut R c o =
  (exists k : AI0c.AI0c.DKind,
     AI0c.AI0c.dcall R c = Some k /\
     match o with
     | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.Until R (fun y : AI0c.AI0c.conf R => AI0c.AI0c.dret R y = Some k)
           (fun _wc1 : AI0c.AI0c.conf R => True) c c'
     | AI0c.AI0c.DHalt rc st =>
         AI0c.AI0c.HaltsBefore R (fun y : AI0c.AI0c.conf R => AI0c.AI0c.dret R y = Some k)
           (fun _wc2 : AI0c.AI0c.conf R => True) c rc st
     end)
  := fun R c o => eq_refl.
Definition COut_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
  @AI0c.AI0c.COut L R lg c o =
  (AI0c.AI0c.OwnOut R c o \/ AI0c.AI0c.doutD L R lg c o)
  := fun L R lg c o => eq_refl.
Definition twin_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.twin L R lg c c' =
  (exists c0 : AI0c.AI0c.conf R,
     AI0c.AI0c.COut L R lg c0 (AI0c.AI0c.DRet c) /\ AI0c.AI0c.COut L R lg c0 (AI0c.AI0c.DRet c'))
  := fun L R lg c c' => eq_refl.
Definition twin13_eq : forall (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality)
         (c c' : AI0c.AI0c.conf R),
  @AI0c.AI0c.twin13 R lg c c' =
  (AI0c.AI0c.dout R lg c (AI0c.AI0c.DRet c'))
  := fun R lg c c' => eq_refl.
Definition LEnds_eq : forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R) (rc : Z) (st : PS.Values.state),
  @AI0c.AI0c.LEnds L R lg c rc st =
  (AI0c.AI0c.step R c = AI0c.AI0c.SHalted rc st \/
   AI0c.AI0c.dcall R c <> None /\ AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DHalt rc st))
  := fun L R lg c rc st => eq_refl.
Definition OutHolds_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R) (a : AI0c.AI0c.kA K)
         (br : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
  @AI0c.AI0c.OutHolds O L R K a br o =
  (match br with
   | AI0c.AI0c.BPost w _wc1 =>
       match o with
       | AI0c.AI0c.DRet c' => AI0c.AI0c.k_gamma K (AI0c.AI0c.k_apply K a w) c'
       | AI0c.AI0c.DHalt _wc2 _wc3 => False
       end
   | AI0c.AI0c.BEnd al =>
       match o with
       | AI0c.AI0c.DRet _wc4 => False
       | AI0c.AI0c.DHalt rc st =>
           AI0c.AI0c.AltHolds L R K
             (AI0c.AI0c.alt_map
                (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)) al) rc
             (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)
       end
   end)
  := fun O L R K a br o => eq_refl.
Definition CallsCovered_eq : forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
  @AI0c.AI0c.CallsCovered O L R lg Inv K =
  (forall (B : AI0c.AI0c.kBody K) (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R)
     (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
     (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG K) (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
     (r : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
   Inv c ->
   AI0c.AI0c.k_gamma K a c ->
   AI0c.AI0c.DecCall R c ->
   AI0c.AI0c.k_cut K B a = AI0c.AI0c.CutSeg u ->
   AI0c.AI0c.lookup L R K (AI0c.AI0c.sg_kind u) a = Some cs ->
   AI0c.AI0c.select L R K a u cs = AI0c.AI0c.SelOk (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) r ->
   AI0c.AI0c.doutD L R lg c o ->
   exists br : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K),
     In br (AI0c.AI0c.res_branches r) /\ AI0c.AI0c.OutHolds O L R K a br o)
  := fun O L R lg Inv K => eq_refl.
Definition GradedOut_eq : forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable) (d : AI0c.AI0c.Doc)
         (ro : AI0c.AI0c.PassRole) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R))
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
  @AI0c.AI0c.GradedOut E O W R d ro o v e =
  (match o with
   | AI0c.AI0c.DRet c' => AI0c.AI0c.GradedIn E O W R d ro c' v e
   | AI0c.AI0c.DHalt rc st =>
       match ro with
       | AI0c.AI0c.RLoop k =>
           AI0c.AI0c.LoopAfter (AI0c.AI0c.Pass E O W d) k
             (AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st)
                (AI0c.AI0c.ob_files O st)) v e
       | AI0c.AI0c.RConfirm =>
           v = AI0c.AI0c.verdict_of rc (AI0c.AI0c.ob_pdf O st) /\ e = AI0c.AI0c.ob_err O st
       end
   end)
  := fun E O W R d ro o v e => eq_refl.
Definition AI0c_DOut_ind :
         forall (C : Type) (P : AI0c.AI0c.DOut C -> Prop),
         (forall c : C, P (AI0c.AI0c.DRet c)) ->
         (forall (rc : Z) (st : PS.Values.state), P (AI0c.AI0c.DHalt rc st)) ->
         forall d : AI0c.AI0c.DOut C, P d
  := @AI0c.AI0c.DOut_ind.
Definition AI0c_DesignRequirements13_ind :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (P : Prop),
         (AI0c.AI0c.av_local_stmt L R K ->
         AI0c.AI0c.args_scanned_stmt L R K ->
         AI0c.AI0c.gamma_copies_stmt L R K ->
         AI0c.AI0c.page_segments_stmt L R K ->
         AI0c.AI0c.world_clears_stmt W -> AI0c.AI0c.dec_segments_stmt L R K -> P) ->
         AI0c.AI0c.DesignRequirements13 W L R K -> P
  := @AI0c.AI0c.DesignRequirements13_ind.
Definition Proofs_call_trace :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (G : AI0c.AI0c.conf R -> Prop),
         (forall c c1 : AI0c.AI0c.conf R, G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> G c1) ->
         (forall c c1 : AI0c.AI0c.conf R,
         G c -> AI0c.AI0c.step R c = AI0c.AI0c.SNext c1 -> AI0c.AI0c.HeightStep L R c c1) ->
         AI0c.AI0c.Obligations E O W L R K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)) (n : nat),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         (forall (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (c : AI0c.AI0c.conf R),
         In (fr, a) wl ->
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         AI0c.Proofs.FramesExcl O L R K G fr c ->
         AI0c.AI0c.fold L R K n B wl acc = r ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c c_s ->
         AI0c.AI0c.DecCall R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (wl : list (AI0c.AI0c.Item L R K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (r0 : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         AI0c.AI0c.res L R K n B wl acc fr a r0 = r ->
         (forall (fr1 : list (AI0c.AI0c.Frame L R K)) (a1 : AI0c.AI0c.kA K)
         (c1 : AI0c.AI0c.conf R),
         In (fr1, a1) wl ->
         G c1 ->
         AI0c.AI0c.k_gamma K a1 c1 ->
         AI0c.AI0c.AtBoundary L R c1 ->
         AI0c.Proofs.FramesExcl O L R K G fr1 c1 ->
         forall c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c1 c_s ->
         AI0c.AI0c.DecCall R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r) /\
         (forall (B0 : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c0 c : AI0c.AI0c.conf R),
         G c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.Proofs.FramesIncl O L R K G fr c ->
         AI0c.AI0c.SoundRes O L R K (AI0c.AI0c.SegEnd L R K (map fst fr) B0 u c0) u a c
         r0 ->
         forall x c_s : AI0c.AI0c.conf R,
         AI0c.AI0c.Reach R c x ->
         AI0c.AI0c.step R x = AI0c.AI0c.SNext c_s ->
         AI0c.AI0c.DecCall R c_s ->
         exists
         (n' : nat) (wl' : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr' :
         list
         (AI0c.AI0c.Frame L R K))
         (a' : AI0c.AI0c.kA K),
         AI0c.AI0c.k_gamma K a' c_s /\
         AI0c.AI0c.fold L R K n' B ((fr', a') :: wl') acc' = r))
  := @AI0c.Proofs.call_trace.
Definition Proofs_doutD_call :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         AI0c.AI0c.doutD L R lg c o -> AI0c.AI0c.DecCall R c
  := @AI0c.Proofs.doutD_call.
Definition Proofs_doutD_ret :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') -> AI0c.AI0c.DecRet R c'
  := @AI0c.Proofs.doutD_ret.
Definition Proofs_doutD_ncall :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         AI0c.AI0c.doutD L R lg c o -> AI0c.AI0c.dcall R c <> None
  := @AI0c.Proofs.doutD_ncall.
Definition Proofs_jump_lreach :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') -> AI0c.AI0c.LReach L R lg c c'
  := @AI0c.Proofs.jump_lreach.
Definition Proofs_dret_boundary :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') -> AI0c.AI0c.AtBoundary L R c'
  := @AI0c.Proofs.dret_boundary.
Definition Proofs_nocall_doutD :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         forall (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         ~ AI0c.AI0c.doutD L R lg c o
  := @AI0c.Proofs.nocall_doutD.
Definition Proofs_nocall_cout :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         forall (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         ~ AI0c.AI0c.COut L R lg c o
  := @AI0c.Proofs.nocall_cout.
Definition Proofs_nocall_twinD :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         forall c c' : AI0c.AI0c.conf R, ~ AI0c.AI0c.twinD L R lg c c'
  := @AI0c.Proofs.nocall_twinD.
Definition Proofs_nocall_lreach :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         forall c x : AI0c.AI0c.conf R, AI0c.AI0c.LReach L R lg c x -> AI0c.AI0c.Reach R c x
  := @AI0c.Proofs.nocall_lreach.
Definition Proofs_nocall_lends :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         forall (c : AI0c.AI0c.conf R) (code : Z) (st : PS.Values.state),
         AI0c.AI0c.LEnds L R lg c code st -> AI0c.AI0c.step R c = AI0c.AI0c.SHalted code st
  := @AI0c.Proofs.nocall_lends.
Definition Proofs_nocall_dec_segments :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dret R c = None) ->
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         AI0c.AI0c.dec_segments_stmt L R K
  := @AI0c.Proofs.nocall_dec_segments.
Definition Proofs_nocall_call_segments :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         AI0c.AI0c.call_segments_stmt L R K
  := @AI0c.Proofs.nocall_call_segments.
Definition Proofs_nocall_after_body :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         AI0c.AI0c.DecAfterBody W L R K
  := @AI0c.Proofs.nocall_after_body.
Definition Proofs_nocall_calls_covered :
         forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         AI0c.AI0c.CallsCovered O L R lg Inv K
  := @AI0c.Proofs.nocall_calls_covered.
Definition Proofs_nocall_lhalts :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (lg : AI0c.AI0c.Legality),
         (forall c : AI0c.AI0c.conf R, AI0c.AI0c.dcall R c = None) ->
         forall c : AI0c.AI0c.conf R, AI0c.AI0c.LHalts L R lg c -> AI0c.AI0c.Halts R c
  := @AI0c.Proofs.nocall_lhalts.
Definition Proofs_call_segend :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.call_segments_stmt L R K ->
         forall (B : AI0c.AI0c.kBody K) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K))
         (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.DecCall R c ->
         AI0c.AI0c.SegEnd L R K [] B u c c' ->
         AI0c.AI0c.DecRet R c' \/ AI0c.AI0c.DecCall R c' \/ AI0c.AI0c.PageStart R c'
  := @AI0c.Proofs.call_segend.
Definition Proofs_catCall_conflict_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R) (b : Z),
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') ->
         AI0c.AI0c.l_cat L (AI0c.AI0c.store R c) b <> AI0c.AI0c.l_cat L (AI0c.AI0c.store R c') b ->
         False
  := @AI0c.Proofs.catCall_conflict_unsat.
Definition Proofs_endlineCall_conflict_unsat :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf R),
         AI0c.AI0c.doutD L R lg c (AI0c.AI0c.DRet c') ->
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c) <>
         AI0c.AI0c.l_endlinechar L (AI0c.AI0c.store R c') -> False
  := @AI0c.Proofs.endlineCall_conflict_unsat.
Definition Proofs_call_no_frames :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.dec_segments_stmt L R K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K))
         (n : nat) (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (fr : list (AI0c.AI0c.Frame L R K))
         (a : AI0c.AI0c.kA K) (c : AI0c.AI0c.conf R),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.fold L R K n B ((fr, a) :: wl) acc = r ->
         AI0c.AI0c.k_gamma K a c -> AI0c.AI0c.DecCall R c -> fr = []
  := @AI0c.Proofs.call_no_frames.
Definition Proofs_fold_select :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.k_popped K a = None ->
         AI0c.AI0c.fold L R K n B ((fr, a) :: wl) acc = r ->
         exists
         (n' : nat) (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK K)) (cs :
         AI0c.AI0c.Summary
         (AI0c.AI0c.kG K)
         (AI0c.AI0c.kWr K)
         (AI0c.AI0c.kA K))
         (rr : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)),
         n = S n' /\
         AI0c.AI0c.k_cut K B a = AI0c.AI0c.CutSeg u /\
         AI0c.AI0c.lookup L R K (AI0c.AI0c.sg_kind u) a = Some cs /\
         AI0c.AI0c.select L R K a u cs =
         AI0c.AI0c.SelOk (AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K)) rr /\
         AI0c.AI0c.res L R K n' B wl acc fr a rr = r
  := @AI0c.Proofs.fold_select.
Definition Proofs_res_branch_cover :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (n : nat) (B : AI0c.AI0c.kBody K)
         (wl : list (AI0c.AI0c.Item L R K)) (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K)))
         (fr : list (AI0c.AI0c.Frame L R K)) (a : AI0c.AI0c.kA K)
         (rr : AI0c.AI0c.Res (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K))
         (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         AI0c.AI0c.res L R K n B wl acc fr a rr = r ->
         (forall (w : AI0c.AI0c.kWr K) (dd : AI0c.AI0c.kA K -> AI0c.AI0c.Delta),
         In (AI0c.AI0c.BPost w dd) (AI0c.AI0c.res_branches rr) ->
         exists
         (n1 : nat) (wl1 : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc1 : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))),
         In (fr, AI0c.AI0c.k_apply K a w) wl1 /\ AI0c.AI0c.fold L R K n1 B wl1 acc1 = r) /\
         (forall al : AI0c.AI0c.Alt (AI0c.AI0c.kWr K),
         In (AI0c.AI0c.BEnd al) (AI0c.AI0c.res_branches rr) ->
         In
         (AI0c.AI0c.alt_map
         (fun w : AI0c.AI0c.kWr K => AI0c.AI0c.k_files K (AI0c.AI0c.k_apply K a w)) al)
         (AI0c.AI0c.alts_of r))
  := @AI0c.Proofs.res_branch_cover.
Definition Proofs_call_case :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.CallsCovered O L R lg Inv K ->
         forall (B : AI0c.AI0c.kBody K) (r : AI0c.AI0c.PassRes (AI0c.AI0c.kF K)),
         (forall w : AI0c.AI0c.Why, r <> AI0c.AI0c.POutside w) ->
         forall (c x : AI0c.AI0c.conf R) (n0 : nat)
         (wl : list (list (AI0c.AI0c.Frame L R K) * AI0c.AI0c.kA K))
         (acc : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (a : AI0c.AI0c.kA K),
         Inv c ->
         AI0c.AI0c.k_gamma K a c ->
         AI0c.AI0c.AtBoundary L R c ->
         In ([], a) wl ->
         AI0c.AI0c.fold L R K n0 B wl acc = r ->
         AI0c.AI0c.Reach R c x ->
         forall o : AI0c.AI0c.DOut (AI0c.AI0c.conf R),
         AI0c.AI0c.doutD L R lg x o ->
         exists
         (a' : AI0c.AI0c.kA K) (n' : nat) (wl' : list (AI0c.AI0c.Item L R K))
         (acc' : list (AI0c.AI0c.PassRes (AI0c.AI0c.kF K))) (rr :
         AI0c.AI0c.Res
         (AI0c.AI0c.kWr K)
         (AI0c.AI0c.kA K)),
         AI0c.AI0c.k_gamma K a' x /\
         AI0c.AI0c.res L R K n' B wl' acc' [] a' rr = r /\
         (exists br : AI0c.AI0c.Branch (AI0c.AI0c.kWr K) (AI0c.AI0c.kA K),
         In br (AI0c.AI0c.res_branches rr) /\ AI0c.AI0c.OutHolds O L R K a' br o)
  := @AI0c.Proofs.call_case.
Definition Proofs_lpass_graded :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap)
         (rc : Z) (st : PS.Values.state) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LRunsAs O W L R lg d ro fs ->
         AI0c.AI0c.LPass O W L R lg d fs
         (AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)) ->
         match ro with
         | AI0c.AI0c.RLoop k =>
         AI0c.AI0c.LoopAfter (AI0c.AI0c.Pass E O W d) k
         (AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st)
         (AI0c.AI0c.ob_files O st)) v e
         | AI0c.AI0c.RConfirm =>
         v = AI0c.AI0c.verdict_of rc (AI0c.AI0c.ob_pdf O st) /\ e = AI0c.AI0c.ob_err O st
         end -> AI0c.AI0c.LProtocol O W L R lg d v e
  := @AI0c.Proofs.lpass_graded.
Definition Proofs_graded_out_lprotocol :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ai7_agrees_stmt E R ->
         forall (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R))
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LRunsAs O W L R lg d ro fs ->
         AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.COut L R lg c o ->
         AI0c.AI0c.GradedOut E O W R d ro o v e -> AI0c.AI0c.LProtocol O W L R lg d v e
  := @AI0c.Proofs.graded_out_lprotocol.
Definition Proofs_graded_out_functional :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.fuel_monotone_stmt E ->
         forall (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R))
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut E O W R d ro o v e ->
         AI0c.AI0c.GradedOut E O W R d ro o v' e' -> v = v' /\ e = e'
  := @AI0c.Proofs.graded_out_functional.
Definition Proofs_kill_needs_two_outcomes :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         (forall (c : AI0c.AI0c.conf R) (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         AI0c.AI0c.COut L R lg c o -> AI0c.AI0c.COut L R lg c o' -> o = o') ->
         ~ AI0c.AI0c.ai0c_kill_stmt E O W L R lg Inv same_obs d
  := @AI0c.Proofs.kill_needs_two_outcomes.
Definition Proofs_kill_v_of_decision_split_all :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.DecisionSplitV E O W L R AI0c.AI0c.LegalAll d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_v_of_decision_split_all.
Definition Proofs_kill_v_of_decision_split_chosen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         AI0c.AI0c.DecisionSplitV E O W L R AI0c.AI0c.LegalChosen d ->
         forall K : AI0c.AI0c.Kernel L R,
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalChosen Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Proofs.kill_v_of_decision_split_chosen.

(* Version 14, part 2b (review 13, R13P-1, R13T-2, R13K-1, R13K-2, R13C-1; brief §4): THE SENTINELS
   of version 14's classes and the ports. Split.v's version 14 block (the toy's call its return:
   split_decision14, split_kill14, split_no_pass14, the lower bounds, k0_not_covered14); Sentinels.v
   §L (the call family CToys and its generic lemmas; (a) HaltSpan.v's shape and (b) t0/t1's on hl:
   hl_split_a, hl_split_b, hl_kill, hl_no_pass, the weakenings hl_weak and hl_pass13, and, bound
   at the block's end, hl_kill_under_eq with hl_cout_ret and hl_twinD_eq; the forced
   fold at a call, hl_cross_not_sound), the generic refutations nb_outside_gen, stuck_outside_gen
   and twins_halt_fails_gen, §M (cm_kill, cm_no_kill_v, cm_outside, cm_gray), §H (d) (RG: rg_pass,
   rg_outside13, rg_kill_without_split13, rg_no_split; RG2: rg2_pass, rg2_outside13, rg2_no_split,
   rg2_meaning), §A ported (sa_twins_halt_fails, sa_outside, sa_no_pass, sa_weak; and, bound after
   the equations, sa_no_split and sa_kill_without_split, the split conjunct's sentinel), and §B, §C and
   §F under version 14 (two_pass_refuted14, only_every_pass_fails14, kill68_*14, wide_refuted14,
   wide_rest14), and §K ported (DecAfterBody at calls: k14_split, k14_weak, k14_meaning_fails,
   k14_kill, after the equations). Every new lemma and theorem is bound; the definitions they reach
   are pinned by the equations that follow them. Generated by ~/.cache/lp-ai0c/v14/p2b/gen/gen12.py
   (part 2a's, unchanged) from spec_thm.txt, spec_eq.txt (the names stage 4a found reached and
   unpinned) and spec_k14.txt. *)
Definition Split_split_keepscall :
         forall c c' : AI0c.Split.SC,
         AI0c.Split.bit_twin c c' -> AI0c.AI0c.KeepsCall AI0c.Split.Lsplit AI0c.Split.Rsplit c c'
  := @AI0c.Split.split_keepscall.
Definition Split_split_doutD :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.Split.SC),
         AI0c.Split.sc_pc c = 1 ->
         AI0c.Split.bit_twin c c' ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Split.Rsplit lg c (AI0c.AI0c.DRet c')
  := @AI0c.Split.split_doutD.
Definition Split_body0_doutD :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Split.Rsplit lg AI0c.Split.body0
         (AI0c.AI0c.DRet AI0c.Split.twin0)
  := @AI0c.Split.body0_doutD.
Definition Split_body0_twinD14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg AI0c.Split.body0 AI0c.Split.twin0
  := @AI0c.Split.body0_twinD14.
Definition Split_split_admissible14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg))
  := @AI0c.Split.split_admissible14.
Definition Split_body0_lreached :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg AI0c.Split.body0
  := @AI0c.Split.body0_lreached.
Definition Split_twin0_lreached :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg AI0c.Split.twin0
  := @AI0c.Split.twin0_lreached.
Definition Split_split_decision14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg AI0c.Split.d0
  := @AI0c.Split.split_decision14.
Definition Split_k0_design14 :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit AI0c.Split.K0
  := @AI0c.Split.k0_design14.
Definition Split_split_kill14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg)) AI0c.Split.d0
  := @AI0c.Split.split_kill14.
Definition Split_split_no_pass14 :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Split.Rsplit -> AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg Inv same_obs battery members
  := @AI0c.Split.split_no_pass14.
Definition Split_split_eq_not_admissible14 :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop),
         ~ AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg Inv eq
  := @AI0c.Split.split_eq_not_admissible14.
Definition Split_split_reached_not_admissible14 :
         forall (lg : AI0c.AI0c.Legality)
         (same_obs : AI0c.AI0c.conf AI0c.Split.Rsplit -> AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop),
         ~
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg
         (AI0c.AI0c.Reached AI0c.Toy.Wtoy AI0c.Split.Rsplit) same_obs
  := @AI0c.Split.split_reached_not_admissible14.
Definition Split_no_kill_under_eq14 :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Split.Rsplit -> Prop),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg Inv eq AI0c.Split.d0
  := @AI0c.Split.no_kill_under_eq14.
Definition Split_k0_not_covered14 :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.CallsCovered AI0c.Split.Osplit AI0c.Split.Lsplit AI0c.Split.Rsplit lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg) AI0c.Split.K0
  := @AI0c.Split.k0_not_covered14.
Definition Sentinels_ct_job0 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (x : PS.Values.io),
         AI0c.AI0c.job (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout)) 0 x =
         PS.Interp.EStk PS.Values.StFuel
         (AI0c.AI0c.e_init (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout)) x)
  := @AI0c.Sentinels.ct_job0.
Definition Sentinels_ct_job1 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (x : PS.Values.io),
         exists st : PS.Values.state,
         AI0c.AI0c.job (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout)) 1 x =
         PS.Interp.EStk (PS.Values.StIn 0 PS.Values.StFuel) st
  := @AI0c.Sentinels.ct_job1.
Definition Sentinels_ct_job2 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (x : PS.Values.io),
         exists st : PS.Values.state,
         AI0c.AI0c.job (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout)) 2 x =
         PS.Interp.EStk (PS.Values.StIn 0 PS.Values.StFuel) st
  := @AI0c.Sentinels.ct_job2.
Definition Sentinels_ct_job3 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (f : nat) (x : PS.Values.io),
         AI0c.AI0c.job (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout))
         (S (S (S f))) x =
         PS.Interp.EHalt (fst (AI0c.Sentinels.ct_fin own hout cont pout x))
         (snd (AI0c.Sentinels.ct_fin own hout cont pout x))
  := @AI0c.Sentinels.ct_job3.
Definition Sentinels_ct_fuel :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state)),
         AI0c.AI0c.fuel_monotone_stmt
         (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout))
  := @AI0c.Sentinels.ct_fuel.
Definition Sentinels_ct_halts_from_start :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop),
         AI0c.Sentinels.ct_own_halts own cont pout ->
         forall x : PS.Values.io,
         AI0c.AI0c.HaltsBefore (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => False)
         (fun _wc2 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |} (fst (AI0c.Sentinels.ct_fin own hout cont pout x))
         (snd (AI0c.Sentinels.ct_fin own hout cont pout x))
  := @AI0c.Sentinels.ct_halts_from_start.
Definition Sentinels_ct_ai7 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop),
         AI0c.Sentinels.ct_own_halts own cont pout ->
         AI0c.AI0c.ai7_agrees_stmt
         (AI0c.Sentinels.Ec (AI0c.Sentinels.ct_fin own hout cont pout))
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
  := @AI0c.Sentinels.ct_ai7.
Definition Sentinels_ct_height :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (c c1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.step (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) c =
         AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.HeightStep AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) c c1
  := @AI0c.Sentinels.ct_height.
Definition Sentinels_ct_lev :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop),
         AI0c.AI0c.lev_coherent_stmt AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
  := @AI0c.Sentinels.ct_lev.
Definition Sentinels_ct_hist :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.hist_ok AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) c
  := @AI0c.Sentinels.ct_hist.
Definition Sentinels_ct_admissible :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg))
  := @AI0c.Sentinels.ct_admissible.
Definition Sentinels_ct_start_not_body :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d : AI0c.AI0c.Doc) (x : PS.Values.io),
         ~
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.ct_start_not_body.
Definition Sentinels_ct_c1_body_start :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.step (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) =
         AI0c.AI0c.SNext
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |} /\
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.ct_c1_body_start.
Definition Sentinels_ct_a0_until :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d)
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs))
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.ct_a0_until.
Definition Sentinels_ct_body_first :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (P : AI0c.Split.SC -> Prop) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok))
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         (forall c' : AI0c.Split.SC,
         P c' <->
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d c') ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         c =
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.ct_body_first.
Definition Sentinels_ct_pinned_gen :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (P : AI0c.Split.SC -> Prop) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok))
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         (forall c' : AI0c.Split.SC,
         P c' <->
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d c') ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun y : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         =>
         ~
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d y)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.ct_pinned_gen.
Definition Sentinels_ct_after_gen :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (P : AI0c.Split.SC -> Prop) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok))
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         (forall c' : AI0c.Split.SC,
         P c' <->
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d c') ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun y : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         =>
         ~ AI0c.AI0c.DecCall (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) y)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.ct_after_gen.
Definition Sentinels_ct_after13_gen :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (P : AI0c.Split.SC -> Prop) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok))
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         (forall c' : AI0c.Split.SC,
         P c' <->
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d c') ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) P
         (fun y : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => ~ AI0c.AI0c.DecRet (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) y)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.ct_after13_gen.
Definition Sentinels_ct_doutD :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok))
         (o : AI0c.AI0c.DOut
         (AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok))),
         AI0c.AI0c.doutD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c o ->
         AI0c.Split.sc_pc c = 2 /\
         match o with
         | AI0c.AI0c.DRet c' =>
         c' =
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := AI0c.Split.sc_bit c';
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |} /\ dret_ok (AI0c.Split.sc_io c) (AI0c.Split.sc_bit c')
         | AI0c.AI0c.DHalt rc st => dhalt_ok (AI0c.Split.sc_io c) rc st
         end
  := @AI0c.Sentinels.ct_doutD.
Definition Sentinels_ct_doutD_ret :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (l co : Z) (x : PS.Values.io)
         (b : bool),
         dret_ok x b ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         (AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |})
  := @AI0c.Sentinels.ct_doutD_ret.
Definition Sentinels_ct_doutD_halt :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (l co : Z) (x : PS.Values.io)
         (rc : Z) (st : PS.Values.state),
         dhalt_ok x rc st ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |} (AI0c.AI0c.DHalt rc st)
  := @AI0c.Sentinels.ct_doutD_halt.
Definition Sentinels_ct_cr_step :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (x : PS.Values.io) (c : AI0c.Split.SC)
         (c' : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.Sentinels.CR own cont dret_ok x c ->
         AI0c.AI0c.step (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) c =
         AI0c.AI0c.SNext c' -> AI0c.Sentinels.CR own cont dret_ok x c'
  := @AI0c.Sentinels.ct_cr_step.
Definition Sentinels_ct_cr_jump :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (x : PS.Values.io) (c : AI0c.Split.SC)
         (c' : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.Sentinels.CR own cont dret_ok x c ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c
         (AI0c.AI0c.DRet c') -> AI0c.Sentinels.CR own cont dret_ok x c'
  := @AI0c.Sentinels.ct_cr_jump.
Definition Sentinels_ct_cr_lreach :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c c' : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c c' ->
         AI0c.Sentinels.CR own cont dret_ok x c -> AI0c.Sentinels.CR own cont dret_ok x c'
  := @AI0c.Sentinels.ct_cr_lreach.
Definition Sentinels_ct_cr_start :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (x : PS.Values.io),
         AI0c.Sentinels.CR own cont dret_ok x
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) x)
  := @AI0c.Sentinels.ct_cr_start.
Definition Sentinels_ct_lreach_cr :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) x) c ->
         AI0c.Sentinels.CR own cont dret_ok x c
  := @AI0c.Sentinels.ct_lreach_cr.
Definition Sentinels_ct_lends :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (x : PS.Values.io) (c : AI0c.Split.SC)
         (rc : Z) (st : PS.Values.state),
         AI0c.Sentinels.CR own cont dret_ok x c ->
         AI0c.AI0c.LEnds AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c rc st ->
         own x = None /\ hout x = (rc, st) \/
         dhalt_ok x rc st \/
         (exists b : bool,
         AI0c.Sentinels.RetBit own dret_ok x b /\ cont b x = Some (rc, st)) \/
         (exists b : bool,
         AI0c.Sentinels.RetBit own dret_ok x b /\
         cont b x = None /\ pout b x = Some (rc, st))
  := @AI0c.Sentinels.ct_lends.
Definition Sentinels_ct_lpass :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (O : AI0c.AI0c.Observation) (lg : AI0c.AI0c.Legality)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass O AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg d fs po ->
         exists (rc : Z) (st : PS.Values.state),
         po =
         AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st) /\
         (own (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) = None /\
         hout (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) = (rc, st) \/
         dhalt_ok (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) rc st \/
         (exists b : bool,
         AI0c.Sentinels.RetBit own dret_ok (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) b /\
         cont b (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) = Some (rc, st)) \/
         (exists b : bool,
         AI0c.Sentinels.RetBit own dret_ok (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) b /\
         cont b (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) = None /\
         pout b (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs) = Some (rc, st)))
  := @AI0c.Sentinels.ct_lpass.
Definition Sentinels_ct_reach_call :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Reach (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs))
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.ct_reach_call.
Definition Sentinels_ct_twin_pos :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality)
         (c c' : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.twinD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c c' ->
         AI0c.Split.sc_pc c = 3 /\
         AI0c.Split.sc_pc c' = 3 /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.ct_twin_pos.
Definition Sentinels_ct_rst_pos :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (c c' : AI0c.Split.SC),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg) c c' ->
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.ct_rst_pos.
Definition Sentinels_ct_closed :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (P : AI0c.Split.SC -> Prop),
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' ->
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' ->
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' ->
         AI0c.Split.sc_io c = AI0c.Split.sc_io c' ->
         (AI0c.Split.sc_pc c <> 3 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c') -> P c -> P c') ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg)) P
  := @AI0c.Sentinels.ct_closed.
Definition Sentinels_ct_no_twinD13 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality)
         (c c' : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         ~
         AI0c.AI0c.twinD13 AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c c'
  := @AI0c.Sentinels.ct_no_twinD13.
Definition Sentinels_ct_lreach13 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality)
         (c c' : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.LReach13 AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c c' ->
         AI0c.AI0c.Reach (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) c c'
  := @AI0c.Sentinels.ct_lreach13.
Definition Sentinels_ct_admissible13 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality),
         AI0c.AI0c.ObsAdmissible13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg))
  := @AI0c.Sentinels.ct_admissible13.
Definition Sentinels_ct_closed13 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (P : AI0c.Split.SC -> Prop),
         AI0c.AI0c.ObsClosed13 AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg)) P
  := @AI0c.Sentinels.ct_closed13.
Definition Sentinels_ct_kparse_pinned :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) cfg)
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None /\
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) cfg)
         (fun y : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         =>
         ~
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) d y)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.ct_kparse_pinned.
Definition Sentinels_ct_kparse_after :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) cfg)
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) cfg)
         (fun y : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         =>
         ~ AI0c.AI0c.DecCall (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) y)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.ct_kparse_after.
Definition Sentinels_ct_kparse_after13 :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) cfg)
         (fun _wc1 : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => True)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.BodyStart AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) cfg)
         (fun y : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         => ~ AI0c.AI0c.DecRet (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) y)
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.ct_kparse_after13.
Definition Sentinels_ct_reaches_body :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) K AI0c.Split.d0 /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) K AI0c.Split.d1
  := @AI0c.Sentinels.ct_reaches_body.
Definition Sentinels_ct_cr_halts :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop),
         (forall (x : PS.Values.io) (b : bool),
         AI0c.Sentinels.RetBit own dret_ok x b -> cont b x = None -> pout b x <> None) ->
         forall (x : PS.Values.io) (c : AI0c.Split.SC),
         AI0c.Sentinels.CR own cont dret_ok x c ->
         AI0c.AI0c.Halts (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) c
  := @AI0c.Sentinels.ct_cr_halts.
Definition Sentinels_hl_own_halts :
         AI0c.Sentinels.ct_own_halts AI0c.Sentinels.hl_own AI0c.Sentinels.hl_cont
         AI0c.Sentinels.hl_pout
  := @AI0c.Sentinels.hl_own_halts.
Definition Sentinels_hl_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Rhl
  := @AI0c.Sentinels.hl_ai7.
Definition Sentinels_khl_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl AI0c.Split.d0 =
         AI0c.AI0c.KReady /\
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl AI0c.Split.d1 =
         AI0c.AI0c.KNotReady 1 false AI0c.Sentinels.hl_err
  := @AI0c.Sentinels.khl_decides.
Definition Sentinels_khl_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl AI0c.Sentinels.Khl
  := @AI0c.Sentinels.khl_obligations.
Definition Sentinels_khl_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl
         AI0c.Sentinels.Khl
  := @AI0c.Sentinels.khl_design.
Definition Sentinels_khl_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl
  := @AI0c.Sentinels.khl_pinned.
Definition Sentinels_khl_after :
         AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl
  := @AI0c.Sentinels.khl_after.
Definition Sentinels_khl_after13 :
         AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl
  := @AI0c.Sentinels.khl_after13.
Definition Sentinels_hl_halts :
         forall (x : PS.Values.io) (c : AI0c.Split.SC),
         AI0c.Sentinels.CR AI0c.Sentinels.hl_own AI0c.Sentinels.hl_cont AI0c.Sentinels.hl_ret x c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rhl c
  := @AI0c.Sentinels.hl_halts.
Definition Sentinels_hl_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rhl (AI0c.AI0c.start AI0c.Sentinels.Rhl AI0c.Split.x0)
         AI0c.Sentinels.hl_c2
  := @AI0c.Sentinels.hl_reach_c2.
Definition Sentinels_hl_reach_c2a :
         AI0c.AI0c.Reach AI0c.Sentinels.Rhl (AI0c.AI0c.start AI0c.Sentinels.Rhl AI0c.Sentinels.x1)
         AI0c.Sentinels.hl_c2a
  := @AI0c.Sentinels.hl_reach_c2a.
Definition Sentinels_hl_split_b :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg AI0c.Split.d0
  := @AI0c.Sentinels.hl_split_b.
Definition Sentinels_hl_split_a :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg AI0c.Split.d1 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg AI0c.Split.d1
  := @AI0c.Sentinels.hl_split_a.
Definition Sentinels_hl_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)) AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)) AI0c.Split.d1
  := @AI0c.Sentinels.hl_kill.
Definition Sentinels_hl_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members \/ In AI0c.Split.d1 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs battery members
  := @AI0c.Sentinels.hl_no_pass.
Definition Sentinels_hl_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl AI0c.Sentinels.Khl /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl
         AI0c.Sentinels.Khl /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl /\
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.Khl,
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.Khl a)) /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.Khl)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.Khl)),
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.k_occurs AI0c.Sentinels.Khl B u)) /\
         (forall
         (key : AI0c.AI0c.Key (AI0c.AI0c.kSK AI0c.Sentinels.Khl) (AI0c.AI0c.kAV AI0c.Sentinels.Khl))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG AI0c.Sentinels.Khl)
         (AI0c.AI0c.kWr AI0c.Sentinels.Khl) (AI0c.AI0c.kA AI0c.Sentinels.Khl)),
         In (key, cs) (AI0c.AI0c.k_cache AI0c.Sentinels.Khl) ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.KeyHolds AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl key)) /\
         AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl /\
         ~
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg) AI0c.Sentinels.Khl /\
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl AI0c.Split.d0 =
         AI0c.AI0c.KReady /\
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khl AI0c.Split.d1 =
         AI0c.AI0c.KNotReady 1 false AI0c.Sentinels.hl_err
  := @AI0c.Sentinels.hl_weak.
Definition Sentinels_hl_pass13 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass13_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached13 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD13 AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)) []
         [AI0c.Split.d0; AI0c.Split.d1]
  := @AI0c.Sentinels.hl_pass13.
Definition Sentinels_nb_outside_gen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc) (c2 rh rp p4 : AI0c.AI0c.conf R)
         (code : Z) (st : PS.Values.state),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
         AI0c.Proofs.CacheNoBranches L R K ->
         AI0c.AI0c.Reach R
         (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))))
         c2 ->
         AI0c.AI0c.doutD L R lg c2 (AI0c.AI0c.DRet rh) ->
         AI0c.AI0c.doutD L R lg c2 (AI0c.AI0c.DRet rp) ->
         AI0c.AI0c.step R rh = AI0c.AI0c.SHalted code st ->
         AI0c.AI0c.step R rp = AI0c.AI0c.SNext p4 ->
         AI0c.AI0c.PageStart R p4 -> AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Sentinels.nb_outside_gen.
Definition Sentinels_stuck_outside_gen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc) (c2 rs : AI0c.AI0c.conf R),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
         AI0c.AI0c.Reach R
         (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))))
         c2 ->
         AI0c.AI0c.doutD L R lg c2 (AI0c.AI0c.DRet rs) ->
         ~ AI0c.AI0c.Halts R rs -> AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = true
  := @AI0c.Sentinels.stuck_outside_gen.
Definition Sentinels_twins_halt_fails_gen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (K : AI0c.AI0c.Kernel L R)
         (d : AI0c.AI0c.Doc) (c2 rs : AI0c.AI0c.conf R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
         AI0c.AI0c.Reach R
         (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d (PS.Values.io_fs (AI0c.AI0c.w_doc_io W d))))
         c2 ->
         AI0c.AI0c.doutD L R lg c2 (AI0c.AI0c.DRet rs) ->
         ~ AI0c.AI0c.Halts R rs -> ~ AI0c.AI0c.LTwinsHalt W L R lg K d
  := @AI0c.Sentinels.twins_halt_fails_gen.
Definition Sentinels_cm_own_halts :
         AI0c.Sentinels.ct_own_halts AI0c.Sentinels.cm_own AI0c.Sentinels.cm_cont
         AI0c.Sentinels.cm_pout
  := @AI0c.Sentinels.cm_own_halts.
Definition Sentinels_cm_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Ecm AI0c.Sentinels.Rcm
  := @AI0c.Sentinels.cm_ai7.
Definition Sentinels_kcm_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rcm AI0c.Sentinels.Kcm AI0c.Split.d0 =
         AI0c.AI0c.KNotReady 1 false (AI0c.Sentinels.cm_err true)
  := @AI0c.Sentinels.kcm_decides.
Definition Sentinels_kcm_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm AI0c.Sentinels.Kcm
  := @AI0c.Sentinels.kcm_obligations.
Definition Sentinels_kcm_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rcm
         AI0c.Sentinels.Kcm
  := @AI0c.Sentinels.kcm_design.
Definition Sentinels_kcm_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rcm AI0c.Sentinels.Kcm
  := @AI0c.Sentinels.kcm_pinned.
Definition Sentinels_cm_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rcm (AI0c.AI0c.start AI0c.Sentinels.Rcm AI0c.Split.x0)
         AI0c.Sentinels.cm_c2
  := @AI0c.Sentinels.cm_reach_c2.
Definition Sentinels_cm_lpass :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rcm lg AI0c.Split.d0
         fs po ->
         exists (err : option AI0c.AI0c.ErrInfo) (fs' : AI0c.AI0c.fsnap),
         po = AI0c.AI0c.PO 1 false err fs'
  := @AI0c.Sentinels.cm_lpass.
Definition Sentinels_cm_looprel :
         forall (lg : AI0c.AI0c.Legality) (k : nat) (s : AI0c.AI0c.fsnap)
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel
         (AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rcm lg
         AI0c.Split.d0) k s v e -> v = AI0c.AI0c.VFails 1 false
  := @AI0c.Sentinels.cm_looprel.
Definition Sentinels_cm_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg AI0c.Split.d0
  := @AI0c.Sentinels.cm_split.
Definition Sentinels_cm_no_split_v :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg AI0c.Split.d0
  := @AI0c.Sentinels.cm_no_split_v.
Definition Sentinels_cm_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rcm lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rcm lg)) AI0c.Split.d0
  := @AI0c.Sentinels.cm_kill.
Definition Sentinels_cm_no_kill_v :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rcm -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rcm -> AI0c.AI0c.conf AI0c.Sentinels.Rcm -> Prop),
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg Inv same_obs AI0c.Split.d0
  := @AI0c.Sentinels.cm_no_kill_v.
Definition Sentinels_cm_outside :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rcm -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rcm -> AI0c.AI0c.conf AI0c.Sentinels.Rcm -> Prop)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rcm),
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rcm lg Inv same_obs ->
         AI0c.AI0c.Treatment AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rcm K AI0c.Split.d0) =
         true
  := @AI0c.Sentinels.cm_outside.
Definition Sentinels_cm_gray :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rcm -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rcm -> AI0c.AI0c.conf AI0c.Sentinels.Rcm -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg Inv same_obs battery members /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ecm AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rcm lg Inv same_obs AI0c.Split.d0
  := @AI0c.Sentinels.cm_gray.
Definition Sentinels_rg_own_halts :
         AI0c.Sentinels.ct_own_halts AI0c.Sentinels.rg_own AI0c.Sentinels.rg_cont
         AI0c.Sentinels.rg_pout
  := @AI0c.Sentinels.rg_own_halts.
Definition Sentinels_rg_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Erg AI0c.Sentinels.Rrg
  := @AI0c.Sentinels.rg_ai7.
Definition Sentinels_krg_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.krg_decides.
Definition Sentinels_krg_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg AI0c.Sentinels.Krg
  := @AI0c.Sentinels.krg_obligations.
Definition Sentinels_krg_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg
         AI0c.Sentinels.Krg
  := @AI0c.Sentinels.krg_design.
Definition Sentinels_krg_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg
  := @AI0c.Sentinels.krg_pinned.
Definition Sentinels_krg_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg) AI0c.Sentinels.Krg
  := @AI0c.Sentinels.krg_calls.
Definition Sentinels_krg_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)) AI0c.Sentinels.Krg
  := @AI0c.Sentinels.krg_treatment.
Definition Sentinels_rg_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rrg (AI0c.AI0c.start AI0c.Sentinels.Rrg AI0c.Split.x0)
         AI0c.Sentinels.rg_c2
  := @AI0c.Sentinels.rg_reach_c2.
Definition Sentinels_rg_lpass :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg AI0c.Split.d0
         fs po ->
         po = AI0c.AI0c.PO 0 true None [AI0c.Sentinels.aux1] \/
         fs = [] /\ po = AI0c.AI0c.PO 1 false AI0c.Sentinels.hl_err [AI0c.Sentinels.aux1]
  := @AI0c.Sentinels.rg_lpass.
Definition Sentinels_rg_loop_aux :
         forall (lg : AI0c.AI0c.Legality) (k : nat) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel
         (AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         AI0c.Split.d0) k [AI0c.Sentinels.aux1] v e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.rg_loop_aux.
Definition Sentinels_rg_lprotocol :
         forall (lg : AI0c.AI0c.Legality) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         AI0c.Split.d0 v e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.rg_lprotocol.
Definition Sentinels_rg_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg AI0c.Split.d0
  := @AI0c.Sentinels.rg_no_split.
Definition Sentinels_rg_pass :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)) [] [AI0c.Split.d0]
  := @AI0c.Sentinels.rg_pass.
Definition Sentinels_rg_outside13 :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rrg -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rrg -> AI0c.AI0c.conf AI0c.Sentinels.Rrg -> Prop)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rrg),
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg Inv same_obs ->
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg Inv same_obs K ->
         AI0c.Proofs.CacheNoBranches AI0c.Split.Lsplit AI0c.Sentinels.Rrg K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg K AI0c.Split.d0) =
         true
  := @AI0c.Sentinels.rg_outside13.
Definition Sentinels_rg_kill_without_split13 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)) /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rrg,
         AI0c.AI0c.Obligations AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg K0 /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg K0 AI0c.Split.d0) = false) /\
         (forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rrg,
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)) K ->
         AI0c.Proofs.CacheNoBranches AI0c.Split.Lsplit AI0c.Sentinels.Rrg K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg K AI0c.Split.d0) =
         true) /\
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg AI0c.Split.d0
  := @AI0c.Sentinels.rg_kill_without_split13.
Definition Sentinels_rg2_own_halts :
         AI0c.Sentinels.ct_own_halts AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont
         AI0c.Sentinels.rg2_pout
  := @AI0c.Sentinels.rg2_own_halts.
Definition Sentinels_rg2_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.Rrg2
  := @AI0c.Sentinels.rg2_ai7.
Definition Sentinels_krg2_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2 AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.krg2_decides.
Definition Sentinels_krg2_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2
  := @AI0c.Sentinels.krg2_obligations.
Definition Sentinels_krg2_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2
         AI0c.Sentinels.Krg2
  := @AI0c.Sentinels.krg2_design.
Definition Sentinels_krg2_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg) AI0c.Sentinels.Krg2
  := @AI0c.Sentinels.krg2_calls.
Definition Sentinels_krg2_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)) AI0c.Sentinels.Krg2
  := @AI0c.Sentinels.krg2_treatment.
Definition Sentinels_rg2_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rrg2 (AI0c.AI0c.start AI0c.Sentinels.Rrg2 AI0c.Split.x0)
         AI0c.Sentinels.rg_c2
  := @AI0c.Sentinels.rg2_reach_c2.
Definition Sentinels_rg2_lpass :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg AI0c.Split.d0
         fs po -> po = AI0c.AI0c.PO 0 true None fs
  := @AI0c.Sentinels.rg2_lpass.
Definition Sentinels_rg2_lprotocol :
         forall (lg : AI0c.AI0c.Legality) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         AI0c.Split.d0 v e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.rg2_lprotocol.
Definition Sentinels_rg2_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 lg AI0c.Split.d0
  := @AI0c.Sentinels.rg2_no_split.
Definition Sentinels_rg2_pass :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)) [] [AI0c.Split.d0]
  := @AI0c.Sentinels.rg2_pass.
Definition Sentinels_rg2_outside13 :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rrg2 -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rrg2 ->
         AI0c.AI0c.conf AI0c.Sentinels.Rrg2 -> Prop)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rrg2),
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg Inv same_obs ->
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 lg Inv same_obs K ->
         AI0c.Proofs.CacheNoBranches AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 K AI0c.Split.d0) =
         true
  := @AI0c.Sentinels.rg2_outside13.
Definition Sentinels_rg2_meaning :
         forall lg : AI0c.AI0c.Legality,
         AI0c.Sentinels.rg2_r0 <> AI0c.Sentinels.rg2_r1 /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.start AI0c.Sentinels.Rrg2 AI0c.Split.x0) AI0c.Sentinels.rg2_r0 /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.start AI0c.Sentinels.Rrg2 AI0c.Split.x0) AI0c.Sentinels.rg2_r1 /\
         AI0c.AI0c.LEnds AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         {|
         AI0c.Split.sc_pc := 4;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |} 0 (AI0c.Sentinels.hst 0 true [] AI0c.Split.x0) /\
         AI0c.AI0c.LEnds AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg AI0c.Sentinels.rg2_r1 0
         (AI0c.Sentinels.hst 0 true [] AI0c.Split.x0) /\
         AI0c.AI0c.pass_meaning_stmt AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2
         lg AI0c.Sentinels.Krg2 AI0c.Split.d0
  := @AI0c.Sentinels.rg2_meaning.
Definition Sentinels_sa_own_halts :
         AI0c.Sentinels.ct_own_halts AI0c.Sentinels.sa_own AI0c.Sentinels.sa_cont
         AI0c.Sentinels.sa_pout
  := @AI0c.Sentinels.sa_own_halts.
Definition Sentinels_sa_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Esa AI0c.Sentinels.Rsa
  := @AI0c.Sentinels.sa_ai7.
Definition Sentinels_ksa_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.ksa_decides.
Definition Sentinels_ksa_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa
  := @AI0c.Sentinels.ksa_obligations.
Definition Sentinels_ksa_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa
         AI0c.Sentinels.Ksa
  := @AI0c.Sentinels.ksa_design.
Definition Sentinels_ksa_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa
  := @AI0c.Sentinels.ksa_pinned.
Definition Sentinels_sa_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rsa (AI0c.AI0c.start AI0c.Sentinels.Rsa AI0c.Split.x0)
         AI0c.Sentinels.sa_c2
  := @AI0c.Sentinels.sa_reach_c2.
Definition Sentinels_sa_jump :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg AI0c.Sentinels.sa_c2
         (AI0c.AI0c.DRet AI0c.Sentinels.sa_r1)
  := @AI0c.Sentinels.sa_jump.
Definition Sentinels_sa_r1_stuck :
         forall (l co : Z) (x : PS.Values.io),
         ~
         AI0c.AI0c.Halts AI0c.Sentinels.Rsa
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.sa_r1_stuck.
Definition Sentinels_sa_r1_lhalts :
         forall (lg : AI0c.AI0c.Legality) (l co : Z) (x : PS.Values.io),
         ~
         AI0c.AI0c.LHalts AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.sa_r1_lhalts.
Definition Sentinels_sa_lreached_r1 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg AI0c.Sentinels.sa_r1
  := @AI0c.Sentinels.sa_lreached_r1.
Definition Sentinels_sa_twins_halt_fails :
         forall (lg : AI0c.AI0c.Legality) (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rsa),
         AI0c.AI0c.Obligations AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rsa K AI0c.Split.d0) =
         false ->
         ~ AI0c.AI0c.LTwinsHalt AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg K AI0c.Split.d0
  := @AI0c.Sentinels.sa_twins_halt_fails.
Definition Sentinels_sa_outside :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rsa -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rsa -> AI0c.AI0c.conf AI0c.Sentinels.Rsa -> Prop)
         (K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rsa),
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg Inv same_obs ->
         AI0c.AI0c.Treatment AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rsa K AI0c.Split.d0) =
         true
  := @AI0c.Sentinels.sa_outside.
Definition Sentinels_sa_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rsa -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rsa -> AI0c.AI0c.conf AI0c.Sentinels.Rsa -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa lg Inv same_obs battery members
  := @AI0c.Sentinels.sa_no_pass.
Definition Sentinels_sa_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa
         AI0c.Sentinels.Ksa /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa /\
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.Ksa,
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.Ksa a)) /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.Ksa)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.Ksa)),
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg))
         (AI0c.AI0c.k_occurs AI0c.Sentinels.Ksa B u)) /\
         (forall
         (key : AI0c.AI0c.Key (AI0c.AI0c.kSK AI0c.Sentinels.Ksa) (AI0c.AI0c.kAV AI0c.Sentinels.Ksa))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG AI0c.Sentinels.Ksa)
         (AI0c.AI0c.kWr AI0c.Sentinels.Ksa) (AI0c.AI0c.kA AI0c.Sentinels.Ksa)),
         In (key, cs) (AI0c.AI0c.k_cache AI0c.Sentinels.Ksa) ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg))
         (AI0c.AI0c.KeyHolds AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa key)) /\
         AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa /\
         ~
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg) AI0c.Sentinels.Ksa /\
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa AI0c.Split.d0 =
         AI0c.AI0c.KReady /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rsa AI0c.Sentinels.Ksa AI0c.Split.d0 fs ->
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rsa,
         AI0c.AI0c.Reach AI0c.Sentinels.Rsa
         (AI0c.AI0c.start AI0c.Sentinels.Rsa (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rsa c) /\
         ~
         AI0c.AI0c.LTwinsHalt AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg AI0c.Sentinels.Ksa
         AI0c.Split.d0
  := @AI0c.Sentinels.sa_weak.
Definition Sentinels_hl_cross_not_sound :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khx AI0c.Split.d0 =
         AI0c.AI0c.KReady /\
         ~
         AI0c.AI0c.cache_sound_stmt AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rhl
         AI0c.Sentinels.Khx
  := @AI0c.Sentinels.hl_cross_not_sound.
Definition Sentinels_i2_admissible14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy lg AI0c.Sentinels.I2 eq
  := @AI0c.Sentinels.i2_admissible14.
Definition Sentinels_k2_treatment14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy lg
         AI0c.Sentinels.I2 eq AI0c.Sentinels.K2
  := @AI0c.Sentinels.k2_treatment14.
Definition Sentinels_two_pass_refuted14 :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Toy.Rtoy -> AI0c.AI0c.conf AI0c.Toy.Rtoy -> Prop)
         (battery : list AI0c.AI0c.Witness),
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy
         lg Inv same_obs battery [AI0c.Sentinels.d2]
  := @AI0c.Sentinels.two_pass_refuted14.
Definition Sentinels_only_every_pass_fails14 :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy lg AI0c.Sentinels.I2 eq /\
         AI0c.AI0c.Treatment AI0c.Toy.Etoy AI0c.Sentinels.O2 AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy lg
         AI0c.Sentinels.I2 eq AI0c.Sentinels.K2 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2) =
         false /\
         AI0c.AI0c.LTwinsHalt AI0c.Toy.Wtoy AI0c.Sentinels.L2 AI0c.Toy.Rtoy lg AI0c.Sentinels.K2
         AI0c.Sentinels.d2 /\
         (exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
         AI0c.AI0c.Reach AI0c.Toy.Rtoy
         (AI0c.AI0c.start AI0c.Toy.Rtoy
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.d2
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Sentinels.d2)))) c /\
         AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.d2 c) /\
         ~
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.K2 AI0c.Sentinels.d2 fs ->
         exists c : AI0c.AI0c.conf AI0c.Toy.Rtoy,
         AI0c.AI0c.Reach AI0c.Toy.Rtoy
         (AI0c.AI0c.start AI0c.Toy.Rtoy (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.d2 fs)) c /\
         AI0c.AI0c.BodyStart AI0c.Sentinels.L2 AI0c.Toy.Rtoy AI0c.Sentinels.d2 c)
  := @AI0c.Sentinels.only_every_pass_fails14.
Definition Sentinels_kill68_obs_upper_fails14 :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c c' : AI0c.AI0c.conf AI0c.Sentinels.Rb,
         AI0c.Sentinels.Iloose c ->
         AI0c.Sentinels.Iloose c' ->
         AI0c.Sentinels.same_obs_b c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf AI0c.Sentinels.Rb)
         (AI0c.AI0c.twinD AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg) c c')
  := @AI0c.Sentinels.kill68_obs_upper_fails14.
Definition Sentinels_kill68_inv_upper_fails14 :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c : AI0c.AI0c.conf AI0c.Sentinels.Rb,
         AI0c.Sentinels.Iloose c -> AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg c)
  := @AI0c.Sentinels.kill68_inv_upper_fails14.
Definition Sentinels_kill68_refuted14 :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg
         AI0c.Sentinels.Iloose AI0c.Sentinels.same_obs_b d
  := @AI0c.Sentinels.kill68_refuted14.
Definition Sentinels_kill68_not_admissible14 :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg AI0c.Sentinels.Iloose
         AI0c.Sentinels.same_obs_b
  := @AI0c.Sentinels.kill68_not_admissible14.
Definition Sentinels_kill68_no_split14 :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.DecisionSplit AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb lg d
  := @AI0c.Sentinels.kill68_no_split14.
Definition Sentinels_kill68_rest14 :
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None ->
         AI0c.AI0c.Obligations AI0c.Toy.Etoy AI0c.Toy.Otoy AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb
         AI0c.Sentinels.K0b /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b /\
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Toy.Ltoy AI0c.Sentinels.Rb AI0c.Sentinels.K0b d) =
         false
  := @AI0c.Sentinels.kill68_rest14.
Definition Sentinels_split_twin_bit14 :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Split.Rsplit),
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg c c' -> AI0c.Split.bit_twin c c'
  := @AI0c.Sentinels.split_twin_bit14.
Definition Sentinels_split_twin_io14 :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Split.Rsplit),
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg c c' ->
         AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.split_twin_io14.
Definition Sentinels_rst_twin_io14 :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.Split.SC),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg) c c' ->
         AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.rst_twin_io14.
Definition Sentinels_body1_lreached :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg AI0c.Sentinels.body1
  := @AI0c.Sentinels.body1_lreached.
Definition Sentinels_wide_obs_upper_fails14 :
         forall lg : AI0c.AI0c.Legality,
         ~
         (forall c c' : AI0c.AI0c.conf AI0c.Split.Rsplit,
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg c ->
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg c' ->
         AI0c.Sentinels.obs_wide c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg) c c')
  := @AI0c.Sentinels.wide_obs_upper_fails14.
Definition Sentinels_wide_refuted14 :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg)
         AI0c.Sentinels.obs_wide d
  := @AI0c.Sentinels.wide_refuted14.
Definition Sentinels_wide_rest14 :
         forall lg : AI0c.AI0c.Legality,
         (forall c c' : AI0c.AI0c.conf AI0c.Split.Rsplit,
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg c ->
         AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit lg c' ->
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Split.Rsplit lg c c' -> AI0c.Sentinels.obs_wide c c') /\
         (forall c c' : AI0c.Split.SC,
         AI0c.Sentinels.obs_wide c c' -> AI0c.AI0c.Keeps AI0c.Split.Lsplit AI0c.Split.Rsplit c c') /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Split.Rsplit,
         AI0c.AI0c.Obligations AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit K0 /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Split.Rsplit K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Split.Rsplit K0 AI0c.Split.d0) = false) /\
         AI0c.AI0c.DecisionSplit AI0c.Split.Esplit AI0c.Split.Osplit AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Split.Rsplit lg AI0c.Split.d0
  := @AI0c.Sentinels.wide_rest14.
Definition Sentinels_CR_eq : forall (own : PS.Values.io -> option bool)
         (cont : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop) (x : PS.Values.io) (c : AI0c.Split.SC),
  @AI0c.Sentinels.CR own cont dret_ok x c =
  (AI0c.Split.sc_io c = x /\
   match AI0c.Split.sc_pc c with
   | 0 =>
       c =
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |}
   | 1 =>
       AI0c.Split.sc_bit c = false /\
       AI0c.Split.sc_line c = fst (AI0c.Split.pos_of (PS.Values.io_stdin x)) /\
       AI0c.Split.sc_col c = snd (AI0c.Split.pos_of (PS.Values.io_stdin x))
   | 2 =>
       AI0c.Split.sc_bit c = false /\
       AI0c.Split.sc_line c = fst (AI0c.Split.pos_of (PS.Values.io_stdin x)) /\
       AI0c.Split.sc_col c = snd (AI0c.Split.pos_of (PS.Values.io_stdin x))
   | 3 =>
       AI0c.Sentinels.RetBit own dret_ok x (AI0c.Split.sc_bit c) /\
       AI0c.Split.sc_line c = fst (AI0c.Split.pos_of (PS.Values.io_stdin x)) /\
       AI0c.Split.sc_col c = snd (AI0c.Split.pos_of (PS.Values.io_stdin x))
   | 4 =>
       AI0c.Sentinels.RetBit own dret_ok x (AI0c.Split.sc_bit c) /\
       cont (AI0c.Split.sc_bit c) x = None /\
       AI0c.Split.sc_line c = fst (AI0c.Split.pos_of (PS.Values.io_stdin x)) /\
       AI0c.Split.sc_col c = snd (AI0c.Split.pos_of (PS.Values.io_stdin x))
   | S (S (S (S (S _wc1)))) => False
   end)
  := fun own cont dret_ok x c => eq_refl.
Definition Sentinels_Ec_eq : forall fin : PS.Values.io -> Z * PS.Values.state,
  @AI0c.Sentinels.Ec fin =
  ({|
     AI0c.AI0c.e_procs := PArray.make 1 AI0c.Toy.toy_proc;
     AI0c.AI0c.e_strings_base := 0;
     AI0c.AI0c.e_ext :=
       fun (_wc1 : Z -> list PS.Values.cell -> PS.Values.state -> PS.Interp.eres) 
         (_wc2 : Z) (_wc3 : list PS.Interp.xarg) (st : PS.Values.state) =>
       PS.Interp.EHalt (fst (fin (PS.Values.st_io st))) (snd (fin (PS.Values.st_io st)));
     AI0c.AI0c.e_main := 0;
     AI0c.AI0c.e_init :=
       fun x : PS.Values.io =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := 0;
         PS.Values.fp := 0;
         PS.Values.fsp := 0;
         PS.Values.st_io := x
       |};
     AI0c.AI0c.e_rev := []
   |})
  := fun fin => eq_refl.
Definition Sentinels_Ecm_eq :
  @AI0c.Sentinels.Ecm =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.cm_own AI0c.Sentinels.cm_hout AI0c.Sentinels.cm_cont
        AI0c.Sentinels.cm_pout))
  := eq_refl.
Definition Sentinels_Ehl_eq :
  @AI0c.Sentinels.Ehl =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.hl_own AI0c.Sentinels.hl_hout AI0c.Sentinels.hl_cont
        AI0c.Sentinels.hl_pout))
  := eq_refl.
Definition Sentinels_Erg_eq :
  @AI0c.Sentinels.Erg =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rg_cont
        AI0c.Sentinels.rg_pout))
  := eq_refl.
Definition Sentinels_Erg2_eq :
  @AI0c.Sentinels.Erg2 =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rg2_cont
        AI0c.Sentinels.rg2_pout))
  := eq_refl.
Definition Sentinels_Esa_eq :
  @AI0c.Sentinels.Esa =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.sa_own AI0c.Sentinels.sa_hout AI0c.Sentinels.sa_cont
        AI0c.Sentinels.sa_pout))
  := eq_refl.
Definition Sentinels_Kcm_eq :
  @AI0c.Sentinels.Kcm =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (1, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : nat * bool) (w : nat) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : nat * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 2 (fun _wc5 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 3 (fun _wc6 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(Some true, AI0c.AI0c.Ends 1 false (AI0c.Sentinels.cm_err true) 3);
          (Some false, AI0c.AI0c.Ends 1 false (AI0c.Sentinels.cm_err false) 3)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : nat * bool) (_wc8 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * bool) (_wc9 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => Some (Bool.eqb b (snd a))
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc10 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc11 :: _wc12 => false
       end;
     AI0c.AI0c.k_depth := fun _wc13 : nat * bool => 1;
     AI0c.AI0c.k_open := fun _wc14 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc15 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc16 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rcm) =>
       AI0c.Split.sc_pc c = fst a /\
       AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a /\
       (AI0c.Split.sc_pc c = 3 -> AI0c.Split.sc_bit c = snd a);
     AI0c.AI0c.k_gamma_files := fun (_wc17 : unit) (_wc18 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc19 : unit) (_wc20 : AI0c.AI0c.obsloc) (_wc21 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rcm) (_wc22 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = b
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc23 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rcm) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.Seg nat) (_wc26 _wc27 : AI0c.AI0c.conf AI0c.Sentinels.Rcm) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc28 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rcm) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rcm d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Ecm;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc29 : AI0c.AI0c.conf AI0c.Sentinels.Rcm) (_wc30 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Khl_eq :
  @AI0c.Sentinels.Khl =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (1, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : nat * bool) (w : nat) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : nat * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 2 (fun _wc5 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(Some true, AI0c.AI0c.Post 3 (fun _wc6 : nat * bool => []));
          (Some false, AI0c.AI0c.Ends 1 false AI0c.Sentinels.hl_err 2)]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Ends 0 true None 3)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : nat * bool) (_wc8 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * bool) (_wc9 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => Some (Bool.eqb b (snd a))
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc10 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc11 :: _wc12 => false
       end;
     AI0c.AI0c.k_depth := fun _wc13 : nat * bool => 1;
     AI0c.AI0c.k_open := fun _wc14 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc15 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc16 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.Split.sc_pc c = fst a /\
       AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a;
     AI0c.AI0c.k_gamma_files := fun (_wc17 : unit) (_wc18 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc19 : unit) (_wc20 : AI0c.AI0c.obsloc) (_wc21 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc22 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = b
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc23 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.Seg nat) (_wc26 _wc27 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc28 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rhl d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Ehl;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc29 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc30 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Khx_eq :
  @AI0c.Sentinels.Khx =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (1, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : nat * bool) (w : nat) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : nat * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 3 (fun _wc5 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Ends 0 true None 3)])];
     AI0c.AI0c.k_key_agrees := fun (_wc6 : nat * bool) (_wc7 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * bool) (_wc8 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => Some (Bool.eqb b (snd a))
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc9 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc10 :: _wc11 => false
       end;
     AI0c.AI0c.k_depth := fun _wc12 : nat * bool => 1;
     AI0c.AI0c.k_open := fun _wc13 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc14 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc15 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.Split.sc_pc c = fst a /\
       AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a;
     AI0c.AI0c.k_gamma_files := fun (_wc16 : unit) (_wc17 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc18 : unit) (_wc19 : AI0c.AI0c.obsloc) (_wc20 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc21 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = b
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc22 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc23 : unit) (_wc24 : AI0c.AI0c.Seg nat) (_wc25 _wc26 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc27 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rhl d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Ehl;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc28 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc29 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Krg_eq :
  @AI0c.Sentinels.Krg =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := bool;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => false;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : bool) => Some (1, f);
     AI0c.AI0c.k_apply :=
       fun (a : nat * bool) (w : nat) =>
       match w with
       | 0 => (fst a, true)
       | 1 => (fst a, true)
       | 2 => (w, snd a)
       | 3 => (w, snd a)
       | 4 => (w, snd a)
       | S (S (S (S (S _wc3)))) => (fst a, true)
       end;
     AI0c.AI0c.k_files := fun a : nat * bool => snd a;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 2 (fun _wc5 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 3 (fun _wc6 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(Some false,
           AI0c.AI0c.Branches (AI0c.AI0c.BEnd (AI0c.AI0c.ARc false 9))
             [AI0c.AI0c.BPost 4 (fun _wc7 : nat * bool => [])]);
          (Some true, AI0c.AI0c.Post 4 (fun _wc8 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 4; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Ends 0 true None 9)])];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : nat * bool) (_wc10 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * bool) (_wc11 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some h => Some (Bool.eqb h (snd a))
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc12 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc13 :: _wc14 => false
       end;
     AI0c.AI0c.k_depth := fun _wc15 : nat * bool => 1;
     AI0c.AI0c.k_open := fun _wc16 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc17 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc18 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg) =>
       AI0c.Split.sc_pc c = fst a /\
       PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo (snd a);
     AI0c.AI0c.k_gamma_files :=
       fun (f : bool) (fs : AI0c.AI0c.fsnap) => fs = AI0c.Sentinels.files_lo f;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc19 : unit) (_wc20 : AI0c.AI0c.obsloc) (_wc21 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg) (_wc22 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some h => PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo h
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc23 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.Seg nat) (_wc26 _wc27 : AI0c.AI0c.conf AI0c.Sentinels.Rrg) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc28 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rrg d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Erg;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc29 : AI0c.AI0c.conf AI0c.Sentinels.Rrg) (_wc30 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Krg2_eq :
  @AI0c.Sentinels.Krg2 =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some 1;
     AI0c.AI0c.k_apply := fun _wc4 w : nat => w;
     AI0c.AI0c.k_files := fun _wc5 : nat => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc6 : unit) (a : nat) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 2 (fun _wc7 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 3 (fun _wc8 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(tt,
           AI0c.AI0c.Branches (AI0c.AI0c.BEnd (AI0c.AI0c.AExact 0 true None 0))
             [AI0c.AI0c.BPost 4 (fun _wc9 : nat => [])])]);
        ({| AI0c.AI0c.key_kind := 4; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None 0)])];
     AI0c.AI0c.k_key_agrees := fun (_wc10 : nat) (_wc11 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval := fun (_wc12 : unit) (_wc13 : nat) (_wc14 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc15 : nat) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc16 :: _wc17 => false
       end;
     AI0c.AI0c.k_depth := fun _wc18 : nat => 1;
     AI0c.AI0c.k_open := fun _wc19 : nat => [];
     AI0c.AI0c.k_popped := fun _wc20 : nat => None;
     AI0c.AI0c.k_copies := fun _wc21 : nat => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg2) => AI0c.Split.sc_pc c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc22 : unit) (_wc23 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.obsloc) (_wc26 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc27 : unit) (_wc28 : AI0c.AI0c.conf AI0c.Sentinels.Rrg2) (_wc29 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc30 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg2) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc31 : unit) (_wc32 : AI0c.AI0c.Seg nat) (_wc33 _wc34 : AI0c.AI0c.conf AI0c.Sentinels.Rrg2) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc35 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg2) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Erg2;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc36 : AI0c.AI0c.conf AI0c.Sentinels.Rrg2) (_wc37 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Ksa_eq :
  @AI0c.Sentinels.Ksa =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some 1;
     AI0c.AI0c.k_apply := fun _wc4 w : nat => w;
     AI0c.AI0c.k_files := fun _wc5 : nat => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc6 : unit) (a : nat) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 2 (fun _wc7 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 3 (fun _wc8 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None 0)])];
     AI0c.AI0c.k_key_agrees := fun (_wc9 : nat) (_wc10 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval := fun (_wc11 : unit) (_wc12 : nat) (_wc13 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc14 : nat) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc15 :: _wc16 => false
       end;
     AI0c.AI0c.k_depth := fun _wc17 : nat => 1;
     AI0c.AI0c.k_open := fun _wc18 : nat => [];
     AI0c.AI0c.k_popped := fun _wc19 : nat => None;
     AI0c.AI0c.k_copies := fun _wc20 : nat => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rsa) =>
       AI0c.Split.sc_pc c = a /\ (AI0c.Split.sc_pc c = 3 -> AI0c.Split.sc_bit c = true);
     AI0c.AI0c.k_gamma_files := fun (_wc21 : unit) (_wc22 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc23 : unit) (_wc24 : AI0c.AI0c.obsloc) (_wc25 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc26 : unit) (_wc27 : AI0c.AI0c.conf AI0c.Sentinels.Rsa) (_wc28 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc29 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rsa) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc30 : unit) (_wc31 : AI0c.AI0c.Seg nat) (_wc32 _wc33 : AI0c.AI0c.conf AI0c.Sentinels.Rsa) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc34 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rsa) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rsa d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Esa;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc35 : AI0c.AI0c.conf AI0c.Sentinels.Rsa) (_wc36 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_Rc_eq : forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop),
  @AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.ct_step own hout cont pout;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => None
       | 4 => Some true
       | S (S (S (S (S _wc4)))) => None
       end;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DLine
       | S (S (S (S _wc5))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | S (S (S _wc6)) => None
       end;
     AI0c.AI0c.dout := AI0c.Sentinels.ct_dout dret_ok dhalt_ok;
     AI0c.AI0c.dstuck :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) => AI0c.Sentinels.ct_dstuck c
   |})
  := fun own hout cont pout dret_ok dhalt_ok => eq_refl.
Definition Sentinels_Rcm_eq :
  @AI0c.Sentinels.Rcm =
  (AI0c.Sentinels.Rc AI0c.Sentinels.cm_own AI0c.Sentinels.cm_hout AI0c.Sentinels.cm_cont
     AI0c.Sentinels.cm_pout AI0c.Sentinels.cm_ret AI0c.Sentinels.cm_halt)
  := eq_refl.
Definition Sentinels_RetBit_eq : forall (own : PS.Values.io -> option bool)
         (dret_ok : PS.Values.io -> bool -> Prop) (x : PS.Values.io) (b : bool),
  @AI0c.Sentinels.RetBit own dret_ok x b =
  (own x = Some b \/ dret_ok x b)
  := fun own dret_ok x b => eq_refl.
Definition Sentinels_Rhl_eq :
  @AI0c.Sentinels.Rhl =
  (AI0c.Sentinels.Rc AI0c.Sentinels.hl_own AI0c.Sentinels.hl_hout AI0c.Sentinels.hl_cont
     AI0c.Sentinels.hl_pout AI0c.Sentinels.hl_ret AI0c.Sentinels.hl_halt)
  := eq_refl.
Definition Sentinels_Rrg_eq :
  @AI0c.Sentinels.Rrg =
  (AI0c.Sentinels.Rc AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rg_cont
     AI0c.Sentinels.rg_pout AI0c.Sentinels.rg_ret AI0c.Sentinels.rg_halt)
  := eq_refl.
Definition Sentinels_Rrg2_eq :
  @AI0c.Sentinels.Rrg2 =
  (AI0c.Sentinels.Rc AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rg2_cont
     AI0c.Sentinels.rg2_pout AI0c.Sentinels.rg_ret AI0c.Sentinels.rg_halt)
  := eq_refl.
Definition Sentinels_Rsa_eq :
  @AI0c.Sentinels.Rsa =
  (AI0c.Sentinels.Rc AI0c.Sentinels.sa_own AI0c.Sentinels.sa_hout AI0c.Sentinels.sa_cont
     AI0c.Sentinels.sa_pout AI0c.Sentinels.sa_ret AI0c.Sentinels.sa_halt)
  := eq_refl.
Definition Sentinels_body1_eq :
  @AI0c.Sentinels.body1 =
  ({|
     AI0c.Split.sc_pc := 1;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Sentinels.x1
   |})
  := eq_refl.
Definition Sentinels_cm_c2_eq :
  @AI0c.Sentinels.cm_c2 =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_cm_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.cm_cont b x =
  (Some (1%Z, AI0c.Sentinels.hst (if b then 1%Z else 2%Z) false (PS.Values.io_fs x) x))
  := fun b x => eq_refl.
Definition Sentinels_cm_err_eq : forall b : bool,
  @AI0c.Sentinels.cm_err b =
  (Some
     {|
       AI0c.AI0c.er_msg := [if b then 1%Z else 2%Z];
       AI0c.AI0c.er_context := [];
       AI0c.AI0c.er_line := None
     |})
  := fun b => eq_refl.
Definition Sentinels_cm_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.cm_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_cm_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.cm_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x))
  := fun x => eq_refl.
Definition Sentinels_cm_own_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.cm_own x =
  (Some (AI0c.Split.pre_bit (PS.Values.io_stdin x)))
  := fun x => eq_refl.
Definition Sentinels_cm_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.cm_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_cm_ret_eq : forall (_wc1 : PS.Values.io) (_wc2 : bool),
  @AI0c.Sentinels.cm_ret _wc1 _wc2 =
  (True)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_ct_dout_eq : forall (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop) (_wc1 : AI0c.AI0c.Legality)
         (c : AI0c.Split.SC) (o : AI0c.AI0c.DOut AI0c.Split.SC),
  @AI0c.Sentinels.ct_dout dret_ok dhalt_ok _wc1 c o =
  (AI0c.Split.sc_pc c = 2 /\
   match o with
   | AI0c.AI0c.DRet c' =>
       AI0c.Split.sc_pc c' = 3 /\
       AI0c.Split.sc_line c' = AI0c.Split.sc_line c /\
       AI0c.Split.sc_col c' = AI0c.Split.sc_col c /\
       AI0c.Split.sc_io c' = AI0c.Split.sc_io c /\ dret_ok (AI0c.Split.sc_io c) (AI0c.Split.sc_bit c')
   | AI0c.AI0c.DHalt rc st => dhalt_ok (AI0c.Split.sc_io c) rc st
   end)
  := fun dret_ok dhalt_ok _wc1 c o => eq_refl.
Definition Sentinels_ct_fin_eq : forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state)) (x : PS.Values.io),
  @AI0c.Sentinels.ct_fin own hout cont pout x =
  (match own x with
   | Some b =>
       match cont b x with
       | Some o => o
       | None =>
           match pout b x with
           | Some o => o
           | None => (0%Z, AI0c.Split.halt_st x)
           end
       end
   | None => hout x
   end)
  := fun own hout cont pout x => eq_refl.
Definition Sentinels_ct_own_halts_eq : forall (own : PS.Values.io -> option bool)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state)),
  @AI0c.Sentinels.ct_own_halts own cont pout =
  (forall (x : PS.Values.io) (b : bool),
   own x = Some b -> cont b x = None -> pout b x <> None)
  := fun own cont pout => eq_refl.
Definition Sentinels_ct_step_eq : forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state)) (c : AI0c.Split.SC),
  @AI0c.Sentinels.ct_step own hout cont pout c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 2 =>
       match own (AI0c.Split.sc_io c) with
       | Some b =>
           AI0c.AI0c.SNext
             {|
               AI0c.Split.sc_pc := 3;
               AI0c.Split.sc_bit := b;
               AI0c.Split.sc_line := AI0c.Split.sc_line c;
               AI0c.Split.sc_col := AI0c.Split.sc_col c;
               AI0c.Split.sc_io := AI0c.Split.sc_io c
             |}
       | None =>
           AI0c.AI0c.SHalted (fst (hout (AI0c.Split.sc_io c))) (snd (hout (AI0c.Split.sc_io c)))
       end
   | 3 =>
       match cont (AI0c.Split.sc_bit c) (AI0c.Split.sc_io c) with
       | Some o => AI0c.AI0c.SHalted (fst o) (snd o)
       | None =>
           AI0c.AI0c.SNext
             {|
               AI0c.Split.sc_pc := 4;
               AI0c.Split.sc_bit := AI0c.Split.sc_bit c;
               AI0c.Split.sc_line := AI0c.Split.sc_line c;
               AI0c.Split.sc_col := AI0c.Split.sc_col c;
               AI0c.Split.sc_io := AI0c.Split.sc_io c
             |}
       end
   | S (S (S (S _wc1))) =>
       match pout (AI0c.Split.sc_bit c) (AI0c.Split.sc_io c) with
       | Some o => AI0c.AI0c.SHalted (fst o) (snd o)
       | None => AI0c.AI0c.SStuck PS.Values.StFuel (AI0c.Split.halt_st (AI0c.Split.sc_io c))
       end
   end)
  := fun own hout cont pout c => eq_refl.
Definition Sentinels_hl_c2_eq :
  @AI0c.Sentinels.hl_c2 =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_hl_c2a_eq :
  @AI0c.Sentinels.hl_c2a =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Sentinels.x1
   |})
  := eq_refl.
Definition Sentinels_hl_cont_eq : forall (_wc1 : bool) (x : PS.Values.io),
  @AI0c.Sentinels.hl_cont _wc1 x =
  (Some (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x))
  := fun _wc1 x => eq_refl.
Definition Sentinels_hl_err_eq :
  @AI0c.Sentinels.hl_err =
  (Some {| AI0c.AI0c.er_msg := [1%Z]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := None |})
  := eq_refl.
Definition Sentinels_hl_halt_eq : forall (x : PS.Values.io) (rc : Z) (st : PS.Values.state),
  @AI0c.Sentinels.hl_halt x rc st =
  (rc = 1%Z /\ st = AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x)
  := fun x rc st => eq_refl.
Definition Sentinels_hl_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.hl_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x))
  := fun x => eq_refl.
Definition Sentinels_hl_own_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.hl_own x =
  (if AI0c.Split.pre_bit (PS.Values.io_stdin x) then Some true else None)
  := fun x => eq_refl.
Definition Sentinels_hl_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.hl_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_hl_ret_eq : forall (_wc1 : PS.Values.io) (b : bool),
  @AI0c.Sentinels.hl_ret _wc1 b =
  (b = true)
  := fun _wc1 b => eq_refl.
Definition Sentinels_rg2_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rg2_cont b x =
  (if b then None else Some (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x))
  := fun b x => eq_refl.
Definition Sentinels_rg2_pout_eq : forall (_wc1 : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rg2_pout _wc1 x =
  (Some (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x))
  := fun _wc1 x => eq_refl.
Definition Sentinels_rg2_r0_eq :
  @AI0c.Sentinels.rg2_r0 =
  ({|
     AI0c.Split.sc_pc := 3;
     AI0c.Split.sc_bit := true;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_rg2_r1_eq :
  @AI0c.Sentinels.rg2_r1 =
  ({|
     AI0c.Split.sc_pc := 3;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_rg_c2_eq :
  @AI0c.Sentinels.rg_c2 =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_rg_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rg_cont b x =
  (match PS.Values.io_fs x with
   | [] =>
       if b then None else Some (1%Z, AI0c.Sentinels.hst 1 false [AI0c.Sentinels.aux1] x)
   | _wc1 :: _wc2 => None
   end)
  := fun b x => eq_refl.
Definition Sentinels_rg_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.rg_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_rg_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.rg_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x))
  := fun x => eq_refl.
Definition Sentinels_rg_own_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.rg_own x =
  (Some (AI0c.Split.pre_bit (PS.Values.io_stdin x)))
  := fun x => eq_refl.
Definition Sentinels_rg_pout_eq : forall (_wc1 : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rg_pout _wc1 x =
  (Some (0%Z, AI0c.Sentinels.hst 0 true [AI0c.Sentinels.aux1] x))
  := fun _wc1 x => eq_refl.
Definition Sentinels_rg_ret_eq : forall (_wc1 : PS.Values.io) (_wc2 : bool),
  @AI0c.Sentinels.rg_ret _wc1 _wc2 =
  (True)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_sa_c2_eq :
  @AI0c.Sentinels.sa_c2 =
  ({|
     AI0c.Split.sc_pc := 2;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_sa_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.sa_cont b x =
  (if b then Some (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x) else None)
  := fun b x => eq_refl.
Definition Sentinels_sa_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.sa_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_sa_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.sa_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x))
  := fun x => eq_refl.
Definition Sentinels_sa_own_eq : forall _wc1 : PS.Values.io,
  @AI0c.Sentinels.sa_own _wc1 =
  (Some true)
  := fun _wc1 => eq_refl.
Definition Sentinels_sa_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.sa_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_sa_r1_eq :
  @AI0c.Sentinels.sa_r1 =
  ({|
     AI0c.Split.sc_pc := 3;
     AI0c.Split.sc_bit := false;
     AI0c.Split.sc_line := 1;
     AI0c.Split.sc_col := 17;
     AI0c.Split.sc_io := AI0c.Split.x0
   |})
  := eq_refl.
Definition Sentinels_sa_ret_eq : forall (_wc1 : PS.Values.io) (_wc2 : bool),
  @AI0c.Sentinels.sa_ret _wc1 _wc2 =
  (True)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_x1_eq :
  @AI0c.Sentinels.x1 =
  (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Split.d1)))
  := eq_refl.
Definition Split_d1_eq :
  @AI0c.Split.d1 =
  ({| AI0c.AI0c.d_files := []; AI0c.AI0c.d_main := [89%Z] ++ AI0c.AI0c.begin_document |})
  := eq_refl.
Definition Sentinels_k14_height :
         forall c c1 : AI0c.AI0c.conf AI0c.Sentinels.Rhl,
         AI0c.AI0c.step AI0c.Sentinels.Rhl c = AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.HeightStep AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl c c1
  := @AI0c.Sentinels.k14_height.
Definition Sentinels_k14_hist :
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rhl,
         AI0c.AI0c.hist_ok AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl c
  := @AI0c.Sentinels.k14_hist.
Definition Sentinels_k14_not_body :
         forall (d : AI0c.AI0c.Doc) (c : AI0c.Split.SC),
         AI0c.Split.sc_pc c < 3 -> ~ AI0c.AI0c.BodyStart AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl d c
  := @AI0c.Sentinels.k14_not_body.
Definition Sentinels_k14_body :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z) (b : bool),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.BodyStart AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl d
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.k14_body.
Definition Sentinels_k14_until :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.Split.pre_bit (AI0c.AI0c.d_main d) = true ->
         AI0c.AI0c.Until AI0c.Sentinels.Rhl (AI0c.AI0c.BodyStart AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl d)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.Rhl =>
         ~ AI0c.AI0c.BodyStart AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl d y /\
         ~ AI0c.AI0c.DecRet AI0c.Sentinels.Rhl y)
         (AI0c.AI0c.start AI0c.Sentinels.Rhl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs))
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.k14_until.
Definition Sentinels_k14_until_first :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.Split.pre_bit (AI0c.AI0c.d_main d) = true ->
         AI0c.AI0c.Until AI0c.Sentinels.Rhl (AI0c.AI0c.BodyStart AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rhl => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rhl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         c =
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.k14_until_first.
Definition Sentinels_k14_parse_some :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit),
         AI0c.Sentinels.k14_parse d = Some (cfg, B) ->
         cfg = d /\
         AI0c.Split.pre_bit (AI0c.AI0c.d_main d) = true /\
         (exists bl bc : Z, AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc))
  := @AI0c.Sentinels.k14_parse_some.
Definition Sentinels_kk14_decides :
         AI0c.AI0c.decide_doc AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.kk14_decides.
Definition Sentinels_kk14_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lk14
         AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14
  := @AI0c.Sentinels.kk14_obligations.
Definition Sentinels_kk14_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl
         AI0c.Sentinels.Kk14
  := @AI0c.Sentinels.kk14_design.
Definition Sentinels_k14_until_mono :
         forall (P Q Q' : AI0c.Split.SC -> Prop) (a b : AI0c.AI0c.conf AI0c.Sentinels.Rhl),
         (forall y : AI0c.Split.SC, Q y -> Q' y) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rhl P Q a b -> AI0c.AI0c.Until AI0c.Sentinels.Rhl P Q' a b
  := @AI0c.Sentinels.k14_until_mono.
Definition Sentinels_kk14_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14
  := @AI0c.Sentinels.kk14_pinned.
Definition Sentinels_kk14_after13 :
         AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14
  := @AI0c.Sentinels.kk14_after13.
Definition Sentinels_kk14_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)
         AI0c.Sentinels.Kk14
  := @AI0c.Sentinels.kk14_calls.
Definition Sentinels_kk14_not_after :
         ~ AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14
  := @AI0c.Sentinels.kk14_not_after.
Definition Sentinels_k14_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lk14
         AI0c.Sentinels.Rhl lg AI0c.Split.d0
  := @AI0c.Sentinels.k14_split.
Definition Sentinels_k14_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lk14
         AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl
         AI0c.Sentinels.Kk14 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 /\
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.Kk14,
         AI0c.AI0c.ObsClosed AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.Kk14 a)) /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.Kk14)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.Kk14)),
         AI0c.AI0c.ObsClosed AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.k_occurs AI0c.Sentinels.Kk14 B u)) /\
         (forall
         (key : AI0c.AI0c.Key (AI0c.AI0c.kSK AI0c.Sentinels.Kk14) (AI0c.AI0c.kAV AI0c.Sentinels.Kk14))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG AI0c.Sentinels.Kk14)
         (AI0c.AI0c.kWr AI0c.Sentinels.Kk14) (AI0c.AI0c.kA AI0c.Sentinels.Kk14)),
         In (key, cs) (AI0c.AI0c.k_cache AI0c.Sentinels.Kk14) ->
         AI0c.AI0c.ObsClosed AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.KeyHolds AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 key)) /\
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)
         AI0c.Sentinels.Kk14 /\
         AI0c.AI0c.DecAfterBody13 AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 /\
         ~ AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 /\
         AI0c.AI0c.decide_doc AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl AI0c.Sentinels.Kk14 AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.k14_weak.
Definition Sentinels_k14_meaning_fails :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.pass_meaning_stmt AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lk14
         AI0c.Sentinels.Rhl lg AI0c.Sentinels.Kk14 AI0c.Split.d0
  := @AI0c.Sentinels.k14_meaning_fails.
Definition Sentinels_k14_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lk14
         AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl lg)) AI0c.Split.d0
  := @AI0c.Sentinels.k14_kill.
Definition Sentinels_Lk14_eq :
  @AI0c.Sentinels.Lk14 =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some
         [AI0c.AI0c.LvFile 0 (if (PS.Values.fsp st <? 3)%Z then 0%Z else PS.Values.hp st)
            (if (PS.Values.fsp st <? 3)%Z then 0%Z else PS.Values.fp st) 0;
          AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc8 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_k14_parse_eq : forall d : AI0c.AI0c.Doc,
  @AI0c.Sentinels.k14_parse d =
  (if AI0c.Split.pre_bit (AI0c.AI0c.d_main d) then AI0c.Split.kparse d else None)
  := fun d => eq_refl.
Definition Sentinels_Kk14_eq :
  @AI0c.Sentinels.Kk14 =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Sentinels.k14_parse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some 3;
     AI0c.AI0c.k_apply := fun _wc4 w : nat => w;
     AI0c.AI0c.k_files := fun _wc5 : nat => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc6 : unit) (a : nat) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None 3)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : nat) (_wc8 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval := fun (_wc9 : unit) (_wc10 : nat) (_wc11 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc12 : nat) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc13 :: _wc14 => false
       end;
     AI0c.AI0c.k_depth := fun _wc15 : nat => 1;
     AI0c.AI0c.k_open := fun _wc16 : nat => [];
     AI0c.AI0c.k_popped := fun _wc17 : nat => None;
     AI0c.AI0c.k_copies := fun _wc18 : nat => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) => AI0c.Split.sc_pc c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc19 : unit) (_wc20 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc21 : unit) (_wc22 : AI0c.AI0c.obsloc) (_wc23 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc26 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc27 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc28 : unit) (_wc29 : AI0c.AI0c.Seg nat) (_wc30 _wc31 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc32 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.BodyStart AI0c.Sentinels.Lk14 AI0c.Sentinels.Rhl d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Ehl;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc33 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc34 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_sa_lpass :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg AI0c.Split.d0
         fs po -> po = AI0c.AI0c.PO 0 true None fs
  := @AI0c.Sentinels.sa_lpass.
Definition Sentinels_sa_lprotocol :
         forall (lg : AI0c.AI0c.Legality) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         AI0c.Split.d0 v e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.sa_lprotocol.
Definition Sentinels_sa_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa lg AI0c.Split.d0
  := @AI0c.Sentinels.sa_no_split.
Definition Sentinels_sa_kill_without_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)) /\
         (exists K0 : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rsa,
         AI0c.AI0c.Obligations AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa K0 /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa K0 /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa K0 /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rsa K0 AI0c.Split.d0) = false) /\
         (forall K : AI0c.AI0c.Kernel AI0c.Split.Lsplit AI0c.Sentinels.Rsa,
         AI0c.AI0c.Treatment AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rsa lg)) K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rsa K AI0c.Split.d0) =
         true) /\
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Esa AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rsa lg AI0c.Split.d0
  := @AI0c.Sentinels.sa_kill_without_split.
Definition Sentinels_hl_cout_ret :
         forall (lg : AI0c.AI0c.Legality) (c0 y : AI0c.AI0c.conf AI0c.Sentinels.Rhl),
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c0 (AI0c.AI0c.DRet y) ->
         y =
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := AI0c.Split.sc_line c0;
         AI0c.Split.sc_col := AI0c.Split.sc_col c0;
         AI0c.Split.sc_io := AI0c.Split.sc_io c0
         |}
  := @AI0c.Sentinels.hl_cout_ret.
Definition Sentinels_hl_twinD_eq :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rhl),
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c c' -> c = c'
  := @AI0c.Sentinels.hl_twinD_eq.
Definition Sentinels_hl_kill_under_eq :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg) eq /\
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg) eq AI0c.Split.d0
  := @AI0c.Sentinels.hl_kill_under_eq.

(* Version 15, part 2 (brief §1 (i), §2): the monotonicity theorems under the subset premise
   ChosenSub (Proofs.v §Mono; AI0c.v §10e, whose pin is below), Sentinels.v §H (c) ported (review
   14's RcPort14.v) and §N; printed by Coq and turned into this form by
   ~/.cache/lp-ai0c/v15/coq/gen/gen12.py from spec15.txt and spec15b.txt (§N (d)). *)
Definition ChosenSub_eq : forall R : AI0c.AI0c.Resumable,
  @AI0c.AI0c.ChosenSub R =
  ((forall (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
    AI0c.AI0c.dout R AI0c.AI0c.LegalChosen c o -> AI0c.AI0c.dout R AI0c.AI0c.LegalAll c o) /\
   (forall c : AI0c.AI0c.conf R,
    AI0c.AI0c.dstuck R AI0c.AI0c.LegalChosen c -> AI0c.AI0c.dstuck R AI0c.AI0c.LegalAll c))
  := fun R => eq_refl.
Definition Proofs_doutD_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         AI0c.AI0c.doutD L R AI0c.AI0c.LegalChosen c o -> AI0c.AI0c.doutD L R AI0c.AI0c.LegalAll c o
  := @AI0c.Proofs.doutD_mono.
Definition Proofs_cout_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (c : AI0c.AI0c.conf R) (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
         AI0c.AI0c.COut L R AI0c.AI0c.LegalChosen c o -> AI0c.AI0c.COut L R AI0c.AI0c.LegalAll c o
  := @AI0c.Proofs.cout_mono.
Definition Proofs_lstep_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LStep L R AI0c.AI0c.LegalChosen c c' ->
         AI0c.AI0c.LStep L R AI0c.AI0c.LegalAll c c'
  := @AI0c.Proofs.lstep_mono.
Definition Proofs_lreach_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReach L R AI0c.AI0c.LegalChosen c c' ->
         AI0c.AI0c.LReach L R AI0c.AI0c.LegalAll c c'
  := @AI0c.Proofs.lreach_mono.
Definition Proofs_lends_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (c : AI0c.AI0c.conf R) (rc : Z) (st : PS.Values.state),
         AI0c.AI0c.LEnds L R AI0c.AI0c.LegalChosen c rc st ->
         AI0c.AI0c.LEnds L R AI0c.AI0c.LegalAll c rc st
  := @AI0c.Proofs.lends_mono.
Definition Proofs_lhalts_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.LHalts L R AI0c.AI0c.LegalChosen c -> AI0c.AI0c.LHalts L R AI0c.AI0c.LegalAll c
  := @AI0c.Proofs.lhalts_mono.
Definition Proofs_twin_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.twin L R AI0c.AI0c.LegalChosen c c' -> AI0c.AI0c.twin L R AI0c.AI0c.LegalAll c c'
  := @AI0c.Proofs.twin_mono.
Definition Proofs_twinD_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.twinD L R AI0c.AI0c.LegalChosen c c' ->
         AI0c.AI0c.twinD L R AI0c.AI0c.LegalAll c c'
  := @AI0c.Proofs.twinD_mono.
Definition Proofs_rst_twinD_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall c c' : AI0c.AI0c.conf R,
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R AI0c.AI0c.LegalChosen) c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R AI0c.AI0c.LegalAll) c c'
  := @AI0c.Proofs.rst_twinD_mono.
Definition Proofs_lreached_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (W : AI0c.AI0c.World) (c : AI0c.AI0c.conf R),
         AI0c.AI0c.LReached W L R AI0c.AI0c.LegalChosen c ->
         AI0c.AI0c.LReached W L R AI0c.AI0c.LegalAll c
  := @AI0c.Proofs.lreached_mono.
Definition Proofs_lpass_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass O W L R AI0c.AI0c.LegalChosen d fs po ->
         AI0c.AI0c.LPass O W L R AI0c.AI0c.LegalAll d fs po
  := @AI0c.Proofs.lpass_mono.
Definition Proofs_lprotocol_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol O W L R AI0c.AI0c.LegalChosen d v e ->
         AI0c.AI0c.LProtocol O W L R AI0c.AI0c.LegalAll d v e
  := @AI0c.Proofs.lprotocol_mono.
Definition Proofs_llooppass_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (d : AI0c.AI0c.Doc) (k : nat) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LLoopPass O W L R AI0c.AI0c.LegalChosen d k fs ->
         AI0c.AI0c.LLoopPass O W L R AI0c.AI0c.LegalAll d k fs
  := @AI0c.Proofs.llooppass_mono.
Definition Proofs_lrunsas_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable),
         AI0c.AI0c.ChosenSub R ->
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LRunsAs O W L R AI0c.AI0c.LegalChosen d ro fs ->
         AI0c.AI0c.LRunsAs O W L R AI0c.AI0c.LegalAll d ro fs
  := @AI0c.Proofs.lrunsas_mono.
Definition Proofs_pass_meaning_mono_runs :
         forall (O : AI0c.AI0c.Observation) (W : AI0c.AI0c.World)
         (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable) (K : AI0c.AI0c.Kernel L R)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.pass_meaning_stmt O W L R AI0c.AI0c.LegalAll K d ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
         (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol O W L R AI0c.AI0c.LegalChosen d v e ->
         AI0c.AI0c.graded_as (AI0c.AI0c.decide_doc L R K d) v e) /\
         (forall (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol O W L R AI0c.AI0c.LegalChosen d v e ->
         AI0c.AI0c.LProtocol O W L R AI0c.AI0c.LegalChosen d v' e' -> v = v' /\ e = e')
  := @AI0c.Proofs.pass_meaning_mono_runs.
Definition Proofs_pass_meaning_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.pass_meaning_stmt O W L R AI0c.AI0c.LegalAll K d ->
         AI0c.AI0c.pass_meaning_stmt O W L R AI0c.AI0c.LegalChosen K d
  := @AI0c.Proofs.pass_meaning_mono.
Definition Proofs_obs_closed_mono_sub :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ChosenSub R ->
         (forall c : AI0c.AI0c.conf R, Inv' c -> Inv c) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv' c -> Inv' c' -> same_obs' c c' -> same_obs c c') ->
         AI0c.AI0c.ObsClosed L R AI0c.AI0c.LegalAll Inv same_obs P ->
         AI0c.AI0c.ObsClosed L R AI0c.AI0c.LegalChosen Inv' same_obs' P
  := @AI0c.Proofs.obs_closed_mono_sub.
Definition Proofs_obs_closed_mono :
         forall (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (P : AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.ObsClosed L R AI0c.AI0c.LegalAll Inv same_obs P ->
         AI0c.AI0c.ObsClosed L R AI0c.AI0c.LegalChosen Inv same_obs P
  := @AI0c.Proofs.obs_closed_mono.
Definition Proofs_calls_covered_mono :
         forall (O : AI0c.AI0c.Observation) (L : AI0c.AI0c.Layout)
         (R : AI0c.AI0c.Resumable) (Inv Inv' : AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.ChosenSub R ->
         (forall c : AI0c.AI0c.conf R, Inv' c -> Inv c) ->
         AI0c.AI0c.CallsCovered O L R AI0c.AI0c.LegalAll Inv K ->
         AI0c.AI0c.CallsCovered O L R AI0c.AI0c.LegalChosen Inv' K
  := @AI0c.Proofs.calls_covered_mono.
Definition Proofs_treatment_mono_sub :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.ChosenSub R ->
         (forall c : AI0c.AI0c.conf R, Inv' c -> Inv c) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv' c -> Inv' c' -> same_obs' c c' -> same_obs c c') ->
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalChosen Inv' same_obs' K
  := @AI0c.Proofs.treatment_mono_sub.
Definition Proofs_treatment_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalAll Inv same_obs K ->
         AI0c.AI0c.Treatment E O W L R AI0c.AI0c.LegalChosen Inv same_obs K
  := @AI0c.Proofs.treatment_mono.
Definition Proofs_ltwins_halt_mono :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.LTwinsHalt W L R AI0c.AI0c.LegalAll K d ->
         AI0c.AI0c.LTwinsHalt W L R AI0c.AI0c.LegalChosen K d
  := @AI0c.Proofs.ltwins_halt_mono.
Definition Proofs_adm_mono :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv same_obs ->
         (forall c : AI0c.AI0c.conf R, Inv c -> AI0c.AI0c.LReached W L R AI0c.AI0c.LegalChosen c) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv c ->
         Inv c' ->
         same_obs c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R AI0c.AI0c.LegalChosen) c c') ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv same_obs
  := @AI0c.Proofs.adm_mono.
Definition Proofs_adm_both_reach :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         forall c : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached W L R AI0c.AI0c.LegalAll c ->
         AI0c.AI0c.LReached W L R AI0c.AI0c.LegalChosen c
  := @AI0c.Proofs.adm_both_reach.
Definition Proofs_adm_both_twin :
         forall (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop),
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv same_obs ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv same_obs ->
         forall c c' : AI0c.AI0c.conf R,
         AI0c.AI0c.LReached W L R AI0c.AI0c.LegalAll c ->
         AI0c.AI0c.LReached W L R AI0c.AI0c.LegalAll c' ->
         AI0c.AI0c.twinD L R AI0c.AI0c.LegalAll c c' ->
         Coq.Relations.Relation_Operators.clos_refl_sym_trans (AI0c.AI0c.conf R)
         (AI0c.AI0c.twinD L R AI0c.AI0c.LegalChosen) c c'
  := @AI0c.Proofs.adm_both_twin.
Definition Proofs_decision_split_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.DecisionSplit E O W L R AI0c.AI0c.LegalChosen d ->
         AI0c.AI0c.DecisionSplit E O W L R AI0c.AI0c.LegalAll d
  := @AI0c.Proofs.decision_split_mono.
Definition Proofs_decision_split_v_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.DecisionSplitV E O W L R AI0c.AI0c.LegalChosen d ->
         AI0c.AI0c.DecisionSplitV E O W L R AI0c.AI0c.LegalAll d
  := @AI0c.Proofs.decision_split_v_mono.
Definition Proofs_kill_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.ai0c_kill_stmt E O W L R AI0c.AI0c.LegalChosen Inv same_obs d ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv' same_obs' ->
         AI0c.AI0c.ai0c_kill_stmt E O W L R AI0c.AI0c.LegalAll Inv' same_obs' d
  := @AI0c.Proofs.kill_mono.
Definition Proofs_kill_v_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.ai0c_kill_v_stmt E O W L R AI0c.AI0c.LegalChosen Inv same_obs d ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalAll Inv' same_obs' ->
         AI0c.AI0c.ai0c_kill_v_stmt E O W L R AI0c.AI0c.LegalAll Inv' same_obs' d
  := @AI0c.Proofs.kill_v_mono.
Definition Proofs_pass_stmt_mono :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.ai0c_pass_stmt E O W L R AI0c.AI0c.LegalAll Inv same_obs battery members ->
         AI0c.AI0c.ObsAdmissible W L R AI0c.AI0c.LegalChosen Inv' same_obs' ->
         (forall c : AI0c.AI0c.conf R, Inv' c -> Inv c) ->
         (forall c c' : AI0c.AI0c.conf R,
         Inv' c -> Inv' c' -> same_obs' c c' -> same_obs c c') ->
         AI0c.AI0c.ai0c_pass_stmt E O W L R AI0c.AI0c.LegalChosen Inv' same_obs' battery
         members
  := @AI0c.Proofs.pass_stmt_mono.
Definition Proofs_pass_excludes_kill_chosen :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (Inv' : AI0c.AI0c.conf R -> Prop)
         (same_obs' : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ChosenSub R ->
         AI0c.AI0c.ai0c_pass_stmt E O W L R AI0c.AI0c.LegalAll Inv same_obs battery members ->
         In d members ->
         ~ AI0c.AI0c.ai0c_kill_stmt E O W L R AI0c.AI0c.LegalChosen Inv' same_obs' d
  := @AI0c.Proofs.pass_excludes_kill_chosen.
Definition Sentinels_rc_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rc_cont b x =
  (match PS.Values.io_fs x with
   | [] =>
       Some
         (if b
          then (0%Z, AI0c.Sentinels.hst 0 true [AI0c.Sentinels.aux1] x)
          else (1%Z, AI0c.Sentinels.hst 1 false [AI0c.Sentinels.aux1] x))
   | _wc1 :: _wc2 => Some (0%Z, AI0c.Sentinels.hst 0 true [AI0c.Sentinels.aux1] x)
   end)
  := fun b x => eq_refl.
Definition Sentinels_Rrc_eq :
  @AI0c.Sentinels.Rrc =
  (AI0c.Sentinels.Rc AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rc_cont
     AI0c.Sentinels.rg_pout AI0c.Sentinels.rg_ret AI0c.Sentinels.rg_halt)
  := eq_refl.
Definition Sentinels_Erc_eq :
  @AI0c.Sentinels.Erc =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rc_cont
        AI0c.Sentinels.rg_pout))
  := eq_refl.
Definition Sentinels_Krc14_eq :
  @AI0c.Sentinels.Krc14 =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := bool;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => false;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : bool) => Some (1, f);
     AI0c.AI0c.k_apply :=
       fun (a : nat * bool) (w : nat) =>
       match w with
       | 0 => (fst a, true)
       | 1 => (fst a, true)
       | 2 => (w, snd a)
       | 3 => (w, snd a)
       | 4 => (w, snd a)
       | S (S (S (S (S _wc3)))) => (fst a, true)
       end;
     AI0c.AI0c.k_files := fun a : nat * bool => snd a;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 2 (fun _wc5 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 3 (fun _wc6 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(Some false,
           AI0c.AI0c.EndsAlt
             [AI0c.AI0c.AExact 0 true None 9; AI0c.AI0c.AExact 1 false AI0c.Sentinels.hl_err 9]);
          (Some true, AI0c.AI0c.Ends 0 true None 9)])];
     AI0c.AI0c.k_key_agrees := fun (_wc7 : nat * bool) (_wc8 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * bool) (_wc9 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some h => Some (Bool.eqb h (snd a))
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc10 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc11 :: _wc12 => false
       end;
     AI0c.AI0c.k_depth := fun _wc13 : nat * bool => 1;
     AI0c.AI0c.k_open := fun _wc14 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc15 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc16 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrc) =>
       AI0c.Split.sc_pc c = fst a /\
       PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo (snd a);
     AI0c.AI0c.k_gamma_files :=
       fun (f : bool) (fs : AI0c.AI0c.fsnap) => fs = AI0c.Sentinels.files_lo f;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc17 : unit) (_wc18 : AI0c.AI0c.obsloc) (_wc19 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrc) (_wc20 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some h => PS.Values.io_fs (AI0c.Split.sc_io c) = AI0c.Sentinels.files_lo h
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc21 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrc) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc22 : unit) (_wc23 : AI0c.AI0c.Seg nat) (_wc24 _wc25 : AI0c.AI0c.conf AI0c.Sentinels.Rrc) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc26 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrc) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rrc d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Erc;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc27 : AI0c.AI0c.conf AI0c.Sentinels.Rrc) (_wc28 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_rc_own_halts :
         AI0c.Sentinels.ct_own_halts AI0c.Sentinels.rg_own AI0c.Sentinels.rc_cont
         AI0c.Sentinels.rg_pout
  := @AI0c.Sentinels.rc_own_halts.
Definition Sentinels_rc_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Erc AI0c.Sentinels.Rrc
  := @AI0c.Sentinels.rc_ai7.
Definition Sentinels_krc14_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrc AI0c.Sentinels.Krc14 AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.krc14_decides.
Definition Sentinels_krc14_no_branches :
         AI0c.Proofs.CacheNoBranches AI0c.Split.Lsplit AI0c.Sentinels.Rrc AI0c.Sentinels.Krc14
  := @AI0c.Sentinels.krc14_no_branches.
Definition Sentinels_krc14_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Erc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrc AI0c.Sentinels.Krc14
  := @AI0c.Sentinels.krc14_obligations.
Definition Sentinels_krc14_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc
         AI0c.Sentinels.Krc14
  := @AI0c.Sentinels.krc14_design.
Definition Sentinels_krc14_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc AI0c.Sentinels.Krc14
  := @AI0c.Sentinels.krc14_pinned.
Definition Sentinels_krc14_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg) AI0c.Sentinels.Krc14
  := @AI0c.Sentinels.krc14_calls.
Definition Sentinels_krc14_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Sentinels.Erc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrc lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg)) AI0c.Sentinels.Krc14
  := @AI0c.Sentinels.krc14_treatment.
Definition Sentinels_rc14_lpass :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg AI0c.Split.d0
         fs po ->
         po = AI0c.AI0c.PO 0 true None [AI0c.Sentinels.aux1] \/
         fs = [] /\ po = AI0c.AI0c.PO 1 false AI0c.Sentinels.hl_err [AI0c.Sentinels.aux1]
  := @AI0c.Sentinels.rc14_lpass.
Definition Sentinels_rc14_loop_aux :
         forall (lg : AI0c.AI0c.Legality) (k : nat) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LoopRel
         (AI0c.AI0c.LPass AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg
         AI0c.Split.d0) k [AI0c.Sentinels.aux1] v e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.rc14_loop_aux.
Definition Sentinels_rc14_lprotocol :
         forall (lg : AI0c.AI0c.Legality) (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg
         AI0c.Split.d0 v e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.rc14_lprotocol.
Definition Sentinels_rc14_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Erc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrc lg AI0c.Split.d0
  := @AI0c.Sentinels.rc14_no_split.
Definition Sentinels_rc14_no_kill :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rrc -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rrc -> AI0c.AI0c.conf AI0c.Sentinels.Rrc -> Prop),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Erc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrc lg Inv same_obs AI0c.Split.d0 /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Erc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrc lg Inv same_obs AI0c.Split.d0
  := @AI0c.Sentinels.rc14_no_kill.
Definition Sentinels_rc14_pass :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrc lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrc lg)) [] [AI0c.Split.d0]
  := @AI0c.Sentinels.rc14_pass.
Definition Sentinels_Lkc_eq :
  @AI0c.Sentinels.Lkc =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (st : PS.Values.state) (_wc5 : Z) => Some (PS.Values.fsp st);
     AI0c.AI0c.l_endlinechar := fun _wc6 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc7 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_kc_own_eq : forall _wc1 : PS.Values.io,
  @AI0c.Sentinels.kc_own _wc1 =
  (Some true)
  := fun _wc1 => eq_refl.
Definition Sentinels_kc_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.kc_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x))
  := fun x => eq_refl.
Definition Sentinels_kc_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.kc_cont b x =
  (Some
     (if b
      then (0%Z, AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x)
      else (1%Z, AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x)))
  := fun b x => eq_refl.
Definition Sentinels_kc_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.kc_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_kc_ret_eq : forall (_wc1 : PS.Values.io) (_wc2 : bool),
  @AI0c.Sentinels.kc_ret _wc1 _wc2 =
  (True)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_kc_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.kc_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_Rkc_eq :
  @AI0c.Sentinels.Rkc =
  (AI0c.Sentinels.Rc AI0c.Sentinels.kc_own AI0c.Sentinels.kc_hout AI0c.Sentinels.kc_cont
     AI0c.Sentinels.kc_pout AI0c.Sentinels.kc_ret AI0c.Sentinels.kc_halt)
  := eq_refl.
Definition Sentinels_Ekc_eq :
  @AI0c.Sentinels.Ekc =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.kc_own AI0c.Sentinels.kc_hout AI0c.Sentinels.kc_cont
        AI0c.Sentinels.kc_pout))
  := eq_refl.
Definition Sentinels_oo_ret_eq : forall (_wc1 : PS.Values.io) (b : bool),
  @AI0c.Sentinels.oo_ret _wc1 b =
  (b = false)
  := fun _wc1 b => eq_refl.
Definition Sentinels_Roo_eq :
  @AI0c.Sentinels.Roo =
  (AI0c.Sentinels.Rc AI0c.Sentinels.kc_own AI0c.Sentinels.kc_hout AI0c.Sentinels.kc_cont
     AI0c.Sentinels.kc_pout AI0c.Sentinels.oo_ret AI0c.Sentinels.kc_halt)
  := eq_refl.
Definition Sentinels_Eoo_eq :
  @AI0c.Sentinels.Eoo =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.kc_own AI0c.Sentinels.kc_hout AI0c.Sentinels.kc_cont
        AI0c.Sentinels.kc_pout))
  := eq_refl.
Definition Sentinels_ct_chosen_sub :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop),
         AI0c.AI0c.ChosenSub (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
  := @AI0c.Sentinels.ct_chosen_sub.
Definition Sentinels_kc_no_doutD :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rkc)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rkc)),
         ~ AI0c.AI0c.doutD AI0c.Sentinels.Lkc AI0c.Sentinels.Rkc lg c o
  := @AI0c.Sentinels.kc_no_doutD.
Definition Sentinels_kc_cout :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rkc)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rkc)),
         AI0c.AI0c.COut AI0c.Sentinels.Lkc AI0c.Sentinels.Rkc lg c o ->
         o =
         AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
  := @AI0c.Sentinels.kc_cout.
Definition Sentinels_kc_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lkc
         AI0c.Sentinels.Rkc lg AI0c.Split.d0
  := @AI0c.Sentinels.kc_no_split.
Definition Sentinels_kc_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rkc (AI0c.AI0c.start AI0c.Sentinels.Rkc AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.kc_reach_c2.
Definition Sentinels_kc_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rkc)
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rkc)),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lkc AI0c.Sentinels.Rkc lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Sentinels.Lkc AI0c.Sentinels.Rkc lg
         (AI0c.AI0c.start AI0c.Sentinels.Rkc (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut AI0c.Sentinels.Rkc c o /\
         (AI0c.AI0c.dout AI0c.Sentinels.Rkc lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall AI0c.Sentinels.Rkc c = Some k /\
         match o' with
         | AI0c.AI0c.DRet c' => AI0c.AI0c.dret AI0c.Sentinels.Rkc c' = Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall c' : AI0c.AI0c.conf AI0c.Sentinels.Rkc,
         o' = AI0c.AI0c.DRet c' ->
         ~ AI0c.AI0c.KeepsCall AI0c.Sentinels.Lkc AI0c.Sentinels.Rkc c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Rkc
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Rkc
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.kc_split_without_keeps.
Definition Sentinels_oo_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Roo (AI0c.AI0c.start AI0c.Sentinels.Roo AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.oo_reach_c2.
Definition Sentinels_oo_dout_lacks_own :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.OwnOut AI0c.Sentinels.Roo
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
         (AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}) /\
         ~
         AI0c.AI0c.dout AI0c.Sentinels.Roo lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
         (AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}) /\
         (forall o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Roo),
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Roo lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |} o ->
         o =
         AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |})
  := @AI0c.Sentinels.oo_dout_lacks_own.
Definition Sentinels_oo_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Eoo AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Roo lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Eoo AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Roo lg AI0c.Split.d0
  := @AI0c.Sentinels.oo_split.
Definition Sentinels_Khv_eq :
  @AI0c.Sentinels.Khv =
  ({|
     AI0c.AI0c.kA := nat * bool;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 :=
       fun (d : AI0c.AI0c.Doc) (_wc2 : unit) => Some (1, AI0c.Split.pre_bit (AI0c.AI0c.d_main d));
     AI0c.AI0c.k_apply := fun (a : nat * bool) (w : nat) => (w, snd a);
     AI0c.AI0c.k_files := fun _wc3 : nat * bool => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc4 : unit) (a : nat * bool) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post 2 (fun _wc5 : nat * bool => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(Some true,
           AI0c.AI0c.Branches (AI0c.AI0c.BPost 3 (fun _wc6 : nat * bool => []))
             [AI0c.AI0c.BEnd (AI0c.AI0c.AExact 0 true None 3)]);
          (Some false,
           AI0c.AI0c.Branches (AI0c.AI0c.BPost 3 (fun _wc7 : nat * bool => []))
             [AI0c.AI0c.BEnd (AI0c.AI0c.AExact 1 false AI0c.Sentinels.hl_err 2)])]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Ends 0 true None 3)])];
     AI0c.AI0c.k_key_agrees := fun (_wc8 : nat * bool) (_wc9 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * bool) (_wc10 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => Some (Bool.eqb b (snd a))
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc11 : nat * bool) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc12 :: _wc13 => false
       end;
     AI0c.AI0c.k_depth := fun _wc14 : nat * bool => 1;
     AI0c.AI0c.k_open := fun _wc15 : nat * bool => [];
     AI0c.AI0c.k_popped := fun _wc16 : nat * bool => None;
     AI0c.AI0c.k_copies := fun _wc17 : nat * bool => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.Split.sc_pc c = fst a /\
       AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = snd a;
     AI0c.AI0c.k_gamma_files := fun (_wc18 : unit) (_wc19 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc20 : unit) (_wc21 : AI0c.AI0c.obsloc) (_wc22 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc23 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c)) = b
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc24 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc25 : unit) (_wc26 : AI0c.AI0c.Seg nat) (_wc27 _wc28 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc29 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rhl d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Ehl;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc30 : AI0c.AI0c.conf AI0c.Sentinels.Rhl) (_wc31 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_khv_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.khv_decides.
Definition Sentinels_khv_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl AI0c.Sentinels.Khv
  := @AI0c.Sentinels.khv_obligations.
Definition Sentinels_khv_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl
         AI0c.Sentinels.Khv
  := @AI0c.Sentinels.khv_design.
Definition Sentinels_khv_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv
  := @AI0c.Sentinels.khv_pinned.
Definition Sentinels_khv_after :
         AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv
  := @AI0c.Sentinels.khv_after.
Definition Sentinels_hv_vacuous :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Obligations AI0c.Sentinels.Ehl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl AI0c.Sentinels.Khv /\
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl
         AI0c.Sentinels.Khv /\
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv /\
         (forall a : AI0c.AI0c.kA AI0c.Sentinels.Khv,
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.k_gamma AI0c.Sentinels.Khv a)) /\
         (forall (B : AI0c.AI0c.kBody AI0c.Sentinels.Khv)
         (u : AI0c.AI0c.Seg (AI0c.AI0c.kSK AI0c.Sentinels.Khv)),
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.k_occurs AI0c.Sentinels.Khv B u)) /\
         (forall
         (key : AI0c.AI0c.Key (AI0c.AI0c.kSK AI0c.Sentinels.Khv) (AI0c.AI0c.kAV AI0c.Sentinels.Khv))
         (cs : AI0c.AI0c.Summary (AI0c.AI0c.kG AI0c.Sentinels.Khv)
         (AI0c.AI0c.kWr AI0c.Sentinels.Khv) (AI0c.AI0c.kA AI0c.Sentinels.Khv)),
         In (key, cs) (AI0c.AI0c.k_cache AI0c.Sentinels.Khv) ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg))
         (AI0c.AI0c.KeyHolds AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv key)) /\
         AI0c.AI0c.DecAfterBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv /\
         ~
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg) AI0c.Sentinels.Khv /\
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rhl AI0c.Sentinels.Khv AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.hv_vacuous.
(* Version 16 (review 15, R15K-1; brief §1 (b)): DecisionSplit's and DecisionSplitV's equations
   reprinted with the capacity conjunct; CapErr, CapErrO and their byte lists pinned (AI0c.v §1);
   Proofs.v's caperro_none, caperr_length and caperro_short; Sentinels.v §O (cap_msg, Ocap and the
   cap toy's theorems); by ~/.cache/lp-ai0c/v16/coq/gen/ (spec16_changed.txt, spec16_new.txt). *)
Definition cap_main_memory_eq :
  @AI0c.AI0c.cap_main_memory =
  ([109%Z; 97%Z; 105%Z; 110%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z;
    32%Z; 115%Z; 105%Z; 122%Z; 101%Z])
  := eq_refl.
Definition cap_pool_eq :
  @AI0c.AI0c.cap_pool =
  ([112%Z; 111%Z; 111%Z; 108%Z; 32%Z; 115%Z; 105%Z; 122%Z; 101%Z])
  := eq_refl.
Definition cap_strings_eq :
  @AI0c.AI0c.cap_strings =
  ([110%Z; 117%Z; 109%Z; 98%Z; 101%Z; 114%Z; 32%Z; 111%Z; 102%Z; 32%Z; 115%Z;
    116%Z; 114%Z; 105%Z; 110%Z; 103%Z; 115%Z])
  := eq_refl.
Definition cap_font_memory_eq :
  @AI0c.AI0c.cap_font_memory =
  ([102%Z; 111%Z; 110%Z; 116%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z])
  := eq_refl.
Definition cap_font_max_eq :
  @AI0c.AI0c.cap_font_max =
  ([109%Z; 97%Z; 120%Z; 105%Z; 109%Z; 117%Z; 109%Z; 32%Z; 105%Z; 110%Z; 116%Z;
    101%Z; 114%Z; 110%Z; 97%Z; 108%Z; 32%Z; 102%Z; 111%Z; 110%Z; 116%Z; 32%Z;
    110%Z; 117%Z; 109%Z; 98%Z; 101%Z; 114%Z; 32%Z; 40%Z; 102%Z; 111%Z; 110%Z;
    116%Z; 95%Z; 109%Z; 97%Z; 120%Z; 41%Z])
  := eq_refl.
Definition cap_font_mem_size_eq :
  @AI0c.AI0c.cap_font_mem_size =
  ([110%Z; 117%Z; 109%Z; 98%Z; 101%Z; 114%Z; 32%Z; 111%Z; 102%Z; 32%Z; 119%Z;
    111%Z; 114%Z; 100%Z; 115%Z; 32%Z; 111%Z; 102%Z; 32%Z; 102%Z; 111%Z; 110%Z;
    116%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z; 32%Z; 40%Z; 102%Z;
    111%Z; 110%Z; 116%Z; 95%Z; 109%Z; 101%Z; 109%Z; 95%Z; 115%Z; 105%Z; 122%Z;
    101%Z; 41%Z])
  := eq_refl.
Definition cap_pdf_mem_eq :
  @AI0c.AI0c.cap_pdf_mem =
  ([80%Z; 68%Z; 70%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z; 32%Z; 115%Z;
    105%Z; 122%Z; 101%Z; 32%Z; 40%Z; 112%Z; 100%Z; 102%Z; 95%Z; 109%Z; 101%Z;
    109%Z; 95%Z; 115%Z; 105%Z; 122%Z; 101%Z; 41%Z])
  := eq_refl.
Definition cap_names_eq :
  @AI0c.AI0c.cap_names =
  ([AI0c.AI0c.cap_pool; AI0c.AI0c.cap_strings; AI0c.AI0c.cap_main_memory; AI0c.AI0c.cap_font_memory;
    AI0c.AI0c.cap_pdf_mem; AI0c.AI0c.cap_font_max; AI0c.AI0c.cap_font_mem_size])
  := eq_refl.
Definition cap_room_suffix_eq :
  @AI0c.AI0c.cap_room_suffix =
  ([32%Z; 110%Z; 111%Z; 116%Z; 32%Z; 108%Z; 111%Z; 97%Z; 100%Z; 101%Z; 100%Z;
    58%Z; 32%Z; 78%Z; 111%Z; 116%Z; 32%Z; 101%Z; 110%Z; 111%Z; 117%Z; 103%Z;
    104%Z; 32%Z; 114%Z; 111%Z; 111%Z; 109%Z; 32%Z; 108%Z; 101%Z; 102%Z; 116%Z;
    46%Z])
  := eq_refl.
Definition CapErr_eq : forall e : AI0c.AI0c.ErrInfo,
  @AI0c.AI0c.CapErr e =
  (exists (nl : option Z) (pre : list Z),
     (exists nm rest : list Z,
        In nm AI0c.AI0c.cap_names /\
        AI0c.AI0c.er_msg e =
        pre ++ AI0c.AI0c.nl_subst nl (AI0c.AI0c.cap_text ++ nm ++ [61%Z]) ++ rest) \/
     (exists mid : list Z,
        AI0c.AI0c.er_msg e =
        pre ++
        AI0c.AI0c.nl_subst nl AI0c.AI0c.cap_room_text ++
        mid ++ AI0c.AI0c.nl_subst nl AI0c.AI0c.cap_room_suffix))
  := fun e => eq_refl.
Definition CapErrO_eq : forall e : option AI0c.AI0c.ErrInfo,
  @AI0c.AI0c.CapErrO e =
  (match e with
   | Some x => AI0c.AI0c.CapErr x
   | None => False
   end)
  := fun e => eq_refl.
Definition Proofs_caperro_none :
         ~ AI0c.AI0c.CapErrO None
  := @AI0c.Proofs.caperro_none.
Definition Proofs_caperr_length :
         forall e : AI0c.AI0c.ErrInfo, AI0c.AI0c.CapErr e -> 39 <= length (AI0c.AI0c.er_msg e)
  := @AI0c.Proofs.caperr_length.
Definition Proofs_caperro_short :
         forall (m : list Z) (ctx : list (list Z)) (l : option Z),
         length m < 39 ->
         ~
         AI0c.AI0c.CapErrO
         (Some
         {| AI0c.AI0c.er_msg := m; AI0c.AI0c.er_context := ctx; AI0c.AI0c.er_line := l |})
  := @AI0c.Proofs.caperro_short.
Definition Sentinels_cap_msg_eq :
  @AI0c.Sentinels.cap_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z] ++
       AI0c.AI0c.cap_text ++
       AI0c.AI0c.cap_main_memory ++
       [61%Z; 53%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 93%Z; 46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_Ocap_eq :
  @AI0c.Sentinels.Ocap =
  ({|
     AI0c.AI0c.ob_pdf := fun st : PS.Values.state => (PS.Values.fp st =? 1)%Z;
     AI0c.AI0c.ob_err :=
       fun st : PS.Values.state =>
       if (PS.Values.hp st =? 0)%Z then None else Some AI0c.Sentinels.cap_msg;
     AI0c.AI0c.ob_files := fun st : PS.Values.state => PS.Values.io_fs (PS.Values.st_io st)
   |})
  := eq_refl.
Definition Sentinels_cap_msg_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.cap_msg
  := @AI0c.Sentinels.cap_msg_caperr.
Definition Sentinels_cap_lpass :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
         AI0c.AI0c.LPass AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg d fs po ->
         (exists fs' : AI0c.AI0c.fsnap, po = AI0c.AI0c.PO 0 true None fs') \/
         (exists fs' : AI0c.AI0c.fsnap,
         po = AI0c.AI0c.PO 1 false (Some AI0c.Sentinels.cap_msg) fs')
  := @AI0c.Sentinels.cap_lpass.
Definition Sentinels_cap_lprotocol :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LProtocol AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg d v
         e ->
         v = AI0c.AI0c.VCompiles /\ e = None \/
         v = AI0c.AI0c.VFails 1 false /\ e = Some AI0c.Sentinels.cap_msg
  := @AI0c.Sentinels.cap_lprotocol.
Definition Sentinels_cap_pair_a :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rhl)),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         AI0c.Split.d1 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rhl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o' /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Sentinels.Rhl
         AI0c.Split.d1 ro o (AI0c.AI0c.VFails 1 false) (Some AI0c.Sentinels.cap_msg) /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Sentinels.Rhl
         AI0c.Split.d1 ro o' AI0c.AI0c.VCompiles None
  := @AI0c.Sentinels.cap_pair_a.
Definition Sentinels_cap_pair_b :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rhl)),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rhl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o' /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Sentinels.Rhl
         AI0c.Split.d0 ro o AI0c.AI0c.VCompiles None /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Sentinels.Rhl
         AI0c.Split.d0 ro o' (AI0c.AI0c.VFails 1 false) (Some AI0c.Sentinels.cap_msg)
  := @AI0c.Sentinels.cap_pair_b.
Definition Sentinels_cap_graded_nocap :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole)
         (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rhl)) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg d ro
         fs ->
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rhl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o ->
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Sentinels.Rhl d ro
         o v e -> ~ AI0c.AI0c.CapErrO e -> v = AI0c.AI0c.VCompiles /\ e = None
  := @AI0c.Sentinels.cap_graded_nocap.
Definition Sentinels_cap_no_split :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg d /\
         ~
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg d
  := @AI0c.Sentinels.cap_no_split.
Definition Sentinels_cap_no_kill :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs d /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs d
  := @AI0c.Sentinels.cap_no_kill.
Definition Sentinels_cap_gray :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d1 members \/ In AI0c.Split.d0 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs battery members /\
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs AI0c.Split.d1 /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs AI0c.Split.d1 /\
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs AI0c.Split.d0 /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocap AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs AI0c.Split.d0
  := @AI0c.Sentinels.cap_gray.
(* Version 16, part 2 (review 16, R16S-1 HIGH, R16S-2, R16S-4 MEDIUM/LOW; review 15, R15K-2,
   R15K-3 LOW; brief §1 (b), §6): CapErr's equation reprinted with its free prefix and nl_subst
   (cap_prefix and cap_room_prefix replaced by cap_text and cap_room_text), DecisionSplit's and
   DecisionSplitV's with NoCapOut; at the end po_err, LaterPass, SplitPass, GradedPass and
   NoCapOut pinned, Proofs.v's NoCapOut lemmas, Sentinels.v §O (b) (the two-pass cap toy), §O (c)
   (the measured message lines), §P (a) (each kept item) and §P (b) (two calls in one pass); by
   ~/.cache/lp-ai0c/v16/coq/gen2/ (spec_changed.txt, spec_new.txt, splice.py). *)
Definition cap_text_eq :
  @AI0c.AI0c.cap_text =
  ([84%Z; 101%Z; 88%Z; 32%Z; 99%Z; 97%Z; 112%Z; 97%Z; 99%Z; 105%Z; 116%Z; 121%Z;
    32%Z; 101%Z; 120%Z; 99%Z; 101%Z; 101%Z; 100%Z; 101%Z; 100%Z; 44%Z; 32%Z;
    115%Z; 111%Z; 114%Z; 114%Z; 121%Z; 32%Z; 91%Z])
  := eq_refl.
Definition cap_room_text_eq :
  @AI0c.AI0c.cap_room_text =
  ([70%Z; 111%Z; 110%Z; 116%Z; 32%Z])
  := eq_refl.
Definition nl_subst_eq : forall (nl : option Z) (m : list Z),
  @AI0c.AI0c.nl_subst nl m =
  (match nl with
   | Some c => map (fun b : Z => if (b =? c)%Z then 10%Z else b) m
   | None => m
   end)
  := fun nl m => eq_refl.
Definition po_err_eq : forall (St : Type) (po : AI0c.AI0c.PassOut St),
  @AI0c.AI0c.po_err St po =
  (match po with
   | AI0c.AI0c.PO _wc1 _wc2 err _wc3 => err
   end)
  := fun St po => eq_refl.
Definition SplitPass_eq : forall (O : AI0c.AI0c.Observation) (R : AI0c.AI0c.Resumable)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)) (po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap),
  @AI0c.AI0c.SplitPass O R o po =
  (match o with
   | AI0c.AI0c.DRet c' =>
       exists (rc : Z) (st : PS.Values.state),
         AI0c.AI0c.HaltsBefore R (fun _wc1 : AI0c.AI0c.conf R => False)
           (fun _wc2 : AI0c.AI0c.conf R => True) c' rc st /\
         po =
         AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)
   | AI0c.AI0c.DHalt rc st =>
       po = AI0c.AI0c.PO rc (AI0c.AI0c.ob_pdf O st) (AI0c.AI0c.ob_err O st) (AI0c.AI0c.ob_files O st)
   end)
  := fun O R o po => eq_refl.
Definition NoCapOut_eq : forall (O : AI0c.AI0c.Observation) (R : AI0c.AI0c.Resumable)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)),
  @AI0c.AI0c.NoCapOut O R o =
  (forall po : AI0c.AI0c.PassOut AI0c.AI0c.fsnap,
   AI0c.AI0c.SplitPass O R o po -> ~ AI0c.AI0c.CapErrO (AI0c.AI0c.po_err po))
  := fun O R o => eq_refl.
Definition Proofs_nl_subst_length :
         forall (nl : option Z) (m : list Z),
         length (AI0c.AI0c.nl_subst nl m) = length m
  := @AI0c.Proofs.nl_subst_length.
Definition Proofs_nocap_of_obs :
         forall (O : AI0c.AI0c.Observation) (R : AI0c.AI0c.Resumable),
         (forall st : PS.Values.state, ~ AI0c.AI0c.CapErrO (AI0c.AI0c.ob_err O st)) ->
         forall o : AI0c.AI0c.DOut (AI0c.AI0c.conf R), AI0c.AI0c.NoCapOut O R o
  := @AI0c.Proofs.nocap_of_obs.
Definition Sentinels_oh_nocap :
         forall st : PS.Values.state, ~ AI0c.AI0c.CapErrO (AI0c.AI0c.ob_err AI0c.Sentinels.Oh st)
  := @AI0c.Sentinels.oh_nocap.
Definition Sentinels_fsA_eq :
  @AI0c.Sentinels.fsA =
  ([([1%Z], [])])
  := eq_refl.
Definition Sentinels_fsB_eq :
  @AI0c.Sentinels.fsB =
  ([([2%Z], [])])
  := eq_refl.
Definition Sentinels_c2_tag_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.c2_tag x =
  (match PS.Values.io_fs x with
   | [] => 0%Z
   | ([], _wc1) :: _wc2 => 0%Z
   | (n :: _wc3, _wc4) :: _wc5 => n
   end)
  := fun x => eq_refl.
Definition Sentinels_c2_own_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.c2_own x =
  (if (AI0c.Sentinels.c2_tag x =? 0)%Z then None else Some true)
  := fun x => eq_refl.
Definition Sentinels_c2_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.c2_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false AI0c.Sentinels.fsA x))
  := fun x => eq_refl.
Definition Sentinels_c2_cont_eq : forall (_wc1 : bool) (x : PS.Values.io),
  @AI0c.Sentinels.c2_cont _wc1 x =
  (Some
     (if (AI0c.Sentinels.c2_tag x =? 1)%Z
      then (1%Z, AI0c.Sentinels.hst 2 false AI0c.Sentinels.fsA x)
      else (0%Z, AI0c.Sentinels.hst 0 true AI0c.Sentinels.fsB x)))
  := fun _wc1 x => eq_refl.
Definition Sentinels_c2_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.c2_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_c2_ret_eq : forall (_wc1 : PS.Values.io) (b : bool),
  @AI0c.Sentinels.c2_ret _wc1 b =
  (b = true)
  := fun _wc1 b => eq_refl.
Definition Sentinels_c2_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.c2_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_Rc2_eq :
  @AI0c.Sentinels.Rc2 =
  (AI0c.Sentinels.Rc AI0c.Sentinels.c2_own AI0c.Sentinels.c2_hout AI0c.Sentinels.c2_cont
     AI0c.Sentinels.c2_pout AI0c.Sentinels.c2_ret AI0c.Sentinels.c2_halt)
  := eq_refl.
Definition Sentinels_Ec2_eq :
  @AI0c.Sentinels.Ec2 =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.c2_own AI0c.Sentinels.c2_hout AI0c.Sentinels.c2_cont
        AI0c.Sentinels.c2_pout))
  := eq_refl.
Definition Sentinels_err2_eq :
  @AI0c.Sentinels.err2 =
  ({| AI0c.AI0c.er_msg := [2%Z]; AI0c.AI0c.er_context := []; AI0c.AI0c.er_line := None |})
  := eq_refl.
Definition Sentinels_Ocap2_eq :
  @AI0c.Sentinels.Ocap2 =
  ({|
     AI0c.AI0c.ob_pdf := fun st : PS.Values.state => (PS.Values.fp st =? 1)%Z;
     AI0c.AI0c.ob_err :=
       fun st : PS.Values.state =>
       if (PS.Values.hp st =? 0)%Z
       then None
       else
        if (PS.Values.hp st =? 1)%Z
        then Some AI0c.Sentinels.cap_msg
        else
         Some
           {|
             AI0c.AI0c.er_msg := [PS.Values.hp st];
             AI0c.AI0c.er_context := [];
             AI0c.AI0c.er_line := None
           |};
     AI0c.AI0c.ob_files := fun st : PS.Values.state => PS.Values.io_fs (PS.Values.st_io st)
   |})
  := eq_refl.
Definition Sentinels_cap2_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rc2 (AI0c.AI0c.start AI0c.Sentinels.Rc2 AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.cap2_reach_c2.
Definition Sentinels_cap2_cout :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rc2)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rc2)),
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rc2 lg c o ->
         o =
         AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |} \/
         o = AI0c.AI0c.DHalt 1 (AI0c.Sentinels.hst 1 false AI0c.Sentinels.fsA (AI0c.Split.sc_io c))
  := @AI0c.Sentinels.cap2_cout.
Definition Sentinels_cap2_own_cap :
         forall x : PS.Values.io,
         ~
         AI0c.AI0c.NoCapOut AI0c.Sentinels.Ocap2 AI0c.Sentinels.Rc2
         (AI0c.AI0c.DHalt 1 (AI0c.Sentinels.hst 1 false AI0c.Sentinels.fsA x))
  := @AI0c.Sentinels.cap2_own_cap.
Definition Sentinels_cap2_pair :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rc2)
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rc2)),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rc2 lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rc2 lg
         (AI0c.AI0c.start AI0c.Sentinels.Rc2 (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rc2 lg c o /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rc2 lg c o' /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ec2 AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Sentinels.Rc2
         AI0c.Split.d0 ro o (AI0c.AI0c.VFails 1 false) (Some AI0c.Sentinels.err2) /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ec2 AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Sentinels.Rc2
         AI0c.Split.d0 ro o' AI0c.AI0c.VCompiles None /\
         ~ AI0c.AI0c.CapErrO (Some AI0c.Sentinels.err2) /\
         ~ AI0c.AI0c.CapErrO None /\
         o = AI0c.AI0c.DHalt 1 (AI0c.Sentinels.hst 1 false AI0c.Sentinels.fsA AI0c.Split.x0)
  := @AI0c.Sentinels.cap2_pair.
Definition Sentinels_cap2_no_split :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ec2 AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rc2 lg d /\
         ~
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ec2 AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rc2 lg d
  := @AI0c.Sentinels.cap2_no_split.
Definition Sentinels_cap2_no_kill :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rc2 -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rc2 -> AI0c.AI0c.conf AI0c.Sentinels.Rc2 -> Prop)
         (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ec2 AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rc2 lg Inv same_obs d /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ec2 AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy
         AI0c.Split.Lsplit AI0c.Sentinels.Rc2 lg Inv same_obs d
  := @AI0c.Sentinels.cap2_no_kill.
Definition Sentinels_cap_nl_msg_eq :
  @AI0c.Sentinels.cap_nl_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 84%Z; 101%Z; 88%Z; 32%Z; 99%Z; 97%Z; 112%Z; 97%Z; 99%Z; 105%Z;
        116%Z; 121%Z; 32%Z; 101%Z; 120%Z; 99%Z; 101%Z; 101%Z; 100%Z; 101%Z; 100%Z;
        44%Z; 32%Z; 115%Z; 111%Z; 114%Z; 114%Z; 121%Z; 32%Z; 91%Z; 109%Z; 97%Z;
        105%Z; 110%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z; 32%Z; 115%Z;
        105%Z; 122%Z; 101%Z; 10%Z; 53%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 93%Z;
        46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_cap_nle_msg_eq :
  @AI0c.Sentinels.cap_nle_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 84%Z; 10%Z; 88%Z; 32%Z; 99%Z; 97%Z; 112%Z; 97%Z; 99%Z; 105%Z;
        116%Z; 121%Z; 32%Z; 10%Z; 120%Z; 99%Z; 10%Z; 10%Z; 100%Z; 10%Z; 100%Z;
        44%Z; 32%Z; 115%Z; 111%Z; 114%Z; 114%Z; 121%Z; 32%Z; 91%Z; 109%Z; 97%Z;
        105%Z; 110%Z; 32%Z; 109%Z; 10%Z; 109%Z; 111%Z; 114%Z; 121%Z; 32%Z; 115%Z;
        105%Z; 122%Z; 10%Z; 61%Z; 53%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 93%Z;
        46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_cap_fle_msg_eq :
  @AI0c.Sentinels.cap_fle_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [46%Z; 47%Z; 109%Z; 101%Z; 109%Z; 46%Z; 116%Z; 101%Z; 120%Z; 58%Z; 53%Z;
        58%Z; 32%Z; 84%Z; 101%Z; 88%Z; 32%Z; 99%Z; 97%Z; 112%Z; 97%Z; 99%Z; 105%Z;
        116%Z; 121%Z; 32%Z; 101%Z; 120%Z; 99%Z; 101%Z; 101%Z; 100%Z; 101%Z; 100%Z;
        44%Z; 32%Z; 115%Z; 111%Z; 114%Z; 114%Z; 121%Z; 32%Z; 91%Z; 109%Z; 97%Z;
        105%Z; 110%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z; 32%Z; 115%Z;
        105%Z; 122%Z; 101%Z; 61%Z; 53%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 93%Z;
        46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_cap_nl_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.cap_nl_msg
  := @AI0c.Sentinels.cap_nl_caperr.
Definition Sentinels_cap_nle_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.cap_nle_msg
  := @AI0c.Sentinels.cap_nle_caperr.
Definition Sentinels_cap_fle_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.cap_fle_msg
  := @AI0c.Sentinels.cap_fle_caperr.
Definition Sentinels_Rkx_eq : forall (dsp : AI0c.Split.SC -> option (option (Z * Z * Z)))
         (lvx : AI0c.Split.SC -> option AI0c.AI0c.LevelEvent)
         (pbx : AI0c.Split.SC -> option bool),
  @AI0c.Sentinels.Rkx dsp lvx pbx =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step :=
       AI0c.Sentinels.ct_step AI0c.Sentinels.kc_own AI0c.Sentinels.kc_hout AI0c.Sentinels.kc_cont
         AI0c.Sentinels.kc_pout;
     AI0c.AI0c.dispatch := dsp;
     AI0c.AI0c.lev := lvx;
     AI0c.AI0c.scan := fun _wc1 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := pbx;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DLine
       | S (S (S (S _wc2))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | S (S (S _wc3)) => None
       end;
     AI0c.AI0c.dout := AI0c.Sentinels.ct_dout AI0c.Sentinels.kc_ret AI0c.Sentinels.kc_halt;
     AI0c.AI0c.dstuck := fun (_wc4 : AI0c.AI0c.Legality) (_wc5 : AI0c.Split.SC) => False
   |})
  := fun dsp lvx pbx => eq_refl.
Definition Sentinels_kx_no_doutD :
         forall (Lx : AI0c.AI0c.Layout)
         (dsp : AI0c.Split.SC -> option (option (Z * Z * Z)))
         (lvx : AI0c.Split.SC -> option AI0c.AI0c.LevelEvent)
         (pbx : AI0c.Split.SC -> option bool),
         (forall (b b' : bool) (l co : Z) (x : PS.Values.io),
         ~
         AI0c.AI0c.KeepsCall Lx (AI0c.Sentinels.Rkx dsp lvx pbx)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b';
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}) ->
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf (AI0c.Sentinels.Rkx dsp lvx pbx))
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf (AI0c.Sentinels.Rkx dsp lvx pbx))),
         ~ AI0c.AI0c.doutD Lx (AI0c.Sentinels.Rkx dsp lvx pbx) lg c o
  := @AI0c.Sentinels.kx_no_doutD.
Definition Sentinels_kx_cout :
         forall (Lx : AI0c.AI0c.Layout)
         (dsp : AI0c.Split.SC -> option (option (Z * Z * Z)))
         (lvx : AI0c.Split.SC -> option AI0c.AI0c.LevelEvent)
         (pbx : AI0c.Split.SC -> option bool),
         (forall (b b' : bool) (l co : Z) (x : PS.Values.io),
         ~
         AI0c.AI0c.KeepsCall Lx (AI0c.Sentinels.Rkx dsp lvx pbx)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b';
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}) ->
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf (AI0c.Sentinels.Rkx dsp lvx pbx))
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf (AI0c.Sentinels.Rkx dsp lvx pbx))),
         AI0c.AI0c.COut Lx (AI0c.Sentinels.Rkx dsp lvx pbx) lg c o ->
         o =
         AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
  := @AI0c.Sentinels.kx_cout.
Definition Sentinels_kx_no_split :
         forall (Lx : AI0c.AI0c.Layout)
         (dsp : AI0c.Split.SC -> option (option (Z * Z * Z)))
         (lvx : AI0c.Split.SC -> option AI0c.AI0c.LevelEvent)
         (pbx : AI0c.Split.SC -> option bool),
         (forall (b b' : bool) (l co : Z) (x : PS.Values.io),
         ~
         AI0c.AI0c.KeepsCall Lx (AI0c.Sentinels.Rkx dsp lvx pbx)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b';
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}) ->
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy Lx
         (AI0c.Sentinels.Rkx dsp lvx pbx) lg AI0c.Split.d0
  := @AI0c.Sentinels.kx_no_split.
Definition Sentinels_kx_reach_c2 :
         forall (dsp : AI0c.Split.SC -> option (option (Z * Z * Z)))
         (lvx : AI0c.Split.SC -> option AI0c.AI0c.LevelEvent)
         (pbx : AI0c.Split.SC -> option bool),
         AI0c.AI0c.Reach (AI0c.Sentinels.Rkx dsp lvx pbx)
         (AI0c.AI0c.start (AI0c.Sentinels.Rkx dsp lvx pbx) AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.kx_reach_c2.
Definition Sentinels_kx_split_without_keeps :
         forall (Lx : AI0c.AI0c.Layout)
         (dsp : AI0c.Split.SC -> option (option (Z * Z * Z)))
         (lvx : AI0c.Split.SC -> option AI0c.AI0c.LevelEvent)
         (pbx : AI0c.Split.SC -> option bool),
         (forall (b b' : bool) (l co : Z) (x : PS.Values.io),
         ~
         AI0c.AI0c.KeepsCall Lx (AI0c.Sentinels.Rkx dsp lvx pbx)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b';
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}) ->
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx dsp lvx pbx))
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf (AI0c.Sentinels.Rkx dsp lvx pbx))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy Lx (AI0c.Sentinels.Rkx dsp lvx pbx) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach Lx (AI0c.Sentinels.Rkx dsp lvx pbx) lg
         (AI0c.AI0c.start (AI0c.Sentinels.Rkx dsp lvx pbx)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx dsp lvx pbx) c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx dsp lvx pbx) lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall (AI0c.Sentinels.Rkx dsp lvx pbx) c = Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret (AI0c.Sentinels.Rkx dsp lvx pbx) c' = Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall c' : AI0c.AI0c.conf (AI0c.Sentinels.Rkx dsp lvx pbx),
         o' = AI0c.AI0c.DRet c' ->
         ~ AI0c.AI0c.KeepsCall Lx (AI0c.Sentinels.Rkx dsp lvx pbx) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx dsp lvx pbx) AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx dsp lvx pbx) AI0c.Split.d0 ro o' v' e' /\
         ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.kx_split_without_keeps.
Definition Sentinels_kd0_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.kd0 c =
  (match AI0c.Split.sc_pc c with
   | 0 => None
   | 1 => Some None
   | S (S _wc1) => None
   end)
  := fun c => eq_refl.
Definition Sentinels_kv0_eq : forall _wc1 : AI0c.Split.SC,
  @AI0c.Sentinels.kv0 _wc1 =
  (None)
  := fun _wc1 => eq_refl.
Definition Sentinels_kp0_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.kp0 c =
  (match AI0c.Split.sc_pc c with
   | 0 => None
   | 1 => None
   | 2 => None
   | 3 => None
   | 4 => Some true
   | S (S (S (S (S _wc1)))) => None
   end)
  := fun c => eq_refl.
Definition Sentinels_Lks_eq :
  @AI0c.Sentinels.Lks =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some
         (if (PS.Values.fsp st =? 3)%Z
          then [AI0c.AI0c.LvTerminal]
          else [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal]);
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history := fun _wc8 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_Lke_eq :
  @AI0c.Sentinels.Lke =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun st : PS.Values.state => Some (PS.Values.fsp st);
     AI0c.AI0c.l_history := fun _wc7 : PS.Values.state => Some 0%Z;
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_Lkh_eq :
  @AI0c.Sentinels.Lkh =
  ({|
     AI0c.AI0c.l_stack :=
       fun st : PS.Values.state =>
       Some [AI0c.AI0c.LvFile 0 (PS.Values.hp st) (PS.Values.fp st) 0; AI0c.AI0c.LvTerminal];
     AI0c.AI0c.l_tok := fun (_wc1 : PS.Values.state) (_wc2 : Z) => None;
     AI0c.AI0c.l_toklist := fun (_wc3 : PS.Values.state) (_wc4 : Z) => None;
     AI0c.AI0c.l_cat := fun (_wc5 : PS.Values.state) (_wc6 : Z) => None;
     AI0c.AI0c.l_endlinechar := fun _wc7 : PS.Values.state => None;
     AI0c.AI0c.l_history :=
       fun st : PS.Values.state => Some (if (PS.Values.fsp st =? 3)%Z then 2%Z else 0%Z);
     AI0c.AI0c.l_caps := []
   |})
  := eq_refl.
Definition Sentinels_kd1_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.kd1 c =
  (match AI0c.Split.sc_pc c with
   | 0 => None
   | 1 => Some None
   | 2 => None
   | 3 => Some None
   | S (S (S (S _wc1))) => None
   end)
  := fun c => eq_refl.
Definition Sentinels_kv1_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.kv1 c =
  (match AI0c.Split.sc_pc c with
   | 0 => None
   | 1 => None
   | 2 => None
   | 3 => Some (AI0c.AI0c.EvPush AI0c.AI0c.LvTerminal 0)
   | S (S (S (S _wc1))) => None
   end)
  := fun c => eq_refl.
Definition Sentinels_kp1_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.kp1 c =
  (match AI0c.Split.sc_pc c with
   | 0 => None
   | 1 => None
   | 2 => None
   | 3 => Some false
   | 4 => Some true
   | S (S (S (S (S _wc1)))) => None
   end)
  := fun c => eq_refl.
Definition Sentinels_ks_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lks
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg AI0c.Split.d0
  := @AI0c.Sentinels.ks_no_split.
Definition Sentinels_ks_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0
         AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))
         (o
         o' : AI0c.AI0c.DOut
         (AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lks
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Sentinels.Lks
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         (AI0c.AI0c.start
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c =
         Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c' =
         Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall
         c' : AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0),
         o' = AI0c.AI0c.DRet c' ->
         ~
         AI0c.AI0c.KeepsCall AI0c.Sentinels.Lks
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.ks_split_without_keeps.
Definition Sentinels_ke_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lke
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg AI0c.Split.d0
  := @AI0c.Sentinels.ke_no_split.
Definition Sentinels_ke_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0
         AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))
         (o
         o' : AI0c.AI0c.DOut
         (AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lke
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Sentinels.Lke
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         (AI0c.AI0c.start
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c =
         Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c' =
         Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall
         c' : AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0),
         o' = AI0c.AI0c.DRet c' ->
         ~
         AI0c.AI0c.KeepsCall AI0c.Sentinels.Lke
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.ke_split_without_keeps.
Definition Sentinels_kh_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lkh
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg AI0c.Split.d0
  := @AI0c.Sentinels.kh_no_split.
Definition Sentinels_kh_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0
         AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))
         (o
         o' : AI0c.AI0c.DOut
         (AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Lkh
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Sentinels.Lkh
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         (AI0c.AI0c.start
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c =
         Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c' =
         Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall
         c' : AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0),
         o' = AI0c.AI0c.DRet c' ->
         ~
         AI0c.AI0c.KeepsCall AI0c.Sentinels.Lkh
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.kh_split_without_keeps.
Definition Sentinels_kd_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg AI0c.Split.d0
  := @AI0c.Sentinels.kd_no_split.
Definition Sentinels_kd_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1
         AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))
         (o
         o' : AI0c.AI0c.DOut
         (AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) lg
         (AI0c.AI0c.start
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c =
         Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c' =
         Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall
         c' : AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0),
         o' = AI0c.AI0c.DRet c' ->
         ~
         AI0c.AI0c.KeepsCall AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd1 AI0c.Sentinels.kv0 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.kd_split_without_keeps.
Definition Sentinels_kv_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0) lg AI0c.Split.d0
  := @AI0c.Sentinels.kv_no_split.
Definition Sentinels_kv_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0
         AI0c.Sentinels.kv1 AI0c.Sentinels.kp0))
         (o
         o' : AI0c.AI0c.DOut
         (AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0) lg
         (AI0c.AI0c.start
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0)
         c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0)
         lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0) c =
         Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0) c' =
         Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall
         c' : AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0),
         o' = AI0c.AI0c.DRet c' ->
         ~
         AI0c.AI0c.KeepsCall AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv1 AI0c.Sentinels.kp0)
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.kv_split_without_keeps.
Definition Sentinels_kp_no_split :
         forall lg : AI0c.AI0c.Legality,
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1) lg AI0c.Split.d0
  := @AI0c.Sentinels.kp_no_split.
Definition Sentinels_kp_split_without_keeps :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c :
         AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0
         AI0c.Sentinels.kv0 AI0c.Sentinels.kp1))
         (o
         o' : AI0c.AI0c.DOut
         (AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1))),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1) lg
         AI0c.Split.d0 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1) lg
         (AI0c.AI0c.start
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d0 fs)) c /\
         AI0c.AI0c.OwnOut (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1)
         c o /\
         (AI0c.AI0c.dout (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1)
         lg c o' /\
         (exists k : AI0c.AI0c.DKind,
         AI0c.AI0c.dcall
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1) c =
         Some k /\
         match o' with
         | AI0c.AI0c.DRet c' =>
         AI0c.AI0c.dret
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1) c' =
         Some k
         | AI0c.AI0c.DHalt _wc1 _wc2 => True
         end)) /\
         (forall
         c' : AI0c.AI0c.conf
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1),
         o' = AI0c.AI0c.DRet c' ->
         ~
         AI0c.AI0c.KeepsCall AI0c.Split.Lsplit
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1) c c') /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1)
         AI0c.Split.d0 ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy
         (AI0c.Sentinels.Rkx AI0c.Sentinels.kd0 AI0c.Sentinels.kv0 AI0c.Sentinels.kp1)
         AI0c.Split.d0 ro o' v' e' /\ ~ (v = v' /\ e = e'))
  := @AI0c.Sentinels.kp_split_without_keeps.
Definition Sentinels_tc_step_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.tc_step c =
  (let l := AI0c.Split.sc_line c in
   let co := AI0c.Split.sc_col c in
   let x := AI0c.Split.sc_io c in
   match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin x));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin x));
           AI0c.Split.sc_io := x
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := l;
           AI0c.Split.sc_col := co;
           AI0c.Split.sc_io := x
         |}
   | 2 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 3;
           AI0c.Split.sc_bit := true;
           AI0c.Split.sc_line := l;
           AI0c.Split.sc_col := co;
           AI0c.Split.sc_io := x
         |}
   | 3 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := if AI0c.Split.sc_bit c then 4 else 6;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := l;
           AI0c.Split.sc_col := co;
           AI0c.Split.sc_io := x
         |}
   | 4 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 5;
           AI0c.Split.sc_bit := true;
           AI0c.Split.sc_line := l;
           AI0c.Split.sc_col := co;
           AI0c.Split.sc_io := x
         |}
   | 5 => AI0c.AI0c.SHalted 0 (AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x)
   | 6 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 7;
           AI0c.Split.sc_bit := true;
           AI0c.Split.sc_line := l;
           AI0c.Split.sc_col := co;
           AI0c.Split.sc_io := x
         |}
   | 7 =>
       if AI0c.Split.sc_bit c
       then AI0c.AI0c.SHalted 0 (AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x)
       else AI0c.AI0c.SHalted 1 (AI0c.Sentinels.hst 1 false (PS.Values.io_fs x) x)
   | S (S (S (S (S (S (S (S _wc1))))))) =>
       AI0c.AI0c.SStuck PS.Values.StFuel (AI0c.Split.halt_st x)
   end)
  := fun c => eq_refl.
Definition Sentinels_tc_dout_eq : forall (_wc1 : AI0c.AI0c.Legality) (c : AI0c.Split.SC)
         (o : AI0c.AI0c.DOut AI0c.Split.SC),
  @AI0c.Sentinels.tc_dout _wc1 c o =
  (match o with
   | AI0c.AI0c.DRet c' =>
       (AI0c.Split.sc_pc c = 2 /\ AI0c.Split.sc_pc c' = 3 \/
        AI0c.Split.sc_pc c = 4 /\ AI0c.Split.sc_pc c' = 5 /\ AI0c.Split.sc_bit c' = true \/
        AI0c.Split.sc_pc c = 6 /\ AI0c.Split.sc_pc c' = 7) /\
       AI0c.Split.sc_line c' = AI0c.Split.sc_line c /\
       AI0c.Split.sc_col c' = AI0c.Split.sc_col c /\ AI0c.Split.sc_io c' = AI0c.Split.sc_io c
   | AI0c.AI0c.DHalt _wc1 _wc2 => False
   end)
  := fun _wc1 c o => eq_refl.
Definition Sentinels_Rtc_eq :
  @AI0c.Sentinels.Rtc =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.tc_step;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DLine
       | 4 => None
       | 5 => Some AI0c.AI0c.DLine
       | 6 => None
       | 7 => Some AI0c.AI0c.DLine
       | S (S (S (S (S (S (S (S _wc5))))))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | 3 => None
       | 4 => Some AI0c.AI0c.DLine
       | 5 => None
       | 6 => Some AI0c.AI0c.DLine
       | S (S (S (S (S (S (S _wc6)))))) => None
       end;
     AI0c.AI0c.dout := AI0c.Sentinels.tc_dout;
     AI0c.AI0c.dstuck := fun (_wc7 : AI0c.AI0c.Legality) (_wc8 : AI0c.Split.SC) => False
   |})
  := eq_refl.
Definition Sentinels_tc_cout_ret :
         forall (lg : AI0c.AI0c.Legality) (c0 c : AI0c.AI0c.conf AI0c.Sentinels.Rtc),
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg c0 (AI0c.AI0c.DRet c) ->
         AI0c.Split.sc_pc c = S (AI0c.Split.sc_pc c0) /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c0 /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c0 /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c0
  := @AI0c.Sentinels.tc_cout_ret.
Definition Sentinels_tc_cout_halt :
         forall (lg : AI0c.AI0c.Legality) (c0 : AI0c.AI0c.conf AI0c.Sentinels.Rtc)
         (rc : Z) (st : PS.Values.state),
         ~ AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg c0 (AI0c.AI0c.DHalt rc st)
  := @AI0c.Sentinels.tc_cout_halt.
Definition Sentinels_tc_own_first :
         forall c' : AI0c.AI0c.conf AI0c.Sentinels.Rtc,
         AI0c.AI0c.OwnOut AI0c.Sentinels.Rtc
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |} (AI0c.AI0c.DRet c') ->
         c' =
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.tc_own_first.
Definition Sentinels_tc_twin_same_pc :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rtc),
         AI0c.AI0c.twin AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg c c' ->
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c'
  := @AI0c.Sentinels.tc_twin_same_pc.
Definition Sentinels_tc_adm_same_pc :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rtc -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rtc -> AI0c.AI0c.conf AI0c.Sentinels.Rtc -> Prop),
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg Inv same_obs ->
         forall c c' : AI0c.AI0c.conf AI0c.Sentinels.Rtc,
         Inv c -> Inv c' -> same_obs c c' -> AI0c.Split.sc_pc c = AI0c.Split.sc_pc c'
  := @AI0c.Sentinels.tc_adm_same_pc.
Definition Sentinels_TCo_eq : forall (x : PS.Values.io) (c : AI0c.Split.SC),
  @AI0c.Sentinels.TCo x c =
  (AI0c.Split.sc_io c = x /\
   match AI0c.Split.sc_pc c with
   | 0 =>
       c =
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |}
   | 1 => AI0c.Split.sc_bit c = false
   | 2 => AI0c.Split.sc_bit c = false
   | 3 => AI0c.Split.sc_bit c = true
   | 4 => AI0c.Split.sc_bit c = false
   | 5 => AI0c.Split.sc_bit c = true
   | S (S (S (S (S (S _wc1))))) => False
   end)
  := fun x c => eq_refl.
Definition Sentinels_tc_reach_own :
         forall (x : PS.Values.io) (c : AI0c.AI0c.conf AI0c.Sentinels.Rtc),
         AI0c.AI0c.Reach AI0c.Sentinels.Rtc (AI0c.AI0c.start AI0c.Sentinels.Rtc x) c ->
         AI0c.Sentinels.TCo x c
  := @AI0c.Sentinels.tc_reach_own.
Definition Sentinels_tc_halt_own :
         forall (x : PS.Values.io) (b : bool) (l co rc : Z)
         (st : PS.Values.state) (pc : nat),
         pc = 3 \/ pc = 5 /\ b = true ->
         AI0c.AI0c.HaltsBefore AI0c.Sentinels.Rtc
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rtc => False)
         (fun _wc2 : AI0c.AI0c.conf AI0c.Sentinels.Rtc => True)
         {|
         AI0c.Split.sc_pc := pc;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |} rc st -> rc = 0%Z /\ st = AI0c.Sentinels.hst 0 true (PS.Values.io_fs x) x
  := @AI0c.Sentinels.tc_halt_own.
Definition Sentinels_tc_no_split_reach :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         (exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rtc)
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rtc)),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg d ro
         fs /\
         AI0c.AI0c.Reach AI0c.Sentinels.Rtc
         (AI0c.AI0c.start AI0c.Sentinels.Rtc (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg c o /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rtc lg c o' /\
         (exists
         (v : AI0c.AI0c.Verdict) (e : option AI0c.AI0c.ErrInfo)
         (v' : AI0c.AI0c.Verdict) (e' : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Rtc d
         ro o v e /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.Rtc d
         ro o' v' e' /\ ~ (v = v' /\ e = e')))
  := @AI0c.Sentinels.tc_no_split_reach.
Definition Sentinels_tc_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rtc (AI0c.AI0c.start AI0c.Sentinels.Rtc AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.tc_reach_c2.
Definition Sentinels_tc_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rtc lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ekc AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rtc lg AI0c.Split.d0
  := @AI0c.Sentinels.tc_split.
(* Version 16, part 3 (brief §9, CapErr widened to every overflow): Sentinels.v §O (d), a split
   whose failing outcome is the save stack's overflow (save_msg, Osave, prefixb, infixb and their
   lemmas, save_not_caperr, osave_nocap, save_split); by ~/.cache/lp-ai0c/v16/p3/gen/ (spec_new.txt,
   append.py). *)
Definition Sentinels_save_msg_eq :
  @AI0c.Sentinels.save_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z] ++
       AI0c.AI0c.cap_text ++
       [115%Z; 97%Z; 118%Z; 101%Z; 32%Z; 115%Z; 105%Z; 122%Z; 101%Z] ++
       [61%Z; 56%Z; 48%Z; 48%Z; 48%Z; 48%Z; 93%Z; 46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_Osave_eq :
  @AI0c.Sentinels.Osave =
  ({|
     AI0c.AI0c.ob_pdf := fun st : PS.Values.state => (PS.Values.fp st =? 1)%Z;
     AI0c.AI0c.ob_err :=
       fun st : PS.Values.state =>
       if (PS.Values.hp st =? 0)%Z then None else Some AI0c.Sentinels.save_msg;
     AI0c.AI0c.ob_files := fun st : PS.Values.state => PS.Values.io_fs (PS.Values.st_io st)
   |})
  := eq_refl.
Definition Sentinels_prefixb_eq :
  @AI0c.Sentinels.prefixb =
  (fix prefixb (x m : list Z) {struct x} : bool :=
     match x with
     | [] => true
     | a :: x' =>
         match m with
         | [] => false
         | b :: m' => ((a =? b)%Z && prefixb x' m')%bool
         end
     end)
  := eq_refl.
Definition Sentinels_infixb_eq :
  @AI0c.Sentinels.infixb =
  (fix infixb (x m : list Z) {struct m} : bool :=
     (AI0c.Sentinels.prefixb x m
      || match m with
         | [] => false
         | _wc1 :: m' => infixb x m'
         end)%bool)
  := eq_refl.
Definition Sentinels_prefixb_app :
         forall x r : list Z, AI0c.Sentinels.prefixb x (x ++ r) = true
  := @AI0c.Sentinels.prefixb_app.
Definition Sentinels_infixb_unfold :
         forall x m : list Z,
         AI0c.Sentinels.infixb x m =
         (AI0c.Sentinels.prefixb x m
         || match m with
         | [] => false
         | _wc1 :: m' => AI0c.Sentinels.infixb x m'
         end)%bool
  := @AI0c.Sentinels.infixb_unfold.
Definition Sentinels_infixb_app :
         forall pre x r : list Z, AI0c.Sentinels.infixb x (pre ++ x ++ r) = true
  := @AI0c.Sentinels.infixb_app.
Definition Sentinels_nl_subst_no10 :
         forall (nl : option Z) (p : list Z),
         existsb (Z.eqb 10) (AI0c.AI0c.nl_subst nl p) = false ->
         AI0c.AI0c.nl_subst nl p = p
  := @AI0c.Sentinels.nl_subst_no10.
Definition Sentinels_save_not_caperr :
         ~ AI0c.AI0c.CapErr AI0c.Sentinels.save_msg
  := @AI0c.Sentinels.save_not_caperr.
Definition Sentinels_osave_nocap :
         forall st : PS.Values.state,
         ~ AI0c.AI0c.CapErrO (AI0c.AI0c.ob_err AI0c.Sentinels.Osave st)
  := @AI0c.Sentinels.osave_nocap.
Definition Sentinels_save_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ehl AI0c.Sentinels.Osave AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg AI0c.Split.d1 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ehl AI0c.Sentinels.Osave AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg AI0c.Split.d1
  := @AI0c.Sentinels.save_split.
(* Version 17 (review 16, R16K-1, R16P-1 MEDIUM; brief §1, §2): NoCapOut on the split pass alone
   (NoCapOut's equation reprinted, GradedPass's and LaterPass's bindings and Proofs.v's
   laterpass_pass, looprel_laterpass, loopafter_laterpass and nocap_graded dropped; DecisionSplit's,
   DecisionSplitV's, nocap_of_obs's and cap2_own_cap's reprinted); Resumable's dstuck field
   (Resumable's eliminator, every toy Resumable's equation, LTwinsHalt's and ChosenSub's equations
   reprinted); at the end Proofs.v's nocap_graded_confirm and no_pass_of_dstuck, Sentinels.v §O's
   cap_cout_halt and cap_nocap_cout, §O (e) (review 16's LP.v, a KILL under the split-pass reading),
   §L's ct_dstuck and ct_no_dstuck, and §Q (the dstuck sentinel); by
   ~/.cache/lp-ai0c/v17/coq/gen/ (gen17.py, spec_new.txt, changed_names.txt, splice17.py). *)
Definition Proofs_nocap_graded_confirm :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (R : AI0c.AI0c.Resumable) (d : AI0c.AI0c.Doc)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf R)) (v : AI0c.AI0c.Verdict)
         (e : option AI0c.AI0c.ErrInfo),
         AI0c.AI0c.NoCapOut O R o ->
         AI0c.AI0c.GradedOut E O W R d AI0c.AI0c.RConfirm o v e -> ~ AI0c.AI0c.CapErrO e
  := @AI0c.Proofs.nocap_graded_confirm.
Definition Proofs_no_pass_of_dstuck :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc)
         (d : AI0c.AI0c.Doc) (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf R),
         In d members ->
         AI0c.AI0c.LRunsAs O W L R lg d ro fs ->
         AI0c.AI0c.LReach L R lg (AI0c.AI0c.start R (AI0c.AI0c.pass_io W d fs)) c ->
         AI0c.AI0c.dstuck R lg c ->
         ~ AI0c.AI0c.ai0c_pass_stmt E O W L R lg Inv same_obs battery members
  := @AI0c.Proofs.no_pass_of_dstuck.
Definition Sentinels_cap_cout_halt :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (rc : Z) (st : PS.Values.state),
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c (AI0c.AI0c.DHalt rc st) ->
         st =
         AI0c.Sentinels.hst 1 false (PS.Values.io_fs (AI0c.Split.sc_io c)) (AI0c.Split.sc_io c)
  := @AI0c.Sentinels.cap_cout_halt.
Definition Sentinels_cap_nocap_cout :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rhl)),
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o ->
         AI0c.AI0c.NoCapOut AI0c.Sentinels.Ocap AI0c.Sentinels.Rhl o ->
         o =
         AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
  := @AI0c.Sentinels.cap_nocap_cout.
Definition Sentinels_lp_own_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.lp_own x =
  (if (AI0c.Sentinels.c2_tag x =? 2)%Z then None else Some true)
  := fun x => eq_refl.
Definition Sentinels_lp_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.lp_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false AI0c.Sentinels.fsB x))
  := fun x => eq_refl.
Definition Sentinels_lp_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.lp_cont b x =
  (Some
     (if (AI0c.Sentinels.c2_tag x =? 0)%Z
      then
       if b
       then (0%Z, AI0c.Sentinels.hst 0 true AI0c.Sentinels.fsA x)
       else (0%Z, AI0c.Sentinels.hst 0 true AI0c.Sentinels.fsB x)
      else (0%Z, AI0c.Sentinels.hst 0 true AI0c.Sentinels.fsA x)))
  := fun b x => eq_refl.
Definition Sentinels_lp_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.lp_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_lp_ret_eq : forall (x : PS.Values.io) (_wc1 : bool),
  @AI0c.Sentinels.lp_ret x _wc1 =
  (AI0c.Sentinels.c2_tag x = 0%Z)
  := fun x _wc1 => eq_refl.
Definition Sentinels_lp_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.lp_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_Rlp_eq :
  @AI0c.Sentinels.Rlp =
  (AI0c.Sentinels.Rc AI0c.Sentinels.lp_own AI0c.Sentinels.lp_hout AI0c.Sentinels.lp_cont
     AI0c.Sentinels.lp_pout AI0c.Sentinels.lp_ret AI0c.Sentinels.lp_halt)
  := eq_refl.
Definition Sentinels_Elp_eq :
  @AI0c.Sentinels.Elp =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.lp_own AI0c.Sentinels.lp_hout AI0c.Sentinels.lp_cont
        AI0c.Sentinels.lp_pout))
  := eq_refl.
Definition Sentinels_olpA_eq :
  @AI0c.Sentinels.olpA =
  (AI0c.AI0c.DRet
     {|
       AI0c.Split.sc_pc := 3;
       AI0c.Split.sc_bit := true;
       AI0c.Split.sc_line := 1;
       AI0c.Split.sc_col := 17;
       AI0c.Split.sc_io := AI0c.Split.x0
     |})
  := eq_refl.
Definition Sentinels_olpB_eq :
  @AI0c.Sentinels.olpB =
  (AI0c.AI0c.DRet
     {|
       AI0c.Split.sc_pc := 3;
       AI0c.Split.sc_bit := false;
       AI0c.Split.sc_line := 1;
       AI0c.Split.sc_col := 17;
       AI0c.Split.sc_io := AI0c.Split.x0
     |})
  := eq_refl.
Definition Sentinels_lp_graded :
         AI0c.AI0c.GradedOut AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Sentinels.Rlp
         AI0c.Split.d0 (AI0c.AI0c.RLoop 0) AI0c.Sentinels.olpA AI0c.AI0c.VCompiles None /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Sentinels.Rlp
         AI0c.Split.d0 (AI0c.AI0c.RLoop 0) AI0c.Sentinels.olpB (AI0c.AI0c.VFails 1 false)
         (Some AI0c.Sentinels.cap_msg)
  := @AI0c.Sentinels.lp_graded.
Definition Sentinels_lp_split_pass_clean :
         forall o : AI0c.AI0c.DOut AI0c.Split.SC,
         o = AI0c.Sentinels.olpA \/ o = AI0c.Sentinels.olpB ->
         AI0c.AI0c.NoCapOut AI0c.Sentinels.Ocap2 AI0c.Sentinels.Rlp o
  := @AI0c.Sentinels.lp_split_pass_clean.
Definition Sentinels_lp_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rlp (AI0c.AI0c.start AI0c.Sentinels.Rlp AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.lp_reach_c2.
Definition Sentinels_lp_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Elp AI0c.Sentinels.Rlp
  := @AI0c.Sentinels.lp_ai7.
Definition Sentinels_lp_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rlp lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rlp lg AI0c.Split.d0
  := @AI0c.Sentinels.lp_split.
Definition Sentinels_lp_tagf_eq : forall fs : AI0c.AI0c.fsnap,
  @AI0c.Sentinels.lp_tagf fs =
  (match fs with
   | [] => 0%Z
   | ([], _wc1) :: _wc2 => 0%Z
   | (n :: _wc3, _wc4) :: _wc5 => n
   end)
  := fun fs => eq_refl.
Definition Sentinels_Klp_eq :
  @AI0c.Sentinels.Klp =
  ({|
     AI0c.AI0c.kA := nat * Z;
     AI0c.AI0c.kF := Z;
     AI0c.AI0c.kWr := nat * option Z;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option bool;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => 0%Z;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : Z) => Some (1, f);
     AI0c.AI0c.k_apply :=
       fun (a : nat * Z) (w : nat * option Z) =>
       (fst w, match snd w with
               | Some t => t
               | None => snd a
               end);
     AI0c.AI0c.k_files := fun a : nat * Z => snd a;
     AI0c.AI0c.k_cut :=
       fun (_wc3 : unit) (a : nat * Z) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post (2, None) (fun _wc4 : nat * Z => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(Some true, AI0c.AI0c.Ends 1 false (Some AI0c.Sentinels.cap_msg) (2, Some 2%Z));
          (Some false, AI0c.AI0c.Post (3, None) (fun _wc5 : nat * Z => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Ends 0 true None (3, Some 1%Z))])];
     AI0c.AI0c.k_key_agrees := fun (_wc6 : nat * Z) (_wc7 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option bool) (a : nat * Z) (_wc8 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => Some (Bool.eqb b (snd a =? 2)%Z)
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc9 : nat * Z) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc10 :: _wc11 => false
       end;
     AI0c.AI0c.k_depth := fun _wc12 : nat * Z => 1;
     AI0c.AI0c.k_open := fun _wc13 : nat * Z => [];
     AI0c.AI0c.k_popped := fun _wc14 : nat * Z => None;
     AI0c.AI0c.k_copies := fun _wc15 : nat * Z => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * Z) (c : AI0c.AI0c.conf AI0c.Sentinels.Rlp) =>
       AI0c.Split.sc_pc c = fst a /\
       AI0c.Sentinels.c2_tag (AI0c.Split.sc_io c) = snd a /\
       (AI0c.Split.sc_pc c = 3 -> AI0c.Split.sc_bit c = true);
     AI0c.AI0c.k_gamma_files :=
       fun (f : Z) (fs : AI0c.AI0c.fsnap) => AI0c.Sentinels.lp_tagf fs = f;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc16 : unit) (_wc17 : AI0c.AI0c.obsloc) (_wc18 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option bool) (c : AI0c.AI0c.conf AI0c.Sentinels.Rlp) (_wc19 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some b => (AI0c.Sentinels.c2_tag (AI0c.Split.sc_io c) =? 2)%Z = b
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc20 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rlp) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc21 : unit) (_wc22 : AI0c.AI0c.Seg nat) (_wc23 _wc24 : AI0c.AI0c.conf AI0c.Sentinels.Rlp) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc25 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rlp) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rlp d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Elp;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc26 : AI0c.AI0c.conf AI0c.Sentinels.Rlp) (_wc27 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_klp_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rlp AI0c.Sentinels.Klp AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.klp_decides.
Definition Sentinels_klp_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rlp AI0c.Sentinels.Klp
  := @AI0c.Sentinels.klp_obligations.
Definition Sentinels_klp_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rlp
         AI0c.Sentinels.Klp
  := @AI0c.Sentinels.klp_design.
Definition Sentinels_klp_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rlp AI0c.Sentinels.Klp
  := @AI0c.Sentinels.klp_pinned.
Definition Sentinels_lp_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rlp lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rlp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rlp lg)) AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Elp AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy
         AI0c.Split.Lsplit AI0c.Sentinels.Rlp lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rlp lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rlp lg)) AI0c.Split.d0
  := @AI0c.Sentinels.lp_kill.
Definition Sentinels_ct_dstuck_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.ct_dstuck c =
  (AI0c.Split.sc_pc c = 2 /\
   (existsb (Z.eqb 83) (PS.Values.io_stdin (AI0c.Split.sc_io c)) = true \/
    existsb (Z.eqb 76) (PS.Values.io_stdin (AI0c.Split.sc_io c)) = true /\
    PS.Values.io_fs (AI0c.Split.sc_io c) <> []))
  := fun c => eq_refl.
Definition Sentinels_ct_no_dstuck :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         existsb (Z.eqb 83) (AI0c.AI0c.d_main d) = false ->
         existsb (Z.eqb 76) (AI0c.AI0c.d_main d) = false ->
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         ~ AI0c.AI0c.dstuck (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c
  := @AI0c.Sentinels.ct_no_dstuck.
Definition Sentinels_ds_eq :
  @AI0c.Sentinels.ds =
  ({|
     AI0c.AI0c.d_files := []; AI0c.AI0c.d_main := [90%Z] ++ AI0c.AI0c.begin_document ++ [83%Z]
   |})
  := eq_refl.
Definition Sentinels_xs_eq :
  @AI0c.Sentinels.xs =
  (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.ds
     (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Sentinels.ds)))
  := eq_refl.
Definition Sentinels_pos_ds :
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main AI0c.Sentinels.ds) = Some (1%Z, 17%Z)
  := @AI0c.Sentinels.pos_ds.
Definition Sentinels_dst_reach :
         AI0c.AI0c.Reach AI0c.Sentinels.Rrg2 (AI0c.AI0c.start AI0c.Sentinels.Rrg2 AI0c.Sentinels.xs)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Sentinels.xs
         |}
  := @AI0c.Sentinels.dst_reach.
Definition Sentinels_dst_at_call :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.dstuck AI0c.Sentinels.Rrg2 lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Sentinels.xs
         |}
  := @AI0c.Sentinels.dst_at_call.
Definition Sentinels_dst_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rrg2 -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rrg2 ->
         AI0c.AI0c.conf AI0c.Sentinels.Rrg2 -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Sentinels.ds members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 lg Inv same_obs battery members
  := @AI0c.Sentinels.dst_no_pass.
Definition Sentinels_krg2_decides_ds :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2 AI0c.Sentinels.ds =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.krg2_decides_ds.
Definition Sentinels_dst_reaches_body :
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2
         AI0c.Sentinels.ds
  := @AI0c.Sentinels.dst_reaches_body.
Definition Sentinels_dst_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)) /\
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg)) AI0c.Sentinels.Krg2 /\
         AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rrg2
         AI0c.Sentinels.Krg2 [] /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2
         AI0c.Sentinels.ds /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2 AI0c.Sentinels.ds fs ->
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rrg2,
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 lg
         (AI0c.AI0c.start AI0c.Sentinels.Rrg2 (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.ds fs)) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rrg2 c) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg2 AI0c.Sentinels.Krg2
         AI0c.Sentinels.ds) = false
  := @AI0c.Sentinels.dst_weak.
(* Version 17, part 2 (review 16, R16C-1 = R16K-2 LOW; review 17's design checks, R17SP-2 LOW; brief
   §4): Sentinels.v §O (c)'s room-error lines (room_msg, room_fle_msg, room_nlo_msg, room_nldot_msg
   and their theorems room_caperr, room_fle_caperr, room_nlo_caperr, room_nldot_caperr: the measured
   read_font_info room error is CapErr's under print_nl's "! ", under file_line_error_style's prefix
   and under a \newlinechar that is a byte of "Font " and of the suffix, or the "." alone), and §O
   (f), a retry pass's overflow, a KILL under the split-pass reading (the toy rty_*, Rrty, Erty,
   orty_A, orty_B, its kernel Krty and the theorems rty_graded, rty_split_pass_clean, rty_reach_c2,
   rty_ai7, rty_split, krty_decides, krty_obligations, krty_design, krty_pinned, rty_kill); by
   ~/.cache/lp-ai0c/v17/coq/gen2/ (gen17.py, spec_new.txt, new.out, appended). *)
Definition Sentinels_room_msg_eq :
  @AI0c.Sentinels.room_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 70%Z; 111%Z; 110%Z; 116%Z; 32%Z; 92%Z; 102%Z; 56%Z; 57%Z;
        53%Z; 49%Z; 61%Z; 99%Z; 109%Z; 114%Z; 49%Z; 48%Z; 32%Z; 97%Z; 116%Z; 32%Z;
        48%Z; 46%Z; 49%Z; 51%Z; 54%Z; 53%Z; 56%Z; 112%Z; 116%Z; 32%Z; 110%Z;
        111%Z; 116%Z; 32%Z; 108%Z; 111%Z; 97%Z; 100%Z; 101%Z; 100%Z; 58%Z; 32%Z;
        78%Z; 111%Z; 116%Z; 32%Z; 101%Z; 110%Z; 111%Z; 117%Z; 103%Z; 104%Z; 32%Z;
        114%Z; 111%Z; 111%Z; 109%Z; 32%Z; 108%Z; 101%Z; 102%Z; 116%Z; 46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_room_fle_msg_eq :
  @AI0c.Sentinels.room_fle_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [46%Z; 47%Z; 109%Z; 97%Z; 105%Z; 110%Z; 46%Z; 116%Z; 101%Z; 120%Z; 58%Z;
        53%Z; 58%Z; 32%Z; 70%Z; 111%Z; 110%Z; 116%Z; 32%Z; 92%Z; 102%Z; 56%Z;
        57%Z; 53%Z; 49%Z; 61%Z; 99%Z; 109%Z; 114%Z; 49%Z; 48%Z; 32%Z; 97%Z; 116%Z;
        32%Z; 48%Z; 46%Z; 49%Z; 51%Z; 54%Z; 53%Z; 56%Z; 112%Z; 116%Z; 32%Z; 110%Z;
        111%Z; 116%Z; 32%Z; 108%Z; 111%Z; 97%Z; 100%Z; 101%Z; 100%Z; 58%Z; 32%Z;
        78%Z; 111%Z; 116%Z; 32%Z; 101%Z; 110%Z; 111%Z; 117%Z; 103%Z; 104%Z; 32%Z;
        114%Z; 111%Z; 111%Z; 109%Z; 32%Z; 108%Z; 101%Z; 102%Z; 116%Z; 46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_room_nlo_msg_eq :
  @AI0c.Sentinels.room_nlo_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 70%Z; 10%Z; 110%Z; 116%Z; 32%Z; 92%Z; 102%Z; 56%Z; 57%Z; 53%Z;
        49%Z; 61%Z; 99%Z; 109%Z; 114%Z; 49%Z; 48%Z; 32%Z; 97%Z; 116%Z; 32%Z; 48%Z;
        46%Z; 49%Z; 51%Z; 54%Z; 53%Z; 56%Z; 112%Z; 116%Z; 32%Z; 110%Z; 10%Z;
        116%Z; 32%Z; 108%Z; 10%Z; 97%Z; 100%Z; 101%Z; 100%Z; 58%Z; 32%Z; 78%Z;
        10%Z; 116%Z; 32%Z; 101%Z; 110%Z; 10%Z; 117%Z; 103%Z; 104%Z; 32%Z; 114%Z;
        10%Z; 10%Z; 109%Z; 32%Z; 108%Z; 101%Z; 102%Z; 116%Z; 46%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_room_nldot_msg_eq :
  @AI0c.Sentinels.room_nldot_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 70%Z; 111%Z; 110%Z; 116%Z; 32%Z; 92%Z; 102%Z; 56%Z; 57%Z;
        53%Z; 49%Z; 61%Z; 99%Z; 109%Z; 114%Z; 49%Z; 48%Z; 32%Z; 97%Z; 116%Z; 32%Z;
        48%Z; 10%Z; 49%Z; 51%Z; 54%Z; 53%Z; 56%Z; 112%Z; 116%Z; 32%Z; 110%Z;
        111%Z; 116%Z; 32%Z; 108%Z; 111%Z; 97%Z; 100%Z; 101%Z; 100%Z; 58%Z; 32%Z;
        78%Z; 111%Z; 116%Z; 32%Z; 101%Z; 110%Z; 111%Z; 117%Z; 103%Z; 104%Z; 32%Z;
        114%Z; 111%Z; 111%Z; 109%Z; 32%Z; 108%Z; 101%Z; 102%Z; 116%Z; 10%Z];
     AI0c.AI0c.er_context := [];
     AI0c.AI0c.er_line := None
   |})
  := eq_refl.
Definition Sentinels_room_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.room_msg
  := @AI0c.Sentinels.room_caperr.
Definition Sentinels_room_fle_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.room_fle_msg
  := @AI0c.Sentinels.room_fle_caperr.
Definition Sentinels_room_nlo_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.room_nlo_msg
  := @AI0c.Sentinels.room_nlo_caperr.
Definition Sentinels_room_nldot_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.room_nldot_msg
  := @AI0c.Sentinels.room_nldot_caperr.
Definition Sentinels_rty_own_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.rty_own x =
  (if (AI0c.Sentinels.c2_tag x =? 2)%Z then None else Some true)
  := fun x => eq_refl.
Definition Sentinels_rty_hout_eq : forall x : PS.Values.io,
  @AI0c.Sentinels.rty_hout x =
  ((1%Z, AI0c.Sentinels.hst 1 false AI0c.Sentinels.fsB x))
  := fun x => eq_refl.
Definition Sentinels_rty_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rty_cont b x =
  (Some
     (if (AI0c.Sentinels.c2_tag x =? 0)%Z
      then
       (1%Z, AI0c.Sentinels.hst 2 false (if b then AI0c.Sentinels.fsA else AI0c.Sentinels.fsB) x)
      else (0%Z, AI0c.Sentinels.hst 0 true AI0c.Sentinels.fsA x)))
  := fun b x => eq_refl.
Definition Sentinels_rty_pout_eq : forall (_wc1 : bool) (_wc2 : PS.Values.io),
  @AI0c.Sentinels.rty_pout _wc1 _wc2 =
  (None)
  := fun _wc1 _wc2 => eq_refl.
Definition Sentinels_rty_ret_eq : forall (x : PS.Values.io) (_wc1 : bool),
  @AI0c.Sentinels.rty_ret x _wc1 =
  (AI0c.Sentinels.c2_tag x = 0%Z)
  := fun x _wc1 => eq_refl.
Definition Sentinels_rty_halt_eq : forall (_wc1 : PS.Values.io) (_wc2 : Z)
         (_wc3 : PS.Values.state),
  @AI0c.Sentinels.rty_halt _wc1 _wc2 _wc3 =
  (False)
  := fun _wc1 _wc2 _wc3 => eq_refl.
Definition Sentinels_Rrty_eq :
  @AI0c.Sentinels.Rrty =
  (AI0c.Sentinels.Rc AI0c.Sentinels.rty_own AI0c.Sentinels.rty_hout AI0c.Sentinels.rty_cont
     AI0c.Sentinels.rty_pout AI0c.Sentinels.rty_ret AI0c.Sentinels.rty_halt)
  := eq_refl.
Definition Sentinels_Erty_eq :
  @AI0c.Sentinels.Erty =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.rty_own AI0c.Sentinels.rty_hout AI0c.Sentinels.rty_cont
        AI0c.Sentinels.rty_pout))
  := eq_refl.
Definition Sentinels_orty_A_eq :
  @AI0c.Sentinels.orty_A =
  (AI0c.AI0c.DRet
     {|
       AI0c.Split.sc_pc := 3;
       AI0c.Split.sc_bit := true;
       AI0c.Split.sc_line := 1;
       AI0c.Split.sc_col := 17;
       AI0c.Split.sc_io := AI0c.Split.x0
     |})
  := eq_refl.
Definition Sentinels_orty_B_eq :
  @AI0c.Sentinels.orty_B =
  (AI0c.AI0c.DRet
     {|
       AI0c.Split.sc_pc := 3;
       AI0c.Split.sc_bit := false;
       AI0c.Split.sc_line := 1;
       AI0c.Split.sc_col := 17;
       AI0c.Split.sc_io := AI0c.Split.x0
     |})
  := eq_refl.
Definition Sentinels_rty_graded :
         AI0c.AI0c.GradedOut AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Sentinels.Rrty
         AI0c.Split.d0 (AI0c.AI0c.RLoop 0) AI0c.Sentinels.orty_A AI0c.AI0c.VCompiles None /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Sentinels.Rrty
         AI0c.Split.d0 (AI0c.AI0c.RLoop 0) AI0c.Sentinels.orty_B (AI0c.AI0c.VFails 1 false)
         (Some AI0c.Sentinels.cap_msg)
  := @AI0c.Sentinels.rty_graded.
Definition Sentinels_rty_split_pass_clean :
         forall o : AI0c.AI0c.DOut AI0c.Split.SC,
         o = AI0c.Sentinels.orty_A \/ o = AI0c.Sentinels.orty_B ->
         AI0c.AI0c.NoCapOut AI0c.Sentinels.Ocap2 AI0c.Sentinels.Rrty o
  := @AI0c.Sentinels.rty_split_pass_clean.
Definition Sentinels_rty_reach_c2 :
         AI0c.AI0c.Reach AI0c.Sentinels.Rrty (AI0c.AI0c.start AI0c.Sentinels.Rrty AI0c.Split.x0)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Split.x0
         |}
  := @AI0c.Sentinels.rty_reach_c2.
Definition Sentinels_rty_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Erty AI0c.Sentinels.Rrty
  := @AI0c.Sentinels.rty_ai7.
Definition Sentinels_rty_split :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrty lg AI0c.Split.d0 /\
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrty lg AI0c.Split.d0
  := @AI0c.Sentinels.rty_split.
Definition Sentinels_Krty_eq :
  @AI0c.Sentinels.Krty =
  ({|
     AI0c.AI0c.kA := nat * Z;
     AI0c.AI0c.kF := Z;
     AI0c.AI0c.kWr := nat * option Z;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := option (Z * bool);
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => 0%Z;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (f : Z) => Some (1, f);
     AI0c.AI0c.k_apply :=
       fun (a : nat * Z) (w : nat * option Z) =>
       (fst w, match snd w with
               | Some t => t
               | None => snd a
               end);
     AI0c.AI0c.k_files := fun a : nat * Z => snd a;
     AI0c.AI0c.k_cut :=
       fun (_wc3 : unit) (a : nat * Z) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := fst a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(None, AI0c.AI0c.Post (2, None) (fun _wc4 : nat * Z => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(Some (2%Z, true),
           AI0c.AI0c.Ends 1 false (Some AI0c.Sentinels.cap_msg) (2, Some 2%Z));
          (Some (2%Z, false), AI0c.AI0c.Post (3, None) (fun _wc5 : nat * Z => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(Some (0%Z, true), AI0c.AI0c.Ends 1 false (Some AI0c.Sentinels.err2) (3, Some 1%Z));
          (Some (0%Z, false), AI0c.AI0c.Ends 0 true None (3, Some 1%Z))])];
     AI0c.AI0c.k_key_agrees := fun (_wc6 : nat * Z) (_wc7 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval :=
       fun (g : option (Z * bool)) (a : nat * Z) (_wc8 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some (t, b) => Some (Bool.eqb b (snd a =? t)%Z)
       | None => Some true
       end;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc9 : nat * Z) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc10 :: _wc11 => false
       end;
     AI0c.AI0c.k_depth := fun _wc12 : nat * Z => 1;
     AI0c.AI0c.k_open := fun _wc13 : nat * Z => [];
     AI0c.AI0c.k_popped := fun _wc14 : nat * Z => None;
     AI0c.AI0c.k_copies := fun _wc15 : nat * Z => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat * Z) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrty) =>
       AI0c.Split.sc_pc c = fst a /\
       AI0c.Sentinels.c2_tag (AI0c.Split.sc_io c) = snd a /\
       (AI0c.Split.sc_pc c = 3 -> AI0c.Split.sc_bit c = true);
     AI0c.AI0c.k_gamma_files :=
       fun (f : Z) (fs : AI0c.AI0c.fsnap) => AI0c.Sentinels.lp_tagf fs = f;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc16 : unit) (_wc17 : AI0c.AI0c.obsloc) (_wc18 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (g : option (Z * bool)) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrty)
         (_wc19 : AI0c.AI0c.Seg nat) =>
       match g with
       | Some (t, b) => (AI0c.Sentinels.c2_tag (AI0c.Split.sc_io c) =? t)%Z = b
       | None => True
       end;
     AI0c.AI0c.k_occurs :=
       fun (_wc20 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrty) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc21 : unit) (_wc22 : AI0c.AI0c.Seg nat) (_wc23 _wc24 : AI0c.AI0c.conf AI0c.Sentinels.Rrty) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc25 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrty) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rrty d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Erty;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc26 : AI0c.AI0c.conf AI0c.Sentinels.Rrty) (_wc27 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_krty_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrty AI0c.Sentinels.Krty AI0c.Split.d0 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.krty_decides.
Definition Sentinels_krty_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrty AI0c.Sentinels.Krty
  := @AI0c.Sentinels.krty_obligations.
Definition Sentinels_krty_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrty
         AI0c.Sentinels.Krty
  := @AI0c.Sentinels.krty_design.
Definition Sentinels_krty_pinned :
         AI0c.AI0c.Pinned AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrty AI0c.Sentinels.Krty
  := @AI0c.Sentinels.krty_pinned.
Definition Sentinels_rty_kill :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrty lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrty lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrty lg)) AI0c.Split.d0 /\
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Erty AI0c.Sentinels.Ocap2 AI0c.Toy.Wtoy
         AI0c.Split.Lsplit AI0c.Sentinels.Rrty lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrty lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrty lg)) AI0c.Split.d0
  := @AI0c.Sentinels.rty_kill.
(* Version 18, part 2 (review 17, R17C-1 = R17K-1 = R17P-5 LOW; brief §3): Proofs.v's lkernel_loop,
   lkpass_of_lruns and kpass_of_lruns (a treatment that decides d runs every pass of every pdfTeX_L
   protocol run of d), §L's ct_no_dstuck_nofiles, and Sentinels.v §R: (a) dl, whose dstuck call is reached
   only on the confirming pass (dsl_no_pass, dsl_first_clean, dsl_weak), (b) Rj and Kj, whose dstuck call
   is reached only through a doutD jump (dsj_no_pass, dsj_own_clean, dsj_weak), with the lemmas they rest
   on; by ~/.cache/lp-ai0c/v18/coq/gen/ (gen18.py, spec_new.txt, new.out, splice18.py). *)
Definition Proofs_lkernel_loop :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody W L R K ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.CallsCovered O L R lg Inv K ->
         forall (d : AI0c.AI0c.Doc) (cfg : AI0c.AI0c.kCfg K) (B : AI0c.AI0c.kBody K),
         AI0c.AI0c.k_parse K d = Some (cfg, B) ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide L R K cfg B) = false ->
         forall (k : nat) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LLoopPass O W L R lg d k fs ->
         exists f : AI0c.AI0c.kF K,
         AI0c.AI0c.k_gamma_files K f fs /\
         k < AI0c.AI0c.max_passes /\
         AI0c.AI0c.loop_dec (AI0c.AI0c.kpass L R K cfg B) (AI0c.AI0c.max_passes - k) f =
         AI0c.AI0c.loop_dec (AI0c.AI0c.kpass L R K cfg B) AI0c.AI0c.max_passes
         (AI0c.AI0c.k_init_files K cfg)
  := @AI0c.Proofs.lkernel_loop.
Definition Proofs_lkpass_of_lruns :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R),
         AI0c.AI0c.Obligations E O W L R K ->
         AI0c.AI0c.dec_segments_stmt L R K ->
         AI0c.AI0c.DecAfterBody W L R K ->
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.CallsCovered O L R lg Inv K ->
         forall d : AI0c.AI0c.Doc,
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
         forall (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LRunsAs O W L R lg d ro fs -> AI0c.AI0c.KPass L R K d fs
  := @AI0c.Proofs.lkpass_of_lruns.
Definition Proofs_kpass_of_lruns :
         forall (E : AI0c.AI0c.Engine) (O : AI0c.AI0c.Observation)
         (W : AI0c.AI0c.World) (L : AI0c.AI0c.Layout) (R : AI0c.AI0c.Resumable)
         (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf R -> Prop)
         (same_obs : AI0c.AI0c.conf R -> AI0c.AI0c.conf R -> Prop)
         (K : AI0c.AI0c.Kernel L R) (d : AI0c.AI0c.Doc),
         AI0c.AI0c.ObsAdmissible W L R lg Inv same_obs ->
         AI0c.AI0c.Treatment E O W L R lg Inv same_obs K ->
         AI0c.AI0c.is_outside (AI0c.AI0c.decide_doc L R K d) = false ->
         forall (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LRunsAs O W L R lg d ro fs -> AI0c.AI0c.KPass L R K d fs
  := @AI0c.Proofs.kpass_of_lruns.
Definition Sentinels_ct_no_dstuck_nofiles :
         forall (own : PS.Values.io -> option bool)
         (hout : PS.Values.io -> Z * PS.Values.state)
         (cont pout : bool -> PS.Values.io -> option (Z * PS.Values.state))
         (dret_ok : PS.Values.io -> bool -> Prop)
         (dhalt_ok : PS.Values.io -> Z -> PS.Values.state -> Prop)
         (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc)
         (c : AI0c.AI0c.conf (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)),
         existsb (Z.eqb 83) (AI0c.AI0c.d_main d) = false ->
         AI0c.AI0c.LReach AI0c.Split.Lsplit
         (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg
         (AI0c.AI0c.start (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok)
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d [])) c ->
         ~ AI0c.AI0c.dstuck (AI0c.Sentinels.Rc own hout cont pout dret_ok dhalt_ok) lg c
  := @AI0c.Sentinels.ct_no_dstuck_nofiles.
Definition Sentinels_dl_eq :
  @AI0c.Sentinels.dl =
  ({|
     AI0c.AI0c.d_files := []; AI0c.AI0c.d_main := [90%Z] ++ AI0c.AI0c.begin_document ++ [76%Z]
   |})
  := eq_refl.
Definition Sentinels_xl_eq :
  @AI0c.Sentinels.xl =
  (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.dl [AI0c.Sentinels.aux1])
  := eq_refl.
Definition Sentinels_pos_dl :
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main AI0c.Sentinels.dl) = Some (1%Z, 17%Z)
  := @AI0c.Sentinels.pos_dl.
Definition Sentinels_dsl_pass1 :
         AI0c.AI0c.Pass AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Sentinels.dl
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Sentinels.dl))
         (AI0c.AI0c.PO 0 true None [AI0c.Sentinels.aux1])
  := @AI0c.Sentinels.dsl_pass1.
Definition Sentinels_dsl_runs :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         AI0c.Sentinels.dl AI0c.AI0c.RConfirm [AI0c.Sentinels.aux1]
  := @AI0c.Sentinels.dsl_runs.
Definition Sentinels_dsl_reach :
         AI0c.AI0c.Reach AI0c.Sentinels.Rrg (AI0c.AI0c.start AI0c.Sentinels.Rrg AI0c.Sentinels.xl)
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Sentinels.xl
         |}
  := @AI0c.Sentinels.dsl_reach.
Definition Sentinels_dsl_at_call :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.dstuck AI0c.Sentinels.Rrg lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.Sentinels.xl
         |}
  := @AI0c.Sentinels.dsl_at_call.
Definition Sentinels_dsl_first_clean :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rrg),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.start AI0c.Sentinels.Rrg
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.dl
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Sentinels.dl)))) c ->
         ~ AI0c.AI0c.dstuck AI0c.Sentinels.Rrg lg c
  := @AI0c.Sentinels.dsl_first_clean.
Definition Sentinels_dsl_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rrg -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rrg -> AI0c.AI0c.conf AI0c.Sentinels.Rrg -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Sentinels.dl members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg Inv same_obs battery members
  := @AI0c.Sentinels.dsl_no_pass.
Definition Sentinels_krg_decides_dl :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg AI0c.Sentinels.dl =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.krg_decides_dl.
Definition Sentinels_dsl_reaches_body :
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg
         AI0c.Sentinels.dl
  := @AI0c.Sentinels.dsl_reaches_body.
Definition Sentinels_dsl_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)) /\
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg)) AI0c.Sentinels.Krg /\
         AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg
         [] /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg
         AI0c.Sentinels.dl /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg AI0c.Sentinels.dl fs ->
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rrg,
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rrg lg
         (AI0c.AI0c.start AI0c.Sentinels.Rrg (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Sentinels.dl fs)) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rrg c) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rrg AI0c.Sentinels.Krg AI0c.Sentinels.dl) =
         false
  := @AI0c.Sentinels.dsl_weak.
Definition Sentinels_Rj_eq :
  @AI0c.Sentinels.Rj =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step :=
       AI0c.Sentinels.ct_step AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rg2_cont
         AI0c.Sentinels.rg2_pout;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DLine
       | S (S (S (S _wc5))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | 3 => None
       | 4 => Some AI0c.AI0c.DLine
       | S (S (S (S (S _wc6)))) => None
       end;
     AI0c.AI0c.dout := AI0c.Sentinels.ct_dout AI0c.Sentinels.rg_ret AI0c.Sentinels.rg_halt;
     AI0c.AI0c.dstuck := fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) => AI0c.Split.sc_pc c = 4
   |})
  := eq_refl.
Definition Sentinels_rj_halts_from_start :
         forall x : PS.Values.io,
         AI0c.AI0c.HaltsBefore AI0c.Sentinels.Rj (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rj => False)
         (fun _wc2 : AI0c.AI0c.conf AI0c.Sentinels.Rj => True)
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
         (fst
         (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout
         AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg2_pout x))
         (snd
         (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout
         AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg2_pout x))
  := @AI0c.Sentinels.rj_halts_from_start.
Definition Sentinels_rj_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.Rj
  := @AI0c.Sentinels.rj_ai7.
Definition Sentinels_rj_height :
         forall c c1 : AI0c.AI0c.conf AI0c.Sentinels.Rj,
         AI0c.AI0c.step AI0c.Sentinels.Rj c = AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.HeightStep AI0c.Split.Lsplit AI0c.Sentinels.Rj c c1
  := @AI0c.Sentinels.rj_height.
Definition Sentinels_rj_lev :
         AI0c.AI0c.lev_coherent_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rj
  := @AI0c.Sentinels.rj_lev.
Definition Sentinels_rj_hist :
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rj,
         AI0c.AI0c.hist_ok AI0c.Split.Lsplit AI0c.Sentinels.Rj c
  := @AI0c.Sentinels.rj_hist.
Definition Sentinels_rj_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg))
  := @AI0c.Sentinels.rj_admissible.
Definition Sentinels_rj_start_not_body :
         forall (d : AI0c.AI0c.Doc) (x : PS.Values.io),
         ~
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj d
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.rj_start_not_body.
Definition Sentinels_rj_c1_body_start :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.step AI0c.Sentinels.Rj
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) =
         AI0c.AI0c.SNext
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |} /\
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj d
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.rj_c1_body_start.
Definition Sentinels_rj_a0_until :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rj (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rj => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs))
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.rj_a0_until.
Definition Sentinels_rj_body_first :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rj)
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rj (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rj => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         c =
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.rj_body_first.
Definition Sentinels_rj_kparse_pinned :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rj (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj cfg)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rj => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None /\
         AI0c.AI0c.Until AI0c.Sentinels.Rj (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj cfg)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.Rj =>
         ~ AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj d y)
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.rj_kparse_pinned.
Definition Sentinels_rj_kparse_after :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rj (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj cfg)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rj => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until AI0c.Sentinels.Rj (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj cfg)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.Rj => ~ AI0c.AI0c.DecCall AI0c.Sentinels.Rj y)
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.rj_kparse_after.
Definition Sentinels_rj_doutD :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rj)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rj)),
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg c o ->
         AI0c.Split.sc_pc c = 2 /\
         match o with
         | AI0c.AI0c.DRet c' =>
         c' =
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := AI0c.Split.sc_bit c';
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
         | AI0c.AI0c.DHalt _wc1 _wc2 => False
         end
  := @AI0c.Sentinels.rj_doutD.
Definition Sentinels_rj_doutD_ret :
         forall (lg : AI0c.AI0c.Legality) (l co : Z) (x : PS.Values.io) (b : bool),
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         (AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |})
  := @AI0c.Sentinels.rj_doutD_ret.
Definition Sentinels_rj_cr_jump :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io) (c : AI0c.Split.SC)
         (c' : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg_ret x c ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg c (AI0c.AI0c.DRet c') ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg_ret x c'
  := @AI0c.Sentinels.rj_cr_jump.
Definition Sentinels_rj_cr_lreach :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rj lg c c' ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg_ret x c ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg_ret x c'
  := @AI0c.Sentinels.rj_cr_lreach.
Definition Sentinels_rj_lreach_cr :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io) (c : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rj lg (AI0c.AI0c.start AI0c.Sentinels.Rj x) c ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg_ret x c
  := @AI0c.Sentinels.rj_lreach_cr.
Definition Sentinels_rj_cr_halts :
         forall (x : PS.Values.io) (c : AI0c.Split.SC),
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg_ret x c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rj c
  := @AI0c.Sentinels.rj_cr_halts.
Definition Sentinels_rj_twin_pos :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg c c' ->
         AI0c.Split.sc_pc c = 3 /\
         AI0c.Split.sc_pc c' = 3 /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.rj_twin_pos.
Definition Sentinels_rj_rst_pos :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.Split.SC),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg) c c' ->
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.rj_rst_pos.
Definition Sentinels_rj_closed :
         forall (lg : AI0c.AI0c.Legality) (P : AI0c.Split.SC -> Prop),
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' ->
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' ->
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' ->
         AI0c.Split.sc_io c = AI0c.Split.sc_io c' ->
         (AI0c.Split.sc_pc c <> 3 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c') -> P c -> P c') ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)) P
  := @AI0c.Sentinels.rj_closed.
Definition Sentinels_Kj_eq :
  @AI0c.Sentinels.Kj =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some 1;
     AI0c.AI0c.k_apply := fun _wc4 w : nat => w;
     AI0c.AI0c.k_files := fun _wc5 : nat => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc6 : unit) (a : nat) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 2 (fun _wc7 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 3 (fun _wc8 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(tt,
           AI0c.AI0c.Branches (AI0c.AI0c.BEnd (AI0c.AI0c.AExact 0 true None 0))
             [AI0c.AI0c.BPost 4 (fun _wc9 : nat => [])])]);
        ({| AI0c.AI0c.key_kind := 4; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None 0)])];
     AI0c.AI0c.k_key_agrees := fun (_wc10 : nat) (_wc11 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval := fun (_wc12 : unit) (_wc13 : nat) (_wc14 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc15 : nat) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc16 :: _wc17 => false
       end;
     AI0c.AI0c.k_depth := fun _wc18 : nat => 1;
     AI0c.AI0c.k_open := fun _wc19 : nat => [];
     AI0c.AI0c.k_popped := fun _wc20 : nat => None;
     AI0c.AI0c.k_copies := fun _wc21 : nat => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rj) => AI0c.Split.sc_pc c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc22 : unit) (_wc23 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.obsloc) (_wc26 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc27 : unit) (_wc28 : AI0c.AI0c.conf AI0c.Sentinels.Rj) (_wc29 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc30 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rj) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc31 : unit) (_wc32 : AI0c.AI0c.Seg nat) (_wc33 _wc34 : AI0c.AI0c.conf AI0c.Sentinels.Rj) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc35 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rj) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rj d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Erg2;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc36 : AI0c.AI0c.conf AI0c.Sentinels.Rj) (_wc37 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_kj_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj AI0c.Split.d1 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.kj_decides.
Definition Sentinels_kj_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rj AI0c.Sentinels.Kj
  := @AI0c.Sentinels.kj_obligations.
Definition Sentinels_kj_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj
  := @AI0c.Sentinels.kj_design.
Definition Sentinels_kj_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg) AI0c.Sentinels.Kj
  := @AI0c.Sentinels.kj_calls.
Definition Sentinels_kj_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rj lg (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)) AI0c.Sentinels.Kj
  := @AI0c.Sentinels.kj_treatment.
Definition Sentinels_dsj_own_clean :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rj),
         AI0c.AI0c.Reach AI0c.Sentinels.Rj
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c ->
         ~ AI0c.AI0c.dstuck AI0c.Sentinels.Rj lg c
  := @AI0c.Sentinels.dsj_own_clean.
Definition Sentinels_dsj_jump_reach :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs))
         {|
         AI0c.Split.sc_pc := 4;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs
         |}
  := @AI0c.Sentinels.dsj_jump_reach.
Definition Sentinels_dsj_at_call :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io),
         AI0c.AI0c.dstuck AI0c.Sentinels.Rj lg
         {|
         AI0c.Split.sc_pc := 4;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.dsj_at_call.
Definition Sentinels_dsj_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rj -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rj -> AI0c.AI0c.conf AI0c.Sentinels.Rj -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d1 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rj lg Inv same_obs battery members
  := @AI0c.Sentinels.dsj_no_pass.
Definition Sentinels_dsj_reaches_body :
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj
         AI0c.Split.d1
  := @AI0c.Sentinels.dsj_reaches_body.
Definition Sentinels_dsj_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)) /\
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rj lg (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rj lg)) AI0c.Sentinels.Kj /\
         AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj
         [] /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj
         AI0c.Split.d1 /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj AI0c.Split.d1 fs ->
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rj,
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rj lg
         (AI0c.AI0c.start AI0c.Sentinels.Rj (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rj c) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rj AI0c.Sentinels.Kj AI0c.Split.d1) =
         false
  := @AI0c.Sentinels.dsj_weak.
(* Version 19, part 2 (review 18, R18C-6 = C R18D-1, R18K-1 LOW; brief §3): Sentinels.v §O (c)'s measured
   overflows whose ErrInfo carries show_context's lines and the l.N, and §O's pair over them (cap_ctx1_caperr,
   cap_ctx2_caperr, capx_no_split, capx_no_kill), §R (c) (dsjl_no_pass, dsjl_weak, dsjl_first_clean,
   dsjl_own_clean) and §R (d) (dsj2_no_pass, dsj2_weak, dsj2_one_jump_clean), with every definition and lemma
   they rest on; by ~/.cache/lp-ai0c/v19/coq/gen/ (gen19.py, spec_new19.txt, new19.out, splice19.py). *)
Definition Sentinels_cap_ctx1_msg_eq :
  @AI0c.Sentinels.cap_ctx1_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 84%Z; 101%Z; 88%Z; 32%Z; 99%Z; 97%Z; 112%Z; 97%Z; 99%Z; 105%Z;
        116%Z; 121%Z; 32%Z; 101%Z; 120%Z; 99%Z; 101%Z; 101%Z; 100%Z; 101%Z; 100%Z;
        44%Z; 32%Z; 115%Z; 111%Z; 114%Z; 114%Z; 121%Z; 32%Z; 91%Z; 109%Z; 97%Z;
        105%Z; 110%Z; 32%Z; 109%Z; 101%Z; 109%Z; 111%Z; 114%Z; 121%Z; 32%Z; 115%Z;
        105%Z; 122%Z; 101%Z; 61%Z; 53%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 48%Z; 93%Z;
        46%Z];
     AI0c.AI0c.er_context :=
       [[92%Z; 97%Z; 32%Z; 45%Z; 62%Z; 120%Z];
        [32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 121%Z; 92%Z; 97%Z; 32%Z];
        [108%Z; 46%Z; 50%Z; 32%Z; 92%Z; 115%Z; 101%Z; 116%Z; 98%Z; 111%Z; 120%Z;
         48%Z; 92%Z; 104%Z; 98%Z; 111%Z; 120%Z; 123%Z; 65%Z; 92%Z; 97%Z];
        [32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 66%Z; 125%Z]];
     AI0c.AI0c.er_line := Some 2%Z
   |})
  := eq_refl.
Definition Sentinels_cap_ctx2_msg_eq :
  @AI0c.Sentinels.cap_ctx2_msg =
  ({|
     AI0c.AI0c.er_msg :=
       [33%Z; 32%Z; 84%Z; 101%Z; 88%Z; 32%Z; 99%Z; 97%Z; 112%Z; 97%Z; 99%Z; 105%Z;
        116%Z; 121%Z; 32%Z; 101%Z; 120%Z; 99%Z; 101%Z; 101%Z; 100%Z; 101%Z; 100%Z;
        44%Z; 32%Z; 115%Z; 111%Z; 114%Z; 114%Z; 121%Z; 32%Z; 91%Z; 110%Z; 117%Z;
        109%Z; 98%Z; 101%Z; 114%Z; 32%Z; 111%Z; 102%Z; 32%Z; 115%Z; 116%Z; 114%Z;
        105%Z; 110%Z; 103%Z; 115%Z; 61%Z; 52%Z; 57%Z; 52%Z; 53%Z; 53%Z; 50%Z;
        93%Z; 46%Z];
     AI0c.AI0c.er_context :=
       [[60%Z; 114%Z; 101%Z; 99%Z; 101%Z; 110%Z; 116%Z; 108%Z; 121%Z; 32%Z; 114%Z;
         101%Z; 97%Z; 100%Z; 62%Z; 32%Z; 92%Z; 101%Z; 110%Z; 100%Z; 99%Z; 115%Z;
         110%Z; 97%Z; 109%Z; 101%Z; 32%Z];
        [32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 32%Z];
        [92%Z; 99%Z; 32%Z; 46%Z; 46%Z; 46%Z; 116%Z; 101%Z; 114%Z; 32%Z; 92%Z;
         108%Z; 101%Z; 116%Z; 32%Z; 92%Z; 99%Z; 115%Z; 110%Z; 97%Z; 109%Z; 101%Z;
         32%Z; 113%Z; 92%Z; 116%Z; 104%Z; 101%Z; 32%Z; 92%Z; 99%Z; 111%Z; 117%Z;
         110%Z; 116%Z; 32%Z; 50%Z; 53%Z; 53%Z; 92%Z; 101%Z; 110%Z; 100%Z; 99%Z;
         115%Z; 110%Z; 97%Z; 109%Z; 101%Z; 32%Z];
        [32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z;
         32%Z; 32%Z; 92%Z; 114%Z; 101%Z; 108%Z; 97%Z; 120%Z; 32%Z; 92%Z; 99%Z;
         32%Z]; [108%Z; 46%Z; 51%Z; 32%Z; 71%Z; 111%Z; 32%Z; 92%Z; 99%Z];
        [32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z; 32%Z]];
     AI0c.AI0c.er_line := Some 3%Z
   |})
  := eq_refl.
Definition Sentinels_cap_ctx1_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.cap_ctx1_msg
  := @AI0c.Sentinels.cap_ctx1_caperr.
Definition Sentinels_cap_ctx2_caperr :
         AI0c.AI0c.CapErr AI0c.Sentinels.cap_ctx2_msg
  := @AI0c.Sentinels.cap_ctx2_caperr.
Definition Sentinels_Ocapx_eq :
  @AI0c.Sentinels.Ocapx =
  ({|
     AI0c.AI0c.ob_pdf := fun st : PS.Values.state => (PS.Values.fp st =? 1)%Z;
     AI0c.AI0c.ob_err :=
       fun st : PS.Values.state =>
       if (PS.Values.hp st =? 0)%Z then None else Some AI0c.Sentinels.cap_ctx1_msg;
     AI0c.AI0c.ob_files := fun st : PS.Values.state => PS.Values.io_fs (PS.Values.st_io st)
   |})
  := eq_refl.
Definition Sentinels_capx_pair_a :
         forall lg : AI0c.AI0c.Legality,
         exists
         (ro : AI0c.AI0c.PassRole) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (o o' : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rhl)),
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         AI0c.Split.d1 ro fs /\
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rhl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o /\
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o' /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy AI0c.Sentinels.Rhl
         AI0c.Split.d1 ro o (AI0c.AI0c.VFails 1 false) (Some AI0c.Sentinels.cap_ctx1_msg) /\
         AI0c.AI0c.GradedOut AI0c.Sentinels.Ehl AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy AI0c.Sentinels.Rhl
         AI0c.Split.d1 ro o' AI0c.AI0c.VCompiles None
  := @AI0c.Sentinels.capx_pair_a.
Definition Sentinels_capx_nocap_cout :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rhl)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rhl)),
         AI0c.AI0c.COut AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg c o ->
         AI0c.AI0c.NoCapOut AI0c.Sentinels.Ocapx AI0c.Sentinels.Rhl o ->
         o =
         AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
  := @AI0c.Sentinels.capx_nocap_cout.
Definition Sentinels_capx_no_split :
         forall (lg : AI0c.AI0c.Legality) (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.DecisionSplit AI0c.Sentinels.Ehl AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg d /\
         ~
         AI0c.AI0c.DecisionSplitV AI0c.Sentinels.Ehl AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg d
  := @AI0c.Sentinels.capx_no_split.
Definition Sentinels_capx_no_kill :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rhl -> AI0c.AI0c.conf AI0c.Sentinels.Rhl -> Prop)
         (d : AI0c.AI0c.Doc),
         ~
         AI0c.AI0c.ai0c_kill_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rhl lg Inv same_obs d /\
         ~
         AI0c.AI0c.ai0c_kill_v_stmt AI0c.Sentinels.Ehl AI0c.Sentinels.Ocapx AI0c.Toy.Wtoy
         AI0c.Split.Lsplit AI0c.Sentinels.Rhl lg Inv same_obs d
  := @AI0c.Sentinels.capx_no_kill.
Definition Sentinels_rgl_cont_eq : forall (b : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rgl_cont b x =
  (if b then None else Some (0%Z, AI0c.Sentinels.hst 0 true [AI0c.Sentinels.aux1] x))
  := fun b x => eq_refl.
Definition Sentinels_rgl_pout_eq : forall (_wc1 : bool) (x : PS.Values.io),
  @AI0c.Sentinels.rgl_pout _wc1 x =
  (Some (0%Z, AI0c.Sentinels.hst 0 true [AI0c.Sentinels.aux1] x))
  := fun _wc1 x => eq_refl.
Definition Sentinels_Ergl_eq :
  @AI0c.Sentinels.Ergl =
  (AI0c.Sentinels.Ec
     (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rgl_cont
        AI0c.Sentinels.rgl_pout))
  := eq_refl.
Definition Sentinels_Rjl_eq :
  @AI0c.Sentinels.Rjl =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step :=
       AI0c.Sentinels.ct_step AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout AI0c.Sentinels.rgl_cont
         AI0c.Sentinels.rgl_pout;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DLine
       | S (S (S (S _wc5))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | 3 => None
       | 4 => Some AI0c.AI0c.DLine
       | S (S (S (S (S _wc6)))) => None
       end;
     AI0c.AI0c.dout := AI0c.Sentinels.ct_dout AI0c.Sentinels.rg_ret AI0c.Sentinels.rg_halt;
     AI0c.AI0c.dstuck :=
       fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) =>
       AI0c.Split.sc_pc c = 4 /\ PS.Values.io_fs (AI0c.Split.sc_io c) <> []
   |})
  := eq_refl.
Definition Sentinels_rjl_halts_from_start :
         forall x : PS.Values.io,
         AI0c.AI0c.HaltsBefore AI0c.Sentinels.Rjl
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rjl => False)
         (fun _wc2 : AI0c.AI0c.conf AI0c.Sentinels.Rjl => True)
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
         (fst
         (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout
         AI0c.Sentinels.rgl_cont AI0c.Sentinels.rgl_pout x))
         (snd
         (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout
         AI0c.Sentinels.rgl_cont AI0c.Sentinels.rgl_pout x))
  := @AI0c.Sentinels.rjl_halts_from_start.
Definition Sentinels_rjl_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Ergl AI0c.Sentinels.Rjl
  := @AI0c.Sentinels.rjl_ai7.
Definition Sentinels_rjl_height :
         forall c c1 : AI0c.AI0c.conf AI0c.Sentinels.Rjl,
         AI0c.AI0c.step AI0c.Sentinels.Rjl c = AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.HeightStep AI0c.Split.Lsplit AI0c.Sentinels.Rjl c c1
  := @AI0c.Sentinels.rjl_height.
Definition Sentinels_rjl_lev :
         AI0c.AI0c.lev_coherent_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rjl
  := @AI0c.Sentinels.rjl_lev.
Definition Sentinels_rjl_hist :
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rjl,
         AI0c.AI0c.hist_ok AI0c.Split.Lsplit AI0c.Sentinels.Rjl c
  := @AI0c.Sentinels.rjl_hist.
Definition Sentinels_rjl_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg))
  := @AI0c.Sentinels.rjl_admissible.
Definition Sentinels_rjl_start_not_body :
         forall (d : AI0c.AI0c.Doc) (x : PS.Values.io),
         ~
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl d
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.rjl_start_not_body.
Definition Sentinels_rjl_c1_body_start :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.step AI0c.Sentinels.Rjl
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) =
         AI0c.AI0c.SNext
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |} /\
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl d
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.rjl_c1_body_start.
Definition Sentinels_rjl_a0_until :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rjl (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rjl => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs))
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.rjl_a0_until.
Definition Sentinels_rjl_body_first :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl)
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rjl (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rjl => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         c =
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.rjl_body_first.
Definition Sentinels_rjl_kparse_pinned :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rjl (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl cfg)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rjl => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None /\
         AI0c.AI0c.Until AI0c.Sentinels.Rjl (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl cfg)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.Rjl =>
         ~ AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl d y)
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.rjl_kparse_pinned.
Definition Sentinels_rjl_kparse_after :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until AI0c.Sentinels.Rjl (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl cfg)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.Rjl => True)
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until AI0c.Sentinels.Rjl (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl cfg)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.Rjl => ~ AI0c.AI0c.DecCall AI0c.Sentinels.Rjl y)
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.rjl_kparse_after.
Definition Sentinels_rjl_doutD :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.Rjl)),
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg c o ->
         AI0c.Split.sc_pc c = 2 /\
         match o with
         | AI0c.AI0c.DRet c' =>
         c' =
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := AI0c.Split.sc_bit c';
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
         | AI0c.AI0c.DHalt _wc1 _wc2 => False
         end
  := @AI0c.Sentinels.rjl_doutD.
Definition Sentinels_rjl_doutD_ret :
         forall (lg : AI0c.AI0c.Legality) (l co : Z) (x : PS.Values.io) (b : bool),
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         {|
         AI0c.Split.sc_pc := 2;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         (AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := 3;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |})
  := @AI0c.Sentinels.rjl_doutD_ret.
Definition Sentinels_rjl_cr_jump :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io) (c : AI0c.Split.SC)
         (c' : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rgl_cont AI0c.Sentinels.rg_ret x c ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg c (AI0c.AI0c.DRet c') ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rgl_cont AI0c.Sentinels.rg_ret x c'
  := @AI0c.Sentinels.rjl_cr_jump.
Definition Sentinels_rjl_cr_lreach :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg c c' ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rgl_cont AI0c.Sentinels.rg_ret x c ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rgl_cont AI0c.Sentinels.rg_ret x c'
  := @AI0c.Sentinels.rjl_cr_lreach.
Definition Sentinels_rjl_lreach_cr :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg (AI0c.AI0c.start AI0c.Sentinels.Rjl x) c ->
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rgl_cont AI0c.Sentinels.rg_ret x c
  := @AI0c.Sentinels.rjl_lreach_cr.
Definition Sentinels_rjl_cr_halts :
         forall (x : PS.Values.io) (c : AI0c.Split.SC),
         AI0c.Sentinels.CR AI0c.Sentinels.rg_own AI0c.Sentinels.rgl_cont AI0c.Sentinels.rg_ret x c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rjl c
  := @AI0c.Sentinels.rjl_cr_halts.
Definition Sentinels_rjl_twin_pos :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg c c' ->
         AI0c.Split.sc_pc c = 3 /\
         AI0c.Split.sc_pc c' = 3 /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.rjl_twin_pos.
Definition Sentinels_rjl_rst_pos :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.Split.SC),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg) c c' ->
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.rjl_rst_pos.
Definition Sentinels_rjl_closed :
         forall (lg : AI0c.AI0c.Legality) (P : AI0c.Split.SC -> Prop),
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' ->
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' ->
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' ->
         AI0c.Split.sc_io c = AI0c.Split.sc_io c' ->
         (AI0c.Split.sc_pc c <> 3 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c') -> P c -> P c') ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)) P
  := @AI0c.Sentinels.rjl_closed.
Definition Sentinels_Kjl_eq :
  @AI0c.Sentinels.Kjl =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some 1;
     AI0c.AI0c.k_apply := fun _wc4 w : nat => w;
     AI0c.AI0c.k_files := fun _wc5 : nat => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc6 : unit) (a : nat) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 2 (fun _wc7 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 3 (fun _wc8 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(tt,
           AI0c.AI0c.Branches (AI0c.AI0c.BEnd (AI0c.AI0c.AExact 0 true None 0))
             [AI0c.AI0c.BPost 4 (fun _wc9 : nat => [])])]);
        ({| AI0c.AI0c.key_kind := 4; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None 0)])];
     AI0c.AI0c.k_key_agrees := fun (_wc10 : nat) (_wc11 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval := fun (_wc12 : unit) (_wc13 : nat) (_wc14 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc15 : nat) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc16 :: _wc17 => false
       end;
     AI0c.AI0c.k_depth := fun _wc18 : nat => 1;
     AI0c.AI0c.k_open := fun _wc19 : nat => [];
     AI0c.AI0c.k_popped := fun _wc20 : nat => None;
     AI0c.AI0c.k_copies := fun _wc21 : nat => [];
     AI0c.AI0c.k_fuel := 10;
     AI0c.AI0c.k_gamma :=
       fun (a : nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl) => AI0c.Split.sc_pc c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc22 : unit) (_wc23 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc24 : unit) (_wc25 : AI0c.AI0c.obsloc) (_wc26 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc27 : unit) (_wc28 : AI0c.AI0c.conf AI0c.Sentinels.Rjl) (_wc29 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc30 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc31 : unit) (_wc32 : AI0c.AI0c.Seg nat) (_wc33 _wc34 : AI0c.AI0c.conf AI0c.Sentinels.Rjl) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc35 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.Rjl d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Ergl;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc36 : AI0c.AI0c.conf AI0c.Sentinels.Rjl) (_wc37 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_kjl_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl AI0c.Split.d1 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.kjl_decides.
Definition Sentinels_kjl_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Ergl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl
  := @AI0c.Sentinels.kjl_obligations.
Definition Sentinels_kjl_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl
         AI0c.Sentinels.Kjl
  := @AI0c.Sentinels.kjl_design.
Definition Sentinels_kjl_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg) AI0c.Sentinels.Kjl
  := @AI0c.Sentinels.kjl_calls.
Definition Sentinels_kjl_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Sentinels.Ergl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)) AI0c.Sentinels.Kjl
  := @AI0c.Sentinels.kjl_treatment.
Definition Sentinels_dsjl_reaches_body :
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl
         AI0c.Split.d1
  := @AI0c.Sentinels.dsjl_reaches_body.
Definition Sentinels_dsjl_own_clean :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.AI0c.Reach AI0c.Sentinels.Rjl
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c ->
         ~ AI0c.AI0c.dstuck AI0c.Sentinels.Rjl lg c
  := @AI0c.Sentinels.dsjl_own_clean.
Definition Sentinels_dsjl_first_clean :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.Rjl),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rjl
         (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Split.d1)))) c ->
         ~ AI0c.AI0c.dstuck AI0c.Sentinels.Rjl lg c
  := @AI0c.Sentinels.dsjl_first_clean.
Definition Sentinels_dsjl_pass1 :
         AI0c.AI0c.Pass AI0c.Sentinels.Ergl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.d1
         (PS.Values.io_fs (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy AI0c.Split.d1))
         (AI0c.AI0c.PO 0 true None [AI0c.Sentinels.aux1])
  := @AI0c.Sentinels.dsjl_pass1.
Definition Sentinels_dsjl_runs :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.LRunsAs AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         AI0c.Split.d1 AI0c.AI0c.RConfirm [AI0c.Sentinels.aux1]
  := @AI0c.Sentinels.dsjl_runs.
Definition Sentinels_dsjl_at_call :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.dstuck AI0c.Sentinels.Rjl lg
         {|
         AI0c.Split.sc_pc := 4;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 [AI0c.Sentinels.aux1]
         |}
  := @AI0c.Sentinels.dsjl_at_call.
Definition Sentinels_dsjl_jump_reach :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs))
         {|
         AI0c.Split.sc_pc := 4;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs
         |}
  := @AI0c.Sentinels.dsjl_jump_reach.
Definition Sentinels_dsjl_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.Rjl -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.Rjl -> AI0c.AI0c.conf AI0c.Sentinels.Rjl -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d1 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Ergl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rjl lg Inv same_obs battery members
  := @AI0c.Sentinels.dsjl_no_pass.
Definition Sentinels_dsjl_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)) /\
         AI0c.AI0c.Treatment AI0c.Sentinels.Ergl AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg)) AI0c.Sentinels.Kjl /\
         AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Split.Lsplit AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl
         [] /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl
         AI0c.Split.d1 /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl AI0c.Split.d1 fs ->
         forall c : AI0c.AI0c.conf AI0c.Sentinels.Rjl,
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.Rjl lg
         (AI0c.AI0c.start AI0c.Sentinels.Rjl (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.Rjl c) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.Rjl AI0c.Sentinels.Kjl AI0c.Split.d1) =
         false
  := @AI0c.Sentinels.dsjl_weak.
Definition Sentinels_r2_step_eq : forall c : AI0c.Split.SC,
  @AI0c.Sentinels.r2_step c =
  (match AI0c.Split.sc_pc c with
   | 0 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 1;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := fst (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_col := snd (AI0c.Split.pos_of (PS.Values.io_stdin (AI0c.Split.sc_io c)));
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 1 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 2;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 2 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 3;
           AI0c.Split.sc_bit := AI0c.Split.pre_bit (PS.Values.io_stdin (AI0c.Split.sc_io c));
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 3 =>
       if AI0c.Split.sc_bit c
       then
        AI0c.AI0c.SNext
          {|
            AI0c.Split.sc_pc := 4;
            AI0c.Split.sc_bit := true;
            AI0c.Split.sc_line := AI0c.Split.sc_line c;
            AI0c.Split.sc_col := AI0c.Split.sc_col c;
            AI0c.Split.sc_io := AI0c.Split.sc_io c
          |}
       else
        AI0c.AI0c.SHalted 0
          (AI0c.Sentinels.hst 0 true (PS.Values.io_fs (AI0c.Split.sc_io c)) (AI0c.Split.sc_io c))
   | 4 =>
       AI0c.AI0c.SNext
         {|
           AI0c.Split.sc_pc := 5;
           AI0c.Split.sc_bit := false;
           AI0c.Split.sc_line := AI0c.Split.sc_line c;
           AI0c.Split.sc_col := AI0c.Split.sc_col c;
           AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
   | 5 =>
       if AI0c.Split.sc_bit c
       then
        AI0c.AI0c.SNext
          {|
            AI0c.Split.sc_pc := 6;
            AI0c.Split.sc_bit := true;
            AI0c.Split.sc_line := AI0c.Split.sc_line c;
            AI0c.Split.sc_col := AI0c.Split.sc_col c;
            AI0c.Split.sc_io := AI0c.Split.sc_io c
          |}
       else
        AI0c.AI0c.SHalted 0
          (AI0c.Sentinels.hst 0 true (PS.Values.io_fs (AI0c.Split.sc_io c)) (AI0c.Split.sc_io c))
   | S (S (S (S (S (S _wc1))))) =>
       AI0c.AI0c.SHalted 0
         (AI0c.Sentinels.hst 0 true (PS.Values.io_fs (AI0c.Split.sc_io c)) (AI0c.Split.sc_io c))
   end)
  := fun c => eq_refl.
Definition Sentinels_r2_dout_eq : forall (_wc1 : AI0c.AI0c.Legality) (c : AI0c.Split.SC)
         (o : AI0c.AI0c.DOut AI0c.Split.SC),
  @AI0c.Sentinels.r2_dout _wc1 c o =
  ((AI0c.Split.sc_pc c = 2 \/ AI0c.Split.sc_pc c = 4) /\
   match o with
   | AI0c.AI0c.DRet c' =>
       AI0c.Split.sc_pc c' = S (AI0c.Split.sc_pc c) /\
       AI0c.Split.sc_line c' = AI0c.Split.sc_line c /\
       AI0c.Split.sc_col c' = AI0c.Split.sc_col c /\ AI0c.Split.sc_io c' = AI0c.Split.sc_io c
   | AI0c.AI0c.DHalt _wc1 _wc2 => False
   end)
  := fun _wc1 c o => eq_refl.
Definition Sentinels_R2j_eq :
  @AI0c.Sentinels.R2j =
  ({|
     AI0c.AI0c.conf := AI0c.Split.SC;
     AI0c.AI0c.store :=
       fun c : AI0c.Split.SC =>
       {|
         PS.Values.heap := PArray.make 4 PS.Values.empty_block;
         PS.Values.hp := AI0c.Split.sc_line c;
         PS.Values.fp := AI0c.Split.sc_col c;
         PS.Values.fsp := Z.of_nat (AI0c.Split.sc_pc c);
         PS.Values.st_io := AI0c.Split.sc_io c
       |};
     AI0c.AI0c.start :=
       fun x : PS.Values.io =>
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |};
     AI0c.AI0c.step := AI0c.Sentinels.r2_step;
     AI0c.AI0c.dispatch :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => Some None
       | S (S _wc1) => None
       end;
     AI0c.AI0c.lev := fun _wc2 : AI0c.Split.SC => None;
     AI0c.AI0c.scan := fun _wc3 : AI0c.Split.SC => None;
     AI0c.AI0c.pb := fun _wc4 : AI0c.Split.SC => None;
     AI0c.AI0c.dret :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => None
       | 3 => Some AI0c.AI0c.DLine
       | 4 => None
       | 5 => Some AI0c.AI0c.DLine
       | S (S (S (S (S (S _wc5))))) => None
       end;
     AI0c.AI0c.dcall :=
       fun c : AI0c.Split.SC =>
       match AI0c.Split.sc_pc c with
       | 0 => None
       | 1 => None
       | 2 => Some AI0c.AI0c.DLine
       | 3 => None
       | 4 => Some AI0c.AI0c.DLine
       | 5 => None
       | 6 => Some AI0c.AI0c.DLine
       | S (S (S (S (S (S (S _wc6)))))) => None
       end;
     AI0c.AI0c.dout := AI0c.Sentinels.r2_dout;
     AI0c.AI0c.dstuck := fun (_wc7 : AI0c.AI0c.Legality) (c : AI0c.Split.SC) => AI0c.Split.sc_pc c = 6
   |})
  := eq_refl.
Definition Sentinels_r2j_halts_from_start :
         forall x : PS.Values.io,
         AI0c.AI0c.HaltsBefore AI0c.Sentinels.R2j
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.R2j => False)
         (fun _wc2 : AI0c.AI0c.conf AI0c.Sentinels.R2j => True)
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
         (fst
         (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout
         AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg2_pout x))
         (snd
         (AI0c.Sentinels.ct_fin AI0c.Sentinels.rg_own AI0c.Sentinels.rg_hout
         AI0c.Sentinels.rg2_cont AI0c.Sentinels.rg2_pout x))
  := @AI0c.Sentinels.r2j_halts_from_start.
Definition Sentinels_r2j_ai7 :
         AI0c.AI0c.ai7_agrees_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.R2j
  := @AI0c.Sentinels.r2j_ai7.
Definition Sentinels_r2j_height :
         forall c c1 : AI0c.AI0c.conf AI0c.Sentinels.R2j,
         AI0c.AI0c.step AI0c.Sentinels.R2j c = AI0c.AI0c.SNext c1 ->
         AI0c.AI0c.HeightStep AI0c.Split.Lsplit AI0c.Sentinels.R2j c c1
  := @AI0c.Sentinels.r2j_height.
Definition Sentinels_r2j_lev :
         AI0c.AI0c.lev_coherent_stmt AI0c.Split.Lsplit AI0c.Sentinels.R2j
  := @AI0c.Sentinels.r2j_lev.
Definition Sentinels_r2j_hist :
         forall c : AI0c.AI0c.conf AI0c.Sentinels.R2j,
         AI0c.AI0c.hist_ok AI0c.Split.Lsplit AI0c.Sentinels.R2j c
  := @AI0c.Sentinels.r2j_hist.
Definition Sentinels_r2j_admissible :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg))
  := @AI0c.Sentinels.r2j_admissible.
Definition Sentinels_r2j_start_not_body :
         forall (d : AI0c.AI0c.Doc) (x : PS.Values.io),
         ~
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j d
         {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.r2j_start_not_body.
Definition Sentinels_r2j_c1_body_start :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.step AI0c.Sentinels.R2j
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) =
         AI0c.AI0c.SNext
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |} /\
         AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j d
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.r2j_c1_body_start.
Definition Sentinels_r2j_a0_until :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until AI0c.Sentinels.R2j (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.R2j => True)
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs))
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.r2j_a0_until.
Definition Sentinels_r2j_body_first :
         forall (d : AI0c.AI0c.Doc) (fs : AI0c.AI0c.fsnap) (c : AI0c.AI0c.conf AI0c.Sentinels.R2j)
         (bl bc : Z),
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) = Some (bl, bc) ->
         AI0c.AI0c.Until AI0c.Sentinels.R2j (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j d)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.R2j => True)
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         c =
         {|
         AI0c.Split.sc_pc := 1;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := bl;
         AI0c.Split.sc_col := bc;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs
         |}
  := @AI0c.Sentinels.r2j_body_first.
Definition Sentinels_r2j_kparse_pinned :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until AI0c.Sentinels.R2j (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j cfg)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.R2j => True)
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.body_pos (AI0c.AI0c.d_main d) <> None /\
         AI0c.AI0c.Until AI0c.Sentinels.R2j (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j cfg)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.R2j =>
         ~ AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j d y)
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.r2j_kparse_pinned.
Definition Sentinels_r2j_kparse_after :
         forall (d cfg : AI0c.AI0c.Doc) (B : unit) (fs : AI0c.AI0c.fsnap)
         (c : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.Split.kparse d = Some (cfg, B) ->
         AI0c.AI0c.Until AI0c.Sentinels.R2j (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j cfg)
         (fun _wc1 : AI0c.AI0c.conf AI0c.Sentinels.R2j => True)
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c ->
         AI0c.AI0c.Until AI0c.Sentinels.R2j (AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j cfg)
         (fun y : AI0c.AI0c.conf AI0c.Sentinels.R2j => ~ AI0c.AI0c.DecCall AI0c.Sentinels.R2j y)
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy d fs)) c
  := @AI0c.Sentinels.r2j_kparse_after.
Definition Sentinels_r2j_doutD :
         forall (lg : AI0c.AI0c.Legality) (c : AI0c.AI0c.conf AI0c.Sentinels.R2j)
         (o : AI0c.AI0c.DOut (AI0c.AI0c.conf AI0c.Sentinels.R2j)),
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg c o ->
         (AI0c.Split.sc_pc c = 2 \/ AI0c.Split.sc_pc c = 4) /\
         match o with
         | AI0c.AI0c.DRet c' =>
         c' =
         {|
         AI0c.Split.sc_pc := S (AI0c.Split.sc_pc c);
         AI0c.Split.sc_bit := AI0c.Split.sc_bit c';
         AI0c.Split.sc_line := AI0c.Split.sc_line c;
         AI0c.Split.sc_col := AI0c.Split.sc_col c;
         AI0c.Split.sc_io := AI0c.Split.sc_io c
         |}
         | AI0c.AI0c.DHalt _wc1 _wc2 => False
         end
  := @AI0c.Sentinels.r2j_doutD.
Definition Sentinels_r2j_doutD_ret :
         forall (lg : AI0c.AI0c.Legality) (pc : nat) (l co : Z)
         (x : PS.Values.io) (b : bool),
         pc = 2 \/ pc = 4 ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         {|
         AI0c.Split.sc_pc := pc;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |}
         (AI0c.AI0c.DRet
         {|
         AI0c.Split.sc_pc := S pc;
         AI0c.Split.sc_bit := b;
         AI0c.Split.sc_line := l;
         AI0c.Split.sc_col := co;
         AI0c.Split.sc_io := x
         |})
  := @AI0c.Sentinels.r2j_doutD_ret.
Definition Sentinels_CR2_eq : forall (x : PS.Values.io) (c : AI0c.Split.SC),
  @AI0c.Sentinels.CR2 x c =
  (AI0c.Split.sc_io c = x /\
   match AI0c.Split.sc_pc c with
   | 0 =>
       c =
       {|
         AI0c.Split.sc_pc := 0;
         AI0c.Split.sc_bit := false;
         AI0c.Split.sc_line := 0;
         AI0c.Split.sc_col := 0;
         AI0c.Split.sc_io := x
       |}
   | S _wc1 =>
       AI0c.Split.sc_pc c <= 6 /\
       AI0c.Split.sc_line c = fst (AI0c.Split.pos_of (PS.Values.io_stdin x)) /\
       AI0c.Split.sc_col c = snd (AI0c.Split.pos_of (PS.Values.io_stdin x))
   end)
  := fun x c => eq_refl.
Definition Sentinels_r2j_cr_step :
         forall (x : PS.Values.io) (c : AI0c.Split.SC) (c' : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.Sentinels.CR2 x c ->
         AI0c.AI0c.step AI0c.Sentinels.R2j c = AI0c.AI0c.SNext c' -> AI0c.Sentinels.CR2 x c'
  := @AI0c.Sentinels.r2j_cr_step.
Definition Sentinels_r2j_cr_jump :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io) (c : AI0c.Split.SC)
         (c' : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.Sentinels.CR2 x c ->
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg c (AI0c.AI0c.DRet c') ->
         AI0c.Sentinels.CR2 x c'
  := @AI0c.Sentinels.r2j_cr_jump.
Definition Sentinels_r2j_cr_lreach :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c c' : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.R2j lg c c' ->
         AI0c.Sentinels.CR2 x c -> AI0c.Sentinels.CR2 x c'
  := @AI0c.Sentinels.r2j_cr_lreach.
Definition Sentinels_r2j_lreach_cr :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io)
         (c : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.R2j lg (AI0c.AI0c.start AI0c.Sentinels.R2j x) c ->
         AI0c.Sentinels.CR2 x c
  := @AI0c.Sentinels.r2j_lreach_cr.
Definition Sentinels_r2j_cr_halts :
         forall (x : PS.Values.io) (c : AI0c.Split.SC),
         AI0c.Sentinels.CR2 x c -> AI0c.AI0c.Halts AI0c.Sentinels.R2j c
  := @AI0c.Sentinels.r2j_cr_halts.
Definition Sentinels_r2j_twin_pos :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg c c' ->
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.r2j_twin_pos.
Definition Sentinels_r2j_rst_pos :
         forall (lg : AI0c.AI0c.Legality) (c c' : AI0c.Split.SC),
         Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg) c c' ->
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' /\
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' /\
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' /\ AI0c.Split.sc_io c = AI0c.Split.sc_io c'
  := @AI0c.Sentinels.r2j_rst_pos.
Definition Sentinels_r2j_closed :
         forall (lg : AI0c.AI0c.Legality) (P : AI0c.Split.SC -> Prop),
         (forall c c' : AI0c.Split.SC,
         AI0c.Split.sc_pc c = AI0c.Split.sc_pc c' ->
         AI0c.Split.sc_line c = AI0c.Split.sc_line c' ->
         AI0c.Split.sc_col c = AI0c.Split.sc_col c' ->
         AI0c.Split.sc_io c = AI0c.Split.sc_io c' ->
         (AI0c.Split.sc_pc c <> 3 ->
         AI0c.Split.sc_pc c <> 5 -> AI0c.Split.sc_bit c = AI0c.Split.sc_bit c') ->
         P c -> P c') ->
         AI0c.AI0c.ObsClosed AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)) P
  := @AI0c.Sentinels.r2j_closed.
Definition Sentinels_K2j_eq :
  @AI0c.Sentinels.K2j =
  ({|
     AI0c.AI0c.kA := nat;
     AI0c.AI0c.kF := unit;
     AI0c.AI0c.kWr := nat;
     AI0c.AI0c.kSK := nat;
     AI0c.AI0c.kG := unit;
     AI0c.AI0c.kAV := unit;
     AI0c.AI0c.kCfg := AI0c.AI0c.Doc;
     AI0c.AI0c.kBody := unit;
     AI0c.AI0c.kCopyId := unit;
     AI0c.AI0c.k_parse := AI0c.Split.kparse;
     AI0c.AI0c.k_init_files := fun _wc1 : AI0c.AI0c.Doc => tt;
     AI0c.AI0c.k_a0 := fun (_wc2 : AI0c.AI0c.Doc) (_wc3 : unit) => Some 1;
     AI0c.AI0c.k_apply := fun _wc4 w : nat => w;
     AI0c.AI0c.k_files := fun _wc5 : nat => tt;
     AI0c.AI0c.k_cut :=
       fun (_wc6 : unit) (a : nat) =>
       AI0c.AI0c.CutSeg {| AI0c.AI0c.sg_kind := a; AI0c.AI0c.sg_args := [] |};
     AI0c.AI0c.k_cache :=
       [({| AI0c.AI0c.key_kind := 1; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 2 (fun _wc7 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 2; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 3 (fun _wc8 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 3; AI0c.AI0c.key_reads := [] |},
         [(tt,
           AI0c.AI0c.Branches (AI0c.AI0c.BEnd (AI0c.AI0c.AExact 0 true None 0))
             [AI0c.AI0c.BPost 4 (fun _wc9 : nat => [])])]);
        ({| AI0c.AI0c.key_kind := 4; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Post 5 (fun _wc10 : nat => []))]);
        ({| AI0c.AI0c.key_kind := 5; AI0c.AI0c.key_reads := [] |},
         [(tt,
           AI0c.AI0c.Branches (AI0c.AI0c.BEnd (AI0c.AI0c.AExact 0 true None 0))
             [AI0c.AI0c.BPost 6 (fun _wc11 : nat => [])])]);
        ({| AI0c.AI0c.key_kind := 6; AI0c.AI0c.key_reads := [] |},
         [(tt, AI0c.AI0c.Ends 0 true None 0)])];
     AI0c.AI0c.k_key_agrees := fun (_wc12 : nat) (_wc13 : AI0c.AI0c.Key nat unit) => true;
     AI0c.AI0c.k_sk_eqb := Nat.eqb;
     AI0c.AI0c.k_geval := fun (_wc14 : unit) (_wc15 : nat) (_wc16 : AI0c.AI0c.Seg nat) => Some true;
     AI0c.AI0c.k_cap_ok :=
       fun (_wc17 : nat) (dl : AI0c.AI0c.Delta) =>
       match dl with
       | [] => true
       | _wc18 :: _wc19 => false
       end;
     AI0c.AI0c.k_depth := fun _wc20 : nat => 1;
     AI0c.AI0c.k_open := fun _wc21 : nat => [];
     AI0c.AI0c.k_popped := fun _wc22 : nat => None;
     AI0c.AI0c.k_copies := fun _wc23 : nat => [];
     AI0c.AI0c.k_fuel := 20;
     AI0c.AI0c.k_gamma :=
       fun (a : nat) (c : AI0c.AI0c.conf AI0c.Sentinels.R2j) => AI0c.Split.sc_pc c = a;
     AI0c.AI0c.k_gamma_files := fun (_wc24 : unit) (_wc25 : AI0c.AI0c.fsnap) => True;
     AI0c.AI0c.k_av_gamma :=
       fun (_wc26 : unit) (_wc27 : AI0c.AI0c.obsloc) (_wc28 : PS.Values.state) => True;
     AI0c.AI0c.k_gmean :=
       fun (_wc29 : unit) (_wc30 : AI0c.AI0c.conf AI0c.Sentinels.R2j) (_wc31 : AI0c.AI0c.Seg nat) => True;
     AI0c.AI0c.k_occurs :=
       fun (_wc32 : unit) (u : AI0c.AI0c.Seg nat) (c : AI0c.AI0c.conf AI0c.Sentinels.R2j) =>
       AI0c.AI0c.sg_args u = [] /\ AI0c.Split.sc_pc c = AI0c.AI0c.sg_kind u;
     AI0c.AI0c.k_segend :=
       fun (_wc33 : unit) (_wc34 : AI0c.AI0c.Seg nat) (_wc35 _wc36 : AI0c.AI0c.conf AI0c.Sentinels.R2j) => False;
     AI0c.AI0c.k_body_start :=
       fun (d : AI0c.AI0c.Doc) (_wc37 : unit) (c : AI0c.AI0c.conf AI0c.Sentinels.R2j) =>
       AI0c.AI0c.BodyStart AI0c.Split.Lsplit AI0c.Sentinels.R2j d c;
     AI0c.AI0c.k_inst :=
       fun d : AI0c.AI0c.Doc =>
       {|
         AI0c.AI0c.inst_rev := AI0c.AI0c.e_rev AI0c.Sentinels.Erg2;
         AI0c.AI0c.inst_char_signed := PS.Values.io_char_signed (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_tree := AI0c.AI0c.w_tree_digest AI0c.Toy.Wtoy (AI0c.AI0c.w_doc_io AI0c.Toy.Wtoy d);
         AI0c.AI0c.inst_fs := AI0c.AI0c.fs_exact
       |};
     AI0c.AI0c.k_copy_ptr := fun (_wc38 : AI0c.AI0c.conf AI0c.Sentinels.R2j) (_wc39 : unit) => None
   |})
  := eq_refl.
Definition Sentinels_k2j_decides :
         AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.R2j AI0c.Sentinels.K2j AI0c.Split.d1 =
         AI0c.AI0c.KReady
  := @AI0c.Sentinels.k2j_decides.
Definition Sentinels_k2j_obligations :
         AI0c.AI0c.Obligations AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.R2j AI0c.Sentinels.K2j
  := @AI0c.Sentinels.k2j_obligations.
Definition Sentinels_k2j_design :
         AI0c.AI0c.DesignRequirements AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j
         AI0c.Sentinels.K2j
  := @AI0c.Sentinels.k2j_design.
Definition Sentinels_k2j_calls :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.CallsCovered AI0c.Sentinels.Oh AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg) AI0c.Sentinels.K2j
  := @AI0c.Sentinels.k2j_calls.
Definition Sentinels_k2j_treatment :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.R2j lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)) AI0c.Sentinels.K2j
  := @AI0c.Sentinels.k2j_treatment.
Definition Sentinels_dsj2_one_jump_clean :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap)
         (c1 c2 c : AI0c.AI0c.conf AI0c.Sentinels.R2j),
         AI0c.AI0c.Reach AI0c.Sentinels.R2j
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c1 ->
         c2 = c1 \/
         AI0c.AI0c.dcall AI0c.Sentinels.R2j c1 <> None /\
         AI0c.AI0c.doutD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg c1 (AI0c.AI0c.DRet c2) ->
         AI0c.AI0c.Reach AI0c.Sentinels.R2j c2 c -> ~ AI0c.AI0c.dstuck AI0c.Sentinels.R2j lg c
  := @AI0c.Sentinels.dsj2_one_jump_clean.
Definition Sentinels_dsj2_jump_reach :
         forall (lg : AI0c.AI0c.Legality) (fs : AI0c.AI0c.fsnap),
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs))
         {|
         AI0c.Split.sc_pc := 6;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs
         |}
  := @AI0c.Sentinels.dsj2_jump_reach.
Definition Sentinels_dsj2_at_call :
         forall (lg : AI0c.AI0c.Legality) (x : PS.Values.io),
         AI0c.AI0c.dstuck AI0c.Sentinels.R2j lg
         {|
         AI0c.Split.sc_pc := 6;
         AI0c.Split.sc_bit := true;
         AI0c.Split.sc_line := 1;
         AI0c.Split.sc_col := 17;
         AI0c.Split.sc_io := x
         |}
  := @AI0c.Sentinels.dsj2_at_call.
Definition Sentinels_dsj2_no_pass :
         forall (lg : AI0c.AI0c.Legality) (Inv : AI0c.AI0c.conf AI0c.Sentinels.R2j -> Prop)
         (same_obs : AI0c.AI0c.conf AI0c.Sentinels.R2j -> AI0c.AI0c.conf AI0c.Sentinels.R2j -> Prop)
         (battery : list AI0c.AI0c.Witness) (members : list AI0c.AI0c.Doc),
         In AI0c.Split.d1 members ->
         ~
         AI0c.AI0c.ai0c_pass_stmt AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.R2j lg Inv same_obs battery members
  := @AI0c.Sentinels.dsj2_no_pass.
Definition Sentinels_dsj2_reaches_body :
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j AI0c.Sentinels.K2j
         AI0c.Split.d1
  := @AI0c.Sentinels.dsj2_reaches_body.
Definition Sentinels_dsj2_weak :
         forall lg : AI0c.AI0c.Legality,
         AI0c.AI0c.ObsAdmissible AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)) /\
         AI0c.AI0c.Treatment AI0c.Sentinels.Erg2 AI0c.Sentinels.Oh AI0c.Toy.Wtoy AI0c.Split.Lsplit
         AI0c.Sentinels.R2j lg
         (AI0c.AI0c.LReached AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)
         (Coq.Relations.Relation_Operators.clos_refl_sym_trans AI0c.Split.SC
         (AI0c.AI0c.twinD AI0c.Split.Lsplit AI0c.Sentinels.R2j lg)) AI0c.Sentinels.K2j /\
         AI0c.AI0c.ai0c_no_contradiction_stmt AI0c.Split.Lsplit AI0c.Sentinels.R2j AI0c.Sentinels.K2j
         [] /\
         AI0c.AI0c.ReachesBody AI0c.Toy.Wtoy AI0c.Split.Lsplit AI0c.Sentinels.R2j AI0c.Sentinels.K2j
         AI0c.Split.d1 /\
         (forall fs : AI0c.AI0c.fsnap,
         AI0c.AI0c.KPass AI0c.Split.Lsplit AI0c.Sentinels.R2j AI0c.Sentinels.K2j AI0c.Split.d1 fs ->
         forall c : AI0c.AI0c.conf AI0c.Sentinels.R2j,
         AI0c.AI0c.LReach AI0c.Split.Lsplit AI0c.Sentinels.R2j lg
         (AI0c.AI0c.start AI0c.Sentinels.R2j (AI0c.AI0c.pass_io AI0c.Toy.Wtoy AI0c.Split.d1 fs)) c ->
         AI0c.AI0c.Halts AI0c.Sentinels.R2j c) /\
         AI0c.AI0c.is_outside
         (AI0c.AI0c.decide_doc AI0c.Split.Lsplit AI0c.Sentinels.R2j AI0c.Sentinels.K2j AI0c.Split.d1) =
         false
  := @AI0c.Sentinels.dsj2_weak.
