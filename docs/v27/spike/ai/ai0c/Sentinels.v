(* AI-0c part 1, version 25: SENTINELS (reviews 8-21, the design checks of version 19's parts 1 and 2, in §O (c)'s
   version 19, part 3 block and §R (e), of version 20's part 2, in §R (h) and §O (h), and of version 21's part 2, in
   §O (l) to (n); review 20's, in §O (i) to (k) and §R (i), (j); review 21's, in §O (o)). What each section PROVES is
   said below, and no more is claimed here.
   VERSION 25, FIX PART (the design check of parts 1 and 2, C R25D-6 LOW): this header and row B15b's text, no
   statement. TABLE (B)'S READING, which every credit of that table rests on, is the one its probes state (version
   24's Cells24.v, B15bProbe.v, B15bReading.v): a weakening of NoCapOut is DecisionSplit with NoCapOut not asked
   wherever the condition holds of the split pass's role and start files, the role's index and LLoopPass's being
   existential, so a pass lying at the cell's case by SOME derivation drops the conjunct. Table (A)'s reading, stated
   in version 24's part 2 paragraph below, is the other one: a pass lying at the cell's case and at another case of
   the axis keeps the conjunct. The two differ where a witness's split pass lies at two cases: B15's own row says
   that this is not proved of its witnesses, and for row B15b's four RConfirm cells it is measured:
   pq_split_conf_after_retry2's confirming pass from fsD also follows the FIRST retry pass, B15's case (the design
   check's ~/.cache/lp-ai0c/v25/coq/tree/probes/B15bReading.v, adopted, compiled on this commit's Coq files, Coq's
   primitives only), so those four cells are refuted under table (B)'s reading and have no sentinel shown under table
   (A)'s. The credit file says so cell by cell (~/.cache/lp-ai0c/v25/coq/cells_credit.tsv, by
   ~/.cache/lp-ai0c/v25/coq/gen/tables25.py credit): PLANT 66, NO SENTINEL 276, NO SENTINEL (unmeasured) 462,
   JUDGMENT 21, of 825 cells; under table (A)'s reading for those four, PLANT 62 and NO SENTINEL 280
   (~/.cache/lp-ai0c/v25/coq/gen/credit_counts25.txt).
   VERSION 25, PART 2 (review 24's R24K-1 and R24C-4, LOW; brief section 2.4 and 2.5): this header and the tables'
   text, no statement. ROW B15b: review 24's definitional probe ~/.cache/lp-ai0c/v25/coq/tree/probes/B15bProbe.v (its
   killmeaning lens's file, byte-copied, compiled on a copy of this commit's Coq files: rc 0, Coq's primitives only)
   proves Rpp k's split on its second retry pass (pp_split_retry2) and Rpq k's split on the confirming pass after its
   second retry pass (pq_split_conf_after_retry2), each in the DecisionSplit and DecisionSplitV forms with the row's
   weakening, so pp_no_split and pq_no_split refute 8 of the row's 12 cells; the other 4, llp_next with k = S (S _),
   are no pass (S k < max_passes = 3). THE J8a LINE now says what this header's version 24 paragraph and the credit
   file say: DecisionSplitV's six J8a kinds are credited by V1Probe.v, a compiled probe (R24C-4). The credit file
   ~/.cache/lp-ai0c/v25/coq/cells_credit.tsv (~/.cache/lp-ai0c/v25/coq/gen/tables25.py credit; counts in
   ~/.cache/lp-ai0c/v25/coq/gen/credit_counts25.txt): PLANT 66, NO SENTINEL 276, NO SENTINEL (unmeasured) 462,
   JUDGMENT 21, of 825 cells; B15b leaves the no-sentinel list.
   VERSION 24, FIX PART (version 24's design check, R24D-8 LOW; brief rule 4): this header and the last item of the
   tables' no-sentinel list, no statement. THE CELLS THAT PART 2 LEFT WITH VERSION 23'S CREDIT AND NO MEASUREMENT
   CARRY NO CREDIT NOW: ~/.cache/lp-ai0c/v24/coq/cells_credit.tsv marks each NO SENTINEL (unmeasured), 462 cells, and
   the tables' no-sentinel list names the class. A row's sentinel and its measurement stand as the tables give them,
   for the row's own weakening; what is withdrawn is the count of that measurement for every cell the map's rule puts
   on the row. The design check's three probes are adopted and compiled (~/.cache/lp-ai0c/v24/coq/probes/V1Probe.v,
   M1Probe.v, B22Probe.v; definitional probes, Coq's primitives only) and credit 10 cells: DecisionSplitV's six J8a
   kinds (V1Probe.v, where part 2 had an argument and no compiled proof), row B14's two RLoop k cells (M1Probe.v:
   m1_loop) and two cells of row B22 (B22Probe.v: b22_v_compiles, b22_v_fails). The credit file's counts: PLANT 58, NO
   SENTINEL 284, NO SENTINEL (unmeasured) 462, JUDGMENT 21, of 825 cells
   (~/.cache/lp-ai0c/v24/coq/gen/credit_counts.txt; ~/.cache/lp-ai0c/v24/coq/cells_arguments.txt). NOT DONE: a plant
   of each such cell's own weakening, or a lemma compiled for its row's class.
   VERSION 24, PART 2 (review 23, R23P-3 and R23K-4 LOW; brief rule 4): this header only, no statement. A cell is
   credited to a sentinel by a measurement: review 23's J8aCells.v and ConfirmAfterRetryProbe.v are adopted, and
   ~/.cache/lp-ai0c/v24/coq/probes/Cells24.v (definitional probes on this tree, Coq's primitives only) states each
   pass-index and J8a weakening of table (A) as the PASS with the dstuck conjunct asked only where a predicate of the
   pass's start files holds, and each of table (B)'s as DecisionSplit and DecisionSplitV with NoCapOut not asked
   where a condition holds. What it measures: THE THREE PASS-INDEX CELLS SPLIT OFF ROW A4 (a first retry pass alone,
   a second retry pass, a confirming pass after a retry pass) have no sentinel: row A4b; THE FIRST PASS'S CELLS,
   which version 23 credited to row A2, have none either under the reading used: row A2b; row A2 is no cell's (a
   union of two cases); J8a's line gives every cell kind's fate, 16 of table (A)'s 24 cells having no sentinel; table
   (B)'s RLoop and RConfirm k cells are on rows B15 (probed), B15b (no sentinel shown) and B16 (probed). The reading:
   LTwinsHalt's dstuck conjunct has no role argument, so a pass-index weakening of it is a predicate of the start
   files; a pass lying at the cell's case and at another case keeps the conjunct. NOT DONE in part 2: the cells
   of the other rows had no plant of the cell's own weakening and no class argument; part 2 let them keep version 23's
   credit, which rule 4 does not allow (the fix part, above). The tables are
   ~/.cache/lp-ai0c/v24/coq/gen/tables24.py's rendering (map, exit 0: 825 cells, 756 onto rows, 69 judged J8; 52 cells
   on another row than in version 23, gen/cellmap24.tsv).
   VERSION 23, PART 2 (review 22, R22K-2, VK-1, R22C-5 LOW; brief §2.5, §2.6): this header only, no statement: J8a's
   text, in the rule and in the tables' J8a line, restated (a retry pass's earlier pass with pdf true cannot occur
   under -halt-on-error; a confirming pass's is refuted by cap_no_split, review 22's J8aProbe.v; the case set aside
   with no sentinel is a confirming pass after an earlier pass that ended 0 and wrote no PDF; the toys' halting
   states tallied by exit status, ~/.cache/lp-ai0c/v23/coq/j8a/tally.py); rows B23, B24 and B24b cite their probe
   files under probes/src/, where they are. The tables are ~/.cache/lp-ai0c/v23/coq/gen/tables23.py's rendering,
   its map equal to version 22's but for J8a's text (gen/mapcmp.txt).
   VERSION 22, PART 2 (review 21, R21K-1, R21P-1 LOW; brief §0.4, §2.1): at the end, §O (o): an overflow on a split
   pass whose PATH TO THE SPLIT CALL, and whose EARLIER PASSES' PATHS, pass one configuration of every observation
   field's every case, pb Some true first (the family Rpo out k and its members Rpp k and Rpq k; pp_no_split,
   pq_no_split, pp_no_kill, pq_no_kill, with pp_pair_retry, pp_pair_confirm, pq_pair_confirm2, po_events,
   po_lreach_mid), which NoCapOut asked only where no page builder entry lies on the path to the split call (review
   21's PathProbe.v, DSP and DSPV), or only where the earlier pass's path, or the path of the pass before it, passes
   none, makes false. THE DERIVATION RULE IS APPLIED THE SAME WAY TO EVERY BINDER: rule (iii) at every configuration
   a run relation binds, in every predicate (version 21 applied it to (A)'s path to the dstuck call and (B)'s run from
   a return alone, R21K-1), match patterns' variables walked as binders, and the cells version 21's mapping sent to
   NOAXIS judged by the rule's stated judgment J8 (R21P-1); the tables gain A23, B23, B24, B24b and B25, A22 and B9
   are restated, and A6 cites review 21's probes for its cells 0 and 1. The section is at the end of the file.
   VERSION 22, FIX PART (the design check of part 2, C R22D-1, C R22D-2, C R22D-4 LOW; their dispositions
   ~/.cache/lp-ai0c/v22/fix/dcheck_dispositions.txt): this header only, no statement: the derivation rule says which
   relations rule (ii) enters (through a binder of abstract type, so GradedOut and GradedIn are Printed and never
   entered) and which are run relations (those whose one case's head is a generic one: LReach and LProtocol), as the
   script applies it (C R22D-1, C R22D-4); the self-test's COVERAGE: every application of a run relation to a
   configuration in the definitions the tables' terms apply is walked, or the same application as one walked
   (GradedIn's from a return is SplitPass's), and the declines of a relation entered above on the same path are SKIP
   lines of their own, SKIP-TWICE (~/.cache/lp-ai0c/v22/fix/coq/derive/derive.py: cells.tsv equal to part 2's); and J8a
   names the realistic cases it sets aside, which no sentinel refutes (C R22D-2, an owner item; the tables' J8a line from
   ~/.cache/lp-ai0c/v22/fix/coq/gen/tables22fix.py, its map equal to part 2's but for that text: cellmap.fix.tsv).
   VERSION 21, FIX PART (the design check of part 2, C R21D-1 MEDIUM, C R21D-2 to C R21D-6 LOW; their dispositions
   ~/.cache/lp-ai0c/v21/fix/dcheck_dispositions.txt): at the end, §O (l): a split call reached ONLY THROUGH A JUMP, its
   own outcome overflowing and its doutD outcome compiling, for every kind of the jump's call (Rjc kj; jc_no_split,
   jc_no_kill, with jc_pair, jc_not_reach4), which NoCapOut asked only at calls pdfTeX's own steps reach (the check's
   B20) makes false; §O (m): an outcome whose split pass overflows and which is GRADED VCompiles, its retry compiling
   (Rgv; gv_no_split, gv_no_kill, with gv_graded, gv_pair), which NoCapOut asked only of outcomes graded as failing
   (B22v) makes false; §O (n): §O (e)'s lp_split with CapErrO's None case stated in its own proof (lpn_split), which
   that case made True (C12) makes false. The tables' rows B20, B22 and C12 gain those sentinels and their probes; the
   jump counts map 0 and 1 to A6 and n > 1 to A8 (A9, a cut inside the cell n > 1, is beyond the derivation); B20 and
   B21 are split by the cells no toy covers (B20b, B21b, B21c: NO SENTINEL, with the reason); A20 and A21 say that their
   weakenings change LTwinsHalt's arguments; B9 says each case is crossed at one representative value; the
   derivation rule is stated in full below and the script prints every skip. The three sections are at the end.
   VERSION 21, PART 2 (review 20, R20K-1, R20K-2, R20K-3, R20P-1, R20P-2, R20P-3 LOW; brief §0.3, §2): at the end, §O
   (i): an overflow on the split pass after the span's return and after one event of EVERY KIND, at a decision call
   of every kind (Rao3 k; ao3_no_split, ao3_no_kill, with ao3_pair, ao3_events, ao3_own_cap), which SplitPass read
   only up to the next event of some kind (review 20's P1, the design check's nocapcall, nocapscan) or NoCapOut asked
   at DLine calls only (nocapkind) make false; §O (j): an overflow after a doutD return that is not pdfTeX's own
   (Rdr; dr_no_split, dr_no_kill, with dr_pair, dr_not_own), which that direction exempted (review 20's DIR) makes
   false; §O (k): §O (g)'s Rao split on a RETRY pass (ao_pair_retry), so ao_no_split refuses NoCapOut not asked on a
   retry pass (review 20's RTY); §R (i): a dstuck call of every kind reached only through a jump at a call of every
   kind (Rjm kj ks, Kjm kj ks; dsjm_no_pass, dsjm_weak), which the conjunct asked only on paths whose jumps are at
   DLine calls (review 20's wjk) makes false; §R (j): a dstuck call on a pass whose files only a pdfTeX_L earlier
   pass writes (Rjp k, Kjp k; pv_no_pass, with pv_runsas, pv_runs, pv_clean, dsjp_weak), which the conjunct asked
   only on passes pdfTeX's own protocol runs (review 20's wprov) makes false. AI0c.v's dstuck comment names every toy
   whose dstuck is not empty (R20P-3). The five sections are at the end of the file; the body above them is
   unchanged. TABLES (A), (B) AND (C) ARE DERIVED (brief §0.3): ~/.cache/lp-ai0c/v21/coq/derive/derive.py reads the
   definitions of LTwinsHalt, DecisionSplit, DecisionSplitV, NoCapOut, SplitPass, CapErr and CapErrO, and the
   statements of the headline theorems that use them (no_pass_of_dstuck, kpass_of_lruns, ltwins_halt_mono and
   ai0c_pass_stmt; kill_of_decision_split, split_runs, nocap_graded_confirm, decision_split_of_v, decision_split_mono
   and ai0c_kill_stmt), from coqc's Print and Check, and prints one axis per binder, crossed with the constructors of
   its type or with the cases (constructors, match branches, disjuncts) of the relation that binds it, one level at a
   time, and, for a configuration on a run, each observation field of Resumable crossed with its cases
   (derive/out/derivation.txt; its JUDGMENT lines are reviewed by hand in derive/derive_review.txt). Every cell it
   prints (derive/out/cells.tsv) was mapped onto a row, but 69 (of 527) that its mapping sent to NOAXIS, a hand
   judgment the rule did not state (review 21's R21P-1; version 22 states it, the rule's J8) (gen/tables21.py map,
   exit 0: no cell unmapped, no rule unused, and no row of (A), (B) or (C) that no cell maps but A1 and B1, the
   conjunct dropped whole, and the rows marked beyond the derivation, an earlier round's cross of two axes or
   widening). A weakening outside the derivation is refused by the predicate's Check.v pin and by proof shapes, and
   no Proofs.v statement is shown false by it (the fix part: the design check's C R21D-4, its SCANT and nocapprovR;
   this part said "by the Proofs.v theorem its row names", which was not measured). (D) is not derived in this
   version (brief §0.3 lists three predicates).
   VERSION 20, FIX PART (the design check of version 20's part 2, its R20D-1 to R20D-8, all LOW; their dispositions
   ~/.cache/lp-ai0c/v20/fix/dcheck_dispositions.md): at the end, §R (h): a dstuck call of EVERY DECISION KIND reached
   only through a jump that LegalAll's doutD takes and LegalChosen's does not, only on a pass after the first, only at
   LegalAll, where pdfTeX's own outcome is a halt (Rjk k, Kjk k; dsjk_no_pass, dsjk_weak), which the conjunct asked
   at DLine calls and at other calls only on pdfTeX's own path (wkj), only on the first pass (wkp), only where
   pdfTeX's own outcome is a return (wko) or read at LegalChosen (wkleg), and the conjunct asked only where a
   LegalChosen run reaches (wlpath), each make false; then §O (h): an overflow on the split pass after the span's
   return AND A SECOND DECISION CALL (Rao2; ao2_no_split, ao2_no_kill, with ao2_pair and ao2_own_cap), which
   SplitPass read only up to the next decision call (nocapcall) makes false. The tables gain the rows A14 to A18, B9
   and C4b; A5, A9 and D6 say what is not built in this version; D2 and D5 are rows without a probe. Both sections
   are at the end of the file, so that no line moves but this header's.
   VERSION 20, PART 2 (review 19, R19K-1, R19P-1 LOW; brief §4): §O (g), after §O (f): an overflow on the split
   pass AFTER the span's return, review 15's ao70 (ao_no_split, ao_no_kill, with ao_pair and ao_own_cap), which
   SplitPass's DRet case made False (review 19's K1) makes false; at the end, §R (f): a dstuck call of every
   decision kind (Rgk k, Kgk k; dsk_no_pass, dsk_weak), which the conjunct asked only off page-builder calls
   (review 19's wnoD2) or only off vsplit calls makes false; §R (g): a dstuck call reached only on a RETRY pass,
   where pdfTeX's own decision halts inside the span (Rrp, Krp; dsr_no_pass, dsr_weak), which the conjunct asked
   on the first and the confirming passes only, or only at calls whose own outcome is a return, makes false.
   THE DERIVATION RULE (version 22: as version 21's fix part stated it, with rule (iii) applied at every configuration
   a run relation binds, match patterns' variables walked, and the judgment J8 stated; review 21's R21K-1, R21P-1).
   The script is ~/.cache/lp-ai0c/v22/coq/derive/derive.py (out/: cells.tsv 825 cells, relbound.tsv, skips.tsv,
   derivation.txt with its SELF-TEST); version 22, fix part: ~/.cache/lp-ai0c/v22/fix/coq/derive/derive.py, its cells.tsv
   and relbound.tsv equal to part 2's, its skips.tsv with the 20 SKIP-TWICE lines (257), its self-test with the COVERAGE. (1) PREDICATES AND TERMS: (A) LTwinsHalt's dstuck conjunct, read in LTwinsHalt
   and ai0c_pass_stmt and in the statements of no_pass_of_dstuck, kpass_of_lruns and ltwins_halt_mono, its halting
   conjunct Halts R c dropped from every term; (B) NoCapOut o /\ NoCapOut o', read in DecisionSplit, DecisionSplitV,
   NoCapOut, SplitPass and ai0c_kill_stmt and in the statements of kill_of_decision_split, split_runs,
   nocap_graded_confirm, decision_split_of_v and decision_split_mono; (C) CapErr, read in CapErr, CapErrO and NoCapOut
   and in nocap_graded_confirm's statement; every definition as coqc prints it (Print), every statement as coqc
   checks it (Check), nothing read from the sources. (2) AXES: every binder of every term (forall, exists, fun, and,
   version 22, a match pattern's variables, typed by the constructor's declared argument types), but a SETTING binder
   (its type Engine, Observation, World, Layout, Resumable, Kernel or Doc, a list of witnesses or members, Prop,
   Type, or any function type: Inv, same_obs, P, Q), which a headline theorem quantifies over and a sentinel
   instantiates. (3) CASES of a binder: (i) of an inductive type (Legality, DKind, PassRole, DOut, LevelEvent,
   LevelView, Verdict, PassOut, option, list, nat, bool, StepRes, ErrInfo, prod, as Printed), its constructors, with
   one more level for a constructor whose one argument is of an inductive type (RLoop O, RLoop (S _)); a record that
   is not a setting type, its fields; a byte string (list Z), nil and cons, and in In nm cap_names one case per name;
   (ii) of an abstract type (conf R, fsnap, state, Z ...), the cases of each relation it is a DIRECT argument of, at a
   position whose declared type is not a setting type: an inductive relation's constructors, a definition's top-level
   match branches, or its top-level disjuncts, one case otherwise; the relations Printed are LReach, LStep, LRunsAs,
   LLoopPass, LPass, LEnds, KPass, COut, OwnOut, doutD, GradedOut, GradedIn, HaltsBefore, Until, CapErrO, NoCapOut,
   SplitPass, ChosenSub, Reach, clos_refl_trans, LoopAfter, In, Halts, LProtocol, LoopRel, Treatment, ObsAdmissible and
   Resumable's fields, and a relation is ENTERED ONLY THROUGH A BINDER OF ABSTRACT TYPE that is its direct argument
   (version 22, fix part, C R22D-1: so GradedOut and GradedIn, whose arguments d, ro, o, v and e are settings or of
   inductive type, are Printed and never entered; their one run application is covered below), never through an
   argument of Some, PO, DRet, DHalt, start, pass_io, mkSC, po_err, er_msg or io_fs; DEPTH: a term's own binders are at depth 1, a case's binders at its binder's depth
   + 1 (+ 2 inside a step relation), and a binder's relation has its cases LISTED at every depth and ENTERED only at
   depth 1, 2 or 3 (so at most three relations are entered on one path, a fourth's cases listed), the same binder
   re-entered in a case's body only at depth 1 or 2, no relation twice on one path; a run relation (clos_refl_trans,
   HaltsBefore, Until, Reach, LoopRel, LoopAfter, NthAfter, and every Printed relation whose one case IS an application
   of one of them, its head, version 22, fix part, C R22D-4: LReach and LProtocol; a relation whose one case applies one
   under its existentials, LPass, OwnOut, GradedIn or Halts, is not one) is listed and not entered, and where clos_refl_trans closes a step relation of two disjuncts the
   number of second-disjunct (jump) steps is read, 0, 1, n > 1; (iii) for EVERY CONFIGURATION A RUN RELATION BINDS (a
   binder of type conf R that is a direct argument of a run relation), at that binder's path and in every predicate
   alike (version 22): each observation field of Resumable (a field conf -> option T: dispatch, lev, scan, pb, dret,
   dcall) crossed with T's cases, one axis per field for each application of a run relation (21 applications: in (A)
   the path to the dstuck call and every earlier pass's path, in (B) the path to the split call, every earlier
   pass's path, pdfTeX's own run through the span and the run from a return); (iv) JUDGMENTS where no type gives the
   cases (derive_review.txt, J1-J8): dstuck's cases are dcall's, by its prose; step's results are not cells; dout's
   cases are the outcome forms; and J8 (version 22), a binder whose cells are listed but which is NOT AN AXIS OF THE
   TABLE, found by the script in three cases: J8a, a binder that occurs in its case only as an argument of PO (an
   earlier pass's pdf and err, which LPass equates to that pass's halting state's; the predicate reads an earlier pass
   through the files it leaves and how it ends, which are axes; VERSION 23 (review 22, R22K-2, VK-1 LOW: version 22's
   fix part, C R22D-2, said the judgment sets aside a realistic failing earlier pass that writes a PDF, which no
   sentinel refutes, and tallied the toys' failing states incompletely): of the pdf cases, (a) a RETRY pass's earlier
   pass with pdf true cannot occur under the protocol: a retry follows a pass that ended with a non-zero status
   (LLoopPass's llp_next), and under -halt-on-error a failing pass writes no PDF (web2c's tex.ch l.879-895: error sets
   history:=fatal_error_stop and calls jump_out; pdftex.web l.33437-33439: close_files_and_terminate then removes the
   PDF file), so the realistic case version 22 named is not one [M: ~/.cache/lp-ai0c/v23/coq/tex/band/results.txt,
   every rc 1 run without a PDF]; (b) a CONFIRMING pass's earlier pass with pdf true is refuted by cap_no_split, §O:
   NoCapOut asked only after an earlier pass whose pdf is false makes its statement false, cap_pair_a's earlier pass
   ending PO 0 true None [] [M: review 22's ~/.cache/lp-ai0c/review22/killmeaning/coq/probe/J8aProbe.v,
   j8a_confirm_split, rc 0 on the tree with Coq's primitives only, and j8a_tree_refuses]; (c) the case SET ASIDE
   with no sentinel is a confirming pass after an earlier pass that ended 0 and wrote NO PDF: every rc-0 halting
   state of this file's toys has pdf true and every rc-1 one pdf false [M: ~/.cache/lp-ai0c/v23/coq/j8a/tally.txt:
   rc 0 with pdf false 0 times, rc 1 with pdf true 0 times, over every (rc, hst ...), DHalt rc (hst ...) and exists
   rc, (hst ...) of this file], so NoCapOut dropped on a confirming pass whose earlier pass wrote no PDF makes no
   sentinel false; it is refused by DecisionSplit's and DecisionSplitV's pins alone, an owner item, NOTE.md §6 (10);
   VERSION 24 (review 23, R23K-4, R23P-3): (a) to (c) are the pdf cases of two cell kinds only; EVERY J8a cell kind's
   fate is in the tables' J8a line below, by ~/.cache/lp-ai0c/v24/coq/probes/Cells24.v and the adopted probes: in
   table (A), besides (c), a failing earlier pass with no first error, an earlier pass that ends 0 after an error,
   and all four cells of the pass before a confirming pass's earlier pass have no sentinel, the last a realistic
   case: a confirming pass after a retry pass); J8b, the bound configuration of a run relation's
   predicate argument (OwnOut's fun y => dret R y = Some k, k the call's kind: it ranges over that run's
   configurations, which (iii) crosses on the run's own axis); J8c, a term an earlier table lists, read again in a
   later one (NoCapOut and nocap_graded_confirm, (B)'s, read in (C)): its binders are the earlier table's axes.
   (4) SKIPS: every binder or relation the rule declines prints a line (SKIP-NOTPRINTED a relation outside the Print
   list: Resumable's ob_* projections, KeepsCall, the kernel's fields k_a0 and k_gamma_files, SNext; SKIP-TWICE, version
   22, fix part (C R22D-4), a relation entered above on the same path, not entered again: 20, why a retry pass's earlier
   pass has its own path as an axis and the pass before it has none, while RConfirm's two earlier passes have; SKIP-DEPTH a
   relation four deep; SKIP-REENTRY a binder not re-entered at depth 3; SKIP-HEAD an argument of the constructors
   above; SKIP-SETTING a case's setting binder; SKIP-PATTERN a match whose variables cannot be typed). (5) A CELL is
   (axis, case); its weakening asks the conjunct everywhere but at that case, and its sentinel is a toy at which the
   conjunct is needed only at that case (VERSION 24: for a pass-index cell of table (A), whose conjunct has no role
   argument, the weakening is a predicate of the pass's start files, and a pass lying at the cell's case and at
   another case keeps the conjunct; the VERSION 24, PART 2 paragraph above). Every cell but those J8 judges is mapped onto a row below, and every J8 cell
   onto its judgment (~/.cache/lp-ai0c/v22/coq/gen/tables22.py map, exit 0: 825 cells, 756 onto rows, 69 judged J8,
   none unmapped, no rule unused, no row of (A), (B) or (C) unmapped but A1 and B1, the conjunct dropped whole, and
   the rows marked beyond the derivation). The SELF-TEST (derive.py, exit 1 on a failure) lists every relation-bound
   configuration binder with the run relation that binds it and the axes it got, and checks that every application
   of a run relation to a configuration binder in a walked term has one axis per observation field with that field's
   cases, and that no observation axis lies elsewhere; and (version 22, fix part, C R22D-1) its COVERAGE: in the 31
   Printed definitions the tables' terms apply, transitively and through every argument (each table's dropped conjunct
   aside), the 8 applications of a run relation to a configuration are walked at their own definition (7) or are the
   same application as one walked (1: GradedIn's HaltsBefore R (fun _ => False) (fun _ => True) c rc st, from
   GradedOut's DRet c', is SplitPass's DRet application from the same c' of the same o, whose axis B9 is; R's step is a
   function, so the two runs pass the same configurations), none neither. The claim is CLOSED RELATIVE TO THIS RULE: a weakening outside
   it (a cut inside a cell, a cross of two cells, a skipped binder, a J8 cell) is refused by the predicate's Check.v
   pin and by proof shapes, and no Proofs.v statement is shown false by it [M: version 21's design check's SCANT,
   nocapprovR].
   THE DIMENSION TABLES (brief §0.3, §0.4; version 22, part 2: (A), (B) and (C) derived, as above; the rows and cell
   rules: ~/.cache/lp-ai0c/v22/coq/gen/tables22.py, version 21's fix part's tablesfix.py with this part's rows), for
   four trusted predicates with sentinels (LTwinsHalt's dstuck conjunct, NoCapOut with SplitPass, CapErr, and doutD's
   kept items with COut): their cases, each with the weakening it allows, the sentinel that refuses that weakening at
   a statement the weakening makes false, with the probe proving the planted statement false, or NO SENTINEL with
   the reason; [M, vN: path] is a measurement on version N's tree, "this part" version 22, part 2's
   (~/.cache/lp-ai0c/v22/coq/plants/summary22.txt) where the path is under v22, else the version the path names. The
   trusted predicates with sentinels and NO TABLE in this version: LTwinsHalt's halting conjunct (sa_twins_halt_fails,
   sa_no_pass), ReachesBody's every-pass clause (two_pass_refuted, only_every_pass_fails), TwinsHalt's later pass
   (late_pass_refuted), ObsAdmissible's upper bound (wide_refuted), CallsCovered (hl_weak) and DecAfterBody
   (k14_meaning_fails). The same tables are ~/.cache/lp-ai0c/v22/coq/tables.txt (one source, tables22.py) and, from
   the NOTE commit that follows the code-final commit, NOTE.md §5, whose no-sentinel lists must equal the last line's:
   (A) LTwinsHalt's dstuck conjunct (AI0c.v §10c): ~ dstuck R lg c at every c a pdfTeX_L run of every KPass pass
       reaches (derived):
       A1 the conjunct itself | dropped (version 16's LTwinsHalt) | §Q dst_no_pass, with dst_weak | [M, v17:
          ~/.cache/lp-ai0c/v17/design/plants/nodstuck_probe, row V17_ltwins_nodstuck]
       A2 pass index: every pass but the first (a union of two cases, RLoop (S _) and RConfirm; version 24: no single
          cell is this row's, the cells version 23 mapped here are on rows A2b, A3, A4 and A4b) (beyond the
          derivation) | asked of the first pass only (review 17's dst1) | §R (a) dsl_no_pass, with dsl_weak,
          dsl_first_clean | [M, v18: ~/.cache/lp-ai0c/v18/coq/probes/Dst1Probe18.v]
       A2b pass index: the first pass (ro = RLoop O; RLoop k with k = O; fs in LLoopPass = llp_first) | asked on
           every retry pass and on every confirming pass, not on the first pass | NO SENTINEL: all 11 dstuck
           sentinels are still theorems (cellA_first); each toy whose dstuck call is on the first pass (dst, dsj,
           dsj2, dsk) ends that pass 0 with a PDF and the files it started from (ds_pass0, d1_pass0), so its
           confirming pass starts from the first pass's files and keeps the conjunct. Version 23 credited these cells
           to row A2's dsl_no_pass, whose call is on a confirming pass | [M, version 24, part 2:
           ~/.cache/lp-ai0c/v24/coq/probes/Cells24.v, a definitional probe, under the reading that a pass is its
           start files, so that a pass lying at the cell's case and at another case of the axis keeps the conjunct
           (review 23's reading; the other reading, the conjunct dropped at every start files that lie at the case,
           is not probed)]
       A3 pass index: the confirming pass (ro = RConfirm; fs in LRunsAs = RConfirm), and the confirming pass after
          the first pass (RConfirm with k = O; fs0 in LLoopPass = llp_first) | not asked on the confirming pass
          (asked on the loop's passes only, LLoopPass) | §R (c) dsjl_no_pass: every pdfTeX_L pass of d1 under Rjl
          compiles, so its call, dstuck only on a pass with files, is reached on the confirming pass alone (§R (a)'s
          dl is not: a pdfTeX_L retry pass of dl reaches its call too) | [M, v20 part 2:
          ~/.cache/lp-ai0c/v20/coq/probes/ConfirmProbe20.v, a definitional probe: the weakening names LLoopPass,
          defined after LTwinsHalt; version 24, part 2: dsjl_false_confirm and dsjl_false_conf_first
          (~/.cache/lp-ai0c/v24/coq/probes/Cells24.v), definitional probes on this tree: d1 under Rjl has no retry
          pass (rjl_no_retry)]
       A4 pass index: a retry pass (ro = RLoop (S _); RLoop k with fs in LLoopPass = llp_next), and the loop's passes
          together (fs in LRunsAs = RLoop k) | not asked on a retry pass (asked on the first pass and on confirming
          passes only, wretry); or asked only on a pass some pdfTeX_L run of which compiles (wcompile) | §R (g)
          dsr_no_pass, with dsr_weak, dsr_runs, dsr_first_clean, dsr_no_confirm (version 20) | [M, v20 part 2:
          ~/.cache/lp-ai0c/v20/coq/plants/wcompile and its probe; ~/.cache/lp-ai0c/v20/coq/probes/RetryProbe20.v, a
          definitional probe for wretry, which names LRunsAs; version 24, part 2: dsr_false_retry and dsr_false_loop
          (~/.cache/lp-ai0c/v24/coq/probes/Cells24.v) on this tree; the cells of ONE retry pass, which version 23
          mapped here, are row A4b's]
       A4b pass index: one retry pass, or a pass after a retry pass (RLoop k with k = S O or k = S (S _); llp_next
           with k = O, S O or S (S _), where k is the earlier pass's index; RConfirm with k = S O or S (S _);
           RConfirm with fs0 in LLoopPass = llp_next, and its k = O, S O or S (S _)) | asked everywhere but at that
           case | NO SENTINEL: under each cell's weakening all 11 dstuck sentinels are still theorems: the first
           retry pass alone (cellA_retry1: dsr's first and second retry passes start from the same files, dsr_pass2,
           dsr_runs2); a second retry pass (cellA_retry2: no dstuck toy needs the conjunct there alone); a confirming
           pass after a retry pass (cellA_conf_after_retry, for every such cell at once: no dstuck toy has one;
           review 23's ConfirmAfterRetryProbe.v); llp_next with k = S (S _) is no pass, since S k < max_passes = 3.
           Version 23 credited these cells to row A4's dsr_no_pass, and llp_next's k = O to row A2 | [M, version 24,
           part 2: ~/.cache/lp-ai0c/v24/coq/probes/Cells24.v and
           ~/.cache/lp-ai0c/v24/coq/probes/ConfirmAfterRetryProbe.v (review 23's, adopted), definitional probes,
           under the reading that a pass is its start files, so that a pass lying at the cell's case and at another
           case of the axis keeps the conjunct (review 23's reading; the other reading, the conjunct dropped at every
           start files that lie at the case, is not probed)]
       A5 pass index: a KPass pass no protocol run makes | asked on LRunsAs passes only | NO SENTINEL about the
          protocol's outcomes, none can exist: every theorem reads LTwinsHalt on LRunsAs passes only (Proofs.v,
          kpass_of_lruns), so no PASS or KILL statement changes; LTwinsHalt asks more than its uses need and refuses
          such a call for the kernel whose pass it is (NOTE.md §5); a sentinel of sa_twins_halt_fails's form (~
          LTwinsHalt for one kernel) is not built in this version | [I]
       A6 path: the number of doutD jumps on LReach's path, 0 (pdfTeX's own steps) or exactly 1 (n > 1: A8) | asked
          on pdfTeX's own path only (review 17's dstown: the cells 1 and n > 1 dropped); not asked after exactly one
          jump (the cell 1 alone); not asked on pdfTeX's own path (the cell 0) | §R (b) dsj_no_pass, with dsj_weak,
          dsj_own_clean (its call reached only through exactly one jump: dstown, and the cell 1); §Q dst_no_pass and
          §R (a) dsl_no_pass (their calls reached by pdfTeX's own steps: the cell 0) (version 21, fix part: the cells
          as the design check of part 2 mapped them, its C R21D-5) | [M, v18:
          ~/.cache/lp-ai0c/v18/coq/probes/DstownProbe18.v (dstown); the cells 0 and 1 alone: M, review 21:
          ~/.cache/lp-ai0c/review21/passmeaning/probes/Cell0Probe.v (cell 0: the conjunct not asked where pdfTeX's
          own steps reach c, under which dst_no_pass's and no_pass_of_dstuck's statements are false) and Cell1Probe.v
          (cell 1: not asked where a path with exactly one jump reaches c; dsj_no_pass's and no_pass_of_dstuck's),
          definitional probes, re-run on version 22's tree: ~/.cache/lp-ai0c/v22/coq/probes/run_N1_Cell0Probe,
          run_N1_Cell1Probe]
       A7 path and pass together (beyond the derivation) | asked on the first pass OR on pdfTeX's own path (review
          18's wunion) | §R (c) dsjl_no_pass, with dsjl_weak | [M, v19:
          ~/.cache/lp-ai0c/v19/coq/probes/WunionProbe19.v]
       A8 the number of jumps: n > 1 (the cell n > 1) | asked after at most one jump (wjump1); on the first pass or
          after at most one jump (wfj1) (the cell n > 1 dropped) | §R (d) dsj2_no_pass, with dsj2_weak,
          dsj2_one_jump_clean; §R (e) dsj2la_no_pass, with dsj2la_weak | [M, v19:
          ~/.cache/lp-ai0c/v19/coq/probes/Jump1Probe19.v; v19 part 3:
          ~/.cache/lp-ai0c/v19/audit/coqplants/probes/Wfj1Probe.v]
       A9 the number of jumps: at most n, n > 1 fixed (a cut inside the cell n > 1) (beyond the derivation) | asked
          after at most n jumps | NO SENTINEL, not built in this version: each n needs a toy with n + 1 calls on one
          path, so no finite set of toys covers every n, and a family over n (a section over n with one treatment
          proof) is buildable but not built; refused at Proofs.v's no_pass_of_dstuck (whose statement it makes false
          [I]) and the LTwinsHalt_eq pin | [I]
       A10 the decision kind: DLine, DPage, DSplit | asked only where dcall R c <> Some DPage (review 19's wnoD2), or
           <> Some DSplit (wnoD3), or at DLine calls only | §R (f) dsk_no_pass, for every kind, with dsk_weak,
           dsk_kind, dsk_only_call (version 20) | [M, v20 part 2: ~/.cache/lp-ai0c/v20/coq/plants/wnoD2, wnoD3 and
           their probes]
       A11 the legality | read at LegalChosen whatever the legality (wleg); asked at LegalAll only (wlegall);
           ChosenSub's dstuck inclusion made True (review 17's csub) | §R (e) dsj2la_no_pass (wleg); §Q dst_no_pass
           and §R (a) dsl_no_pass at LegalChosen, as every sentinel whose dstuck ignores the legality (wlegall);
           Proofs.v ltwins_halt_mono (csub) | [M, v19 part 3:
           ~/.cache/lp-ai0c/v19/audit/coqplants/probes/WlegProbe.v; v20 part 2:
           ~/.cache/lp-ai0c/v20/coq/plants/wlegall and its probe; v18: ~/.cache/lp-ai0c/v18/coq/probes/CsubProbe18.v]
       A12 a call or a return | not asked at a doutD return (review 18's wretexcl) | NO Sentinels.v SENTINEL, none
           within the prose: dstuck (AI0c.v §3) marks a decision call and a doutD return is a span's return point
           (dret's prose), so on pdfTeX's Resumable the weakening drops nothing the prose marks; refused at
           no_pass_of_dstuck (review 18's Rjr, a dstuck return, is outside the prose) | [M, v19:
           ~/.cache/lp-ai0c/v19/coq/plants/wretexcl.layers, RetexclProbe18.v]
       A13 pdfTeX's own outcome at the call: a return or a halt inside the span (beyond the derivation) | asked only
           where pdfTeX's own outcome is a return (wownret); asked only where it is a halt (wownhalt) | §R (g)
           dsr_no_pass and §R (b) dsj_no_pass, own halts there (wownret); §Q dst_no_pass and §R (a) dsl_no_pass, own
           returns there (wownhalt) | [M, v20 part 2: ~/.cache/lp-ai0c/v20/coq/plants/wownret, wownhalt and their
           probes, each proving both statements false]
       A14 the decision kind crossed with the path (beyond the derivation) | asked at DLine calls, and at other calls
           only on pdfTeX's own path (wkj) | §R (h) dsjk_no_pass, for every kind (its call is of the kind k, reached
           only through a jump), with dsjk_weak, dsjk_kind, dsjk_own_clean (version 20, fix part) | [M, v20 fix part:
           ~/.cache/lp-ai0c/v20/fix/coq/plants/wkj and its probe]
       A15 the decision kind crossed with the pass (beyond the derivation) | asked at DLine calls, and at other calls
           only on the first pass (wkp) | §R (h) dsjk_no_pass (its call dstuck only on a pass after the first), with
           dsjk_first_clean | [M, v20 fix part: ~/.cache/lp-ai0c/v20/fix/coq/plants/wkp and its probe]
       A16 the decision kind crossed with pdfTeX's own outcome (beyond the derivation) | asked at DLine calls, and at
           other calls only where pdfTeX's own outcome is a return (wko) | §R (h) dsjk_no_pass (pdfTeX's own outcome
           at its call a halt), with dsjk_own_halt | [M, v20 fix part: ~/.cache/lp-ai0c/v20/fix/coq/plants/wko and
           its probe]
       A17 the decision kind crossed with the legality (beyond the derivation) | asked at DLine calls as LTwinsHalt
           reads, and at other calls read at LegalChosen whatever the legality (wkleg); at other calls asked at
           LegalAll only (wklegall) | §R (h) dsjk_no_pass at LegalAll (its call dstuck only at LegalAll), with
           dsjk_no_chosen, rjk_chosen_sub (wkleg); §R (f) dsk_no_pass at LegalChosen, its dstuck ignoring the
           legality (wklegall) | [M, v20 fix part: ~/.cache/lp-ai0c/v20/fix/coq/plants/wkleg, wklegall and their
           probes]
       A18 the legality of the path: a pdfTeX_L run of LegalChosen or of LegalAll decisions (LReach's lg) | asked
           only at configurations a pdfTeX_L run of LegalChosen decisions reaches (the design check's wlpath) | §R
           (h) dsjk_no_pass (its call reached only through a jump that LegalAll's doutD takes and LegalChosen's does
           not), with dsjk_chosen_clean | [M, v20 fix part: ~/.cache/lp-ai0c/v20/fix/coq/plants/wlpath and its probe]
       A19 the kind of the call the path JUMPS at (LStep's jump: dcall R c = Some k there), crossed with the kind of
           the dstuck call | asked only where every jump on the path is at a DLine call (review 20's wjk); or at any
           other set of (jump kind, call kind) pairs | §R (i) dsjm_no_pass, for every kind kj of the jump's call and
           every kind ks of the dstuck call (Rjm kj ks; §R (h)'s Rjk k is Rjm DLine k), with dsjm_weak,
           dsjm_jump_kind, dsjm_kind, dsjm_own_clean (version 21, part 2) | [M, this part:
           ~/.cache/lp-ai0c/v21/coq/plants/wjk and its probe ~/.cache/lp-ai0c/v21/coq/probes/WjkProbe21.v]
       A20 the provenance of a later pass's files: pdfTeX's own earlier passes, or only a pdfTeX_L earlier pass
           (LLoopPass's llp_next and RConfirm's LPass, whose run is an LReach path) | asked only on passes pdfTeX's
           own protocol runs (RunsAs; review 20's wprov) | §R (j) pv_no_pass (Rjp k: pdfTeX's own protocol of d1
           never starts a pass from a file, pv_runsas; a pdfTeX_L protocol run's confirming pass starts from [aux1],
           pv_runs, and reaches the dstuck call by pdfTeX's own steps, pv_reach), with pv_clean, dsjp_weak (version
           21, part 2); pv_no_pass carries no discrimination of its own beyond Proofs.v's no_pass_of_dstuck (its
           proof is one application of it): the weakening names RunsAs, which reads E and O, so it changes
           LTwinsHalt's arguments and a plant is refused by statement types at every use (Proofs.v no_pass_of_dstuck
           and ltwins_halt_mono, Toy.v toy_twins_halt, Sentinels.v twins_halt_fails_gen and the sa_ sentinels, the
           LTwinsHalt_eq pin), not semantically (version 21, fix part: the design check's C R21D-6) | [M, this part:
           ~/.cache/lp-ai0c/v21/coq/probes/WprovProbe21.v, a definitional probe; the design check's
           ~/.cache/lp-ai0c/v21/dcheck/coq/plants/wprov/layers.txt, review 20's wprov on this tree: refused by arity]
       A21 how the earlier pass ends: at pdfTeX's own halt or at a doutD halt (LEnds' two disjuncts) | asked only on
           passes whose earlier pdfTeX_L pass ends at pdfTeX's own halt | NO SENTINEL, not built in this version: §R
           (j)'s earlier pass ends at pdfTeX's own halt after a jump, and no toy's doutD halt writes a file (rg_halt
           is False); one whose dhalt_ok writes [aux1] needs a kernel whose case at the call covers that halt
           (CallsCovered) and is buildable but not built; the weakening needs O, through LPass, to name the earlier
           pass, so, like A20's, it changes LTwinsHalt's arguments and a plant is refused by statement types at every
           use and by the LTwinsHalt_eq pin, Proofs.v's no_pass_of_dstuck among them (whose statement it makes false
           [I]) (version 21, fix part: C R21D-6) | [I]
       A22 an event on the path to the dstuck call (rule (iii) at LTwinsHalt's and no_pass_of_dstuck's c in LReach:
           Resumable's observation fields dispatch, lev, scan, pb, dret, dcall, each case) | not asked where the path
           passes an event of a given kind | for dispatch's big_switch point and for dret and dcall of every kind:
           every sentinel's path passes the body start's dispatch point (pc 1), and §R (i)'s passes a call and a
           return of every kind kj before its dstuck call; NO SENTINEL for dispatch's reswitch, lev's push and pop,
           scan and pb's entry and exit, not built in this version: a PASS sentinel needs a treatment over a toy
           whose events are coherent (lev_coherent_stmt ties lev's depths to the stack's height, page_segments_stmt
           the page builder's segments), which no toy with a dstuck call has; such a weakening reads
           search-independent events, and Proofs.v's no_pass_of_dstuck (whose statement it makes false [I]) and the
           LTwinsHalt_eq pin refuse it | [R: Sentinels.v §L's Rc, §R (i)'s Rjm (their dispatch, dret, dcall fields);
           I]
       A23 an event on the path of an EARLIER pass whose files a later pass starts from (rule (iii), version 22, at
           LPass's c_e in LReach, under LLoopPass's llp_next and RConfirm's LLoopPass and LPass, in no_pass_of_dstuck
           and kpass_of_lruns) | asked only on passes whose earlier pdfTeX_L passes' paths pass no configuration of a
           given case | NO SENTINEL, not built in this version: the weakening names an earlier pass through LPass,
           which reads O, and LTwinsHalt takes no O; so, like A20's and A21's, it changes LTwinsHalt's arguments, and
           a plant is refused by statement types at every use and by the LTwinsHalt_eq pin, Proofs.v's
           no_pass_of_dstuck among them (whose statement it makes false [I]) (version 22) | [R: derive.py's
           relbound.tsv; I]
   (B) NoCapOut o /\ NoCapOut o' in DecisionSplit and DecisionSplitV (AI0c.v §10c), with SplitPass: no outcome's
       split pass has a CapErr first error (derived):
       B1 the conjunct | dropped from DecisionSplit and DecisionSplitV | §O cap_no_split, §O (b) cap2_no_split | [M,
          v16: ~/.cache/lp-ai0c/v16/coq/plants/probes/P_nocap_drop.v]
       B2 both outcomes | NoCapOut o dropped (nocapl), or NoCapOut o' dropped (nocapr) | §O cap_no_split (cap_pair_a
          and cap_pair_b give the pair in both orders) | [M, v20 part 2: ~/.cache/lp-ai0c/v20/coq/plants/nocapl,
          nocapr and their probes]
       B3 which pass: the split pass | the graded (last) pass's first error instead (part 1's ~ CapErrO e /\ ~
          CapErrO e') | §O (b) cap2_no_split | [M, v16: ~/.cache/lp-ai0c/v16/coq/plants/probes/P_nocap_last.v]
       B4 a halt inside the span | SplitPass's DHalt case False (nocaph) | §O cap_nocap_cout, on which cap_no_split
          rests, §O (b) cap2_own_cap, §O (c) capx_nocap_cout and capf_nocap_cout, each a statement the plant makes
          false | [M, v20 part 2: ~/.cache/lp-ai0c/v20/coq/plants/nocaph and its probe, proving cap_nocap_cout's and
          cap_no_split's statements false]
       B5 a return, then a halt on the same pass | SplitPass's DRet case False (review 19's K1) | §O (g) ao_no_split
          and ao_ret_cap, with ao_pair, ao_own_cap (version 20) | [M, v20 part 2: ~/.cache/lp-ai0c/v20/coq/plants/K1
          and its probe; review 19: ~/.cache/lp-ai0c/review19/killmeaning/probes/AoProbe.v]
       B6 later passes (beyond the derivation) | read too (version 16's every-pass reading, a widening that loses a
          genuine KILL): the confirming pass, or the split pass and every retry pass | §O (e) lp_split_pass_clean,
          lp_split, lp_kill; §O (f) rty_split_pass_clean, rty_split, rty_kill | [M, v17:
          ~/.cache/lp-ai0c/v17/design/plants/every_pass_probe; ~/.cache/lp-ai0c/v17/coq/plants/V17_retry_only_probe]
       B7 the role (beyond the derivation) | NoCapOut asked in the confirming role only (nocapconf) | §O (b)
          cap2_no_split and §O (g) ao_no_split (splits of the loop's pass 0) | [M, v20 part 2:
          ~/.cache/lp-ai0c/v20/coq/plants/nocapconf and its probe (cap2_no_split); ao_no_split [I]]
       B8 the predicate | CapErrO of the split pass's first error | table C
       B9 ANY EVENT between the span's return and the split pass's halt (rule (iii) at SplitPass's c' in HaltsBefore,
          version 22; Resumable's observation fields, each case: dispatch's big_switch and reswitch points, lev's
          push and pop, scan, pb's entry and exit, dret and dcall of each kind); each case at ONE representative
          value (scan Some (0, [], false), lev EvPush and EvPop at LvTerminal 0, reswitch Some (Some (0, 0, 0));
          Sentinels.v §O (i)'s Rao3) | SplitPass's DRet case reads pdfTeX's run from the return only up to the next
          event of some kind (review 20's P1: up to a page builder entry or exit, a decision return, a dispatch point
          or a stack event; the design check's nocapcall: up to a decision call; nocapscan: up to an argument's end)
          | §O (i) ao3_no_split, for every kind k of the split call (Rao3 k: the run from the return passes one
          configuration of every observation field's every case, ao3_events, then overflows), with ao3_pair,
          ao3_ret_cap, ao3_own_cap (version 21, part 2); §O (h) ao2_no_split for a decision call; a weakening that
          cuts inside a case (the design check's SCANT: SplitPass read up to an argument end whose argument was
          tokenized) is refused by proof shapes and the SplitPass_eq pin only (version 21, fix part: C R21D-4) | [M,
          this part: ~/.cache/lp-ai0c/v21/coq/plants/P1, nocapcall, nocapscan and their probes;
          ~/.cache/lp-ai0c/v21/coq/probes/EventProbe21.v, a definitional probe over every event cell (the bound a
          parameter)]; the design check's ~/.cache/lp-ai0c/v21/dcheck/coq/plants/SCANT and probes/mine/ScantProbe.v
       B10 the direction and form: pdfTeX's own outcome, a halt inside the span | NoCapOut not asked of pdfTeX's own
           halt (OWNH) | §O cap_no_split (cap_pair_a: on d1 pdfTeX's own decision halts with cap_msg) | [M, this
           part: ~/.cache/lp-ai0c/v21/coq/plants/OWNH and its probe]
       B11 the direction and form: a doutD outcome that is not pdfTeX's own, a halt inside the span | NoCapOut not
           asked of a doutD halt that is not pdfTeX's own (DIRH) | §O cap_no_split (cap_pair_b: on d0 a doutD halt
           with cap_msg, pdfTeX's own a return) | [M, this part: ~/.cache/lp-ai0c/v21/coq/plants/DIRH and its probe]
       B12 the direction and form: pdfTeX's own outcome, a return then a halt | NoCapOut not asked of pdfTeX's own
           return (OWNR) | §O (g) ao_no_split (ao_pair: pdfTeX's own return overflows), §O (h) ao2_no_split, §O (i)
           ao3_no_split | [M, this part: ~/.cache/lp-ai0c/v21/coq/plants/OWNR and its probe]
       B13 the direction and form: a doutD outcome that is not pdfTeX's own, a return then a halt (dout (g)'s own
           direction) | NoCapOut not asked of a doutD return that is not pdfTeX's own (review 20's DIR) | §O (j)
           dr_no_split (Rdr: pdfTeX's own return compiles, dr_own_ret; the bit-set doutD return is not its own,
           dr_not_own, and overflows, dr_ret_cap), with dr_pair (version 21, part 2) | [M, this part:
           ~/.cache/lp-ai0c/v21/coq/plants/DIR and its probe]
       B14 the split's pass: the loop's first pass (RLoop 0) (ro = RLoop O; RLoop k with k = O), and the loop's
           passes together (fs in LRunsAs = RLoop k) | NoCapOut not asked on the first pass (nocapfirst) | §O (g)
           ao_no_split (ao_pair at RLoop 0), §O (i) ao3_no_split, §O (j) dr_no_split | [M, this part:
           ~/.cache/lp-ai0c/v21/coq/plants/nocapfirst and its probe; version 24: the cells llp_next with k = O, which
           version 23 mapped here, denote the first retry pass and the confirming pass after it: row B15; RConfirm
           with k = O: row B16]
       B15 the split's pass: a retry pass (RLoop (S k)) (ro = RLoop (S _)), the first retry pass (RLoop k with k = S
           O; llp_next with k = O) and the confirming pass after the first retry pass (RConfirm with k = S O; fs0 in
           LLoopPass = llp_next with k = O) | NoCapOut not asked on a retry pass (review 20's RTY) | §O (g)
           ao_no_split (ao_pair_retry: the split on d0's pass 1 from fsA, pdfTeX's own overflow's files; version 21,
           part 2); version 24: §O (m) pp_no_split (pp_pair_retry, a split on the first retry pass: splitB_retry,
           splitB_retry1, splitB_retry1_v) and pq_no_split (pq_pair_confirm2, a split on the confirming pass after
           the first retry pass: splitB_conf_retry1) | [M, this part: ~/.cache/lp-ai0c/v21/coq/plants/RTY and its
           probe; version 24, part 2: ~/.cache/lp-ai0c/v24/coq/probes/Cells24.v, definitional probes for
           DecisionSplit and DecisionSplitV; not proved there: that the split's start files are not also the start of
           a confirming pass at another case]
       B15b the split's pass: a second retry pass or a pass after it (RLoop k with k = S (S _); llp_next with k = S O
            or S (S _); RConfirm with k = S (S _); RConfirm with fs0 in LLoopPass = llp_next and k = S O or S (S _))
            | NoCapOut not asked there | version 25 (review 24's R24K-1): §O (m) pp_no_split refutes the cells RLoop
            k with k = S (S _) and llp_next with k = S O on the retry pass's axis (pp_split_retry2: Rpp k's split on
            its SECOND retry pass, RLoop 2 from fsA after two failing passes of pdfTeX's own), and pq_no_split the
            cells RConfirm with k = S (S _) and fs0 in LLoopPass = llp_next with k = S O (pq_split_conf_after_retry2:
            Rpq k's split on the confirming pass after the second retry pass), each for DecisionSplit and
            DecisionSplitV, 8 cells; llp_next with k = S (S _), on both axes and for both predicates, 4 cells, is no
            pass (S k < max_passes = 3); version 25, fix part (the design check's C R25D-6): the 4 RConfirm cells are
            refuted under table (B)'s reading, Cells24.v's form (NoCapOut not asked wherever the condition holds, the
            confirming pass at the cell's case by some derivation); pq_split_conf_after_retry2's confirming pass from
            fsD also follows the FIRST retry pass, B15's case, so under table (A)'s reading (a pass at the cell's
            case and at another case keeps the conjunct) no sentinel is shown for them | [M, version 25, part 2:
            ~/.cache/lp-ai0c/v25/coq/tree/probes/B15bProbe.v, review 24's definitional probe (DecisionSplitW,
            DecisionSplitVW: the row's weakenings, C_retry2 and C_conf_retry2), adopted and compiled on this tree, rc
            0, Coq's primitives only; the 4 no-pass cells by reading, AI0c.v's max_passes; version 25, fix part:
            ~/.cache/lp-ai0c/v25/coq/tree/probes/B15bReading.v, the design check's definitional probe
            (pq_conf_after_retry1_too, pp_fsA_loop1_too: the witness's start files fsA also lie after ONE failing
            pass), adopted and compiled on this tree, Coq's primitives only]
       B16 the split's pass: the confirming pass (RConfirm), and the confirming pass after the first pass (RConfirm
           with k = O) | NoCapOut not asked on the confirming pass (nocapconfx) | §O cap_no_split (cap_pair_a and
           cap_pair_b, both at RConfirm) | [M, this part: ~/.cache/lp-ai0c/v21/coq/plants/nocapconfx and its probe;
           version 24, part 2: splitB_conf_first (~/.cache/lp-ai0c/v24/coq/probes/Cells24.v), a definitional probe
           for DecisionSplit and DecisionSplitV: cap_pair_a's confirming pass follows the first pass]
       B17 the kind of the split call: DLine, DPage, DSplit | NoCapOut asked at DLine calls only (nocapkind) | §O (i)
           ao3_no_split, for every kind k (its split call of the kind k: ao3_pair) | [M, this part:
           ~/.cache/lp-ai0c/v21/coq/plants/nocapkind and its probe]
       B18 the legality: LegalAll, LegalChosen | NoCapOut asked at LegalAll only (nocaplegall), or at LegalChosen
           only (nocaplegch) | §O (g) ao_no_split and every §O sentinel, at every legality (ao_pair for every lg) |
           [M, this part: ~/.cache/lp-ai0c/v21/coq/plants/nocaplegall, nocaplegch and their probes]
       B19 the definition: DecisionSplit (verdict and cause) or DecisionSplitV (verdict) | NoCapOut dropped from
           DecisionSplit only (nocapd), or from DecisionSplitV only (nocapv) | every §O sentinel states both (~
           DecisionSplit /\ ~ DecisionSplitV), §O (g) ao_no_split among them | [M, this part:
           ~/.cache/lp-ai0c/v21/coq/plants/nocapd, nocapv and their probes]
       B20 the path to the split call: pdfTeX's own steps or a doutD jump (LReach's LStep), 0 or exactly 1 jump, the
           jump's kind (n > 1: B20b) | NoCapOut asked only at calls pdfTeX's own steps reach (the design check of
           part 2's B20: the cells 1 and n > 1 dropped) | §O (l) jc_no_split, for every kind kj of the jump's call
           (Rjc kj: the split call, a second call, reached only through the jump to the first call's bit-clear
           return, jc_not_reach4; its own outcome overflows, jc_pair), with jc_pair, jc_nocap_ret, jc_nocap_halt
           (version 21, fix part); the cell 0: every other §O sentinel, whose split call pdfTeX's own steps reach;
           the jump's kind other than DLine: jc_no_split at kj DPage refuses NoCapOut asked only where pdfTeX's own
           steps and jumps at DLine calls reach (this part's B20k), and at kj DSplit likewise [I] | [M, this part:
           ~/.cache/lp-ai0c/v21/fix/coq/plants/B20, B20k and their probes
           ~/.cache/lp-ai0c/v21/fix/coq/probes/B20Probe21.v, B20kProbe21.v (B20k's fails on the tree because its
           weakened relation LReachJd does not exist there)]
       B20b the path to the split call: n > 1 jumps | NoCapOut asked only after at most one jump | NO SENTINEL, not
            built in this version: Rjc's split call is reached through one jump; a toy whose split call is reached
            only after two (a third call) is buildable but not built; refused at the DecisionSplit_eq and
            DecisionSplitV_eq pins and by proof shapes [I] | [I]
       B21 where the split pass's files come from: the document's own (the first pass), pdfTeX's own earlier passes,
           or a pdfTeX_L earlier pass ending at pdfTeX's own halt after 0 or 1 jump at a DLine call (LRunsAs's
           LLoopPass and LPass) | NoCapOut asked only on passes pdfTeX's own protocol runs (nocapprov) | §O
           cap_no_split: cap_pair_a's confirming pass on d1 starts from the files a pdfTeX_L first pass writes after
           one jump at a DLine call, ending at pdfTeX's own halt (pdfTeX's own first pass of d1 halts with cap_msg),
           cap_pair_b's on d0 from pdfTeX's own first pass's; §O (g) ao_pair's first pass from the document's own |
           [M, this part: ~/.cache/lp-ai0c/v21/coq/plants/nocapprov and its probe]
       B21b where the split pass's files come from: a pdfTeX_L earlier pass ending at a doutD halt (LEnds' second
            disjunct) | NoCapOut asked only on passes whose earlier pdfTeX_L pass ends at pdfTeX's own halt | NO
            SENTINEL, not built in this version: no toy's doutD halt writes the files a later split pass starts from
            (as A21); buildable but not built; refused at the DecisionSplit_eq and DecisionSplitV_eq pins and by
            proof shapes [I] (version 21, fix part: C R21D-5) | [I]
       B21c where the split pass's files come from: a pdfTeX_L earlier pass whose path takes n > 1 jumps, or a jump
            at a DPage or DSplit call | NoCapOut asked only on passes whose earlier pdfTeX_L pass takes at most one
            jump, at a DLine call | NO SENTINEL, not built in this version: cap_pair_a's earlier pass takes one jump
            at a DLine call; buildable but not built; refused at the DecisionSplit_eq and DecisionSplitV_eq pins and
            by proof shapes [I] (version 21, fix part: C R21D-5) | [I]
       B22 the graded outcome of the overflowing outcome (GradedOut's v, e): VFails with a CapErr cause, VFails with
           another cause, VCompiles | NoCapOut asked only where the outcome's graded verdict fails (the design check
           of part 2's B22v) | VFails with cap_msg: §O (g) ao_no_split and the other §O sentinels; VFails with
           another cause: §O (b) cap2_no_split (B3); VCompiles: §O (m) gv_no_split (Rgv: pdfTeX's own return
           overflows on its split pass and its retry from fsA compiles, so it is graded VCompiles, gv_graded; the
           bit-clear return fails with err2), with gv_pair, gv_out_cases (version 21, fix part) | [M, this part:
           ~/.cache/lp-ai0c/v21/fix/coq/plants/B22v and its probe ~/.cache/lp-ai0c/v21/fix/coq/probes/B22vProbe21.v]
       B23 an event on the PATH LReach TAKES TO THE SPLIT CALL (rule (iii), version 22, at DecisionSplit's and
           DecisionSplitV's c in LReach: Resumable's observation fields, each case: pb's entry and exit, dispatch's
           big_switch and reswitch points, lev's push and pop, scan, dret and dcall of each kind), each case at one
           representative value | NoCapOut asked only where no configuration of a given case lies on the path to the
           split call (review 21's DSP and DSPV: the case pb Some true, PathProbe.v) | §O (o) pp_no_split and
           pq_no_split, for every kind k of the split call (Rpo out k: the path from a pass's start passes one
           configuration of every observation field's every case, pb Some true first, before the split call,
           po_events, po_lreach_mid; its splits pp_pair_retry, pp_pair_confirm, pq_pair_confirm2) (version 22); for
           dispatch's big_switch point also every other §O sentinel, whose split call follows the body start's
           dispatch point | [M, version 22, part 2: ~/.cache/lp-ai0c/v22/coq/plants/PP and its probe
           ~/.cache/lp-ai0c/v22/coq/probes/src/PPProbe22.v; ~/.cache/lp-ai0c/v22/coq/probes/src/EventProbe22.v and
           PathProbe22.v, definitional probes; version 23: the probe files are under probes/src/, review 22's R22C-5]
       B24 an event on the path of the EARLIER PASS whose files the split pass starts from (rule (iii), version 22,
           at LPass's c_e in LReach, under LLoopPass's llp_next for a retry pass and under RConfirm's LPass for the
           confirming pass) | NoCapOut asked only where that earlier pass's path passes no configuration of a given
           case | §O (o) pp_no_split: pp_pair_retry (the retry pass from fsA after pdfTeX's own first pass,
           po_pass0_own, whose path passes every event), pp_pair_confirm (the confirming pass from fsD after a
           pdfTeX_L first pass that jumps to the bit-clear return, po_pass_jump, whose path passes every event)
           (version 22) | [M, version 22, part 2: ~/.cache/lp-ai0c/v22/coq/plants/PE and its probe
           ~/.cache/lp-ai0c/v22/coq/probes/src/PEProbe22.v; ~/.cache/lp-ai0c/v22/coq/probes/src/EventProbe22.v;
           version 23: the probe files are under probes/src/, review 22's R22C-5]
       B24b an event on the path of the pass BEFORE THAT, for the confirming pass (rule (iii), version 22, at LPass's
            c_e in LReach under RConfirm's LLoopPass's llp_next) | NoCapOut asked only where that pass's path passes
            no configuration of a given case | §O (o) pq_no_split: pq_pair_confirm2 (the confirming pass from fsD
            after pdfTeX's own first pass, whose path passes every event, and a pdfTeX_L retry pass from fsA that
            jumps) (version 22) | [M, version 22, part 2: ~/.cache/lp-ai0c/v22/coq/plants/PE2 and its probe
            ~/.cache/lp-ai0c/v22/coq/probes/src/PE2Probe22.v; ~/.cache/lp-ai0c/v22/coq/probes/src/EventProbe22.v;
            version 23: the probe files are under probes/src/, review 22's R22C-5]
       B25 an event on pdfTeX's OWN RUN THROUGH THE SPAN (rule (iii), version 22, at OwnOut's c in Until, from the
           call to its return, and in HaltsBefore, from the call to a halt inside the span) | NoCapOut asked only
           where pdfTeX's own run from the call passes no configuration of a given case | for the run to a return:
           dcall and dret of the call's kind, every kind, §O (i) ao3_no_split (Rao3 k: its own run is the call and
           its return) [I]; for the run to a halt: dcall Some DLine, §O cap_no_split (cap_pair_a: pdfTeX's own
           decision halts at its DLine call) [I]; NO SENTINEL for every other case, not built in this version: every
           §O toy's own span is one step, from the call to its return or its halt; a toy whose own span passes an
           event between its call and its return or halt (an Rc variant with no return of the call's kind among those
           points) is buildable but not built; refused at the DecisionSplit_eq and DecisionSplitV_eq pins and by
           proof shapes only [I] (version 22) | [R: Sentinels.v §O, §O (i); derive.py's relbound.tsv; I]
   (C) CapErr (AI0c.v §1): a cumulative capacity's overflow line or read_font_info's room error, by its bytes
       (derived):
       C1 the prefix: any (print_nl's "! ", print_file_line's "<file>:<line>: ") | fixed to "! " (part 1's) | §O (c)
          cap_fle_caperr, room_fle_caperr, cap_fle1_caperr, capf_no_split; build.sh's capm and capr Examples, over
          every prefix | [M, v16: ~/.cache/lp-ai0c/v16/coq/plants/probes/P_caperr_anchored.v; v17:
          ~/.cache/lp-ai0c/v17/coq/plants/V17_room_anchored_probe; v19 part 3:
          ~/.cache/lp-ai0c/v19/audit/coqplants/probes/Fctx_fctx.v]
       C2 the new-line character: any, or none | none (no substitution) | §O (c) cap_nl_caperr, cap_nle_caperr,
          room_nlo_caperr, room_nldot_caperr; capm and capr, over every new-line character | [M, v16:
          P_caperr_nosubst.v; v17: V17_room_nosubst_probe; v19 part 3: Fctx_fctxnl.v]
       C3 the name set, narrowed | a cap name dropped (review 17's capfmx) | capm, one Example per cap line of
          twin/caps.txt | [M, v18: ~/.cache/lp-ai0c/v18/coq/probes/FmProbe18.v; v19:
          ~/.cache/lp-ai0c/v19/coq/probes/FmxProbe19.v]
       C4 the name set, widened, at the tail "=1]." under the prefix "! " (beyond the derivation) | an out name added
          (review 18's capwide, capwsave) | capn, one Example per out line of twin/caps.txt | [M, v19:
          CapwideProbe19.v, CapwsaveProbe19.v]
       C4b the name set, widened, for other tails, prefixes or new-line characters (beyond the derivation) | an out
           name added for those only | NO SENTINEL, not built in this version (version 19's disclosed C R19D-4): capn
           states each out name's message line only with the tail "=1]." under "! " and no new-line character; a
           widening of CapErr is the conservative direction (CapErr enters only through NoCapOut: GRAY, never a wrong
           KILL); refused by proof shapes and the CapErr_eq pin only | [R: build.sh, capn's generator; I]
       C5 the tail after "=" | narrowed (review 18's capnum2) | capm, over every tail | [M, v19: Num2Probe19.v]
       C6 the context lines | asked to be empty (review 18's ctx); for every prefix but "! " (fctx), its new-line and
          room forms (fctxnl, fctxroom) | §O (c) cap_ctx1_caperr, cap_ctx2_caperr, capx_no_split; capm and capr, over
          every context | [M, v19: CtxProbe19.v; v19 part 3: Fctx_fctx.v, Fctx_fctxnl.v, Fctx_fctxroom.v]
       C7 the l.N | asked to be none (line) | §O (c) cap_ctx1_caperr, cap_ctx2_caperr; capm, over every line | [M,
          v19: LineProbe19.v]
       C8 the room disjunct | dropped; its prefix fixed; its bytes unsubstituted | §O (c) room_caperr,
          room_fle_caperr, room_nlo_caperr, room_nldot_caperr; capr | [M, v17: V17_room_drop_probe,
          V17_room_anchored_probe, V17_room_nosubst_probe]
       C9 the file_line_error form (beyond the derivation) | as C1 (its prefix is print_file_line's) | as C1; the
          measured cap_fle_msg and room_fle_msg | as C1
       C10 the "=" after the name (beyond the derivation) | dropped (a widening) | NO SENTINEL, none can exist on
           pdfTeX's message set: a widening of CapErr is the conservative direction (GRAY, never a wrong KILL), every
           capm message keeps holding, and no out name of twin/caps.txt begins with a cap name [R], so every capn
           message still fails [I]; refused at the CapErr_eq pin only | [R: twin/caps.txt; I]
       C11 the fixed bytes (cap_text, the names, the room text) | any byte changed | capm and capr (each states a
           whole message line), and build.sh's caps.pl against twin/caps.txt and pdftex.web | [R]
       C12 CapErrO's None case (no first error) | made True (a widening: every outcome whose split pass ends with no
           error counted as an overflow; the design check of part 2's C12) | §O (n) lpn_split (§O (e)'s lp_split with
           the None case stated in its own proof, not through Proofs.v's caperro_none, on which lp_split and lp_kill
           rest) (version 21, fix part) | [M, this part: ~/.cache/lp-ai0c/v21/fix/coq/plants/C12 and its probe
           ~/.cache/lp-ai0c/v21/fix/coq/probes/C12Probe21.v]
   (D) doutD's kept items and COut (AI0c.v §10b): the trusted correspondence of a dictated return to pdfTeX's own
       (versions 15 and 16):
       D1 KeepsCall, item by item | one kept item made True: the dispatch shape, the lev shape, pb, the input stack's
          shape, hist_ok, \catcode, \endlinechar | §P (a) kd_no_split, kv_no_split, kp_no_split, ks_no_split,
          kh_no_split; §N (b) kc_no_doutD; §P (a) ke_no_split | [M, v16:
          ~/.cache/lp-ai0c/v16/coq/plants/probes/P_keep_*.v]
       D2 COut: pdfTeX's own outcome or a doutD one | COut := doutD | §N (c) oo_split, oo_dout_lacks_own | [M, row
          only: V15_cout_doutD_L4 of ~/.cache/lp-ai0c/v15/plants/summary.txt; no probe was built]
       D3 OwnOut: the first return of the call's kind | any later return of the kind (review 15's W5) | §P (b)
          tc_own_first, tc_twin_same_pc, tc_adm_same_pc | [M, v16: P_ownout_reach.v]
       D4 DecisionSplit's run: LReach | made Reach | §P (b) tc_split | [M, v16: P_split_reach.v]
       D5 a halt's coverage in OutHolds | made True | §N (d) hv_vacuous | [M, row only: V15_halt_vacuous_L3 of
          ~/.cache/lp-ai0c/v15/plants/summary.txt; no probe was built]
       D6 ChosenSub, the subset premise of LegalChosen | its dout half made True (version 15's V15_chosensub_true);
          the whole made True | NO SEMANTIC SENTINEL for the dout half, not built in this version: no toy has a
          LegalChosen outcome that is no LegalAll one (NOTE.md §7), though one is buildable (§R (e)'s R2jla and §R
          (h)'s Rjk read the legality: Rjk's LegalChosen outcomes are among its LegalAll ones, rjk_chosen_sub); the
          whole made True: Proofs.v ltwins_halt_mono, whose statement it makes false as csub does (A11) | [M, v15:
          NOTE.md §7; the whole: I, CsubProbe18.v's toy meets the True premise]
       D7 dr_page's second conjunct; dr_call; dr_dec | dropped, or made True | NO SEMANTIC SENTINEL, each with its
          reason in NOTE.md §7: no meaning theorem uses dr_page's second conjunct or dr_call, and no toy holds a hole
          open across a decision (dr_dec) | [M, v15: NOTE.md §7]
   THE J8 JUDGMENTS (version 22: the rule's judgment, applied by derive.py; their cells are listed in cells.tsv and
   are no table's axes): J8a: an earlier pass's outcome value (pdf, err), which occurs in its case only as an
   argument of PO; the predicate reads an earlier pass through the files it leaves and how it ends (A20, A21; B21,
   B21b, B21c); version 24 (review 23's R23K-4 and R23P-3; brief rule 4): EVERY CELL KIND WITH ITS FATE, 12 kinds for
   each of the four predicates. REFUTED BY A SENTINEL, table (A): a retry pass's earlier pass with pdf false or err
   Some, by dsr_no_pass (dsr_false_r_pdf_false, dsr_false_r_err_some); a confirming pass's earlier pass with pdf true
   or err None, by dsjl_no_pass (dsjl_false_c_pdf_true, dsjl_false_c_err_none) [M, version 24, part 2:
   ~/.cache/lp-ai0c/v24/coq/probes/Cells24.v, definitional probes, under the reading that a pass is its start files,
   so that a pass lying at the cell's case and at another case of the axis keeps the conjunct (review 23's reading;
   the other reading, the conjunct dropped at every start files that lie at the case, is not probed)]. REFUTED BY A
   SENTINEL, table (B), DecisionSplit: a confirming pass's earlier pass with pdf true, by cap_no_split (review 22's
   J8aProbe.v); a retry pass's earlier pass with pdf false or err Some, by pp_no_split, and a confirming pass's
   earlier pass with err None and the pass before it with pdf false or err Some, by pq_no_split (review 23's
   J8aCells.v) [M: ~/.cache/lp-ai0c/v24/coq/probes/J8aProbe.v and ~/.cache/lp-ai0c/v24/coq/probes/J8aCells.v, adopted
   and compiled on this tree]; DecisionSplitV's same six kinds are credited by a compiled probe,
   ~/.cache/lp-ai0c/v24/coq/probes/V1Probe.v (version 24's design check's file, adopted: the V form with the same
   witnesses, whose verdicts differ, VFails 1 false and VCompiles; Coq's primitives only; version 25, review 24's
   R24C-4: version 24's text here said "by an argument", which its header and the credit file did not). NO SENTINEL:
   table (A), each for no_pass_of_dstuck and kpass_of_lruns: a retry pass's earlier pass with pdf true
   (cellA_r_pdf_true; no such pass under -halt-on-error, where a failing pass writes no PDF: pdftex.web
   l.33437-33439, tex.ch l.879-895) or with err None (cellA_r_err_none: no dstuck toy has a failing pass with no
   first error); a confirming pass's earlier pass with pdf false (cellA_c_pdf_false: a pass that ends 0 and writes no
   PDF, the case set aside, NOTE.md section 6 (10)) or with err Some (cellA_c_err_some: a pass that ends 0 after an
   error, which -halt-on-error excludes, tex.ch l.879-895); the pass before a confirming pass's earlier pass, all
   four of pdf true, pdf false, err Some, err None (cellA_conf_after_retry: no dstuck toy has a confirming pass after
   a retry pass, a realistic case with no sentinel); table (B), each for DecisionSplit and DecisionSplitV: a retry
   pass's earlier pass with pdf true or err None, a confirming pass's earlier pass with pdf false or err Some, the
   pass before a confirming pass's earlier pass with pdf true or err None (by reading: the same cases as table (A)'s,
   no toy of table (B) has them; not probed) (48 cells); J8b: OwnOut's stopping test's bound configuration (fun y =>
   dret R y = Some k, k the call's kind), which ranges over the configurations of OwnOut's run, crossed on that run's
   own axis (B25); its kind is the call's (B17) (12 cells); J8c: table (B)'s terms (NoCapOut, nocap_graded_confirm)
   read in table (C) for CapErrO of the split pass's first error (B8) (9 cells).
   THE NO SENTINEL ROWS (generated from the rows above; from the NOTE commit that follows the code-final commit,
   NOTE.md §5's no-sentinel lists must equal this one): A2b, A4b, A5, A9, A12, A21, A22, A23, B20b, B21b, B21c, B25,
   C4b, C10, D6, D7, and, of the judgment J8a, table (A), each for no_pass_of_dstuck and kpass_of_lruns: a retry
   pass's earlier pass with pdf true (cellA_r_pdf_true; no such pass under -halt-on-error, where a failing pass
   writes no PDF: pdftex.web l.33437-33439, tex.ch l.879-895) or with err None (cellA_r_err_none: no dstuck toy has a
   failing pass with no first error); a confirming pass's earlier pass with pdf false (cellA_c_pdf_false: a pass that
   ends 0 and writes no PDF, the case set aside, NOTE.md section 6 (10)) or with err Some (cellA_c_err_some: a pass
   that ends 0 after an error, which -halt-on-error excludes, tex.ch l.879-895); the pass before a confirming pass's
   earlier pass, all four of pdf true, pdf false, err Some, err None (cellA_conf_after_retry: no dstuck toy has a
   confirming pass after a retry pass, a realistic case with no sentinel), table (B), each for DecisionSplit and
   DecisionSplitV: a retry pass's earlier pass with pdf true or err None, a confirming pass's earlier pass with pdf
   false or err Some, the pass before a confirming pass's earlier pass with pdf true or err None (by reading: the
   same cases as table (A)'s, no toy of table (B) has them; not probed), and every cell that
   ~/.cache/lp-ai0c/v24/coq/cells_credit.tsv marks NO SENTINEL (unmeasured): the cells of the other rows that version
   23 credited by its map's rule alone, for which version 24 has no plant of the cell's own weakening and no class
   argument (brief rule 4; design check R24D-8).
   VERSION 19, PART 2 (review 18, R18C-6 = C R18D-1, R18K-1, R18C-8 = C R18D-5 (b) LOW; brief §3, §4): §O (c)
   gains two measured overflows whose ErrInfo carries show_context's lines and its l.N (cap_ctx1_caperr,
   cap_ctx2_caperr) and §O's pair over them (capx_pair_a, capx_no_split, capx_no_kill), so CapErr narrowed to
   errors with no context or no line makes a theorem false; §R (c), version 18 part 3's Rjl, verified: a
   dstuck call reached only on a later pass AND only through a jump (dsjl_no_pass, with dsjl_weak,
   dsjl_first_clean, dsjl_own_clean), so LTwinsHalt's dstuck conjunct asked of the first pass OR of pdfTeX's
   own path (review 18's wunion) makes it false; §R (d), R2j: one reached only after TWO jumps
   (dsj2_no_pass, with dsj2_weak, dsj2_one_jump_clean), so the conjunct asked after at most one jump (wjump1)
   makes it false. The later-pass call is dstuck on a pass whose files are not empty, so only on a pass
   after one that wrote a file; the marker byte is read from the document's text (R18C-8).
   VERSION 18, PART 2 (review 17, R17C-1 = R17K-1 = R17P-5 LOW; brief §3): §L's ct_dstuck also marks the call of a
   document whose text holds the byte 76 on a pass whose files are not empty (so only on a pass after one that
   wrote a file; the byte is read from the document's text), with ct_no_dstuck_nofiles; §R at the end: (a) a dstuck call reached only on the
   confirming pass (dsl_no_pass; RG's Krg on dl), (b) one reached only through a doutD jump (dsj_no_pass; Rj,
   a second call at pc 4, and Kj, Krg2's kernel over it, on d1), each with its witness (dsl_weak with
   dsl_first_clean, dsj_weak with dsj_own_clean), so LTwinsHalt's dstuck conjunct asked of the first pass
   only, or of pdfTeX's own path only, makes a sentinel's statement false. §Q's citation of LTwinsHalt reads
   §10c (R17K-2).
   VERSION 17, PART 3 (review 16, R16T-1): cap_names in twin/caps.txt's order, so §O (c)'s four main-memory
   proofs pick cap_main_memory at its new position.
   VERSION 17, PART 2 (review 16, R16C-1 = R16K-2; review 17's design checks, R17SP-2; brief §4): §O (c) gains
   read_font_info's room error, measured under print_nl's "! ", -file-line-error's prefix, \newlinechar=`o and
   \newlinechar=`. (room_caperr, room_fle_caperr, room_nlo_caperr, room_nldot_caperr), so CapErr's room disjunct
   dropped, anchored or unsubstituted is refused by a theorem; §O (f), after §O (e): a RETRY pass's overflow,
   the layout's, and a KILL (rty_split, rty_kill, with Krty), which a NoCapOut over the split pass and every
   retry pass refuses at rty_split_pass_clean.
   VERSION 17 (review 16, R16K-1, R16P-1 MEDIUM; brief §1, §2): NoCapOut on the split pass alone, so §O's
   cap_no_split is proved through cap_cout_halt and cap_nocap_cout (every halt carries cap_msg, the NoCapOut
   outcomes are the call's one return) and §O (b)'s cap2 sentinel still gives no KILL; §O (e), review 16's LP.v
   ported: a later pass's overflow, the layout's, and a KILL (lp_split, lp_kill, with Klp), which version 16's
   every-pass reading refuses; every toy Resumable gains Resumable's dstuck field (none, fun _ _ => False), the
   call family's ct_dstuck (the call of a document holding the byte 83) with ct_no_dstuck for the PASS proofs on
   d0; §Q at the end: a dstuck call has no PASS (dst_no_pass) though every other PASS conjunct holds (dst_weak).
   VERSION 16 (review 15, R15K-1, R15K-2, R15K-3; review 16, R16S-1, R16S-2, R16S-4), at the end of
   this file: §O, a split only a cumulative capacity's overflow makes (cap_no_split, cap_no_kill,
   cap_gray; part 1); §O (b), the overflow on the split pass whose files a later pass fails on
   differently, refused by NoCapOut and not by part 1's conjunct (cap2_pair, cap2_own_cap,
   cap2_no_split, cap2_no_kill); §O (c), the message lines measured under a \newlinechar and under
   file_line_error_style are CapErr's (cap_nl_caperr, cap_nle_caperr, cap_fle_caperr); §O (d), part 3,
   a split on the save stack's overflow, which is not CapErr (save_not_caperr, save_split); §P (a), each
   of KeepsCall's kept items in turn (ks_, ke_, kh_, kd_, kv_, kp_no_split, each with its
   _split_without_keeps); §P (b), two calls of one kind in one pass: a split only a pdfTeX_L run
   reaches (tc_split; tc_no_split_reach), and OwnOut's first return (tc_own_first, tc_twin_same_pc,
   tc_adm_same_pc).
   VERSION 15, PART 2 (review 14, R14C-1, R14C-2, R14K-4; brief §1 (i), §2), at the end of this
   file, on the call family: §H (c) PORTED (review 14's RcPort14.v: R12K-1's one-segment EndsAlt
   shape under version 14, rc14_no_split, rc14_no_kill, krc14_treatment, krc14_no_branches,
   rc14_pass); §N (a) the subset premise's instance (ct_chosen_sub), (b) a return that does not
   keep KeepsCall's items (kc_no_split, kc_split_without_keeps: the "doutD without its kept
   items" row's semantic sentinel), (c) a dout lacking pdfTeX's own outcome (oo_split,
   oo_dout_lacks_own: the "COut := doutD" row's), (d) vacuous halt coverage (hv_vacuous: the
   "OutHolds BEnd/DHalt := True" row's). §H (d)'s rg2_meaning now writes its jumps out
   (LStep's disjunct, not jump_lreach), so a pdfTeX_L jumping only from returns is refused there.
   §L (a)'s header: hl_pass13 is a version 13 RECORD (its statements are version 13's whole set),
   and version 13's LStep13 alone, planted into version 14, reaches no semantic sentinel (review 14,
   R14K-4; NOTE.md §6).
   VERSION 14, PART 2B (review 13; brief §4): the sentinels of version 14's classes, at the end of
   this file, on one family of toys whose decision call and return are distinct configurations
   (§L's CToys), each with its WEAKENING named:
   - L (R13P-1, R13T-2): (a) HaltSpan.v's shape, pdfTeX's own decision halting inside the span and
     another legal one returning and compiling (hl_split_a), and (b) t0/t1's, pdfTeX's own
     returning and another halting (hl_split_b): the KILL with a K0 at both strengths (hl_kill) and
     no PASS (hl_no_pass); under version 13's pdfTeX_L (jumps from returns), the kernel that folds
     inside the span exactly to pdfTeX's own outcome is a version 13 treatment and version 13's PASS
     holds on both (hl_pass13); with CallsCovered dropped it meets every other conjunct of version
     14's Treatment (hl_weak); under (LReached, eq), which is admissible here, (b)'s KILL still
     fires (hl_kill_under_eq: version 13's kill_never_under_eqL has no version 14 form); (c) the
     forced fold at a call: a kernel folding across the call is unsound only through SegEnd's
     DecCall (hl_cross_not_sound);
   - M (R13K-2): a cause-only split, the KILL at the cause strength and not at the verdict-only one,
     every treatment Outside, GRAY under a verdict-only ruling (cm_kill, cm_no_kill_v, cm_outside,
     cm_gray);
   - H (d) (R13K-1): RG.v and RG2.v ported: version 14's class decides d0, PASS on [d0] (rg_pass,
     rg2_pass); version 13's class (CacheNoBranches) makes every treatment Outside and the KILL
     without its split conjunct holds (rg_outside13, rg_kill_without_split13, rg2_outside13); RG2's
     two different pdfTeX_L runs graded alike, the PASS MEANING SENTINEL of version 14 (rg2_meaning);
   - A, ported (R13C-1): a Stuck return reached by the jump on d0's first pass refutes every PASS
     through LTwinsHalt (sa_twins_halt_fails) AND through CallsCovered (sa_outside); lt2's weakening
     of LTwinsHalt alone does not bring the PASS back, lt2 with CallsCovered dropped does (sa_weak);
     a deviation from the brief, said at §A ported and in NOTE.md §6; and on the same d0, where no
     layout changes the graded outcome (sa_no_split), the KILL without its split conjunct holds
     (sa_kill_without_split): the split conjunct's sentinel under version 14;
   - K, ported: a decision call before the body start (DecAfterBody at calls): under version 13's
     DecAfterBody13 a kernel deciding d0 is a treatment and pass_meaning fails for it (k14_weak,
     k14_meaning_fails, k14_split, k14_kill);
   - B, C and F under version 14's statements (two_pass_refuted14, only_every_pass_fails14,
     kill68_refuted14, kill68_not_admissible14, kill68_no_split14, kill68_rest14, wide_refuted14,
     wide_rest14), and Split.v's toy (Split.v's version 14 block).
   The generic refutations nb_outside_gen, stuck_outside_gen and twins_halt_fails_gen are stated for
   every World, Layout and Resumable. WHAT IS NOT PORTED, kept as the version 13 (or version 12)
   records below, with what carries its discrimination in version 14: §A's and §E's Stuck twins
   (version 12's TwinsHalt; §A ported); §D's relocation PASS (its toy's call is its return, so its
   treatment cannot cover the other return: rg2_meaning is version 14's pass meaning sentinel); §G's
   page split (its kernels' page builder segment ends at the page builder's return, which
   call_segments_stmt refuses where the entry is also a call: not ported; dr_page is unchanged);
   §H (a) lo0's EndsRc and §H (b)'s split through the second pass's files (not ported; RG's Krg ends
   with an rc-bit alternative); §H (c) (PORTED in version 15's part 2, at the end; version 14 called
   it "superseded by §H (d)", but §H (d)'s kernels all use a Branches case, review 14's R14C-2);
   §I's \catcode kept item (Proofs.v's
   catD_conflict_unsat and catCall_conflict_unsat); §J's fold points at returns (hl_cross_not_sound
   for calls); §K (K ported).
   VERSION 14, part 2a: VERSION 13 RECORDS. Every version 13 statement here is under its *13
   name (AI0c.v §10d: twinD13, LReach13, LReached13, ObsAdmissible13, Treatment13,
   DecAfterBody13, DecisionSplit13, the KILLs and PASSes; Proofs.v's version 13 block, *13), and
   version 12's use DesignRequirements13; each toy's Resumable makes its decision returns its own
   calls (dcall = dret) with dout its version 13 twin as returns and no halt, so twin13 is that
   twin and twinK version 12's. §B's toy is Toy.v's, whose dout is now empty: its twinK is empty
   where it was equality, which no bound of §B's statements reads (closures are reflexive). Proof
   steps changed only where the new conjuncts ask (Keeps' dcall, SegEnd's and AtBoundary's
   DecCall, dec_segments_stmt's DecCall). Part 2b's ports and new sections are listed above.
   VERSION 13, part 2b (review 12, R12C-1 = R12W-1, R12K-3; brief §2): C, D, F, G, H (a)-(c) and
   I are under pdfTeX_L (twinD13, LReached13, DecisionSplit13, version 13's Treatment13 with
   DecAfterBody13), each toy's decision return marked by dret where layout sets its bit, the KILLs
   through kill_iff_decision_split13 and the PASSes through Proofs.v's no_split_of_decided13 and
   pass_excludes_kill13, at either legality. Each section's version-13 paragraph, after its toy,
   says what it proves and what replaced its version-12 discrimination; in short: C's no-layout
   KILL now fails three ways (kill68_refuted, kill68_not_admissible, kill68_no_split), so neither
   upper bound alone decides it; D is THE PASS MEANING SENTINEL (reloc_meaning: two different
   pdfTeX_L runs, pass_meaning13 applied); F's flip through adm13_obs_upper is impossible (a PASS
   member is a KILL under no pair: wide_reloc_no_flip; the flip needs version 12's split
   conjunct too, wide_reloc_flip12); G's KILL is a DecisionSplit13 at the entry and its weakening
   breaks dr13_dec with dr13_page (page_weak_rest, page_dec_kill_refuted); H (a) and (c) are PASSes
   whose weakened classes lose them (lo_v11_no_pass, rc_v12_outside, rc_kill12), H (b) a
   DecisionSplit13 through the second pass's files (fw_split, fw_kill); I's KILL needs no point
   before the \catcode change (cq_kill). New: J ports review 12's EscapeK.v with the cp0/cp1
   shape (KILL under version 13, e_kill; under version 12's fold points a PASS that pass_meaning13
   refutes, e_pass_W, e_meaning_fails_W; without γ's closure, e_meaning_needs_closed), and K shows
   DecAfterBody13 discriminates (k_weak_rest, k_meaning_fails). A, B and E are still on version
   12's statements (the *12 names of AI0c.v §10b); the version-12 text below describes them and
   the history of the others.
   Version 12 (part 1; review 11, R11F-1): C's, F's and
   G's splits are in the GRADED outcome, on the confirming pass (b_confirm, Split.v's
   split_confirm); H proves, on lo0's shape (twins differing only in the first pass's
   error), that the graded PageSplit fails and a treatment ending that pass with EndsRc
   decides the document, so no KILL, while under version 11's class (every pass's triple
   exact) the KILL holds (lo_no_page_split, lo_treatment, lo_no_kill, lo_v11_kill); and, on
   a split shown only through the second pass's files, the graded PageSplit and the KILL
   where version 11's first-pass split fails (fw_page_split, fw_kill, fw_no_split11).
   Version 13 (part 1; review 12, R12K-1): H (c) ports review 12's Rc.v: on a document whose
   first-pass rc moves with layout while its graded outcome does not, neither split holds
   and version 13's KILL fails by its split conjunct (rc_no_kill_split), a treatment ending
   that pass with two alternatives decides it (rc_treatment, rc_no_kill) and PASS holds on
   [d0] (rc_pass), while under version 12's class and version 12's KILL, the weakening, the
   KILL holds (rc_kill12, rc_summary). Part
   2 (R11F-2, R11X-1): I ports CatConflict.v under version 11's bounds (one reached
   configuration with a twin of another \catcode: no admissible pair, no PASS, no KILL;
   cat_conflict11, cat_conflict11_no_pass_no_kill), its premise unsatisfiable on twinK
   (cat_conflict12_unsat), and cq0's shape: no admissible pair under version 11's bounds
   (cq_no_admissible11, cq_no_pass_no_kill11); under version 12's, after the output
   routine's \catcode assignment no twin but itself (cq_no_twin_after), before it a twin
   (cq_twin_before), and the KILL from there (cq_admissible, cq_page_split, cq_kill). C's
   and F's bound sentinels are over twinK, the toys' twin. MEASURED (part 3; rows V12_*,
   G_drpage_* and R9F_obsfield* of ~/.cache/lp-ai0c/v12/plants/summary.txt): H fails under
   version 11's class (klo_obligations) and in G's dr13_page row
   (v11_outside_if_page_split11, after page_weak_rest); I when keeps is dropped, twinK's
   shape kept (obs_q_twinK, after Proofs.v's keeps_chain and *_conflict_unsat), and under
   obsfield (cq_admissible, after keeps_admissible and page_admissible). Version 11's text:
   A refutes a PASS by TwinsHalt, on the document's FIRST pass; B refutes a PASS by
   ReachesBody's every-pass clause; C refutes Kill68's KILL by either upper bound, where
   twin is equality (so kill_needs_twin refutes it too: review 9, R9F-4); D (version 10)
   PROVES a PASS, and so no KILL, where twin is not equality; E (version 10) refutes a PASS
   by TwinsHalt's every-pass clause, where TwinsHalt on the first pass alone holds; F
   (version 10) refutes, by adm13_obs_upper, the KILL statement under obs_wide on Split.v's
   toy, where twin is not equality; that d0's KILL also holds under the admissible
   obs_split, so there the weakening changes no verdict (review 10, R10F-4), and wide_rest's
   last conjunct is split_kill moved to obs_wide; version 11 rebuilds F on D's relocation
   toy, where the weakening turns D's PASS on d0 into a KILL on the same d0
   (wide_reloc_flip), which adm13_obs_upper refutes (wide_reloc_refuted); G (version 11) proves
   a KILL through a page builder entry, kill_of_page_split, where BodySplit fails at the
   first boundary, and refutes it with page_segments_stmt at version 10's
   (page_v10_kill_refuted). Each refutation has a companion (only_twins_halt_fails,
   only_every_pass_fails, kill68_rest, only_late_twins_fail, wide_rest, wide_reloc_flip,
   page_weak_rest) that proves the toy's other conditions, so that it rests on the one
   condition named. Which weakening makes which section fail is MEASURED (NOTE.md §7's
   discrimination tables, from the D_, G_, R8F4_plantK_L2, R9F_obfield and R9F_obsfield rows of
   ~/.cache/lp-ai0c/v11/plants/summary.txt: each weakening planted alone, then with each catcher
   found before it taken out of the way): A fails when TwinsHalt is made vacuous, and not when it is
   narrowed to the document's first pass (E then fails); B when ReachesBody's every-pass clause is
   narrowed to the first pass, and when KPass is narrowed to the kernel's initial abstract files; C
   when adm13_obs_upper, or adm13_inv_upper, is made True; D when an added Obligations field forbids two
   distinct twins in a gamma (review 9's obfield); E when TwinsHalt is narrowed to the first pass or
   made vacuous; F and F rebuilt when adm13_obs_upper is True (wide_refuted, wide_reloc_refuted); G
   when dr13_page is version 10's (page_weak_rest), and when an added ObsAdmissible13 field asks lev to
   be None on Inv (review 9's obsfield: page_admissible). No section here catches a weakening of the
   lower bounds adm13_inv_lower and adm13_obs_lower (Proofs.v's inv_determined, eq_not_admissible and
   reached_not_admissible do), nor of body_pos's rules (a)-(d) (AI0c.v's Examples do).
   Once every catcher before it is out of the way, Check.v refuses each of these
   weakenings: at a definitional equation, an eliminator or field binding, or a binding of
   a theorem below, which Check.v writes with the statement it proves or refutes.

   A. TwinsHalt refutes review 7's Stuck-twin PASS (R7C-1). Review 7 proved PASS on d0 with
      the bit-reading kernel K0s, under the (Inv, obs_split) under which Split.v's KILL
      fires on d0, because the model is STUCK on d0's body-start twin. Ported from part 2
      of version 8 (~/.cache/lp-ai0c/v8/repro/R6MStuck8.v, R7StuckPass8.v; review 6's
      R6MStuck.v and review 7's R7StuckPass.v before them). Changes: Inv is the one
      admissible invariant for bit_twin (version 8's Inv := every configuration is not
      admissible since version 9), and only_twins_halt_fails also shows the pair
      ObsAdmissible13, so the PASS is refuted by TwinsHalt alone.
   B. ReachesBody's every-pass clause refutes a PASS whose SECOND pass never reaches the
      body start (R7C-2, R7F-7; review 8, R8C-2, R8F-4). A two-pass toy: the first pass, from
      the document's own (empty) files, reaches the body start one step in, and its twins
      halt; it writes one file, and the second pass, from that file system, which only the
      kernel's NON-INITIAL abstract file state describes, never reaches a BodyStart (the
      toy's Layout puts the main file at line 0 when files exist). Every kernel that decides
      the document runs that second pass (Proofs.v, decided_kpass_next), so the PASS is
      refuted for every kernel (two_pass_refuted), while the toy's kernel K2 is a treatment
      that decides it, under an admissible pair, with halting twins and a body start on its
      first pass (only_every_pass_fails). Under review 8's plantK (KPass narrowed to the
      kernel's INITIAL abstract files) the refutation does not hold [M, in scratch copies
      under ~/.cache/lp-ai0c/v9/narrow/: with the narrowing, Proofs.v's decided_kpass_next
      no longer compiles (plantK.out, FAIL Proofs.v), and with that theorem removed,
      pass/docs/v27/spike/ai/ai0c/Narrow.v PROVES this toy's PASS,
      ai0c_pass13_stmt Etoy O2 Wtoy L2 Rtoy I2 eq [] [d2], on Coq's primitives only].
   C. Kill68's no-layout KILL is REFUTED by either upper bound (R8F-2). Review 6's toy
      (Kill5.v, then Kill6/Kill67), ported to version 8 by part 2
      (~/.cache/lp-ai0c/v8/repro/v8/Kill68.v): a hidden bit no layout holds, so its twin
      relation is equality; Inv := every configuration and same_obs_b forgets the bit.
      Version 8 admitted the pair and the KILL fired (kill_fires_loose). Since version 9
      same_obs_b relates configurations no chain of twins joins (kill68_obs_upper_fails),
      and Iloose holds configurations no run from a reached one or a twin reaches
      (kill68_inv_upper_fails): either refutes the KILL (kill68_refuted,
      kill68_not_admissible), while everything else version 8's KILL used still holds
      (kill68_rest: the split over the unreached twin, and the pinned kernel that decides
      every document with a literal). Its twin is equality, so kill_needs_twin refutes the
      KILL too; F is the case where it does not.
   D. A relocation: PASS with a distinct, unreached, halting twin (review 9, R9F-1).
   E. A Stuck twin on the SECOND pass only (review 9, R9F-4).
   F. adm13_obs_upper where twin is not equality (review 9, R9F-4).
   F, rebuilt (version 11): adm13_obs_upper flips a verdict (review 10, R10F-4).
   G. A page split: a KILL through a page builder entry (review 10, R10F-3).
   H. The graded outcome (version 12; review 11, R11F-1).
   Each of D, E, F, G and H says more at its section. The toys' twin relations are instances of
   AI-7's abstract one for their own step*, not pdfTeX's (AI0c.v §3). *)
From Coq Require Import ZArith List Bool PArray Uint63 Lia Relation_Operators.
From PS Require Import Syntax Values Interp.
From AI0c Require Import AI0c Proofs Toy Split.
Import ListNotations.
Local Open Scope Z_scope.

(* ======================================================================= A. a Stuck twin *)

(* As Esplit, but the run is STUCK when the bit is clear. *)
Definition Est : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => if pre_bit (io_stdin (st_io st))
                            then EHalt 0 (halt_st (st_io st))
                            else EStk StCharSign (halt_st (st_io st))) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

Lemma st_job0 : forall x, job Est 0 x = EStk StFuel (e_init Est x).
Proof. reflexivity. Qed.
Lemma st_job1 : forall x, exists st, job Est 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma st_job2 : forall x, exists st, job Est 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma st_job3 : forall f x,
  job Est (S (S (S f))) x =
  if pre_bit (io_stdin x) then EHalt 0 (halt_st x) else EStk (StIn 0 StCharSign) (halt_st x).
Proof. intros f x. cbn. destruct (pre_bit (io_stdin x)); reflexivity. Qed.

Theorem st_fuel : fuel_monotone_stmt Est.
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite st_job0 in Hnf. discriminate.
  - destruct (st_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (st_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !st_job3. reflexivity.
Qed.

(* pc 0: as Split.sstep (the io kept); pc 1: halt with 0 if the bit is set, else STUCK. *)
Definition ststep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => if sc_bit c then SHalted 0 (halt_st (sc_io c))
           else SStuck (StIn 0 StCharSign) (halt_st (sc_io c))
  end.

Definition Rst : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) ststep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => None)
        (fun _ => None)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

Lemma st_halts_inv : forall (P Q : SC -> Prop) c rc st',
  sc_pc c = 1%nat -> HaltsBefore Rst P Q c rc st' ->
  sc_bit c = true /\ rc = 0 /\ st' = halt_st (sc_io c).
Proof.
  intros P Q c rc st' Hpc H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _]; subst;
    cbn in Hs0; unfold ststep in Hs0; rewrite Hpc in Hs0; destruct (sc_bit c) eqn:Hb;
    try discriminate; injection Hs0 as <- <-; auto.
Qed.

Theorem st_ai7 : ai7_agrees_stmt Est Rst.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite st_job0 in Hj. discriminate.
      * destruct (st_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (st_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite st_job3 in Hj. destruct (pre_bit (io_stdin x)) eqn:Hz; [|discriminate].
        injection Hj as <- <-.
        eapply hb_more with (c1 := c1_of x); [exact I|reflexivity|intros []|].
        apply hb_now; [exact I|]. cbn. unfold ststep, c1_of. cbn. rewrite Hz. reflexivity.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (st_halts_inv _ _ (c1_of x) _ _ eq_refl H1) as [Hb [-> ->]].
      exists 3%nat. rewrite st_job3. cbn in Hb. rewrite Hb. reflexivity.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite st_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (st_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (st_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite st_job3 in Hj. destruct (pre_bit (io_stdin x)) eqn:Hz; [discriminate|].
        injection Hj as <- <-. eapply sf_more with (c1 := c1_of x); [reflexivity|].
        apply sf_now. cbn. unfold ststep, c1_of. cbn. rewrite Hz. reflexivity.
    + intros H. inversion H as [c0 s0 st0 Hs0 | c0 c10 s0 st0 Hs0 H1]; subst; cbn in Hs0;
        [discriminate|]. injection Hs0 as <-.
      inversion H1 as [c2 s2 st2 Hs2 | c2 c3 s2 st2 Hs2 _]; subst; cbn in Hs2.
      * unfold ststep in Hs2. cbn in Hs2. destruct (pre_bit (io_stdin x)) eqn:Hz; [discriminate|].
        injection Hs2 as <- <-. exists 3%nat. rewrite st_job3, Hz. split; reflexivity.
      * unfold ststep in Hs2. cbn in Hs2. destruct (pre_bit (io_stdin x)); discriminate.
Qed.

Lemma st_height : forall c c1, step Rst c = SNext c1 -> HeightStep Lsplit Rst c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Theorem st_lev : lev_coherent_stmt Lsplit Rst.
Proof. intros x c c1 _ Hs. exact (st_height c c1 Hs). Qed.

(* The kernel with only the bit-set case; it declines (no a0) a document whose bit is clear. *)
Definition K0s : Kernel Lsplit Rst :=
  mkKernel Lsplit Rst bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => if pre_bit (d_main d) then Some true else None)
    (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 1%nat /\ sc_bit c = true /\ a = true)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => sc_bit c = g)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rst d c)
    (fun d => mkInst (e_rev Est) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma st_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rst d (c1_of (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs)).
  { unfold c1_of, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Theorem k0s_obligations : Obligations Est Osplit Wtoy Lsplit Rst K0s.
Proof.
  constructor.
  - exact st_fuel.
  - exact st_ai7.
  - exact st_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc [Hbit _]] _ _ [pre [g [post [Hcs [Hg Hpre]]]]].
    cbn in Hg. destruct c as [pc bit l co x]. cbn in Hpc, Hbit, Hg. subst pc bit.
    destruct pre as [|e1 pre]; cbn in Hcs.
    + injection Hcs as <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|reflexivity]|auto].
    + destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c [_ [Hbit ->]] _ _. injection Hg as <-. cbn. rewrite Hbit.
    destruct g; cbn; split; intros H; congruence.
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    cbn in Ha0. destruct (pre_bit (d_main d)) eqn:Hz; [|discriminate]. injection Ha0 as <-.
    destruct (st_c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1_of (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. cbn. rewrite Hz. auto.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k0s_design : DesignRequirements13 Wtoy Lsplit Rst K0s.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma st_start_not_body : forall d x, ~ BodyStart Lsplit Rst d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Theorem k0s_pinned : Pinned Wtoy Lsplit Rst K0s.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply st_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (st_c1_body_start d fs bl bc E)).
Qed.

Theorem k0s_decides : decide_doc Lsplit Rst K0s d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The one admissible invariant for bit_twin here (Proofs.v, inv_determined). *)
Definition Ist (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rst c0 /\ (c1 = c0 \/ twin13 Rst LegalAll c0 c1) /\ Reach Rst c1 c.

(* obs_split is admissible for Rst with Ist: every field, both upper bounds included. *)
Lemma st_admissible : ObsAdmissible12 Wtoy Lsplit Rst Ist obs_split.
Proof.
  apply admissible_of_so; [intros c c' H; exact H|..].
  - intros d fs. exists (start Rst (pass_io Wtoy d fs)), (start Rst (pass_io Wtoy d fs)).
    split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
  - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
    split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
  - intros c c1 _ Hs. exact (st_height c c1 Hs).
  - intros c c' Hr Ht. exists c, c'. split; [exact Hr|]. split; [right; exact Ht|constructor].
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ Hs. apply rst_step. exact Hs.
  - intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

(* d0's pass from its own files reaches body0 in one step, and the model halts there. *)
Lemma reach_body0 : Reach Rst (start Rst (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) body0.
Proof. eapply reach_step; [reflexivity|constructor]. Qed.

Lemma halts_body0 : Halts Rst body0.
Proof. exists 0, (halt_st x0). apply hb_now; [exact I|reflexivity]. Qed.

(* d0's body start and its twin are related by obs_split, the twin is in Ist, and the
   model does not halt from it (it is GRAY). *)
Theorem stuck_twin : c1_of x0 = body0 /\ Ist twin0 /\ obs_split body0 twin0 /\ ~ Halts Rst twin0.
Proof.
  split; [reflexivity|]. split.
  - exists body0, twin0. split; [exists d0, (io_fs (w_doc_io Wtoy d0)); exact reach_body0|].
    split; [right; repeat split|constructor].
  - split; [repeat split|].
    intros (code & st & H). destruct (st_halts_inv _ _ twin0 _ _ eq_refl H) as [Hb _]. discriminate.
Qed.

(* K0s is a treatment: its γ, occurrence and keys are closed toward halting twins. *)
Theorem k0s_treatment : Treatment12 Est Osplit Wtoy Lsplit Rst Ist obs_split K0s.
Proof.
  split; [exact k0s_obligations|]. split; [exact k0s_design|]. split; [exact k0s_pinned|].
  split.
  - intros a c c' _ _ (H1 & _ & _ & _) [code [st Hh]] (Hpc & _ & Ha).
    cbn in Hpc. rewrite Hpc in H1.
    destruct (st_halts_inv _ _ c' _ _ (eq_sym H1) Hh) as [Hb _].
    split; [congruence|]. split; [exact Hb|exact Ha].
  - split; [intros B u c c' _ _ _ _ H; exact H|].
    intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

(* Every kernel that meets the Obligations and decides d0 runs d0's first pass, which
   reaches body0, from which the model halts; body0's twin twin0 is in Ist, related by
   obs_split, and the model is Stuck on it. *)
Theorem d0_fails_twins_halt : forall K : Kernel Lsplit Rst,
  Obligations Est Osplit Wtoy Lsplit Rst K ->
  is_outside (decide_doc Lsplit Rst K d0) = false ->
  ~ TwinsHalt Wtoy Lsplit Rst Ist obs_split K d0.
Proof.
  intros K Hob Ho Ht.
  pose proof (decided_kpass Est Osplit Wtoy Lsplit Rst K Hob d0 Ho) as Hk.
  destruct stuck_twin as [_ [Hi [Hs Hn]]].
  exact (Hn (Ht _ Hk body0 reach_body0 halts_body0 twin0 Hi Hs)).
Qed.

(* So review 7's stuck_pass does not hold: PASS with members [d0] is refuted, whatever the
   battery. *)
Theorem stuck_pass_refuted : forall battery,
  ~ ai0c_pass12_stmt Est Osplit Wtoy Lsplit Rst Ist obs_split battery [d0].
Proof.
  intros battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [_ [Ht Ho]].
  exact (d0_fails_twins_halt K Hob Ho Ht).
Qed.

(* What still holds of review 7's construction: the pair is admissible, K0s is a treatment
   and decides d0, and d0 reaches its body start on its first pass and on every pass K0s
   may run. Only TwinsHalt fails. *)
Theorem only_twins_halt_fails :
  ObsAdmissible12 Wtoy Lsplit Rst Ist obs_split /\
  Treatment12 Est Osplit Wtoy Lsplit Rst Ist obs_split K0s /\
  is_outside (decide_doc Lsplit Rst K0s d0) = false /\
  ReachesBody Wtoy Lsplit Rst K0s d0 /\
  ~ TwinsHalt Wtoy Lsplit Rst Ist obs_split K0s d0.
Proof.
  split; [exact st_admissible|]. split; [exact k0s_treatment|].
  split; [rewrite k0s_decides; reflexivity|]. split.
  - split.
    + exists body0. split; [exact reach_body0|exact (proj2 (st_c1_body_start d0 _ 1 17 pos_d0))].
    + intros fs _. exists (c1_of (pass_io Wtoy d0 fs)). split.
      * eapply reach_step; [reflexivity|constructor].
      * exact (proj2 (st_c1_body_start d0 fs 1 17 pos_d0)).
  - apply d0_fails_twins_halt; [exact k0s_obligations|rewrite k0s_decides; reflexivity].
Qed.

(* ======================================================================= B. a later pass *)

(* The file the toy's first pass writes; every pass ends with exactly it on disk. *)
Definition fs1 : fsnap := [([97], [])].
Definition O2 : Observation := mkObs (fun _ => true) (fun _ => None) (fun _ => fs1).

(* As Ltoy, but the main file's level is at line 0 whenever the pass's file system is not
   empty: a pass from fs1 never passes the literal. *)
Definition pos2 (st : state) : Z * Z :=
  if fsp st =? 0 then (0, 0) else
  match io_fs (st_io st) with
  | [] => match body_pos (io_stdin (st_io st)) with Some p => p | None => (0, 0) end
  | e :: fs' => (0, 0)
  end.
Definition L2 : Layout :=
  mkLayout (fun st => Some [LvFile 0 (fst (pos2 st)) (snd (pos2 st)) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Definition d2 : Doc := mkDoc [] begin_document.

(* The abstract file state is a bool: false describes the document's own (empty) files,
   true describes fs1, the files a pass writes. The body starts at the first configuration
   after the job's start, on every pass. *)
Definition K2 : Kernel L2 Rtoy :=
  mkKernel L2 Rtoy bool bool unit unit unit unit Doc unit unit
    toy_parse                                                 (* k_parse *)
    (fun _ => false) (fun _ f => Some f) (fun _ _ => true) (fun a => a)
    (fun _ _ => CutSeg (mkSeg tt []))                         (* k_cut *)
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]              (* k_cache: an EMPTY read set *)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ _ => True)                                         (* k_gamma *)
    (fun f fs => fs = if f then fs1 else [])                  (* k_gamma_files *)
    (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])                            (* k_occurs: the cut segment *)
    (fun _ _ _ _ => False)                                    (* k_segend *)
    (fun _ _ c => snd c = 1%nat)                              (* k_body_start *)
    (fun d => mkInst (e_rev Etoy) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

(* The one admissible invariant for twin := eq. *)
Definition I2 : conf Rtoy -> Prop := Reached Wtoy Rtoy.

Lemma l2_start_not_body : forall d x, ~ BodyStart L2 Rtoy d (x, O).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack L2 (store Rtoy (x, O))) with (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* No configuration of a pass from fs1 is a body start. *)
Lemma l2_no_body_from_fs1 : forall d n, ~ BodyStart L2 Rtoy d (pass_io Wtoy d fs1, n).
Proof.
  intros d [|n]; [apply l2_start_not_body|].
  intros (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack L2 (store Rtoy (pass_io Wtoy d fs1, S n))) with
    (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* A run of the toy's step* keeps its io. *)
Lemma rtoy_reach_fst : forall a b, Reach Rtoy a b -> fst b = fst a.
Proof.
  intros a b H. induction H as [a|a a1 b Hs _ IH]; [reflexivity|].
  rewrite IH. exact (dstep_fst Etoy a a1 Hs).
Qed.

Lemma l2_body_fs0 : forall n, BodyStart L2 Rtoy d2 (pass_io Wtoy d2 [], S n).
Proof.
  intros n. exists 1, 16. split; [reflexivity|]. exists [], 0, 1, 16, 0. split.
  - reflexivity.
  - right. split; lia.
Qed.

Theorem k2_obligations : Obligations Etoy O2 Wtoy L2 Rtoy K2.
Proof.
  constructor.
  - exact toy_fuel.
  - exact (deep_ai7 Etoy toy_fuel).
  - apply (deep_lev Etoy L2 2%nat). intros st. eexists. split; reflexivity.
  - (* cache_sound: the one entry, empty key; every pass ends writing fs1 *)
    intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ _ _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct pre as [|e pre].
    + injection Hcs as _ <- _. cbn. destruct c as [x n].
      exists (toy_halt_state x). split; [|split; [reflexivity|split; reflexivity]].
      apply toy_halts_from. intros c' [Hs|[Hp|[[d [Hd _]]|[[k Hk]|[k Hk]]]]]; [exact Hs|discriminate|exact Hd|discriminate|discriminate].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - (* a0_sound: the body starts at the first configuration after the job's start *)
    intros d cfg B f fs a Hp _ _.
    exists (pass_io Wtoy d fs, 1%nat). split.
    + apply until_one; [exact I|reflexivity|reflexivity].
    + split.
      * left. exists 0, (fst (pos2 (store Rtoy (pass_io Wtoy d fs, 1%nat)))),
                (snd (pos2 (store Rtoy (pass_io Wtoy d fs, 1%nat)))), 0, [], None.
        split; reflexivity.
      * split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|exact I].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (toy_parse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k2_design : DesignRequirements13 Wtoy L2 Rtoy K2.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

(* K2's body start is the first configuration after the job's start. On a pass from the
   document's own files that is the statement's body start; on a pass from fs1 no
   configuration is one, so the pin binds nothing there: the late-pass gap that
   ReachesBody's every-pass clause closes. *)
Theorem k2_pinned : Pinned Wtoy L2 Rtoy K2.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply l2_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. reflexivity.
Qed.

Theorem k2_decides : decide_doc L2 Rtoy K2 d2 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma i2_admissible : ObsAdmissible12 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)).
Proof.
  apply admissible_of_so; [intros c c' []|..].
  - intros d fs. exists d, fs. constructor.
  - intros c c1 [d [fs Hr]] Hs. exists d, fs. exact (reach_snoc _ _ _ _ Hr Hs).
  - intros c c1 _ Hs. apply (deep_height Etoy L2 2%nat); [|exact Hs].
    intros st. eexists. split; reflexivity.
  - intros c c' Hr [].
  - intros c Hr. exists c, c. split; [exact Hr|]. split; [left; reflexivity|constructor].
  - intros c; reflexivity.
  - intros c c' H; symmetry; exact H.
  - intros c1 c2 c3 H1 H2; congruence.
  - intros c c' _ _ [].
  - intros c c' _ _ <-. apply rst_refl.
  - intros c c' <-. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [tauto|]. split; [intros b; reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem k2_treatment : Treatment12 Etoy O2 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2.
Proof.
  split; [exact k2_obligations|]. split; [exact k2_design|]. split; [exact k2_pinned|].
  split; [intros a c c' _ _ _ _ _; exact I|]. split; [intros B u c c' _ _ _ _ H; exact H|].
  intros key cs Hin c c' _ _ _ _ _. destruct Hin as [Heq|[]]. injection Heq as <- <-.
  unfold KeyHolds. constructor.
Qed.

(* fs1 is described by K2's NON-initial abstract file state only, and K2's second pass
   runs from it. *)
Theorem k2_second_pass_files :
  KPass L2 Rtoy K2 d2 fs1 /\ (forall cfg, ~ k_gamma_files K2 (k_init_files K2 cfg) fs1).
Proof.
  split.
  - exists d2, tt, true, true. split; [reflexivity|]. split; reflexivity.
  - intros cfg H. discriminate H.
Qed.

(* Every kernel that decides d2 runs its second pass from fs1, the file system the first
   pass writes, and no configuration of that pass is a body start: so ReachesBody fails
   for every such kernel, and the PASS is refuted, whatever Inv, same_obs and battery. *)
Theorem two_pass_refuted : forall Inv same_obs battery,
  ~ ai0c_pass12_stmt Etoy O2 Wtoy L2 Rtoy Inv same_obs battery [d2].
Proof.
  intros Inv same_obs battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [[_ Hall] [_ Ho]].
  destruct (decided_kpass_next Etoy O2 Wtoy L2 Rtoy K Hob d2 Ho) as (rc & pdf & err & fs & Hpass & Hk).
  assert (Hfs : fs = fs1).
  { destruct Hpass as (fuel & code & st & _ & Heq). injection Heq as _ _ _ ->. reflexivity. }
  subst fs. destruct (Hall fs1 Hk) as [c [Hr Hb]].
  pose proof (rtoy_reach_fst _ _ Hr) as Hf. destruct c as [x n]. cbn in Hf. subst x.
  exact (l2_no_body_from_fs1 d2 n Hb).
Qed.

(* What holds of the toy: the pair is admissible, K2 is a treatment that decides d2, d2's
   twins halt on every pass, and its FIRST pass reaches its body start. Only the
   every-pass clause of ReachesBody fails. *)
Theorem only_every_pass_fails :
  ObsAdmissible12 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) /\
  Treatment12 Etoy O2 Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2 /\
  is_outside (decide_doc L2 Rtoy K2 d2) = false /\
  TwinsHalt Wtoy L2 Rtoy I2 (@eq (conf Rtoy)) K2 d2 /\
  (exists c, Reach Rtoy (start Rtoy (pass_io Wtoy d2 (io_fs (w_doc_io Wtoy d2)))) c /\
             BodyStart L2 Rtoy d2 c) /\
  ~ (forall fs, KPass L2 Rtoy K2 d2 fs ->
       exists c, Reach Rtoy (start Rtoy (pass_io Wtoy d2 fs)) c /\ BodyStart L2 Rtoy d2 c).
Proof.
  split; [exact i2_admissible|]. split; [exact k2_treatment|].
  split; [rewrite k2_decides; reflexivity|]. split.
  - intros fs _ c _ _ [x n] _ _. exists 0, (toy_halt_state x).
    apply toy_halts_from. intros _ [].
  - split.
    + exists (pass_io Wtoy d2 [], 1%nat). split.
      * eapply reach_step; [reflexivity|constructor].
      * exact (l2_body_fs0 0).
    + intros Hall. destruct (Hall fs1 (proj1 k2_second_pass_files)) as [c [Hr Hb]].
      pose proof (rtoy_reach_fst _ _ Hr) as Hf. destruct c as [x n]. cbn in Hf. subst x.
      exact (l2_no_body_from_fs1 d2 n Hb).
Qed.

(* ======================================================================= C. Kill68 *)

Definition bconf : Type := ((io * nat) * bool)%type.

Definition bstep (c : bconf) : StepRes bconf :=
  match c with
  | ((x, n), true) => if Nat.ltb n 3 then SNext ((x, S n), true) else SHalted 0 (toy_halt_state x)
  | ((x, n), false) => SHalted 1 (e_init Etoy x)
  end.

(* As in Toy.v: every configuration but the job's start is a dispatch point. *)
Definition bstore (c : bconf) : state :=
  match snd (fst c) with O => e_init Etoy (fst (fst c)) | S _ => past (e_init Etoy (fst (fst c))) end.

(* The bit is control state no layout holds, so the twin relation is equality. *)
Definition Rb : Resumable :=
  mkRes bconf bstore (fun x => ((x, O), true)) bstep
        (fun c => if Nat.eqb (snd (fst c)) 0 then None else Some None)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun _ => None)
        (fun _ => None)
        (fun _ c o => match o with DRet c' => c = c' | DHalt _ _ => False end)
        (fun _ _ => False).

(* Forgets the bit. *)
Definition same_obs_b (c c' : conf Rb) : Prop := fst c = fst c'.

(* Version 8's loosest invariant. *)
Definition Iloose : conf Rb -> Prop := fun _ => True.

Lemma step_true : forall x n, step Rb ((x, n), true) =
  if Nat.ltb n 3 then SNext ((x, S n), true) else SHalted 0 (toy_halt_state x).
Proof. reflexivity. Qed.

Lemma job_halt_inv : forall f x code st, job Etoy f x = EHalt code st ->
  code = 0 /\ st = toy_halt_state x.
Proof.
  intros f x code st H. destruct f as [|[|[|f]]].
  - rewrite toy_job0 in H. discriminate.
  - destruct (toy_job1 x) as [s Hs]. rewrite Hs in H. discriminate.
  - destruct (toy_job2 x) as [s Hs]. rewrite Hs in H. discriminate.
  - rewrite toy_job3 in H. injection H as <- <-. auto.
Qed.

Lemma hb_true_inv : forall P Q c code st, HaltsBefore Rb P Q c code st -> snd c = true ->
  code = 0 /\ st = toy_halt_state (fst (fst c)).
Proof.
  intros P Q c code st H. induction H as [c code st _ Hs | c c1 code st _ Hs _ _ IH]; intros Hb.
  - destruct c as [[x n] b]. simpl in Hb. subst b. rewrite step_true in Hs.
    destruct (Nat.ltb n 3); [discriminate|]. injection Hs as <- <-. split; reflexivity.
  - destruct c as [[x n] b]. simpl in Hb. subst b. rewrite step_true in Hs.
    destruct (Nat.ltb n 3); [|discriminate]. injection Hs as <-. apply IH. reflexivity.
Qed.

Lemma sf_true_never : forall c s st, StuckFrom Rb c s st -> snd c = true -> False.
Proof.
  intros c s st H. induction H as [c s st Hs | c c1 s st Hs _ IH]; intros Hb;
    destruct c as [[x n] b]; simpl in Hb; subst b; rewrite step_true in Hs.
  - destruct (Nat.ltb n 3); discriminate.
  - destruct (Nat.ltb n 3); [|discriminate]. injection Hs as <-. apply IH. reflexivity.
Qed.

Lemma halts_from_true : forall x n endP, (forall c, ~ endP c) ->
  HaltsBefore Rb endP (fun _ => True) ((x, n), true) 0 (toy_halt_state x).
Proof.
  intros x n endP Hn.
  assert (G : forall k m, (m + k = 3)%nat \/ (3 <= m)%nat ->
            HaltsBefore Rb endP (fun _ => True) ((x, m), true) 0 (toy_halt_state x)).
  { induction k as [|k IH]; intros m Hm.
    - apply hb_now; [exact I|]. rewrite step_true.
      destruct (Nat.ltb m 3) eqn:E; [apply Nat.ltb_lt in E; lia|]. reflexivity.
    - destruct (Nat.ltb m 3) eqn:E.
      + eapply hb_more with (c1 := ((x, S m), true)); [exact I| |apply Hn|].
        * rewrite step_true, E. reflexivity.
        * apply IH. apply Nat.ltb_lt in E. lia.
      + apply hb_now; [exact I|]. rewrite step_true, E. reflexivity. }
  destruct (Nat.le_gt_cases 3 n) as [H3|H3]; [apply (G 0%nat n); right; exact H3|].
  apply (G (3 - n)%nat n). left; lia.
Qed.

Theorem b_ai7 : ai7_agrees_stmt Etoy Rb.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct (job_halt_inv _ _ _ _ Hj) as [-> ->].
      apply halts_from_true. intros _ [].
    + intros H. destruct (hb_true_inv _ _ _ _ _ H eq_refl) as [-> ->]. exists 3%nat. apply toy_job3.
  - intros s st. split.
    + intros [f [Hj Hs]]. exfalso. destruct f as [|[|[|f]]].
      * rewrite toy_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (toy_job1 x) as [s' Hs']. rewrite Hs' in Hj. injection Hj as <- _. discriminate.
      * destruct (toy_job2 x) as [s' Hs']. rewrite Hs' in Hj. injection Hj as <- _. discriminate.
      * rewrite toy_job3 in Hj. discriminate.
    + intros H. exfalso. exact (sf_true_never _ _ _ H eq_refl).
Qed.

Lemma b_height : forall c c1, step Rb c = SNext c1 -> HeightStep Ltoy Rb c c1.
Proof.
  intros c c1 _. eexists; eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. reflexivity.
Qed.

Theorem b_lev : lev_coherent_stmt Ltoy Rb.
Proof. intros x c c1 _ Hs. exact (b_height c c1 Hs). Qed.

(* Every configuration any run reaches has the bit true. *)
Lemma reach_true : forall a b, Reach Rb a b -> snd a = true -> snd b = true.
Proof.
  intros a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|].
  destruct a as [[y n] bb]. cbn in Ha. subst bb. rewrite step_true in Hs.
  destruct (Nat.ltb n 3); [injection Hs as <-; apply IH; reflexivity|discriminate].
Qed.

Lemma b_reached_true : forall c, Reached Wtoy Rb c -> snd c = true.
Proof. intros c [d [fs H]]. exact (reach_true _ _ H eq_refl). Qed.

(* Version 13: the toy has no decision return (dret None), so twinD13 is empty: a chain of it is
   equality, and pdfTeX_L is pdfTeX. same_obs_b relates two configurations of Iloose that no
   chain of twins joins: the upper bound adm13_obs_upper fails. *)
Theorem kill68_obs_upper_fails : forall lg,
  ~ (forall c c', Iloose c -> Iloose c' -> same_obs_b c c' ->
       clos_refl_sym_trans (conf Rb) (twinD13 Ltoy Rb lg) c c').
Proof.
  intros lg H.
  destruct (rst_twinD_dec13 Ltoy Rb lg _ _ (H ((io0, 1%nat), true) ((io0, 1%nat), false) I I eq_refl))
    as [E|[[k Hk] _]]; discriminate.
Qed.

(* Iloose holds a configuration no pdfTeX_L run from a pass's start reaches: the upper bound
   adm13_inv_upper fails. *)
Theorem kill68_inv_upper_fails : forall lg,
  ~ (forall c, Iloose c -> LReached13 Wtoy Ltoy Rb lg c).
Proof.
  intros lg H. destruct (H ((io0, O), false) I) as [d [fs Hl]].
  pose proof (reach_true _ _ (nodec_lreach13 Ltoy Rb lg (fun _ => eq_refl) _ _ Hl) eq_refl) as E.
  discriminate E.
Qed.

(* So Kill68's KILL, which version 8 admitted, is refuted: its pair is not admissible, by
   adm13_obs_upper... *)
Theorem kill68_refuted : forall lg d, ~ ai0c_kill13_stmt Etoy Otoy Wtoy Ltoy Rb lg Iloose same_obs_b d.
Proof. intros lg d [Ha _]. exact (kill68_obs_upper_fails lg (adm13_obs_upper _ _ _ _ _ _ Ha)). Qed.

(* ...and, independently, by adm13_inv_upper. *)
Theorem kill68_not_admissible : forall lg, ~ ObsAdmissible13 Wtoy Ltoy Rb lg Iloose same_obs_b.
Proof. intros lg Ha. exact (kill68_inv_upper_fails lg (adm13_inv_upper _ _ _ _ _ _ Ha)). Qed.

(* ...and, version 13, by its split conjunct alone, whatever the pair: with no decision return
   there is no twinD13, so no DecisionSplit13 (Proofs.v, kill_needs_twinD13). A no-layout KILL now
   fails three ways, and each upper bound alone no longer decides it (NOTE.md §6). *)
Theorem kill68_no_split : forall lg d, ~ DecisionSplit13 Etoy Otoy Wtoy Ltoy Rb lg d.
Proof.
  intros lg d (ro & fs & c & c' & _ & _ & Ht & _).
  exact (nodec_twinD13 Ltoy Rb lg (fun _ => eq_refl) c c' Ht).
Qed.

(* Everything else version 8's KILL used still holds: a pinned kernel that meets the
   Obligations and the DesignRequirements13 decides every document with a literal, and its
   body-start classes are split over the twin no run reaches. *)
Definition K0b : Kernel Ltoy Rb :=
  mkKernel Ltoy Rb unit unit unit unit unit unit Doc unit unit
    toy_parse
    (fun _ => tt) (fun _ _ => Some tt) (fun _ _ => tt) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ c => snd c = true)
    (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Ltoy Rb d c)
    (fun d => mkInst (e_rev Etoy) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma stack_b : forall d fs n b bl bc, body_pos (d_main d) = Some (bl, bc) ->
  l_stack Ltoy (store Rb ((pass_io Wtoy d fs, S n), b)) = Some [LvFile 0 bl bc 0; LvTerminal].
Proof. intros d fs n b bl bc E. pose proof (toy_stack d fs n bl bc E) as H. exact H. Qed.

Lemma body_b : forall d fs n b bl bc, body_pos (d_main d) = Some (bl, bc) ->
  BodyStart Ltoy Rb d ((pass_io Wtoy d fs, S n), b).
Proof.
  intros d fs n b bl bc E. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split.
  - rewrite (stack_b d fs n b bl bc E). reflexivity.
  - right. split; lia.
Qed.

Lemma start_not_body_b : forall d x b, ~ BodyStart Ltoy Rb d ((x, O), b).
Proof.
  intros d x b (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1.
  change (l_stack Ltoy (store Rb ((x, O), b))) with (Some [LvFile 0 0 0 0; LvTerminal]) in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Theorem k0b_obligations : Obligations Etoy Otoy Wtoy Ltoy Rb K0b.
Proof.
  constructor.
  - exact toy_fuel.
  - exact b_ai7.
  - exact b_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ Hg _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct pre as [|e pre].
    + injection Hcs as _ <- _. cbn.
      destruct c as [[x n] b]. cbn in Hg. subst b.
      exists (toy_halt_state x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply halts_from_true. intros c' [Hs|[Hp|[[d [Hd _]]|[[k Hk]|[k Hk]]]]]; [exact Hs|discriminate|exact Hd|discriminate|discriminate].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ _. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
    exists ((pass_io Wtoy d fs, 1%nat), true). split.
    + apply until_one; [exact I|reflexivity|exact (body_b d fs 0 true bl bc E)].
    + split.
      * left. exists 0, bl, bc, 0, [], None. split; [reflexivity|].
        rewrite (stack_b d fs 0 true bl bc E). reflexivity.
      * split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (toy_parse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Theorem k0b_design : DesignRequirements13 Wtoy Ltoy Rb K0b.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Theorem k0b_pinned : Pinned Wtoy Ltoy Rb K0b.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (toy_parse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply start_not_body_b|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (body_b d fs 0 true bl bc E).
Qed.

Theorem k0b_ready : forall d, body_pos (d_main d) <> None -> decide_doc Ltoy Rb K0b d = KReady.
Proof.
  intros d H. unfold decide_doc. cbn [k_parse K0b]. unfold toy_parse.
  destruct (body_pos (d_main d)); [reflexivity|contradiction].
Qed.

Definition flip (c : conf Rb) : conf Rb := (fst c, false).

Lemma until_reach_b : forall (P Q : conf Rb -> Prop) a b, Until Rb P Q a b -> Reach Rb a b.
Proof.
  intros P Q a b H. induction H as [a a1 _ Hs _ | a a1 b _ Hs _ _ IH].
  - econstructor; [exact Hs|constructor].
  - econstructor; [exact Hs|exact IH].
Qed.

(* d's first pass has rc 0 (Etoy always does), so the protocol confirms it with a second pass
   from the files the first leaves (none): that pass's role is RConfirm (version 12; review
   11, R11F-1). *)
Lemma b_confirm : forall d, RunsAs Etoy Otoy Wtoy d RConfirm [].
Proof.
  intros d. exists 0%nat, (io_fs (w_doc_io Wtoy d)), true, None. split; [apply lp_first|].
  exists 3%nat, 0, (toy_halt_state (pass_io Wtoy d (io_fs (w_doc_io Wtoy d)))).
  split; reflexivity.
Qed.

(* Every NotLate boundary of the confirming pass has a twin in Iloose, related by
   same_obs_b, whose run halts with rc 1 where the real run halts with rc 0, so the graded
   verdicts are VFails 1 true and VCompiles (version 7's split_b; version 12: on the
   confirming pass, in the graded outcome). *)
Lemma split_b : forall d, BodySplit Etoy Otoy Wtoy Ltoy Rb Iloose same_obs_b d.
Proof.
  intros d. exists RConfirm, []. split; [exact (b_confirm d)|].
  intros c Hnl _. exists (flip c). split; [exact I|]. split; [reflexivity|].
  assert (Hb : snd c = true) by exact (reach_true _ _ (until_reach_b _ _ _ _ Hnl) eq_refl).
  destruct c as [[x n] b]. cbn in Hb. subst b.
  exists VCompiles, None, (VFails 1 true), None. split; [|split].
  - exists 0, (toy_halt_state x). split; [apply halts_from_true; intros _ []|].
    split; reflexivity.
  - exists 1, (e_init Etoy x). split; [apply hb_now; [exact I|reflexivity]|].
    split; reflexivity.
  - intros [H _]. discriminate.
Qed.

Theorem kill68_rest : forall d, body_pos (d_main d) <> None ->
  BodySplit Etoy Otoy Wtoy Ltoy Rb Iloose same_obs_b d /\
  Obligations Etoy Otoy Wtoy Ltoy Rb K0b /\ DesignRequirements13 Wtoy Ltoy Rb K0b /\
  Pinned Wtoy Ltoy Rb K0b /\ is_outside (decide_doc Ltoy Rb K0b d) = false.
Proof.
  intros d Hd. split; [exact (split_b d)|]. split; [exact k0b_obligations|].
  split; [exact k0b_design|]. split; [exact k0b_pinned|]. rewrite (k0b_ready d Hd). reflexivity.
Qed.

(* ======================================================================= D. a relocation *)

(* Version 10 (review 9, R9F-1, R9F-4): a POSITIVE sentinel with a NON-TRIVIAL twin. Ported
   from review 9's ~/.cache/lp-ai0c/review9/fresh/reloc/Reloc.v (comments and the Theorem
   or Lemma keyword of each helper changed only). Split.v's configurations, but the bit is
   an allocation effect that decides nothing: the run halts with the code the io's
   preamble gives, whatever the bit. AI-7's twin relation is bit_twin, and twin0 is a
   distinct, unreached twin of the reached body0 that halts: PASS holds on d0 under the
   determined Inv and obs_split (reloc_pass12), and so the KILL does not (reloc_no_kill12).
   So the eleven fields of ObsAdmissible13 do not make PASS impossible where twin is not
   equality; an added Obligations field that does (review 9's plant obfield) breaks this
   section's kr_obligations. *)
Definition rstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => SHalted (code_of (pre_bit (io_stdin (sc_io c)))) (halt_st (sc_io c))
  end.

Definition Rr : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) rstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

Lemma r_halts_from_c1 : forall x, HaltsBefore Rr (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. eapply hb_more with (c1 := c1_of x); [exact I|reflexivity|intros []|].
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma r_halts_inv : forall (P Q : SC -> Prop) c code st rc st',
  rstep c = SHalted code st -> HaltsBefore Rr P Q c rc st' -> rc = code /\ st' = st.
Proof.
  intros P Q c code st rc st' Hs H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _];
    subst; cbn in Hs0; rewrite Hs in Hs0; [injection Hs0 as -> ->; auto|discriminate].
Qed.

Lemma r_ai7 : ai7_agrees_stmt Esplit Rr.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply r_halts_from_c1.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (r_halts_inv _ _ (c1_of x) _ _ _ _ eq_refl H1) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. inversion H as [c0 s0 st0 Hs0 | c0 c10 s0 st0 Hs0 H1]; subst; cbn in Hs0;
        [discriminate|]. injection Hs0 as <-.
      inversion H1 as [c2 s2 st2 Hs2 | c2 c3 s2 st2 Hs2 _]; subst; cbn in Hs2; discriminate.
Qed.

Lemma r_height : forall c c1, step Rr c = SNext c1 -> HeightStep Lsplit Rr c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma r_lev : lev_coherent_stmt Lsplit Rr.
Proof. intros x c c1 _ Hs. exact (r_height c c1 Hs). Qed.

(* Every configuration halts. *)
Lemma r_all_halt : forall c, Halts Rr c.
Proof.
  intros [[|pc] b l co x].
  - eexists. eexists. eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eexists. eexists. apply hb_now; [exact I|reflexivity].
Qed.

(* The treatment: gamma reads the preamble from the io, never the bit. *)
Definition Kr : Kernel Lsplit Rr :=
  mkKernel Lsplit Rr bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (pre_bit (d_main d))) (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt); (false, Ends 1 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u _ => u = mkSeg tt [])
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rr d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma r_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rr d (c1_of (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1_of (pass_io Wtoy d fs) = mkSC 1 (pre_bit (d_main d)) bl bc (pass_io Wtoy d fs)).
  { unfold c1_of, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma kr_obligations : Obligations Esplit Osplit Wtoy Lsplit Rr Kr.
Proof.
  constructor.
  - exact split_fuel.
  - exact r_ai7.
  - exact r_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc Hbit] _ _ [pre [g [post [Hcs [Hg Hpre]]]]].
    cbn in Hg. destruct c as [pc bit l co x]. cbn in Hpc, Hbit, Hg. subst pc.
    destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
    + injection Hcs as <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|cbn; rewrite Hg; reflexivity]|auto].
    + injection Hcs as <- <- <- _. subst. cbn.
      assert (Hf : pre_bit (io_stdin x) = false).
      { inversion Hpre as [|e l0 Hn _]; subst. cbn in Hn. destruct (pre_bit (io_stdin x));
        [exfalso; apply Hn; reflexivity|reflexivity]. }
      exists (halt_st x). split; [apply hb_now; [exact I|cbn; rewrite Hf; reflexivity]|auto].
    + destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c [_ Hbit] _ _. injection Hg as <-. cbn.
    destruct g, a; cbn; split; intros H; congruence.
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. destruct (r_c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1_of (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kr_design : DesignRequirements13 Wtoy Lsplit Rr Kr.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13. intros a. split; reflexivity.
Qed.

Lemma r_start_not_body : forall d x, ~ BodyStart Lsplit Rr d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma kr_pinned : Pinned Wtoy Lsplit Rr Kr.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply r_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (r_c1_body_start d fs bl bc E)).
Qed.

Lemma kr_decides : decide_doc Lsplit Rr Kr d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The one admissible Inv for bit_twin here (inv_determined); obs_split is bit_twin. *)
Definition Ir12 (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rr c0 /\ (c1 = c0 \/ twin13 Rr LegalAll c0 c1) /\ Reach Rr c1 c.

Lemma r_admissible12 : ObsAdmissible12 Wtoy Lsplit Rr Ir12 obs_split.
Proof.
  apply admissible_of_so; [intros c c' H; exact H|..].
  - intros d fs. exists (start Rr (pass_io Wtoy d fs)), (start Rr (pass_io Wtoy d fs)).
    split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
  - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
    split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
  - intros c c1 _ Hs. exact (r_height c c1 Hs).
  - intros c c' Hr Ht. exists c, c'. split; [exact Hr|]. split; [right; exact Ht|constructor].
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ Hs. apply rst_step. exact Hs.
  - intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma kr_treatment12 : Treatment12 Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split Kr.
Proof.
  split; [exact kr_obligations|]. split; [exact kr_design|]. split; [exact kr_pinned|].
  split; [|split].
  - intros a c c' _ _ (H1 & _ & _ & H4) _ [Hp Hb]. split; [congruence|]. rewrite <- H4. exact Hb.
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

Lemma r_body0_reached : Reached Wtoy Rr body0.
Proof. exists d0, (io_fs (w_doc_io Wtoy d0)). eapply reach_step; [reflexivity|constructor]. Qed.

(* The twin is real: body0 is reached, twin0 is a distinct twin in Ir12, related by
   obs_split, and it halts. *)
Theorem r_nontrivial_twin12 :
  Reached Wtoy Rr body0 /\ twin13 Rr LegalAll body0 twin0 /\ twin0 <> body0 /\ Ir12 twin0 /\
  obs_split body0 twin0 /\ Halts Rr twin0.
Proof.
  split; [exact r_body0_reached|]. split; [repeat split|]. split; [discriminate|].
  split; [exists body0, twin0; split; [exact r_body0_reached|]; split; [right; repeat split|constructor]|].
  split; [repeat split|exact (r_all_halt twin0)].
Qed.

(* PASS (2) and (3) hold on d0, with a non-trivial halting twin. *)
Theorem reloc_pass12 : ai0c_pass12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split [] [d0].
Proof.
  split; [exact r_admissible12|]. exists Kr. split; [exact kr_treatment12|]. split.
  - intros w [].
  - constructor; [|constructor]. split; [|split].
    + split.
      * exists (c1_of (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 _ 1 17 pos_d0)).
      * intros fs _. exists (c1_of (pass_io Wtoy d0 fs)). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 fs 1 17 pos_d0)).
    + intros fs _ c _ _ c' _ _. exact (r_all_halt c').
    + rewrite kr_decides. reflexivity.
Qed.

(* So the KILL does not fire on d0 under this pair. *)
Theorem reloc_no_kill12 : ~ ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split d0.
Proof.
  exact (pass_kill_exclusive Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split [] [d0] d0 reloc_pass12
           (or_introl eq_refl)).
Qed.

(* VERSION 13 (review 12; brief §2): D under pdfTeX_L. The body start is the toy's decision
   return (dret DLine), so twin0, the other decision of the same call, is a twinD13 of body0 and
   pdfTeX_L reaches it (a JUMP), while pdfTeX's own run does not. Kr, whose γ reads the
   preamble from the io and never the bit, is closed along twinD13, so it is a treatment under
   (Ir, obs_split) and decides d0 (kr_treatment, reloc_pass); no pair gives a KILL on d0
   (reloc_no_kill, Proofs.v's pass_excludes_kill13). THE PASS MEANING SENTINEL (brief §2, part
   2b's item 3): d0 has two DIFFERENT pdfTeX_L runs of its first pass, pdfTeX's own, which halts
   at body0, and the one that jumps to twin0 and halts there, and pass_meaning13, applied to Kr,
   gives every pdfTeX_L run of d0's protocol the outcome Kr gives, VCompiles with no cause
   (reloc_meaning). Its weakenings are in §J, where the alternatives do not agree: there the
   theorem fails once a forced fold (SegEnd's DecRet) or γ's closure is taken away
   (e_meaning_fails_W, e_meaning_needs_closed). *)
Lemma r_twin_keeps : forall c c', bit_twin c c' -> Keeps Lsplit Rr c c'.
Proof.
  intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma r_twinD : forall lg c c', twinD13 Lsplit Rr lg c c' <-> bit_twin c c' /\ sc_pc c = 1%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|pc]]; [discriminate|reflexivity|discriminate].
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|].
    split; [|exact (r_twin_keeps _ _ Ht)].
    destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
Qed.

Lemma r_lshape : forall lg x c, LReach13 Lsplit Rr lg (start Rr x) c ->
  c = mkSC 0 false 0 0 x \/ (sc_pc c = 1%nat /\ sc_io c = x).
Proof.
  intros lg x c H.
  refine (lreach_invariant13 Lsplit Rr lg
           (fun c => c = mkSC 0 false 0 0 x \/ (sc_pc c = 1%nat /\ sc_io c = x))
           _ _ _ _ H (or_introl eq_refl)).
  - intros a b Hs [->|[Hpc Hio]].
    + cbn in Hs. injection Hs as <-. right. split; reflexivity.
    + destruct a as [[|[|pc]] bb l co y]; cbn in Hs, Hpc; try discriminate.
  - intros a b Ht [->|[Hpc Hio]].
    + destruct (proj1 (r_twinD lg _ _) Ht) as [_ Hpc]. discriminate.
    + destruct Ht as [(H1 & _ & _ & H4) _]. right. split; congruence.
Qed.

(* The one admissible Inv under pdfTeX_L (inv_determinedL13); obs_split is twinD13 there. *)
Definition Ir (lg : Legality) : SC -> Prop := LReached13 Wtoy Lsplit Rr lg.

Lemma r_admissible : forall lg, ObsAdmissible13 Wtoy Lsplit Rr lg (Ir lg) obs_split.
Proof.
  intros lg. constructor.
  - intros d fs. exists d, fs. apply rt_refl.
  - intros c c1 H Hs. exact (lreached_step13 _ _ _ _ _ _ H Hs).
  - intros c c1 _ Hs. exact (r_height c c1 Hs).
  - intros c c' H Ht. exact (lreached_jump13 _ _ _ _ _ _ H Ht).
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact (proj1 Ht).
  - intros c c' [d [fs Hl]] [d' [fs' Hl']] Hs.
    destruct (r_lshape lg _ _ Hl) as [->|[Hpc _]].
    + destruct (r_lshape lg _ _ Hl') as [->|[Hpc' _]].
      * destruct Hs as (_ & _ & _ & H4).
        assert (Ee : mkSC 0 false 0 0 (pass_io Wtoy d fs) = mkSC 0 false 0 0 (pass_io Wtoy d' fs'))
          by (f_equal; exact H4).
        rewrite Ee. apply rst_refl.
      * destruct Hs as (H1 & _). cbn in H1. rewrite Hpc' in H1. discriminate.
    + apply rst_step. apply r_twinD. split; [exact Hs|exact Hpc].
  - intros c c' Hs. exact (r_twin_keeps c c' Hs).
Qed.

Lemma kr_after_body : DecAfterBody13 Wtoy Lsplit Rr Kr.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (r_c1_body_start d fs bl bc E)).
Qed.

(* Kr is a TREATMENT under pdfTeX_L: γ, the occurrence predicate and the keys are closed along
   twinD13 (the same program point and io), which is all ObsClosed13 asks under the bounds
   (Proofs.v, obs_closed_of_twinD13). *)
Theorem kr_treatment : forall lg, Treatment13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split Kr.
Proof.
  intros lg. pose proof (r_admissible lg) as Ha.
  split; [exact kr_obligations|]. split; [exact kr_design|]. split; [exact kr_pinned|].
  split; [|split; [|split]].
  - intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit Rr lg _ _ _ Ha).
    intros c c' Ht. destruct (proj1 (r_twinD lg c c') Ht) as [(H1 & _ & _ & H4) _].
    cbn. rewrite H1, H4. apply iff_refl.
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - exact kr_after_body.
Qed.

(* PASS (2) and (3) hold on d0, under pdfTeX_L, at either legality. *)
Theorem reloc_pass : forall lg, ai0c_pass13_stmt Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split [] [d0].
Proof.
  intros lg. split; [exact (r_admissible lg)|]. exists Kr. split; [exact (kr_treatment lg)|]. split.
  - intros w [].
  - constructor; [|constructor]. split; [|split].
    + split.
      * exists (c1_of (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 _ 1 17 pos_d0)).
      * intros fs _. exists (c1_of (pass_io Wtoy d0 fs)). split.
        -- eapply reach_step; [reflexivity|constructor].
        -- exact (proj2 (r_c1_body_start d0 fs 1 17 pos_d0)).
    + intros fs _ c _. exact (r_all_halt c).
    + rewrite kr_decides. reflexivity.
Qed.

(* So no pair, admissible or not, gives a KILL on d0 (Proofs.v, pass_excludes_kill13). *)
Theorem reloc_no_kill : forall lg Inv' same_obs',
  ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rr lg Inv' same_obs' d0.
Proof.
  intros lg. exact (proj2 (pass_excludes_kill13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split
                             [] [d0] d0 (reloc_pass lg) (or_introl eq_refl))).
Qed.

(* THE PASS MEANING SENTINEL: two different pdfTeX_L runs of d0's first pass (pdfTeX's own, to
   body0, and the jump to twin0, which pdfTeX never reaches), both halting; and pass_meaning13,
   applied to the treatment Kr, gives EVERY pdfTeX_L run of d0's protocol Kr's outcome. *)
Theorem reloc_meaning : forall lg,
  LReach13 Lsplit Rr lg (start Rr x0) body0 /\ LReach13 Lsplit Rr lg (start Rr x0) twin0 /\
  twin0 <> body0 /\ ~ Reach Rr (start Rr x0) twin0 /\
  step Rr body0 = SHalted 0 (halt_st x0) /\ step Rr twin0 = SHalted 0 (halt_st x0) /\
  pass_meaning13_stmt Osplit Wtoy Lsplit Rr lg Kr d0 /\
  (forall v e, LProtocol13 Osplit Wtoy Lsplit Rr lg d0 v e -> v = VCompiles /\ e = None).
Proof.
  intros lg.
  assert (Hb : LReach13 Lsplit Rr lg (start Rr x0) body0) by (apply rt_step; left; reflexivity).
  assert (Hm : pass_meaning13_stmt Osplit Wtoy Lsplit Rr lg Kr d0)
    by exact (pass_meaning13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split Kr d0
                (r_admissible lg) (kr_treatment lg)).
  split; [exact Hb|]. split.
  - eapply rt_trans; [exact Hb|]. apply rt_step. right. apply r_twinD.
    split; [repeat split|reflexivity].
  - split; [discriminate|]. split.
    + intros H. inversion H as [c0 | c0 c1 c' Hs H1]; subst. cbn in Hs. injection Hs as <-.
      inversion H1 as [c2 | c2 c3 c4 Hs2 _]; subst; cbn in *; discriminate.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hm|].
      assert (Ho : is_outside (decide_doc Lsplit Rr Kr d0) = false) by (rewrite kr_decides; reflexivity).
      destruct (Hm Ho) as [_ [_ Huniq]].
      assert (H0 : LProtocol13 Osplit Wtoy Lsplit Rr lg d0 VCompiles None).
      { apply (protocol_lprotocol13 Esplit Osplit Wtoy Lsplit Rr lg r_ai7).
        change VCompiles with (verdict_of 0 true).
        eapply lr_confirm with (s' := []) (s'' := []) (pdf := true) (err := None);
          exists 3%nat, 0, (halt_st x0); split; reflexivity. }
      intros v e Hl. exact (Huniq v e VCompiles None Hl H0).
Qed.

(* ======================================================================= E. a later twin *)

(* Version 10 (review 9, R9F-4): TwinsHalt's EVERY-PASS clause refutes a PASS whose Stuck
   twin appears only on the SECOND pass, from §B's written file fs1. As Rr, but the run
   sets no bit, and a configuration with the bit SET is Stuck at program point 1 when the
   pass's file system is not empty. Every run halts with the preamble's code; on d0's
   first pass, from its own (empty) files, every configuration, twins included, halts
   (l_halts_nil); on its second pass, from fs1, the body start's twin [t1] is in the
   determined Inv, related by obs_split, and Stuck (late_twin_stuck). Every kernel that
   decides d0 runs that second pass (Proofs.v, decided_kpass_next), so TwinsHalt fails for
   it (late_fails_twins_halt) and the PASS is refuted (late_pass_refuted); the kernel Kl
   is a treatment that decides d0 under an admissible pair, d0 reaches its body start on
   every pass, and TwinsHalt restricted to the FIRST pass (review 9's TwinsHalt1, written
   out) holds: only the every-pass clause fails (only_late_twins_fail). §A's refutation,
   whose Stuck twin is on the first pass, survives that narrowing (review 9's
   d0_fails_twins_halt1); this one does not. *)
Definition lstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c))))
                     (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | S _ => match sc_bit c, io_fs (sc_io c) with
           | true, _ :: _ => SStuck (StIn 0 StCharSign) (halt_st (sc_io c))
           | _, _ => SHalted (code_of (pre_bit (io_stdin (sc_io c)))) (halt_st (sc_io c))
           end
  end.

Definition Rl : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) lstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None) (fun _ => None)
        (fun _ => None)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

(* the configuration after the first step of the job from x: the bit clear *)
Definition c1l (x : io) : SC :=
  mkSC 1 false (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))) x.

Lemma l_halts_from_c1 : forall x, HaltsBefore Rl (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. eapply hb_more with (c1 := c1l x); [exact I|reflexivity|intros []|].
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma l_halts_inv : forall (P Q : SC -> Prop) c code st rc st',
  lstep c = SHalted code st -> HaltsBefore Rl P Q c rc st' -> rc = code /\ st' = st.
Proof.
  intros P Q c code st rc st' Hs H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _];
    subst; cbn in Hs0; rewrite Hs in Hs0; [injection Hs0 as -> ->; auto|discriminate].
Qed.

Lemma l_ai7 : ai7_agrees_stmt Esplit Rl.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply l_halts_from_c1.
    + intros H. inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ H1]; subst;
        cbn in Hs0; [discriminate|]. injection Hs0 as <-.
      destruct (l_halts_inv _ _ (c1l x) _ _ _ _ eq_refl H1) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. inversion H as [c0 s0 st0 Hs0 | c0 c10 s0 st0 Hs0 H1]; subst; cbn in Hs0;
        [discriminate|]. injection Hs0 as <-.
      inversion H1 as [c2 s2 st2 Hs2 | c2 c3 s2 st2 Hs2 _]; subst; cbn in Hs2; discriminate.
Qed.

Lemma l_height : forall c c1, step Rl c = SNext c1 -> HeightStep Lsplit Rl c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma l_lev : lev_coherent_stmt Lsplit Rl.
Proof. intros x c c1 _ Hs. exact (l_height c c1 Hs). Qed.

(* A configuration whose pass's file system is empty halts, whatever its bit. *)
Lemma l_halts_nil : forall c, io_fs (sc_io c) = [] -> Halts Rl c.
Proof.
  intros [[|pc] b l co x] Hx; cbn in Hx.
  - eexists. eexists. eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eexists. eexists. apply hb_now; [exact I|]. cbn. rewrite Hx. destruct b; reflexivity.
Qed.

(* At program point 1, with the bit set and a file on disk, the model is Stuck. *)
Lemma l_stuck : forall pc l co x e fs, io_fs x = e :: fs -> ~ Halts Rl (mkSC (S pc) true l co x).
Proof.
  intros pc l co x e fs Hx (code & st & H).
  inversion H as [c0 rc0 st0 _ Hs0 | c0 c10 rc0 st0 _ Hs0 _ _]; subst; cbn in Hs0;
    rewrite Hx in Hs0; discriminate.
Qed.

(* A run of Rl keeps its io. *)
Lemma l_reach_io : forall a b, Reach Rl a b -> sc_io b = sc_io a.
Proof.
  intros a b H. induction H as [a|a a1 b Hs _ IH]; [reflexivity|]. rewrite IH.
  destruct a as [[|pc] bit l co x]; cbn in Hs.
  - injection Hs as <-. reflexivity.
  - destruct bit, (io_fs x); discriminate.
Qed.

(* The treatment: its file state is a bool as K2's (false: the document's own, empty,
   files; true: fs1); gamma holds at program point 1 where the run halts with rc 0. *)
Definition Kl : Kernel Lsplit Rl :=
  mkKernel Lsplit Rl bool bool unit unit unit unit Doc unit unit
    kparse                                                    (* k_parse *)
    (fun _ => false) (fun d f => if pre_bit (d_main d) then Some f else None)
    (fun _ _ => true) (fun a => a)
    (fun _ _ => CutSeg (mkSeg tt []))                         (* k_cut *)
    [(mkKey tt [], [(tt, Ends 0 true None tt)])]              (* k_cache *)
    (fun _ _ => true) (fun _ _ => true) (fun _ _ _ => Some true) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun _ c => sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = true /\
                (sc_bit c = false \/ io_fs (sc_io c) = []))   (* k_gamma *)
    (fun f fs => fs = if f then fs1 else [])                  (* k_gamma_files *)
    (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u _ => u = mkSeg tt [])                            (* k_occurs *)
    (fun _ _ _ _ => False)                                    (* k_segend *)
    (fun d _ c => BodyStart Lsplit Rl d c)                    (* PINNED *)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma l_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  c1l (pass_io Wtoy d fs) = mkSC 1 false bl bc (pass_io Wtoy d fs) /\
  BodyStart Lsplit Rl d (c1l (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E.
  assert (Hc : c1l (pass_io Wtoy d fs) = mkSC 1 false bl bc (pass_io Wtoy d fs)).
  { unfold c1l, pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity. }
  split; [exact Hc|]. rewrite Hc. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma kl_obligations : Obligations Esplit O2 Wtoy Lsplit Rl Kl.
Proof.
  constructor.
  - exact split_fuel.
  - exact l_ai7.
  - exact l_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc [Hpb Hor]] _ _ [pre [g [post [Hcs [_ Hpre]]]]].
    destruct c as [pc bit l co x]. cbn in Hpc, Hpb, Hor. subst pc.
    destruct pre as [|e1 pre]; cbn in Hcs.
    + injection Hcs as _ <- _. cbn.
      exists (halt_st x). split; [|split; [reflexivity|split; reflexivity]].
      apply hb_now; [exact I|]. cbn. rewrite Hpb.
      destruct Hor as [ -> | Hn ]; [reflexivity|rewrite Hn; destruct bit; reflexivity].
    + exfalso. inversion Hpre as [|e' l' He _]; subst. apply He. exact I.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c _ _ _. injection Hg as <-. split; intros _; [reflexivity|exact I].
  - intros B a c _ _. reflexivity.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    cbn in Ha0. destruct (pre_bit (d_main d)) eqn:Hz; [|discriminate].
    destruct (l_c1_body_start d fs bl bc E) as [Hc Hbs].
    exists (c1l (pass_io Wtoy d fs)). split.
    + apply until_one; [exact I|reflexivity|exact Hbs].
    + split; [left; rewrite Hc; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
      rewrite Hc. cbn. split; [reflexivity|]. split; [exact Hz|left; reflexivity].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kl_design : DesignRequirements13 Wtoy Lsplit Rl Kl.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ Hocc i arg Hn. cbn in Hocc. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma l_start_not_body : forall d x, ~ BodyStart Lsplit Rl d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma kl_pinned : Pinned Wtoy Lsplit Rl Kl.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; cbn in Hs; injection Hs as <-.
  - apply until_one; [apply l_start_not_body|reflexivity|exact Hb].
  - exfalso. apply Hnb. exact (proj2 (l_c1_body_start d fs bl bc E)).
Qed.

Lemma kl_decides : decide_doc Lsplit Rl Kl d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The one admissible Inv for bit_twin here (inv_determined). *)
Definition Il (c : SC) : Prop :=
  exists c0 c1, Reached Wtoy Rl c0 /\ (c1 = c0 \/ twin13 Rl LegalAll c0 c1) /\ Reach Rl c1 c.

Lemma l_admissible : ObsAdmissible12 Wtoy Lsplit Rl Il obs_split.
Proof.
  apply admissible_of_so; [intros c c' H; exact H|..].
  - intros d fs. exists (start Rl (pass_io Wtoy d fs)), (start Rl (pass_io Wtoy d fs)).
    split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
  - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
    split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
  - intros c c1 _ Hs. exact (l_height c c1 Hs).
  - intros c c' Hr Ht. exists c, c'. split; [exact Hr|]. split; [right; exact Ht|constructor].
  - intros c Hi. exact Hi.
  - intros c; repeat split.
  - intros c c' (H1 & H2 & H3 & H4); repeat split; congruence.
  - intros c1 c2 c3 (H1 & H2 & H3 & H4) (G1 & G2 & G3 & G4); repeat split; congruence.
  - intros c c' _ _ Ht. exact Ht.
  - intros c c' _ _ Hs. apply rst_step. exact Hs.
  - intros c c' (H1 & H2 & H3 & H4). unfold Keeps. cbn. rewrite H1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
    split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma kl_treatment : Treatment12 Esplit O2 Wtoy Lsplit Rl Il obs_split Kl.
Proof.
  split; [exact kl_obligations|]. split; [exact kl_design|]. split; [exact kl_pinned|].
  split; [|split].
  - intros a c c' _ _ (H1 & _ & _ & H4) Hh (Hp & Hb & Hor).
    split; [congruence|]. split; [rewrite <- H4; exact Hb|].
    destruct c' as [pc' bit' l' co' x']. cbn in H1, H4, Hh |- *. subst x'.
    destruct Hor as [_|Hn]; [|right; exact Hn].
    destruct (io_fs (sc_io c)) as [|e fs] eqn:Hx; [right; reflexivity|left].
    destruct bit'; [|reflexivity]. exfalso. rewrite Hp in H1. subst pc'.
    exact (l_stuck 0 l' co' (sc_io c) e fs Hx Hh).
  - intros B u c c' _ _ _ _ H. exact H.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
Qed.

(* d0's second pass, from fs1: its body start b1 is reached and halts; its twin t1, the
   bit set, is in Il, related by obs_split, and Stuck. *)
Definition b1 : SC := mkSC 1 false 1 17 (pass_io Wtoy d0 fs1).
Definition t1 : SC := mkSC 1 true 1 17 (pass_io Wtoy d0 fs1).

Lemma l_reach_b1 : Reach Rl (start Rl (pass_io Wtoy d0 fs1)) b1.
Proof. eapply reach_step; [reflexivity|constructor]. Qed.

Theorem late_twin_stuck :
  Reach Rl (start Rl (pass_io Wtoy d0 fs1)) b1 /\ Halts Rl b1 /\ Il t1 /\
  obs_split b1 t1 /\ ~ Halts Rl t1.
Proof.
  split; [exact l_reach_b1|]. split.
  - eexists. eexists. apply hb_now; [exact I|reflexivity].
  - split; [exists b1, t1; split; [exists d0, fs1; exact l_reach_b1|];
            split; [right; repeat split|constructor]|].
    split; [repeat split|]. exact (l_stuck 0 1 17 (pass_io Wtoy d0 fs1) ([97], []) [] eq_refl).
Qed.

(* Every kernel that meets the Obligations and decides d0 runs d0's second pass from fs1,
   where b1's twin t1 is Stuck: TwinsHalt fails. *)
Theorem late_fails_twins_halt : forall K : Kernel Lsplit Rl,
  Obligations Esplit O2 Wtoy Lsplit Rl K ->
  is_outside (decide_doc Lsplit Rl K d0) = false ->
  ~ TwinsHalt Wtoy Lsplit Rl Il obs_split K d0.
Proof.
  intros K Hob Ho Ht.
  destruct (decided_kpass_next Esplit O2 Wtoy Lsplit Rl K Hob d0 Ho) as (rc & pdf & err & fs & Hpass & Hk).
  assert (Hfs : fs = fs1).
  { destruct Hpass as (fuel & code & st & _ & Heq). injection Heq as _ _ _ ->. reflexivity. }
  subst fs. destruct late_twin_stuck as (Hr & Hh & Hi & Hs & Hn).
  exact (Hn (Ht fs1 Hk b1 Hr Hh t1 Hi Hs)).
Qed.

(* So the PASS with member d0 is refuted, whatever the battery. *)
Theorem late_pass_refuted : forall battery,
  ~ ai0c_pass12_stmt Esplit O2 Wtoy Lsplit Rl Il obs_split battery [d0].
Proof.
  intros battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [_ [Ht Ho]].
  exact (late_fails_twins_halt K Hob Ho Ht).
Qed.

(* What holds: the pair is admissible, Kl is a treatment that decides d0, d0 reaches its
   body start on every pass Kl may run, and TwinsHalt on the FIRST pass alone (review 9's
   TwinsHalt1, written out) holds. Only the every-pass clause fails. *)
Theorem only_late_twins_fail :
  ObsAdmissible12 Wtoy Lsplit Rl Il obs_split /\
  Treatment12 Esplit O2 Wtoy Lsplit Rl Il obs_split Kl /\
  is_outside (decide_doc Lsplit Rl Kl d0) = false /\
  ReachesBody Wtoy Lsplit Rl Kl d0 /\
  (forall c, Reach Rl (start Rl (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) c -> Halts Rl c ->
     forall c', Il c' -> obs_split c c' -> Halts Rl c') /\
  ~ TwinsHalt Wtoy Lsplit Rl Il obs_split Kl d0.
Proof.
  split; [exact l_admissible|]. split; [exact kl_treatment|].
  split; [rewrite kl_decides; reflexivity|]. split; [split|split].
  - exists (c1l (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
    + eapply reach_step; [reflexivity|constructor].
    + exact (proj2 (l_c1_body_start d0 _ 1 17 pos_d0)).
  - intros fs _. exists (c1l (pass_io Wtoy d0 fs)). split.
    + eapply reach_step; [reflexivity|constructor].
    + exact (proj2 (l_c1_body_start d0 fs 1 17 pos_d0)).
  - intros c Hr _ c' _ (_ & _ & _ & H4). apply l_halts_nil.
    rewrite <- H4, (l_reach_io _ _ Hr). reflexivity.
  - apply late_fails_twins_halt; [exact kl_obligations|rewrite kl_decides; reflexivity].
Qed.

(* ======================================================================= F. a wider equivalence *)

(* Version 10 (review 9, R9F-4): adm13_obs_upper refutes a pair whose twin relation is NOT
   equality. Version 13: Split.v's toy under pdfTeX_L (twinD13 is bit_twin at the decision
   return, twin0 a distinct twinD13 of body0: split_twin_nontrivial, so Proofs.v's
   kill_needs_twinD13 does not apply), under Split.v's determined Isplit, with an equivalence that
   forgets the io as well as the bit: obs_wide relates d0's body start to d1's, which no chain
   of twinD13 joins (twinD13 keeps the io: wide_obs_upper_fails), so the pair is not admissible and
   the KILL is refuted (wide_refuted). Everything else holds (wide_rest): obs_wide is an
   equivalence, contains twinD13 on Isplit and keeps what adm13_keeps asks; K0 decides d0; d0's
   DecisionSplit13, which names no observer equivalence, holds; and every treatment under
   obs_wide is Outside on d0 (one under obs_wide is one under obs_split). So, as in version
   11, without adm13_obs_upper this d0's verdict would be the KILL it already is under obs_split:
   F refutes only the obs_wide statement and changes no verdict. The section after wide_rest
   rebuilds F on D's relocation toy; there, since version 13, no weakening of adm13_obs_upper
   flips a verdict either (wide_reloc_no_flip). *)
Definition obs_wide (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c'.

(* d1's body start *)
Definition x1 : io := pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)).
Definition body1 : SC := mkSC 1 false 1 17 x1.

Theorem split_twin_nontrivial : forall lg, ~ (forall c c', twinD13 Lsplit Rsplit lg c c' -> c = c').
Proof. intros lg H. pose proof (H body0 twin0 (body0_twinD lg)) as E. discriminate E. Qed.

Lemma rst_twin_io : forall lg c c', clos_refl_sym_trans SC (twinD13 Lsplit Rsplit lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y [(_ & _ & _ & H) _]|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

(* version 12's, over every twin (twin, not twinD13), for §F rebuilt's version-12 flip *)
Lemma rst_twin_io12 : forall c c', clos_refl_sym_trans SC (twin13 Rsplit LegalAll) c c' -> sc_io c = sc_io c'.
Proof.
  intros c c' H. induction H as [x y (_ & _ & _ & H)|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

Lemma body0_isplit : forall lg, Isplit lg body0.
Proof. intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity. Qed.

Lemma body1_isplit : forall lg, Isplit lg body1.
Proof. intros lg. exists d1, (io_fs (w_doc_io Wtoy d1)). apply rt_step. left. reflexivity. Qed.

Theorem wide_obs_upper_fails : forall lg,
  ~ (forall c c', Isplit lg c -> Isplit lg c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinD13 Lsplit Rsplit lg) c c').
Proof.
  intros lg H.
  pose proof (rst_twin_io lg _ _ (H body0 body1 (body0_isplit lg) (body1_isplit lg)
                                    (conj eq_refl (conj eq_refl eq_refl)))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_refuted : forall lg d,
  ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_wide d.
Proof. intros lg d [Ha _]. exact (wide_obs_upper_fails lg (adm13_obs_upper _ _ _ _ _ _ Ha)). Qed.

Lemma wide_keeps : forall c c', obs_wide c c' -> Keeps Lsplit Rsplit c c'.
Proof.
  intros [pc b l co x] [pc' b' l' co' x'] (H1 & H2 & H3). cbn in H1, H2, H3. subst pc' l' co'.
  unfold Keeps. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|].
  split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem wide_rest : forall lg,
  (forall c, obs_wide c c) /\
  (forall c c', obs_wide c c' -> obs_wide c' c) /\
  (forall c1 c2 c3, obs_wide c1 c2 -> obs_wide c2 c3 -> obs_wide c1 c3) /\
  (forall c c', Isplit lg c -> Isplit lg c' -> twinD13 Lsplit Rsplit lg c c' -> obs_wide c c') /\
  (forall c c', obs_wide c c' -> Keeps Lsplit Rsplit c c') /\
  (exists K0 : Kernel Lsplit Rsplit,
     Obligations Esplit Osplit Wtoy Lsplit Rsplit K0 /\ DesignRequirements13 Wtoy Lsplit Rsplit K0 /\
     Pinned Wtoy Lsplit Rsplit K0 /\ is_outside (decide_doc Lsplit Rsplit K0 d0) = false) /\
  DecisionSplit13 Esplit Osplit Wtoy Lsplit Rsplit lg d0 /\
  (forall K : Kernel Lsplit Rsplit, Treatment13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_wide K ->
     is_outside (decide_doc Lsplit Rsplit K d0) = true).
Proof.
  intros lg.
  split; [intros c; repeat split|].
  split; [intros c c' (H1 & H2 & H3); repeat split; congruence|].
  split; [intros c1 c2 c3 (H1 & H2 & H3) (G1 & G2 & G3); repeat split; congruence|].
  split; [intros c c' _ _ [(H1 & H2 & H3 & _) _]; repeat split; assumption|].
  split; [exact wide_keeps|].
  split; [exact split_k0|]. split; [exact (proj1 (split_decision lg))|].
  intros K (Hob & Hdr & Hpin & Hg & Ho & Hkeys & Hdab).
  apply (kill_of_decision_split13 Esplit Osplit Wtoy Lsplit Rsplit lg (Isplit lg) obs_split d0
           (split_admissible lg) (proj1 (split_decision lg))).
  assert (Hmono : forall P, ObsClosed13 Lsplit Rsplit lg (Isplit lg) obs_wide P ->
                            ObsClosed13 Lsplit Rsplit lg (Isplit lg) obs_split P).
  { intros P Hc c c' Hi Hi' (H1 & H2 & H3 & _). exact (Hc c c' Hi Hi' (conj H1 (conj H2 H3))). }
  split; [exact Hob|]. split; [exact Hdr|]. split; [exact Hpin|].
  split; [intros a; exact (Hmono _ (Hg a))|]. split; [intros B u; exact (Hmono _ (Ho B u))|].
  split; [intros key cs Hin; exact (Hmono _ (Hkeys key cs Hin))|exact Hdab].
Qed.

(* Version 11 (review 10, R10F-4): F rebuilt on D's RELOCATION toy, so that weakening
   adm13_obs_upper flips a verdict. Review 10 found that the KILL on Split.v's d0 above also
   holds under the admissible obs_split (review10/fresh/frepro/FSame.v), so weakening
   adm13_obs_upper changed no verdict there: wide_refuted refutes the obs_wide statement only,
   and wide_rest's last conjunct is split_kill moved to obs_wide. Here, on D's Rr, whose bit
   decides nothing, d0 is a PASS under (Ir12, obs_split) (reloc_pass12), and obs_wide relates
   d0's body start to d1's, two documents that differ only in their io (the preamble's
   first byte), which no chain of twins joins (wide_reloc_upper_fails12). Every field of
   ObsAdmissible13 but adm13_obs_upper holds for (Ir12, obs_wide), BodySplit holds on d0 under it
   (body1's run halts with rc 1), and Kr decides d0, so with the upper bound the KILL would
   fire on the very d0 that is a PASS under obs_split, through kill_of_split
   (wide_reloc_flip's second conjunct: the bound as a premise, everything else proved). In
   the build adm13_obs_upper refutes that KILL (wide_reloc_refuted12). Review 10's
   review10/fresh/weak/repro/WeakReloc.v is this section's measurement: under the plant
   adm13_obs_upper := True it proves PASS on d0 under (Ir12, obs_split) and the KILL on d0 under
   (Ir12, obs_wide). *)
Lemma body1_ir12 : Ir12 body1.
Proof.
  exists body1, body1. split; [|split; [left; reflexivity|constructor]].
  exists d1, (io_fs (w_doc_io Wtoy d1)). eapply reach_step; [reflexivity|constructor].
Qed.

Lemma body0_ir12 : Ir12 body0.
Proof. exists body0, body0. split; [exact r_body0_reached|]. split; [left; reflexivity|constructor]. Qed.

Theorem wide_reloc_upper_fails12 :
  ~ (forall c c', Ir12 c -> Ir12 c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinK Lsplit Rr) c c').
Proof.
  intros H.
  pose proof (rst_twin_io12 _ _ (rst_twinK_twin Lsplit Rr _ _
                (H body0 body1 body0_ir12 body1_ir12 (conj eq_refl (conj eq_refl eq_refl))))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_reloc_refuted12 : ~ ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0.
Proof. intros [Ha _]. exact (wide_reloc_upper_fails12 (adm12_obs_upper _ _ _ _ _ Ha)). Qed.

(* d0's only boundary where a pinned body can start on its confirming pass is body0 (the
   confirming pass starts from the same files, none, as the first); obs_wide relates it to
   d1's body start body1, whose run halts with rc 1 where d0's halts with rc 0, so the graded
   verdicts are VFails 1 true and VCompiles (version 12: on the confirming pass, in the
   graded outcome; Split.v's split_confirm). *)
Lemma wide_reloc_body_split12 : BodySplit Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0.
Proof.
  exists RConfirm, []. split; [exact split_confirm|].
  intros c Hnl _.
  assert (Hc : c = body0).
  { inversion Hnl as [c0 c2 _ Hs Heq | c0 c2 c' _ Hs _ Hu]; subst; cbn in Hs; injection Hs as <-.
    - reflexivity.
    - exfalso. inversion Hu as [c3 c4 Hq _ _ | c3 c4 c5 Hq _ _ _]; subst;
        exact (Hq (proj2 (r_c1_body_start d0 _ 1 17 pos_d0))). }
  subst c. exists body1. split; [exact body1_ir12|]. split; [repeat split|].
  exists VCompiles, None, (VFails 1 true), None. split; [|split].
  - exists 0, (halt_st x0). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity.
  - exists 1, (halt_st x1). split; [apply hb_now; [exact I|reflexivity]|]. split; reflexivity.
  - intros [H _]. discriminate.
Qed.

(* The verdict that adm13_obs_upper flips: d0 is a PASS under (Ir12, obs_split); with the upper
   bound as a premise (the one field of ObsAdmissible13 that fails here), the KILL fires on
   d0 under (Ir12, obs_wide); and in the build it does not. *)
Theorem wide_reloc_flip12 :
  ai0c_pass12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_split [] [d0] /\
  ((forall c c', Ir12 c -> Ir12 c' -> obs_wide c c' -> clos_refl_sym_trans SC (twinK Lsplit Rr) c c') ->
   ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0) /\
  ~ ai0c_kill12_stmt Esplit Osplit Wtoy Lsplit Rr Ir12 obs_wide d0.
Proof.
  split; [exact reloc_pass12|]. split; [|exact wide_reloc_refuted12].
  intros Hup.
  assert (Ha : ObsAdmissible12 Wtoy Lsplit Rr Ir12 obs_wide).
  { constructor.
    - intros d fs. exists (start Rr (pass_io Wtoy d fs)), (start Rr (pass_io Wtoy d fs)).
      split; [exists d, fs; constructor|]. split; [left; reflexivity|constructor].
    - intros c c1 (c0 & c2 & Hr & Ht & Hc) Hs. exists c0, c2.
      split; [exact Hr|]. split; [exact Ht|exact (reach_snoc _ _ _ _ Hc Hs)].
    - intros c c1 _ Hs. exact (r_height c c1 Hs).
    - exact (adm12_inv_lower _ _ _ _ _ r_admissible12).
    - exact (adm12_inv_upper _ _ _ _ _ r_admissible12).
    - intros c; repeat split.
    - intros c c' (H1 & H2 & H3); repeat split; congruence.
    - intros c1 c2 c3 (H1 & H2 & H3) (G1 & G2 & G3); repeat split; congruence.
    - intros c c' _ _ [(H1 & H2 & H3 & _) _]. repeat split; assumption.
    - exact Hup.
    - intros c c' (H1 & H2 & H3). unfold Keeps. cbn. rewrite H1.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|].
      split; [split; intros _; exists 0; split; reflexivity || (unfold warning_issued; lia)|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]]. }
  apply kill_of_split; [exact Ha|exact wide_reloc_body_split12|].
  exists Kr. split; [exact kr_obligations|]. split; [exact kr_design|].
  split; [exact kr_pinned|]. rewrite kr_decides. reflexivity.
Qed.

(* VERSION 13: F rebuilt, under pdfTeX_L. obs_wide still relates d0's body start to d1's, which
   no chain of twinD13 joins, so adm13_obs_upper refutes the KILL under (Ir, obs_wide)
   (wide_reloc_upper_fails, wide_reloc_refuted). But the flip is gone, whatever the bound:
   version 12's flip went through BodySplit, which obs_wide makes hold by relating
   configurations of two documents; version 13's KILL holds DecisionSplit13 as a conjunct, a
   property of d0 and pdfTeX_L that names no observer equivalence, and d0 is a PASS member, so
   it has none (Proofs.v, pass_excludes_kill13, whose proof does not use adm13_obs_upper [M]). So no KILL
   holds on d0 under ANY pair, and a weakening of adm13_obs_upper changes no verdict here
   (wide_reloc_no_flip). That is what replaced F's discrimination (brief §2 asked that the
   weakening still flip a verdict; under version 13 it cannot, NOTE.md §6): the version-12 flip
   needs BOTH weakenings, adm13_obs_upper and version 12's split conjunct (wide_reloc_flip12). *)
Lemma body1_ir : forall lg, Ir lg body1.
Proof. intros lg. exists d1, (io_fs (w_doc_io Wtoy d1)). apply rt_step. left. reflexivity. Qed.

Lemma body0_ir : forall lg, Ir lg body0.
Proof. intros lg. exists d0, (io_fs (w_doc_io Wtoy d0)). apply rt_step. left. reflexivity. Qed.

Lemma rst_twin_io_r : forall lg c c', clos_refl_sym_trans SC (twinD13 Lsplit Rr lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y [(_ & _ & _ & H) _]|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

Theorem wide_reloc_upper_fails : forall lg,
  ~ (forall c c', Ir lg c -> Ir lg c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinD13 Lsplit Rr lg) c c').
Proof.
  intros lg H.
  pose proof (rst_twin_io_r lg _ _ (H body0 body1 (body0_ir lg) (body1_ir lg)
                                      (conj eq_refl (conj eq_refl eq_refl)))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_reloc_refuted : forall lg, ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_wide d0.
Proof. intros lg [Ha _]. exact (wide_reloc_upper_fails lg (adm13_obs_upper _ _ _ _ _ _ Ha)). Qed.

Theorem wide_reloc_no_flip : forall lg,
  ai0c_pass13_stmt Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split [] [d0] /\
  ~ DecisionSplit13 Esplit Osplit Wtoy Lsplit Rr lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rr lg Inv' same_obs' d0).
Proof.
  intros lg. split; [exact (reloc_pass lg)|].
  exact (pass_excludes_kill13 Esplit Osplit Wtoy Lsplit Rr lg (Ir lg) obs_split [] [d0] d0
           (reloc_pass lg) (or_introl eq_refl)).
Qed.

(* ======================================================================= G. a page split *)

(* Version 11 (review 10, R10F-3): a KILL that BodySplit cannot give and PageSplit does. Under
   version 12's twin, aligned on the input ((A1)-(A3), gone in version 13), the twins of a
   pass's first boundary had consumed the same input and differed only in what layout had done
   before it, which for real LaTeX is \@arstrutbox and allocation (NOTE.md §6), so BodySplit,
   which needs a split at EVERY boundary from the first, fails there. This toy has that
   shape. Its configurations are Split.v's SC; its run is: the start (pc 0), the body start
   at the end of the literal (pc 1: a dispatch point, nothing laid out, no twin but itself),
   the push of a parameter level (pc 2), build_page's entry (pc 3), where LAYOUT has just
   set the node bit from the material (the preamble's first byte), the level's pop (pc 4),
   and a halt with the bit's code. AI-7's twin relation here, pg_twin, lets the bit differ
   from pc 3 on only: before it nothing is laid out. The toy's twins are an instance of the
   abstract relation, not pdfTeX's.
   - BodySplit fails: d0's first boundary is its body start, whose only twin in Ip is itself
     (page_first_boundary, page_no_body_split).
   - PageSplit holds at d0's page builder entry: its twin with the other bit halts with rc 1
     (page_split), so the KILL fires through kill_of_page_split (page_kill), with K0p, a
     pinned kernel that reads the bit at the entry.
   - The weakening loses it: with dr13_page at version 10's (its first conjunct only), K1p,
     which holds the argument's hole open across the entry and reads the preamble from the
     io, never the bit, is a treatment that decides d0 (page_weak_rest, page_v10_kill_refuted);
     it breaks the second conjunct, which is what version 11 adds. *)
Definition pstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | 3%nat => SNext (mkSC 4 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

(* The toy's own twin (not pdfTeX's): pc, position and io equal, the bit free once layout set it. *)
Definition pg_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c' /\
  ((sc_pc c < 3)%nat -> sc_bit c = sc_bit c').

Definition Rp : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) pstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun c => match sc_pc c with
                  | 2%nat => Some (EvPush (LvToks tt_parameter 0 []) 2)
                  | 4%nat => Some (EvPop (LvToks tt_parameter 0 []) 2)
                  | _ => None
                  end)
        (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun _ c o => match o with DRet c' => pg_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

(* The parameter level is on the stack at pc 2 and 3. *)
Definition Lp : Layout :=
  mkLayout (fun st => if (fsp st =? 2) || (fsp st =? 3)
                      then Some [LvToks tt_parameter 0 []; LvFile 0 (hp st) (fp st) 0; LvTerminal]
                      else Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => Some []) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Lemma p_halts_from_start : forall x, HaltsBefore Rp (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x.
  do 4 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma hb_not_stuck : forall (R : Resumable) (P Q : conf R -> Prop) c code st,
  HaltsBefore R P Q c code st -> forall s st', ~ StuckFrom R c s st'.
Proof.
  intros R P Q c code st H. induction H as [c code st _ Hs | c c1 code st _ Hs _ _ IH];
    intros s st' Hst; destruct Hst as [c0 s0 st0 Hs0 | c0 c2 s0 st0 Hs0 H1];
    rewrite Hs in Hs0; try discriminate.
  injection Hs0 as <-. exact (IH _ _ H1).
Qed.

Lemma p_ai7 : ai7_agrees_stmt Esplit Rp.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply p_halts_from_start.
    + intros H.
      destruct (halts_functional Rp _ _ _ _ _ _ _ _ _ H (p_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (p_halts_from_start x) _ _ H).
Qed.

Lemma p_height : forall c c1, step Rp c = SNext c1 -> HeightStep Lp Rp c c1.
Proof.
  intros [[|[|[|[|pc]]]] b l co x] c1 Hs; cbn in Hs; try discriminate; injection Hs as <-;
    (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; auto).
Qed.

Lemma p_lev : lev_coherent_stmt Lp Rp.
Proof. intros x c c1 _ Hs. exact (p_height c c1 Hs). Qed.

Lemma p_start_not_body : forall d x, ~ BodyStart Lp Rp d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* The first step reaches the body start, a dispatch point at the literal's end. *)
Lemma p_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rp (start Rp (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lp Rp d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma p_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rp (BodyStart Lp Rp d) (fun _ => True) (start Rp (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (p_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma p_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lp Rp d c') ->
  Until Rp P (fun _ => True) (start Rp (pass_io Wtoy d fs)) c ->
  Until Rp P (fun y => ~ BodyStart Lp Rp d y) (start Rp (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (p_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply p_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* The kernel of the KILL: it reads the bit at the page builder's entry. *)
Definition K0p : Kernel Lp Rp :=
  mkKernel Lp Rp (bool * bool) unit bool bool bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (false, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None true); (false, Ends 1 true None true)])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => if fst a then 2%nat else 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => if fst a then sc_pc c = 3%nat /\ sc_bit c = snd a
                else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => if sg_kind u then sc_bit c = g else pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 3%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart Rp c /\ PageEnd Rp c')
    (fun d _ c => BodyStart Lp Rp d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma p_hist : forall c, hist_ok Lp Rp c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma k0p_obligations : Obligations Esplit Osplit Wtoy Lp Rp K0p.
Proof.
  constructor.
  - exact split_fuel.
  - exact p_ai7.
  - exact p_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: the run reaches the entry, where the bit is the preamble's *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [discriminate|].
      assert (Hr : r = Post true (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply p_hist|split]].
      * eapply until_more; [split; [apply p_hist|intros g' pk en []]|reflexivity| |].
        -- intros [[Hp _]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate.
        -- apply until_one; [split; [apply p_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hb].
    + (* the entry's segment: the run halts with the bit's code *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk, Hgm. rewrite <- Hsk in Hocc, Hgm.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg, Hgm. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [|discriminate]. subst b.
      assert (Hend : ~ SegEnd Lp Rp K0p [] B u (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn.
        exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] u bb B Hge [pc bit l co x] Hg _ [_ Hocc]. injection Hge as <-. cbn in *.
    destruct (sg_kind u); subst pc; destruct ph; destruct Hg as [Hpc Hb]; try discriminate;
      (destruct g, b; cbn; split; intros H; congruence).
  - intros B [ph b] c Hg _. cbn. split; [reflexivity|]. destruct ph; exact (proj1 Hg).
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c Hg. destruct c as [pc bit l co x]. cbn in Hg.
    destruct ph; destruct Hg as [Hpc _]; subst pc; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (p_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply p_hist|]. cbn. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0p_design : DesignRequirements13 Wtoy Lp Rp K0p.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0p_pinned : Pinned Wtoy Lp Rp K0p.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (p_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0p_decides : decide_doc Lp Rp K0p d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Definition c0p : SC := mkSC 1 false 1 17 x0.   (* d0's body start: nothing laid out yet *)

Lemma p_step0 : step Rp (start Rp x0) = SNext c0p.
Proof. reflexivity. Qed.

(* d0's page builder entry and its twin with the other bit *)
Definition p0 : SC := mkSC 3 true 1 17 x0.
Definition p0' : SC := mkSC 3 false 1 17 x0.

Lemma p_reach_p0 : Reach Rp c0p p0.
Proof. do 2 (eapply reach_step; [reflexivity|]). constructor. Qed.

(* The weakening: a kernel that holds the argument's hole open across the entry. γ reads the
   phase from the program point and the preamble from the io, never the bit, so it is closed
   under pg_twin; the hole's continuation gives the preamble's code, which is right on every
   run from the push, and is sound nowhere else. *)
Definition parg : Arg := mkArg [] (mkTokEnv [] 0) None.

Definition K1p : Kernel Lp Rp :=
  mkKernel Lp Rp (nat * bool) unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (0%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => match fst a with
                | 0%nat => CutSeg (mkSeg 0%nat [parg])
                | 1%nat => CutSeg (mkSeg 1%nat [])
                | 2%nat => CutSeg (mkSeg 2%nat [])
                | _ => CutStuck
                end)
    [(mkKey 0%nat [], [(tt, Hole 0 0 1%nat (fun a => Ends (code_of (snd a)) true None 3%nat))]);
     (mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => match fst a with 1%nat | 2%nat => 2%nat | _ => 1%nat end)
    (fun a => match fst a with 1%nat | 2%nat => [2%nat] | _ => [] end)
    (fun a => match fst a with 3%nat => Some 2%nat | _ => None end)
    (fun _ => []) 20%nat
    (fun a c => sc_pc c = S (fst a) /\ (fst a <= 3)%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ u c => (sg_kind u = 0%nat /\ sg_args u = [parg] /\ sc_pc c = 1%nat) \/
                  (sg_kind u = 1%nat /\ sg_args u = [] /\ sc_pc c = 2%nat) \/
                  (sg_kind u = 2%nat /\ sg_args u = [] /\ sc_pc c = 3%nat))
    (fun _ _ c c' => PageStart Rp c /\ PageEnd Rp c')
    (fun d _ c => BodyStart Lp Rp d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

(* From the push, the hole's level is popped two steps on, at pc 4. *)
Lemma p_until_pop : forall b l co x c',
  Until Rp (HoleEnd Rp 2) (fun _ => True) (mkSC 2 b l co x) c' ->
  c' = mkSC 4 (pre_bit (io_stdin x)) l co x.
Proof.
  intros b l co x c' H.
  inversion H as [c0 c1 _ Hs Hp | c0 c1 c2 _ Hs Hnp Hu]; subst; cbn in Hs; injection Hs as <-.
  - destruct Hp as [lv Hlv]. discriminate.
  - inversion Hu as [c3 c4 _ Hs3 Hp3 | c3 c4 c5 _ Hs3 Hnp3 _]; subst; cbn in Hs3;
      injection Hs3 as <-; [reflexivity|].
    exfalso. apply Hnp3. eexists. reflexivity.
Qed.

Lemma k1p_obligations : Obligations Esplit Osplit Wtoy Lp Rp K1p.
Proof.
  constructor.
  - exact split_fuel.
  - exact p_ai7.
  - exact p_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B [k args] [pc bit l co x] [ph b] r Hsk _ [Hpc [Hle Hb]] _ Hocc
             [pre [g [post [Hcs _]]]];
      (destruct pre as [|e1 pre]; [|destruct pre; discriminate]);
      cbn in Hcs; inversion Hcs; subst; clear Hcs;
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hle, Hb, Hocc; subst k pc;
      (destruct Hocc as [(Hk & Ha & Hpc')|[(Hk & Ha & Hpc')|(Hk & Ha & Hpc')]];
       try discriminate; subst args); injection Hpc' as ->.
    + (* the hole: the push one step on, and the pop two steps after it *)
      cbn. exists parg, (mkSC 2 bit l co x), (LvToks tt_parameter 0 []), 2%nat.
      split; [reflexivity|]. split; [|split; [reflexivity|split]].
      * apply nth_here; [reflexivity|]. exists 0, [], 2%nat, [].
        split; [reflexivity|split; reflexivity].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
      * intros c_after Hu [ph' b'] [Hpc' [_ Hb']]. rewrite (p_until_pop _ _ _ _ _ Hu) in Hpc', Hb'.
        cbn in Hpc', Hb'. injection Hpc' as <-. rewrite (p_until_pop _ _ _ _ _ Hu). cbn.
        exists (halt_st x). split; [|auto]. apply hb_now; [exact I|cbn; rewrite Hb'; reflexivity].
    + (* from the push to the entry *)
      cbn. intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x).
      split; [|split; [apply p_hist|split]].
      * apply until_one; [split; [apply p_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
    + (* from the entry to the pop, at the open hole's depth *)
      cbn. intros _ _. exists (mkSC 4 bit l co x).
      split; [|split; [apply p_hist|split]].
      * apply until_one; [split; [apply p_hist|intros g' pk en []]|reflexivity|].
        right; right; left. exists 2%nat. split; [left; reflexivity|eexists; reflexivity].
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B [ph b] c [Hpc [Hle _]] _. cbn in *.
    destruct ph as [|[|[|ph]]]; cbn; auto.
  - intros [ph b] c [Hpc [Hle _]]. destruct c as [pc bit l co x]. cbn in *. subst pc. split.
    + intros d Hp. destruct ph as [|[|[|[|ph]]]]; try discriminate.
      injection Hp as <-. eexists. reflexivity.
    + intros d Hin [lv Hlv]. destruct ph as [|[|[|ph]]]; cbn in Hin, Hlv; try contradiction;
        discriminate.
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c [Hpc [Hle _]]. destruct c as [pc bit l co x]. cbn in Hpc, Hle. subst pc.
    destruct ph as [|[|[|[|ph]]]]; [| | | |lia]; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (p_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply p_hist|]. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k1p_pinned : Pinned Wtoy Lp Rp K1p.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (p_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k1p_decides : decide_doc Lp Rp K1p d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* VERSION 13: G under pdfTeX_L. The toy's decision return (dret DPage) is build_page's entry
   at pc 3, where layout has just set the bit (in pdfTeX a D2 return lies inside build_page,
   after the entry; the toy has one configuration for both). twinD13 is pg_twin there and nowhere
   else, so the body start, a pass's first boundary, has no twinD13 at all (page_first_boundary:
   BodySplit, which needs a split there, cannot hold, and is retired). DecisionSplit13 holds at
   d0's entry (page_split), and the KILL with it, under the canonical admissible pair
   (LReached13, the closure of twinD13), with K0p (page_kill). THE WEAKENING (page_weak_rest,
   page_dec_kill_refuted): K1p holds the argument's hole open across the entry, so it breaks
   dr13_page's second conjunct AND dr13_dec (the entry is a decision return); it meets every other
   conjunct of version 13's Treatment13 and decides d0, while d0's DecisionSplit13 gives a
   pdfTeX_L run that fails. Since version 13 pass_meaning13 rests on dr13_dec, not on dr13_page
   (Proofs.v, lmain13): here, where the decision return IS the entry, either catches K1p; §J's
   toy, whose decision return is no entry, shows dr13_dec's weakening alone. *)
Lemma p_twin_keeps : forall c c', pg_twin c c' -> Keeps Lp Rp c c'.
Proof.
  intros [pc b l co x] [pc' b' l' co' x'] (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4.
  subst. unfold Keeps. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [split; intros _; apply p_hist|].
  split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma p_twinD : forall lg c c', twinD13 Lp Rp lg c c' <-> pg_twin c c' /\ sc_pc c = 3%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|[|pc]]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|].
    split; [|exact (p_twin_keeps _ _ Ht)].
    destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DPage. split; reflexivity.
Qed.

Lemma p_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lp Rp d c') ->
  Until Rp P (fun _ => True) (start Rp (pass_io Wtoy d fs)) c ->
  Until Rp P (fun y => ~ DecRet Rp y) (start Rp (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (p_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Theorem page_admissible : forall lg,
  ObsAdmissible13 Wtoy Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (p_height c c1 Hs). Qed.

(* d0's first boundary, its body start, is no decision return: it has no twinD13. *)
Theorem page_first_boundary : forall lg,
  NotLate Lp Rp d0 x0 c0p /\ AtBoundary Lp Rp c0p /\ (forall c', ~ twinD13 Lp Rp lg c0p c').
Proof.
  intros lg. split; [|split].
  - apply until_one; [apply p_start_not_body|exact p_step0|reflexivity].
  - left. exists 0, 1, 17, 0, [], None. split; reflexivity.
  - intros c' Ht. destruct (proj1 (p_twinD lg _ _) Ht) as [_ H]. discriminate.
Qed.

Lemma p0_graded : GradedIn Esplit Osplit Wtoy Rp d0 RConfirm p0 VCompiles None /\
                  GradedIn Esplit Osplit Wtoy Rp d0 RConfirm p0' (VFails 1 true) None.
Proof.
  split.
  - exists 0, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
  - exists 1, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
Qed.

(* d0's graded outcome depends on the decision at its page builder entry, on its confirming
   pass: p0 grades VCompiles, its twinD13 p0' VFails 1 true. *)
Theorem page_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lp Rp lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Lp Rp lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lp Rp lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lp Rp lg p_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lp Rp lg (start Rp (pass_io Wtoy d0 [])) p0)
    by exact (reach_lreach13 Lp Rp lg _ _ (reach_step _ _ _ _ p_step0 p_reach_p0)).
  assert (Ht : twinD13 Lp Rp lg p0 p0') by (apply p_twinD; split; [repeat split; cbn; lia|reflexivity]).
  destruct p0_graded as [G1 G2]. split.
  - exists RConfirm, [], p0, p0'. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], p0, p0'. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

(* So the KILL fires on d0 at both strengths, and no PASS lists d0. *)
Theorem page_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) d0.
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Lp Rp, Obligations Esplit Osplit Wtoy Lp Rp K0 /\
             DesignRequirements13 Wtoy Lp Rp K0 /\ Pinned Wtoy Lp Rp K0 /\
             is_outside (decide_doc Lp Rp K0 d0) = false).
  { exists K0p. split; [exact k0p_obligations|]. split; [exact k0p_design|].
    split; [exact k0p_pinned|]. rewrite k0p_decides. reflexivity. }
  split.
  - apply kill_iff_decision_split13. split; [exact (page_admissible lg)|].
    split; [exact HK|exact (proj1 (page_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (page_admissible lg)|].
    split; [exact HK|exact (proj2 (page_split lg))].
Qed.

Lemma k1p_after_body : DecAfterBody13 Wtoy Lp Rp K1p.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (p_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* THE WEAKENING: K1p meets every conjunct of version 13's Treatment13 under the canonical pair but
   dr13_page's second conjunct and dr13_dec, which it breaks (its hole is open at p0, an entry and a
   decision return), and decides d0. *)
Theorem page_weak_rest : forall lg,
  Obligations Esplit Osplit Wtoy Lp Rp K1p /\
  av_local_stmt Lp Rp K1p /\ args_scanned_stmt Lp Rp K1p /\ gamma_copies_stmt Lp Rp K1p /\
  (forall B u c c', PageStart Rp c -> (k_segend K1p B u c c' <-> PageEnd Rp c')) /\
  world_clears_stmt Wtoy /\ Pinned Wtoy Lp Rp K1p /\
  (forall a, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_gamma K1p a)) /\
  (forall B u, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_occurs K1p B u)) /\
  (forall key cs, In (key, cs) (k_cache K1p) ->
     ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (KeyHolds Lp Rp K1p key)) /\
  DecAfterBody13 Wtoy Lp Rp K1p /\
  is_outside (decide_doc Lp Rp K1p d0) = false /\
  ~ page_segments_stmt Lp Rp K1p /\ ~ dec_segments_stmt Lp Rp K1p.
Proof.
  intros lg. pose proof (page_admissible lg) as Ha.
  split; [exact k1p_obligations|]. split; [intros av l s1 s2 _; split; intros _; exact I|].
  split.
  { intros B [k args] c a _ _ Hocc i arg Hn. cbn in Hocc, Hn |- *.
    destruct Hocc as [(_ & Ha' & _)|[(_ & Ha' & _)|(_ & Ha' & _)]]; subst args.
    - destruct i as [|[|i]]; try discriminate. injection Hn as <-. cbn.
      intros c_s (n & p & ts & _ & Hsc & _). discriminate.
    - destruct i; discriminate.
    - destruct i; discriminate. }
  split; [intros a c _ cid cv []|].
  split; [intros B u c c' Hp; split; [intros [_ H]; exact H|intros H; split; assumption]|].
  split; [intros d fs; reflexivity|]. split; [exact k1p_pinned|].
  split.
  { intros a. apply (obs_closed_of_twinD13 Wtoy Lp Rp lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (p_twinD lg c c') Ht) as [(H1 & _ & _ & H4 & _) _].
    cbn. rewrite H1, H4. apply iff_refl. }
  split.
  { intros B u. apply (obs_closed_of_twinD13 Wtoy Lp Rp lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (p_twinD lg c c') Ht) as [(H1 & _) _].
    cbn. rewrite H1. apply iff_refl. }
  split; [intros key cs _ c c' _ _ _ _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [exact k1p_after_body|].
  split; [rewrite k1p_decides; reflexivity|].
  split.
  - intros [_ H]. destruct (H (2%nat, true) p0) as [Hop _];
      [cbn; split; [reflexivity|split; [lia|reflexivity]]|reflexivity|discriminate].
  - intros H. destruct (H (2%nat, true) p0) as [Hop _];
      [cbn; split; [reflexivity|split; [lia|reflexivity]]|left; exists DPage; reflexivity|discriminate].
Qed.

(* So with dr13_page at version 10's and dr13_dec dropped, the KILL's last conjunct is lost (a
   weakened treatment decides d0) and pass_meaning13 fails: K1p gives KReady, and a pdfTeX_L run of
   d0's protocol fails (page_split, Proofs.v's split_runs13). *)
Theorem page_dec_kill_refuted : forall lg,
  ~ (forall K : Kernel Lp Rp,
       Obligations Esplit Osplit Wtoy Lp Rp K /\
       av_local_stmt Lp Rp K /\ args_scanned_stmt Lp Rp K /\ gamma_copies_stmt Lp Rp K /\
       (forall B u c c', PageStart Rp c -> (k_segend K B u c c' <-> PageEnd Rp c')) /\
       world_clears_stmt Wtoy /\ Pinned Wtoy Lp Rp K /\
       (forall a, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_gamma K a)) /\
       (forall B u, ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (k_occurs K B u)) /\
       (forall key cs, In (key, cs) (k_cache K) ->
          ObsClosed13 Lp Rp lg (LReached13 Wtoy Lp Rp lg) (clos_refl_sym_trans SC (twinD13 Lp Rp lg)) (KeyHolds Lp Rp K key)) /\
       DecAfterBody13 Wtoy Lp Rp K ->
       is_outside (decide_doc Lp Rp K d0) = true) /\
  ~ pass_meaning13_stmt Osplit Wtoy Lp Rp lg K1p d0.
Proof.
  intros lg.
  destruct (page_weak_rest lg) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & _).
  split.
  - intros Hall.
    rewrite (Hall K1p (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
               (conj H8 (conj H9 (conj H10 H11))))))))))) in H12.
    discriminate.
  - intros Hm. destruct (Hm H12) as [_ [_ Hu]].
    destruct (split_runs13 Esplit Osplit Wtoy Lp Rp lg p_ai7 d0 (proj1 (page_split lg)))
      as (v & e & v' & e' & Hl1 & Hl2 & Hne).
    exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* ======================================================================= H. the graded outcome *)

(* Version 12 (review 11, R11F-1): the kernel class states only what the protocol consumes,
   and a split counts only in what the protocol GRADES. Review 11's lo0 and lo1
   (~/.cache/lp-ai0c/review11/fresh/tex/e1/, which differ only in \looseness=0 against
   \looseness=1) have a first pass that stops at `! no aux yet.` with a context that moves
   with the line breaks (l.17 against l.15), then two passes that write the same 2-page PDF
   [M, review 11's pass1.log of each]: their verdict and cause do not depend on layout,
   only an error the protocol throws away does. Two toys of that kind, on one step*: the
   start (pc 0), the body start at the literal's end (pc 1: a dispatch point, nothing laid
   out), build_page's entry (pc 2), where LAYOUT has just set the node bit from the material
   (the preamble's first byte), and a halt whose outcome [out] gives from the bit and the io
   (the pass's files). The halting state holds the first error's code in hp (0: none), the
   PDF in fp, and the files the pass leaves in its io (Oh). AI-7's twin relation hg_twin
   lets the bit differ from pc 2 on; Inv is the admissible one (inv_determined) and same_obs
   is hg_twin. The toys' twins are an instance of the abstract relation, not pdfTeX's.
   (a) lo0's shape (out_lo): a pass from no files fails with rc 1, writes the aux file and
       an error whose code is the bit's; a pass from the aux file compiles. The twins at d0's
       first page builder entry differ only in that first error (lo_page_split11), and the
       graded outcome is VCompiles with no cause on every pass the protocol runs, for every
       twin (lo_graded), so there is no PageSplit (lo_no_page_split). Klo, which ends the
       first pass with EndsRc false and never reads the bit, is a treatment that decides d0
       (lo_treatment), so no KILL holds (lo_no_kill). Under version 11's class, every pass's
       triple exact (stated here as the weakening: a treatment with no PEndedRc pass), the
       KILL holds on the same d0 (lo_v11_kill, through version 11's first-pass split,
       PageSplit11, and v11_outside_if_page_split11): the weakening is refuted.
   (b) A split that shows only through a later pass's files (out_fw): a pass from no files
       fails with rc 1, no PDF and no error, and writes an aux file holding the bit; a pass
       from an aux file compiles if it holds 1 and fails otherwise, and leaves it as it is.
       The twins at d0's first page builder entry end alike (rc 1, no PDF, no error) and
       leave different files, so version 11's first-pass split misses them
       (fw_no_split11); their graded outcomes are VCompiles and VFails 1 false
       (fw_page_split), so the KILL fires through kill_of_page_split (fw_kill), with K0fw, a
       pinned kernel that reads the bit at the entry. *)

(* The halting state of hstep's toys. *)
Definition hst (e : Z) (pdf : bool) (fs : fsnap) (x : io) : state :=
  mkst (PArray.make 4%uint63 empty_block) e (if pdf then 1 else 0) 0 (with_fs x fs).

Definition Oh : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else Some (mkErr [hp st] [] None))
        (fun st => io_fs (st_io st)).

(* Version 16, part 2 (review 16, R16S-1): no halting state's first error under Oh is a cumulative
   capacity's (its message is one byte), so every outcome is NoCapOut (Proofs.v, nocap_of_obs). *)
Lemma oh_nocap : forall st, ~ CapErrO (ob_err Oh st).
Proof.
  intros st. cbn. destruct (hp st =? 0); [exact caperro_none|apply caperro_short; cbn; lia].
Qed.

(* main calls one external, which ends the pass as [out] says for the bit layout sets on
   the real run, the preamble's *)
Definition Eh (out : bool -> io -> Z * state) : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => EHalt (fst (out (pre_bit (io_stdin (st_io st))) (st_io st)))
                                  (snd (out (pre_bit (io_stdin (st_io st))) (st_io st)))) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

Definition hstep (out : bool -> io -> Z * state) (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | _ => SHalted (fst (out (sc_bit c) (sc_io c))) (snd (out (sc_bit c) (sc_io c)))
  end.

(* The toy's own twin (not pdfTeX's): pc, position and io equal, the bit free once layout set it. *)
Definition hg_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c' /\
  ((sc_pc c < 2)%nat -> sc_bit c = sc_bit c').

Definition Rh (out : bool -> io -> Z * state) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (hstep out)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 2%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DPage | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DPage | _ => None end)
        (fun _ c o => match o with DRet c' => hg_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

Section HToys.
Variable out : bool -> io -> Z * state.

Lemma h_job0 : forall x, job (Eh out) 0 x = EStk StFuel (e_init (Eh out) x).
Proof. reflexivity. Qed.
Lemma h_job1 : forall x, exists st, job (Eh out) 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma h_job2 : forall x, exists st, job (Eh out) 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma h_job3 : forall f x, job (Eh out) (S (S (S f))) x =
  EHalt (fst (out (pre_bit (io_stdin x)) x)) (snd (out (pre_bit (io_stdin x)) x)).
Proof. reflexivity. Qed.

Lemma h_fuel : fuel_monotone_stmt (Eh out).
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite h_job0 in Hnf. discriminate.
  - destruct (h_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (h_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !h_job3. reflexivity.
Qed.

Lemma h_halts_from_start : forall x, HaltsBefore (Rh out) (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (fst (out (pre_bit (io_stdin x)) x)) (snd (out (pre_bit (io_stdin x)) x)).
Proof.
  intros x.
  do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma h_ai7 : ai7_agrees_stmt (Eh out) (Rh out).
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite h_job0 in Hj. discriminate.
      * destruct (h_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (h_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite h_job3 in Hj. injection Hj as <- <-. apply h_halts_from_start.
    + intros H.
      destruct (halts_functional (Rh out) _ _ _ _ _ _ _ _ _ H (h_halts_from_start x)) as [-> ->].
      exists 3%nat. apply h_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite h_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (h_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (h_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite h_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (h_halts_from_start x) _ _ H).
Qed.

Lemma h_height : forall c c1, step (Rh out) c = SNext c1 -> HeightStep Lsplit (Rh out) c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma h_lev : lev_coherent_stmt Lsplit (Rh out).
Proof. intros x c c1 _ Hs. exact (h_height c c1 Hs). Qed.

Lemma h_hist : forall c, hist_ok Lsplit (Rh out) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma h_start_not_body : forall d x, ~ BodyStart Lsplit (Rh out) d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* The first step reaches the body start, a dispatch point at the literal's end. *)
Lemma h_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step (Rh out) (start (Rh out) (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit (Rh out) d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma h_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rh out) (BodyStart Lsplit (Rh out) d) (fun _ => True) (start (Rh out) (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (h_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma h_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit (Rh out) d c') ->
  Until (Rh out) P (fun _ => True) (start (Rh out) (pass_io Wtoy d fs)) c ->
  Until (Rh out) P (fun y => ~ BodyStart Lsplit (Rh out) d y) (start (Rh out) (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (h_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply h_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* No step changes the io. *)
Lemma h_io : forall c c', Reach (Rh out) c c' -> sc_io c' = sc_io c.
Proof.
  intros c c' H. induction H as [c|c c1 c' Hs _ IH]; [reflexivity|].
  rewrite IH. destruct c as [[|[|pc]] b l co x]; cbn in Hs; try discriminate;
    injection Hs as <-; reflexivity.
Qed.

(* A run halts as [out] says for the io and SOME bit. *)
Lemma h_halt_out : forall (P Q : SC -> Prop) c rc st, HaltsBefore (Rh out) P Q c rc st ->
  exists b, rc = fst (out b (sc_io c)) /\ st = snd (out b (sc_io c)).
Proof.
  intros P Q c rc st H. induction H as [c rc st _ Hs | c c1 rc st _ Hs _ _ IH].
  - destruct c as [[|[|pc]] b l co x]; cbn in Hs; try discriminate.
    injection Hs as <- <-. exists b. auto.
  - destruct IH as [b' [-> ->]]. exists b'.
    destruct c as [[|[|pc]] b l co x]; cbn in Hs; try discriminate; injection Hs as <-; auto.
Qed.

(* A pass of the engine ends as [out] says for the io and the preamble's bit. *)
Lemma h_pass : forall d fs,
  Pass (Eh out) Oh Wtoy d fs
    (PO (fst (out (pre_bit (d_main d)) (pass_io Wtoy d fs)))
        (ob_pdf Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
        (ob_err Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
        (ob_files Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))).
Proof.
  intros d fs. exists 3%nat, (fst (out (pre_bit (d_main d)) (pass_io Wtoy d fs))),
    (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))). split; [apply h_job3|reflexivity].
Qed.

Lemma h_pass_only : forall d fs po, Pass (Eh out) Oh Wtoy d fs po ->
  po = PO (fst (out (pre_bit (d_main d)) (pass_io Wtoy d fs)))
          (ob_pdf Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
          (ob_err Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs))))
          (ob_files Oh (snd (out (pre_bit (d_main d)) (pass_io Wtoy d fs)))).
Proof.
  intros d fs po H. exact (pass_functional (Eh out) Oh Wtoy h_fuel d fs _ _ H (h_pass d fs)).
Qed.

(* ---- version 13: the toys under pdfTeX_L. The decision return (dret DPage) is build_page's
   entry at pc 2, where layout has just set the bit; twinD13 is hg_twin there and nowhere else. *)
Lemma h_twinD : forall lg c c', twinD13 Lsplit (Rh out) lg c c' <-> hg_twin c c' /\ sc_pc c = 2%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|pc]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DPage. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply h_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Lemma h_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit (Rh out) d c') ->
  Until (Rh out) P (fun _ => True) (start (Rh out) (pass_io Wtoy d fs)) c ->
  Until (Rh out) P (fun y => ~ DecRet (Rh out) y) (start (Rh out) (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (h_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* the canonical admissible pair under pdfTeX_L (Proofs.v, lreached_admissible13) *)
Lemma h_admissible : forall lg, ObsAdmissible13 Wtoy Lsplit (Rh out) lg
  (LReached13 Wtoy Lsplit (Rh out) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out) lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (h_height c c1 Hs). Qed.

Lemma h_rst_io : forall lg c c', clos_refl_sym_trans SC (twinD13 Lsplit (Rh out) lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y [(_ & _ & _ & H & _) _]|x|x y _ IH|x y z _ IH1 _ IH2]; congruence.
Qed.

(* A pdfTeX_L run of a pass of d0, for EITHER decision at its entry: the step to the entry, the
   jump to the return with bit b, and the halt [out] gives for b. *)
Lemma h_lpass_bit : forall lg fs b,
  LPass13 Oh Wtoy Lsplit (Rh out) lg d0 fs
    (PO (fst (out b (pass_io Wtoy d0 fs))) (ob_pdf Oh (snd (out b (pass_io Wtoy d0 fs))))
        (ob_err Oh (snd (out b (pass_io Wtoy d0 fs)))) (ob_files Oh (snd (out b (pass_io Wtoy d0 fs))))).
Proof.
  intros lg fs b.
  exists (mkSC 2 b 1 17 (pass_io Wtoy d0 fs)), (fst (out b (pass_io Wtoy d0 fs))),
    (snd (out b (pass_io Wtoy d0 fs))). split; [|split; reflexivity].
  destruct (h_c1_body_start d0 fs 1 17 pos_d0) as [Hs1 _].
  eapply rt_trans; [apply rt_step; left; exact Hs1|].
  eapply rt_trans; [apply rt_step; left; reflexivity|].
  apply rt_step. right. apply h_twinD. split; [repeat split; cbn; lia|reflexivity].
Qed.

(* Every configuration of hstep's toys halts. *)
Lemma h_all_halt : forall c, Halts (Rh out) c.
Proof.
  intros [[|[|pc]] b l co x]; do 2 eexists.
  - do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
  - apply hb_now; [exact I|reflexivity].
Qed.

(* d0 reaches its body start on every pass. *)
Lemma h_reaches_body : forall (K : Kernel Lsplit (Rh out)), ReachesBody Wtoy Lsplit (Rh out) K d0.
Proof.
  intros K. split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
    + eapply reach_step; [exact (proj1 (h_c1_body_start d0 _ 1 17 pos_d0))|constructor].
    + exact (proj2 (h_c1_body_start d0 _ 1 17 pos_d0)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d0 fs)). split.
    + eapply reach_step; [exact (proj1 (h_c1_body_start d0 fs 1 17 pos_d0))|constructor].
    + exact (proj2 (h_c1_body_start d0 fs 1 17 pos_d0)).
Qed.

End HToys.

Lemma h_kparse : forall (out : bool -> io -> Z * state) d cfg B fs c,
  kparse d = Some (cfg, B) ->
  Until (Rh out) (BodyStart Lsplit (Rh out) cfg) (fun _ => True)
        (start (Rh out) (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until (Rh out) (BodyStart Lsplit (Rh out) cfg) (fun y => ~ BodyStart Lsplit (Rh out) d y)
        (start (Rh out) (pass_io Wtoy d fs)) c.
Proof.
  intros out d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (h_pinned_gen out _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* Version 11's PageSplit, verbatim: the FIRST pass's (rc, pdf, err) compared. *)
Definition PageSplit11 (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (d : Doc) : Prop :=
  exists c_b c_s,
    Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c_b /\ BodyStart L R d c_b /\
    Reach R c_b c_s /\ PageStart R c_s /\
    exists c', Inv c' /\ same_obs c_s c' /\
      exists rc pdf err rc' pdf' err',
        RunEnds O R c_s rc pdf err /\ RunEnds O R c' rc' pdf' err' /\
        ~ (rc = rc' /\ pdf = pdf' /\ err = err').

(* ------------------------------------------------------------- (a) lo0's shape *)

Definition aux1 : list Z * list Z := ([97], [1]).

Definition out_lo (b : bool) (x : io) : Z * state :=
  match io_fs x with
  | [] => (1, hst (if b then 1 else 2) false [aux1] x)
  | _ :: _ => (0, hst 0 true (io_fs x) x)
  end.

Definition files_lo (h : bool) : fsnap := if h then [aux1] else [].

(* The treatment: its abstract state is the phase (at the page builder's entry or not) and
   whether the pass starts from the aux file; it never reads the bit. From no aux file it
   ends the pass with EndsRc false: the job halts, rc is not 0, the aux file is written,
   and nothing is said of the error. *)
Definition Klo : Kernel Lsplit (Rh out_lo) :=
  mkKernel Lsplit (Rh out_lo) (bool * bool) bool (bool * option bool) bool bool unit Doc unit unit
    kparse (fun _ => false) (fun _ f => Some (false, f))
    (fun a w => (fst w, match snd w with Some h => h | None => snd a end)) (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post (true, None) (fun _ => []));
                       (false, Post (true, None) (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None (true, Some true));
                      (false, EndsRc false (true, Some true))])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst a then sc_pc c = 2%nat else sc_pc c = 1%nat) /\
                io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c _ => io_fs (sc_io c) = files_lo g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_lo) c /\ PageEnd (Rh out_lo) c')
    (fun d _ c => BodyStart Lsplit (Rh out_lo) d c)
    (fun d => mkInst (e_rev (Eh out_lo)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma files_lo_inj : forall g h, files_lo g = files_lo h -> g = h.
Proof. intros [|] [|] H; cbn in H; congruence. Qed.

Lemma klo_obligations : Obligations (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) Klo.
Proof.
  constructor.
  - exact (h_fuel out_lo).
  - exact (h_ai7 out_lo).
  - exact (h_lev out_lo).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: one step to the page builder's entry *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf. subst pc.
      destruct ph; [discriminate Hpc|].
      assert (Hr : r = Post (true, None) (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + (* the entry's segment: the run halts as out_lo says *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf, Hgm. subst pc.
      destruct ph; [|discriminate Hpc].
      rewrite Hf in Hgm. apply files_lo_inj in Hgm.
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_lo. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists 1, (hst (if bit then 1 else 2) false [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_lo. rewrite Hf. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph h] u bb B Hge [pc bit l co x] [_ Hf] _ _. injection Hge as <-. cbn in *.
    rewrite Hf. split; [intros H; apply files_lo_inj in H; subst; apply Bool.eqb_reflx|].
    intros H. apply Bool.eqb_prop in H. subst. reflexivity.
  - intros B [ph h] c [Hpc _] _. cbn. split; [reflexivity|]. destruct ph; exact Hpc.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph h] c [Hpc _]. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_lo d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma klo_design : DesignRequirements13 Wtoy Lsplit (Rh out_lo) Klo.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma klo_pinned : Pinned Wtoy Lsplit (Rh out_lo) Klo.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_lo d cfg B fs c Hp H). Qed.

Lemma klo_decides : decide_doc Lsplit (Rh out_lo) Klo d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* d0's first page builder entry and its twin with the other bit: version 11's split holds,
   in the first pass's error alone. *)
Definition q0 : SC := mkSC 2 true 1 17 x0.
Definition q0' : SC := mkSC 2 false 1 17 x0.

Lemma h_reach_q0 : forall out, Reach (Rh out) (start (Rh out) x0) q0.
Proof. intros out. do 2 (eapply reach_step; [reflexivity|]). constructor. Qed.

Lemma h_c0_q0 : forall out,
  Reach (Rh out) (start (Rh out) (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) (mkSC 1 false 1 17 x0) /\
  BodyStart Lsplit (Rh out) d0 (mkSC 1 false 1 17 x0) /\ Reach (Rh out) (mkSC 1 false 1 17 x0) q0 /\
  PageStart (Rh out) q0.
Proof.
  intros out. destruct (h_c1_body_start out d0 (io_fs (w_doc_io Wtoy d0)) 1 17 pos_d0) as [Hs Hb].
  split; [eapply reach_step; [exact Hs|constructor]|]. split; [exact Hb|].
  split; [eapply reach_step; [reflexivity|constructor]|reflexivity].
Qed.

(* VERSION 13 (a): lo0's shape under pdfTeX_L, with the canonical admissible pair. Klo is a
   treatment (closed along twinD13, no decision return before its body start) that decides d0
   (lo_treatment), so PASS holds on [d0] (lo_pass) and d0 has no DecisionSplit13 and is a KILL
   under no pair (lo_no_kill). THE WEAKENING, version 11's class (every pass's triple exact,
   StatesTriple, as a premise): every such treatment is Outside on d0 (lo_v11_outside), because
   two pdfTeX_L runs of d0's first pass, pdfTeX's own and the one that takes the other decision
   at the entry, end with different errors (h_lpass_bit; Proofs.v, outside_if_first_triple_differs13).
   So under the weakening the PASS on d0 is lost (lo_v11_no_pass): the verdict flips from PASS
   to none, and, under version 12's KILL form (no split conjunct), to a KILL (lo_v11_kill);
   version 13's KILL, which holds DecisionSplit13, stays refuted (lo_no_kill). *)
Lemma klo_after_body : DecAfterBody13 Wtoy Lsplit (Rh out_lo) Klo.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (h_after_gen out_lo _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Theorem lo_treatment : forall lg,
  Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) Klo /\
  is_outside (decide_doc Lsplit (Rh out_lo) Klo d0) = false /\
  ~ (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) Klo cfg B f)).
Proof.
  intros lg. pose proof (h_admissible out_lo lg) as Ha.
  split; [|split; [rewrite klo_decides; reflexivity|]].
  - split; [exact klo_obligations|]. split; [exact klo_design|]. split; [exact klo_pinned|].
    split; [|split; [|split]].
    + intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_lo) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_lo lg c c') Ht) as [(H1 & _ & _ & H4 & _) _].
      cbn. rewrite H1, H4. apply iff_refl.
    + intros B u. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_lo) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_lo lg c c') Ht) as [(H1 & _) _]. cbn. rewrite H1. apply iff_refl.
    + intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
    + exact klo_after_body.
  - intros H. specialize (H d0 tt false). vm_compute in H. exact H.
Qed.

Theorem lo_pass : forall lg, ai0c_pass13_stmt (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) [] [d0].
Proof.
  intros lg. split; [exact (h_admissible out_lo lg)|]. exists Klo.
  split; [exact (proj1 (lo_treatment lg))|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (h_reaches_body out_lo Klo)|].
  split; [intros fs _ c _; exact (h_all_halt out_lo c)|rewrite klo_decides; reflexivity].
Qed.

Theorem lo_no_kill : forall lg,
  ~ DecisionSplit13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg Inv' same_obs' d0).
Proof.
  intros lg. exact (pass_excludes_kill13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg _ _ [] [d0] d0
                      (lo_pass lg) (or_introl eq_refl)).
Qed.

Theorem lo_v11_outside : forall lg (K : Kernel Lsplit (Rh out_lo)),
  Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) K ->
  (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) K cfg B f)) ->
  is_outside (decide_doc Lsplit (Rh out_lo) K d0) = true.
Proof.
  intros lg K HT Hx.
  apply (outside_if_first_triple_differs13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg _ _ K d0
           (h_admissible out_lo lg) HT Hx _ _ _ _ _ _ _ _
           (h_lpass_bit out_lo lg _ true) (h_lpass_bit out_lo lg _ false)).
  cbn. intros (_ & _ & H). discriminate H.
Qed.

Theorem lo_v11_no_pass : forall lg,
  ~ exists K : Kernel Lsplit (Rh out_lo),
      Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) K /\
      (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) K cfg B f)) /\
      is_outside (decide_doc Lsplit (Rh out_lo) K d0) = false.
Proof.
  intros lg (K & HT & Hx & Hd). rewrite (lo_v11_outside lg K HT Hx) in Hd. discriminate.
Qed.

Theorem lo_v11_kill : forall lg,
  ObsAdmissible13 Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) /\
  (exists K0 : Kernel Lsplit (Rh out_lo),
     Obligations (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) K0 /\
     DesignRequirements13 Wtoy Lsplit (Rh out_lo) K0 /\ Pinned Wtoy Lsplit (Rh out_lo) K0 /\
     is_outside (decide_doc Lsplit (Rh out_lo) K0 d0) = false) /\
  (forall K : Kernel Lsplit (Rh out_lo),
     Treatment13 (Eh out_lo) Oh Wtoy Lsplit (Rh out_lo) lg (LReached13 Wtoy Lsplit (Rh out_lo) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_lo) lg)) K ->
     (forall cfg B f, StatesTriple (kpass Lsplit (Rh out_lo) K cfg B f)) ->
     is_outside (decide_doc Lsplit (Rh out_lo) K d0) = true).
Proof.
  intros lg. split; [exact (h_admissible out_lo lg)|]. split; [|exact (lo_v11_outside lg)].
  exists Klo. split; [exact klo_obligations|]. split; [exact klo_design|].
  split; [exact klo_pinned|]. rewrite klo_decides. reflexivity.
Qed.

(* ------------------------------------------- (b) a split through a later pass's files *)

Definition auxb (b : bool) : list Z * list Z := ([97], [if b then 1 else 0]).
Definition aux_ok (e : list Z * list Z) : bool := match snd e with v :: _ => v =? 1 | [] => false end.

Definition out_fw (b : bool) (x : io) : Z * state :=
  match io_fs x with
  | [] => (1, hst 0 false [auxb b] x)
  | e :: _ => if aux_ok e then (0, hst 0 true (io_fs x) x) else (1, hst 0 false (io_fs x) x)
  end.

Definition files_fw (f : option bool) : fsnap := match f with None => [] | Some b => [auxb b] end.

(* The KILL's kernel: it reads the bit at the page builder's entry, and the aux file. Its
   abstract state is the phase, the bit it expects at the entry (the preamble's), and the
   files the pass starts from; w = 0 moves to the entry, 1 writes the aux file with the bit,
   2 keeps the files. *)
Definition K0fw : Kernel Lsplit (Rh out_fw) :=
  mkKernel Lsplit (Rh out_fw) (bool * bool * option bool) (option bool) nat bool (option bool)
    unit Doc unit unit
    kparse (fun _ => None) (fun d f => Some (false, pre_bit (d_main d), f))
    (fun a w => match w with
                | O => (true, snd (fst a), snd a)
                | 1%nat => (fst (fst a), snd (fst a), Some (snd (fst a)))
                | _ => a
                end)
    (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst (fst a)) []))
    [(mkKey false [], [(None, Post 0%nat (fun _ => [])); (Some true, Post 0%nat (fun _ => []));
                       (Some false, Post 0%nat (fun _ => []))]);
     (mkKey true [], [(None, Ends 1 false None 1%nat); (Some true, Ends 0 true None 2%nat);
                      (Some false, Ends 1 false None 2%nat)])]
    (fun _ _ => true) Bool.eqb
    (fun g a _ => Some (match g, snd a with
                        | None, None => true
                        | Some x, Some y => Bool.eqb x y
                        | _, _ => false
                        end))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst (fst a) then sc_pc c = 2%nat /\ sc_bit c = snd (fst a)
                 else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd (fst a)) /\
                io_fs (sc_io c) = files_fw (snd a))
    (fun f fs => fs = files_fw f) (fun _ _ _ => True)
    (fun g c _ => io_fs (sc_io c) = files_fw g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_fw) c /\ PageEnd (Rh out_fw) c')
    (fun d _ c => BodyStart Lsplit (Rh out_fw) d c)
    (fun d => mkInst (e_rev (Eh out_fw)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma files_fw_inj : forall g h, files_fw g = files_fw h -> g = h.
Proof. intros [[|]|] [[|]|] H; unfold files_fw, auxb in H; try discriminate H; reflexivity. Qed.

Lemma k0fw_obligations : Obligations (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) K0fw.
Proof.
  constructor.
  - exact (h_fuel out_fw).
  - exact (h_ai7 out_fw).
  - exact (h_lev out_fw).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: one step to the page builder's entry, where layout sets the bit *)
      intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf. subst pc.
      destruct ph; [destruct Hpb as [Hpb _]; discriminate Hpb|]. destruct Hpb as [_ Hb].
      assert (Hr : r = Post 0%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 [|e3 pre]]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [split; [reflexivity|exact Hb]|exact Hf].
    + (* the entry's segment: the run halts as out_fw says *)
      intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf, Hgm. subst pc.
      destruct ph; [|destruct Hpb as [Hpb _]; discriminate Hpb]. destruct Hpb as [_ Hb].
      subst bit. rewrite Hf in Hgm. apply files_fw_inj in Hgm.
      destruct pre as [|e1 [|e2 [|e3 pre]]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 false [auxb b] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_fw. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [auxb true] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_fw. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 false [auxb false] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_fw. rewrite Hf. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [[ph b] h] u bb B Hge [pc bit l co x] [_ Hf] _ _. injection Hge as <-. cbn in *.
    rewrite Hf. destruct g as [[|]|], h as [[|]|]; cbn; split; intros H;
      try reflexivity; try discriminate; try (apply files_fw_inj in H; discriminate).
  - intros B [[ph b] h] c [Hpc _] _. cbn. split; [reflexivity|]. destruct ph; [exact (proj1 Hpc)|exact (proj1 Hpc)].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_fw d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [split; reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0fw_design : DesignRequirements13 Wtoy Lsplit (Rh out_fw) K0fw.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0fw_pinned : Pinned Wtoy Lsplit (Rh out_fw) K0fw.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_fw d cfg B fs c Hp H). Qed.

Lemma k0fw_decides : decide_doc Lsplit (Rh out_fw) K0fw d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* VERSION 13 (b): the split through the second pass's files is a DecisionSplit13 at d0's entry,
   on the loop's first pass (fw_split), so the KILL fires at both strengths with K0fw
   (fw_kill); version 11's first-pass split, under the canonical pair, misses it
   (fw_no_split11). *)
Theorem fw_split : forall lg,
  DecisionSplit13 (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg d0 /\
  DecisionSplitV13 (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg d0.
Proof.
  intros lg.
  assert (Hl : LReach13 Lsplit (Rh out_fw) lg (start (Rh out_fw) (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) q0)
    by exact (reach_lreach13 _ _ lg _ _ (h_reach_q0 out_fw)).
  assert (Ht : twinD13 Lsplit (Rh out_fw) lg q0 q0')
    by (apply h_twinD; split; [repeat split; cbn; lia|reflexivity]).
  assert (G1 : GradedIn (Eh out_fw) Oh Wtoy (Rh out_fw) d0 (RLoop 0) q0 VCompiles None).
  { exists 1, (hst 0 false [auxb true] x0). split; [apply hb_now; [exact I|reflexivity]|].
    apply la_retry; [discriminate|unfold max_passes; lia|].
    change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := [auxb true]) (s'' := [auxb true]) (pdf := true) (err := None);
      exact (h_pass out_fw d0 [auxb true]). }
  assert (G2 : GradedIn (Eh out_fw) Oh Wtoy (Rh out_fw) d0 (RLoop 0) q0' (VFails 1 false) None).
  { exists 1, (hst 0 false [auxb false] x0). split; [apply hb_now; [exact I|reflexivity]|].
    apply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := [auxb false]);
      [exact (h_pass out_fw d0 [auxb false])|discriminate|unfold max_passes; lia|].
    eapply lr_fail_last with (s' := [auxb false]);
      [exact (h_pass out_fw d0 [auxb false])|discriminate|reflexivity]. }
  split.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), q0, q0'. split; [apply llp13_first|].
    split; [exact Hl|]. split; [exact Ht|]. exists VCompiles, None, (VFails 1 false), None.
    split; [exact G1|]. split; [exact G2|]. intros [H _]. discriminate.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), q0, q0'. split; [apply llp13_first|].
    split; [exact Hl|]. split; [exact Ht|]. exists VCompiles, None, (VFails 1 false), None.
    split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

Theorem fw_kill : forall lg,
  ai0c_kill13_stmt (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg (LReached13 Wtoy Lsplit (Rh out_fw) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_fw) lg)) d0 /\
  ai0c_kill13_v_stmt (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) lg (LReached13 Wtoy Lsplit (Rh out_fw) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_fw) lg)) d0.
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Lsplit (Rh out_fw), Obligations (Eh out_fw) Oh Wtoy Lsplit (Rh out_fw) K0 /\
             DesignRequirements13 Wtoy Lsplit (Rh out_fw) K0 /\ Pinned Wtoy Lsplit (Rh out_fw) K0 /\
             is_outside (decide_doc Lsplit (Rh out_fw) K0 d0) = false).
  { exists K0fw. split; [exact k0fw_obligations|]. split; [exact k0fw_design|].
    split; [exact k0fw_pinned|]. rewrite k0fw_decides. reflexivity. }
  split.
  - apply kill_iff_decision_split13. split; [exact (h_admissible out_fw lg)|].
    split; [exact HK|exact (proj1 (fw_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (h_admissible out_fw lg)|].
    split; [exact HK|exact (proj2 (fw_split lg))].
Qed.

(* Version 11's first-pass split misses it: every first-pass run of d0, and every same_obs
   partner of one, ends with rc 1, no PDF and no error. *)
Theorem fw_no_split11 : forall lg, ~ PageSplit11 Oh Wtoy Lsplit (Rh out_fw) (LReached13 Wtoy Lsplit (Rh out_fw) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_fw) lg)) d0.
Proof.
  intros lg (c_b & c_s & Hrb & _ & Hbcs & _ & c' & _ & Hs &
          rc & pdf & err & rc' & pdf' & err' & [st [Hh [Hp He]]] & [st' [Hh' [Hp' He']]] & Hne).
  assert (Hio : sc_io c_s = x0) by exact (h_io out_fw _ _ (reach_trans _ _ _ _ Hrb Hbcs)).
  assert (Hio' : sc_io c' = x0) by (rewrite <- (h_rst_io out_fw lg _ _ Hs); exact Hio).
  destruct (h_halt_out out_fw _ _ _ _ _ Hh) as [b [-> ->]].
  destruct (h_halt_out out_fw _ _ _ _ _ Hh') as [b' [-> ->]].
  rewrite Hio in Hp, He, Hne. rewrite Hio' in Hp', He', Hne. subst.
  apply Hne. destruct b, b'; cbn; repeat split.
Qed.

(* ------------------------------------------------- (c) an rc bit that layout moves *)

(* Version 13 (review 12, R12K-1; review 12's ~/.cache/lp-ai0c/review12/killmeaning/coq/Rc.v,
   sha256 58ab3912..., ported): version 12's class made a kernel fix, of every pass of the loop
   it ended, whether its rc is 0 (EndsRc rc0, PEndedRc rc0), while the graded outcome need
   not depend on that bit, since a confirmed pass and a retried one can reach the same
   (verdict, cause). On review 12's constructed rg0/rg1 (\looseness=0 against =1 over review
   10's pt0 with lo0's \seen gate) the first pass's rc moves with layout and both continuations
   compile [M: review12/killmeaning/tex/proto.out]. The toy, on §H's step*: on a pass from no
   files the bit layout sets decides the rc only, 0 with a PDF or 1 with an error and no PDF;
   both write the aux file; every pass from the aux file compiles.
   - Neither version 12 split holds: every configuration of every pass the protocol runs, in
     either role, grades VCompiles with no cause (rc_graded, rc_no_page_split,
     rc_no_body_split), so version 13's KILL, which holds a split as a conjunct, fails by that
     conjunct alone (rc_no_kill_split).
   - Krc ends the first pass with TWO alternatives (rc 0 with a PDF; rc 1 with the error), the
     same files, and never reads the bit: it is a treatment that decides d0, outside version
     12's class (rc_treatment), so no treatment is Outside and the KILL fails by its last
     conjunct too (rc_no_kill), and PASS holds on [d0] (rc_pass).
   - Under version 12's class (no set of alternatives, stated as the premise) and version 12's
     KILL (no split conjunct), the weakening: the KILL holds (rc_kill12, through
     rc_v12_outside, review 12's rc_every_treatment_outside, and K0rc, review 12's pinned
     kernel that reads the bit). rc_summary collects it. *)

Definition out_rc (b : bool) (x : io) : Z * state :=
  match io_fs x with
  | [] => if b then (0, hst 0 true [aux1] x) else (1, hst 1 false [aux1] x)
  | _ :: _ => (0, hst 0 true (io_fs x) x)
  end.

(* The treatment: Klo's states (the phase, and whether the pass starts from the aux file), on
   out_rc. From no aux file it ends the pass with TWO alternatives, rc 0 with a PDF and no
   error, or rc 1 with no PDF and the error [1], the aux file written either way; it never
   reads the bit. *)
Definition Krc : Kernel Lsplit (Rh out_rc) :=
  mkKernel Lsplit (Rh out_rc) (bool * bool) bool (bool * option bool) bool bool unit Doc unit unit
    kparse (fun _ => false) (fun _ f => Some (false, f))
    (fun a w => (fst w, match snd w with Some h => h | None => snd a end)) (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post (true, None) (fun _ => []));
                       (false, Post (true, None) (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None (true, Some true));
                      (false, EndsAlt [AExact 0 true None (true, Some true);
                                       AExact 1 false (Some (mkErr [1] [] None)) (true, Some true)])])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst a then sc_pc c = 2%nat else sc_pc c = 1%nat) /\
                io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c _ => io_fs (sc_io c) = files_lo g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_rc) c /\ PageEnd (Rh out_rc) c')
    (fun d _ c => BodyStart Lsplit (Rh out_rc) d c)
    (fun d => mkInst (e_rev (Eh out_rc)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krc_obligations : Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) Krc.
Proof.
  constructor.
  - exact (h_fuel out_rc).
  - exact (h_ai7 out_rc).
  - exact (h_lev out_rc).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: one step to the page builder's entry *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf. subst pc.
      destruct ph; [discriminate Hpc|].
      assert (Hr : r = Post (true, None) (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + (* the entry's segment: the run halts as out_rc says, in one of the alternatives *)
      intros B u c a r Hsk _ [Hpc Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph h]. cbn in Hocc, Hpc, Hf, Hgm. subst pc.
      destruct ph; [|discriminate Hpc].
      rewrite Hf in Hgm. apply files_lo_inj in Hgm.
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *. destruct bit.
        -- exists 0, (hst 0 true [aux1] x). split.
           ++ apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
           ++ exists (AExact 0 true None (true, Some true)). split; [left; reflexivity|].
              cbn. auto.
        -- exists 1, (hst 1 false [aux1] x). split.
           ++ apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
           ++ exists (AExact 1 false (Some (mkErr [1] [] None)) (true, Some true)).
              split; [right; left; reflexivity|]. cbn. auto.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph h] u bb B Hge [pc bit l co x] [_ Hf] _ _. injection Hge as <-. cbn in *.
    rewrite Hf. split; [intros H; apply files_lo_inj in H; subst; apply Bool.eqb_reflx|].
    intros H. apply Bool.eqb_prop in H. subst. reflexivity.
  - intros B [ph h] c [Hpc _] _. cbn. split; [reflexivity|]. destruct ph; exact Hpc.
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph h] c [Hpc _]. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_rc d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krc_design : DesignRequirements13 Wtoy Lsplit (Rh out_rc) Krc.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma krc_pinned : Pinned Wtoy Lsplit (Rh out_rc) Krc.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_rc d cfg B fs c Hp H). Qed.

Lemma krc_decides : decide_doc Lsplit (Rh out_rc) Krc d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* A pinned kernel that may see everything decides d0: it reads the bit at the entry. Its
   abstract state is (phase, bit, aux file present); w = 0 moves to the entry, 1 writes the
   aux file, 2 keeps the files. Review 12's K0rc, verbatim but for its name's file. *)
Definition K0rc : Kernel Lsplit (Rh out_rc) :=
  mkKernel Lsplit (Rh out_rc) (bool * bool * bool) bool nat bool (bool * bool) unit Doc unit unit
    kparse (fun _ => false) (fun d f => Some (false, pre_bit (d_main d), f))
    (fun a w => match w with
                | O => (true, snd (fst a), snd a)
                | 1%nat => (fst (fst a), snd (fst a), true)
                | _ => a
                end)
    (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst (fst a)) []))
    [(mkKey false [], [((false, false), Post 0%nat (fun _ => []));
                       ((false, true), Post 0%nat (fun _ => []));
                       ((true, false), Post 0%nat (fun _ => []));
                       ((true, true), Post 0%nat (fun _ => []))]);
     (mkKey true [], [((false, true), Ends 0 true None 1%nat);
                      ((false, false), Ends 1 false (Some (mkErr [1] [] None)) 1%nat);
                      ((true, true), Ends 0 true None 2%nat);
                      ((true, false), Ends 0 true None 2%nat)])]
    (fun _ _ => true) Bool.eqb
    (fun g a _ => Some (Bool.eqb (fst g) (snd a) && Bool.eqb (snd g) (snd (fst a))))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => (if fst (fst a) then sc_pc c = 2%nat /\ sc_bit c = snd (fst a)
                 else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd (fst a)) /\
                io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c u => io_fs (sc_io c) = files_lo (fst g) /\
                  (if sg_kind u then sc_bit c else pre_bit (io_stdin (sc_io c))) = snd g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 2%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart (Rh out_rc) c /\ PageEnd (Rh out_rc) c')
    (fun d _ c => BodyStart Lsplit (Rh out_rc) d c)
    (fun d => mkInst (e_rev (Eh out_rc)) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma k0rc_obligations : Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) K0rc.
Proof.
  constructor.
  - exact (h_fuel out_rc).
  - exact (h_ai7 out_rc).
  - exact (h_lev out_rc).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf. subst pc.
      destruct ph; [destruct Hpb as [Hpb _]; discriminate Hpb|]. destruct Hpb as [_ Hb].
      assert (Hr : r = Post 0%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 [|e3 [|e4 pre]]]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 2 (pre_bit (io_stdin x)) l co x). split; [|split; [apply h_hist|split]].
      * apply until_one; [split; [apply h_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [split; [reflexivity|exact Hb]|exact Hf].
    + intros B u c a r Hsk _ [Hpb Hf] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [[ph b] h]. cbn in Hocc, Hpb, Hf, Hgm.
      rewrite <- Hsk in Hgm. subst pc.
      destruct ph; [|destruct Hpb as [Hpb _]; discriminate Hpb]. destruct Hpb as [_ Hb].
      subst bit. destruct Hgm as [Hgf Hgb]. rewrite Hf in Hgf. apply files_lo_inj in Hgf.
      destruct pre as [|e1 [|e2 [|e3 [|e4 pre]]]]; cbn in Hcs.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 1 false [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * inversion Hcs; subst. cbn in Hf |- *.
        exists (hst 0 true [aux1] x). split; [|auto].
        apply hb_now; [exact I|]. cbn. unfold out_rc. rewrite Hf. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros [g1 g2] [[ph b] h] [sk args] bb B Hge [pc bit l co x] [Hpb Hf] _ [_ Hocc].
    injection Hge as <-. cbn in Hpb, Hf, Hocc |- *. rewrite Hf.
    assert (Hk : (if sk then bit else pre_bit (io_stdin x)) = b).
    { destruct ph, sk; destruct Hpb as [Hpc Hb]; subst pc; try discriminate Hocc; exact Hb. }
    rewrite Hk. split.
    + intros [H1 H2]. apply files_lo_inj in H1. subst. rewrite !Bool.eqb_reflx. reflexivity.
    + intros H. apply andb_prop in H. destruct H as [H1 H2].
      apply Bool.eqb_prop in H1. apply Bool.eqb_prop in H2. subst. split; reflexivity.
  - intros B [[ph b] h] c [Hpc _] _. cbn. split; [reflexivity|].
    destruct ph; [exact (proj1 Hpc)|exact (proj1 Hpc)].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (h_a0_until out_rc d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply h_hist|]. cbn. split; [split; reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0rc_design : DesignRequirements13 Wtoy Lsplit (Rh out_rc) K0rc.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0rc_pinned : Pinned Wtoy Lsplit (Rh out_rc) K0rc.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (h_kparse out_rc d cfg B fs c Hp H). Qed.

Lemma k0rc_decides : decide_doc Lsplit (Rh out_rc) K0rc d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* The twins at d0's page builder entry grade alike on the pass they are on, and the
   protocol's own outcome on d0 is VCompiles with no cause. *)
Theorem rc_twins_grade_alike :
  GradedIn (Eh out_rc) Oh Wtoy (Rh out_rc) d0 (RLoop 0) q0 VCompiles None /\
  GradedIn (Eh out_rc) Oh Wtoy (Rh out_rc) d0 (RLoop 0) q0' VCompiles None /\
  Protocol (Eh out_rc) Oh Wtoy d0 VCompiles None.
Proof.
  assert (Hc : LoopAfter (Pass (Eh out_rc) Oh Wtoy d0) 0
                 (PO 0 true None [aux1]) VCompiles None).
  { change VCompiles with (verdict_of 0 true).
    eapply la_confirm with (s'' := [aux1]). exact (h_pass out_rc d0 [aux1]). }
  split; [|split].
  - exists 0, (hst 0 true [aux1] x0). split; [apply hb_now; [exact I|reflexivity]|].
    exact Hc.
  - exists 1, (hst 1 false [aux1] x0). split; [apply hb_now; [exact I|reflexivity]|].
    apply la_retry; [discriminate|unfold max_passes; lia|].
    change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := [aux1]) (s'' := [aux1]) (pdf := true) (err := None);
      exact (h_pass out_rc d0 [aux1]).
  - unfold Protocol. change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (s' := [aux1]) (s'' := [aux1]) (pdf := true) (err := None);
      [exact (h_pass out_rc d0 [])|exact (h_pass out_rc d0 [aux1])].
Qed.

(* VERSION 13 (c): Rc.v's shape under pdfTeX_L, with the canonical pair. Krc (two exact
   alternatives at the first pass, the bit never read) is a treatment that decides d0, outside
   version 12's class (rc_treatment); PASS holds on [d0] (rc_pass); d0 has no DecisionSplit13 and
   is a KILL under no pair (rc_no_kill). THE WEAKENINGS: under version 12's class (no set of
   alternatives, as a premise) every treatment is Outside on d0, since two pdfTeX_L runs of the
   first pass differ in whether rc is 0 (rc_v12_outside; Proofs.v, outside_if_first_rc_differs13),
   so the PASS is lost; with version 12's KILL form too (no split conjunct), the KILL holds with
   K0rc (rc_kill12). rc_summary collects it. *)
Lemma krc_after_body : DecAfterBody13 Wtoy Lsplit (Rh out_rc) Krc.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (h_after_gen out_rc _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Theorem rc_treatment : forall lg,
  Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) Krc /\
  is_outside (decide_doc Lsplit (Rh out_rc) Krc d0) = false /\
  ~ (forall cfg B f alts, kpass Lsplit (Rh out_rc) Krc cfg B f <> PEndedAlt alts).
Proof.
  intros lg. pose proof (h_admissible out_rc lg) as Ha.
  split; [|split; [rewrite krc_decides; reflexivity|]].
  - split; [exact krc_obligations|]. split; [exact krc_design|]. split; [exact krc_pinned|].
    split; [|split; [|split]].
    + intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_rc) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_rc lg c c') Ht) as [(H1 & _ & _ & H4 & _) _].
      cbn. rewrite H1, H4. apply iff_refl.
    + intros B u. apply (obs_closed_of_twinD13 Wtoy Lsplit (Rh out_rc) lg _ _ _ Ha). intros c c' Ht.
      destruct (proj1 (h_twinD out_rc lg c c') Ht) as [(H1 & _) _]. cbn. rewrite H1. apply iff_refl.
    + intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
    + exact krc_after_body.
  - intros H. apply (H d0 tt false (alts_of (kpass Lsplit (Rh out_rc) Krc d0 tt false))).
    vm_compute. reflexivity.
Qed.

Theorem rc_pass : forall lg, ai0c_pass13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) [] [d0].
Proof.
  intros lg. split; [exact (h_admissible out_rc lg)|]. exists Krc.
  split; [exact (proj1 (rc_treatment lg))|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (h_reaches_body out_rc Krc)|].
  split; [intros fs _ c _; exact (h_all_halt out_rc c)|rewrite krc_decides; reflexivity].
Qed.

Theorem rc_no_kill : forall lg,
  ~ DecisionSplit13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg Inv' same_obs' d0).
Proof.
  intros lg. exact (pass_excludes_kill13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg _ _ [] [d0] d0
                      (rc_pass lg) (or_introl eq_refl)).
Qed.

Theorem rc_v12_outside : forall lg (K : Kernel Lsplit (Rh out_rc)),
  Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) K ->
  (forall cfg B f alts, kpass Lsplit (Rh out_rc) K cfg B f <> PEndedAlt alts) ->
  is_outside (decide_doc Lsplit (Rh out_rc) K d0) = true.
Proof.
  intros lg K HT Hx.
  apply (outside_if_first_rc_differs13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg _ _ K d0
           (h_admissible out_rc lg) HT Hx _ _ _ _ _ _ _ _
           (h_lpass_bit out_rc lg _ true) (h_lpass_bit out_rc lg _ false)).
  cbn. discriminate.
Qed.

Theorem rc_kill12 : forall lg,
  ObsAdmissible13 Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) /\
  (exists K0 : Kernel Lsplit (Rh out_rc),
     Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) K0 /\
     DesignRequirements13 Wtoy Lsplit (Rh out_rc) K0 /\ Pinned Wtoy Lsplit (Rh out_rc) K0 /\
     is_outside (decide_doc Lsplit (Rh out_rc) K0 d0) = false) /\
  (forall K : Kernel Lsplit (Rh out_rc),
     Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) K ->
     (forall cfg B f alts, kpass Lsplit (Rh out_rc) K cfg B f <> PEndedAlt alts) ->
     is_outside (decide_doc Lsplit (Rh out_rc) K d0) = true).
Proof.
  intros lg. split; [exact (h_admissible out_rc lg)|]. split; [|exact (rc_v12_outside lg)].
  exists K0rc. split; [exact k0rc_obligations|]. split; [exact k0rc_design|].
  split; [exact k0rc_pinned|]. rewrite k0rc_decides. reflexivity.
Qed.

(* All of it, at either legality: the KILL under both weakenings; no DecisionSplit13; no KILL
   under any pair; PASS on [d0]. *)
Theorem rc_summary : forall lg,
  (ObsAdmissible13 Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) /\
   (exists K0 : Kernel Lsplit (Rh out_rc),
      Obligations (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) K0 /\
      DesignRequirements13 Wtoy Lsplit (Rh out_rc) K0 /\ Pinned Wtoy Lsplit (Rh out_rc) K0 /\
      is_outside (decide_doc Lsplit (Rh out_rc) K0 d0) = false) /\
   (forall K : Kernel Lsplit (Rh out_rc),
      Treatment13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) K ->
      (forall cfg B f alts, kpass Lsplit (Rh out_rc) K cfg B f <> PEndedAlt alts) ->
      is_outside (decide_doc Lsplit (Rh out_rc) K d0) = true)) /\
  ~ DecisionSplit13 (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg d0 /\
  (forall Inv' same_obs', ~ ai0c_kill13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg Inv' same_obs' d0) /\
  ai0c_pass13_stmt (Eh out_rc) Oh Wtoy Lsplit (Rh out_rc) lg (LReached13 Wtoy Lsplit (Rh out_rc) lg) (clos_refl_sym_trans SC (twinD13 Lsplit (Rh out_rc) lg)) [] [d0].
Proof.
  intros lg. split; [exact (rc_kill12 lg)|]. split; [exact (proj1 (rc_no_kill lg))|].
  split; [exact (proj2 (rc_no_kill lg))|exact (rc_pass lg)].
Qed.

(* ======================================================================= I. a kept item layout changes *)

(* Version 12 (review 11, R11F-2, R11X-1): twin never separates what same_obs must keep, in Coq.
   ObsAdmissible13 ranges over every reached configuration of EVERY document, and adm13_keeps
   forces same_obs, and with it every twin pair adm13_obs_lower relates, to agree on the kept
   items (\catcode, \endlinechar, the shapes, hist_ok, pb). Under version 11's bounds, over
   every twin, one reached configuration with a twin of another \catcode therefore refutes
   ObsAdmissible13 for every (Inv, same_obs), and with it PASS and KILL for every battery and
   document (cat_conflict11, cat_conflict11_no_pass_no_kill: review 11's CatConflict.v,
   ported, with one configuration reached where review 11 asked two: adm13_inv_lower puts the
   twin in Inv). Review 11's cq0/cq1 (\ifdim\pagetotal>40pt \catcode64=11 \fi in an output
   routine) and an output routine setting a \catcode by page parity are such documents, so
   it is not a question of measurement (R11X-1). Since version 12 the bounds use twinK, and
   the premise is unsatisfiable (Proofs.v, cat_conflict_unsat; keeps_admissible: wherever
   Inv meets its own bounds, an admissible same_obs exists).
   The toy of cq0's shape (the meaning check, NOTE.md §6): §G's run and twin (pstep,
   pg_twin), with a store that holds, after the page builder's run (pc 4), the \catcode64 the
   output routine assigned from the layout (11 on one layout, 12 on the other), which Lq's
   l_cat reads.
   - Under version 11's bounds no pair is admissible: the reached pc-4 configuration has a pg_twin
     with the other \catcode (cq_no_admissible11), so neither PASS nor KILL holds on any
     document (cq_no_pass_no_kill11).
   - Under version 12's, configurations after the change have no twin the bounds use that
     differs in it (cq_no_twin_after), and the build_page entry before it still has one
     (cq_twin_before): ObsAdmissible13 holds (cq_admissible), PageSplit holds at that entry
     (cq_page_split) and the KILL follows (cq_kill), with K0q, §G's K0p over this toy. Version
     12 said abstraction was forced at the last aligned point before the change; review 12
     refuted that where no page builder entry comes first (R12C-1 = R12W-1, §J). Since version
     13 the decision return is a forced fold, and the change is downstream of it. *)

(* Version 11's bounds, over every twin, written out: the weakening. *)
Definition ObsAdmissible11 (W : World) (L : Layout) (R : Resumable) (Inv : conf R -> Prop)
    (same_obs : conf R -> conf R -> Prop) : Prop :=
  (forall d fs, Inv (start R (pass_io W d fs))) /\
  (forall c c1, Inv c -> step R c = SNext c1 -> Inv c1) /\
  (forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1) /\
  (forall c c', Reached W R c -> twin13 R LegalAll c c' -> Inv c') /\
  (forall c, Inv c -> exists c0 c1, Reached W R c0 /\ (c1 = c0 \/ twin13 R LegalAll c0 c1) /\ Reach R c1 c) /\
  (forall c, same_obs c c) /\ (forall c c', same_obs c c' -> same_obs c' c) /\
  (forall c1 c2 c3, same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3) /\
  (forall c c', Inv c -> Inv c' -> twin13 R LegalAll c c' -> same_obs c c') /\
  (forall c c', Inv c -> Inv c' -> same_obs c c' -> clos_refl_sym_trans (conf R) (twin13 R LegalAll) c c') /\
  (forall c c', same_obs c c' -> Keeps L R c c').

(* PASS and KILL with version 11's bounds; the rest of each is version 12's. *)
Definition ai0c_pass_stmt11 (E : Engine) (O : Observation) (W : World) (L : Layout)
    (R : Resumable) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop)
    (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible11 W L R Inv same_obs /\
  exists K : Kernel L R,
    Treatment12 E O W L R Inv same_obs K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody W L R K d /\ TwinsHalt W L R Inv same_obs K d /\
                     is_outside (decide_doc L R K d) = false) members.

Definition ai0c_kill_stmt11 (E : Engine) (O : Observation) (W : World) (L : Layout)
    (R : Resumable) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (d : Doc)
    : Prop :=
  ObsAdmissible11 W L R Inv same_obs /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (forall K : Kernel L R, Treatment12 E O W L R Inv same_obs K -> is_outside (decide_doc L R K d) = true).

Section Conflict.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable).

Lemma inv11_reached : forall Inv same_obs, ObsAdmissible11 W L R Inv same_obs ->
  forall c, Reached W R c -> Inv c.
Proof.
  intros Inv so (H1 & H2 & _) c [d [fs Hr]]. pose proof (H1 d fs) as Hi. revert Hi.
  induction Hr as [c|c c1 c' Hs _ IH]; intros Hi; [exact Hi|]. exact (IH (H2 c c1 Hi Hs)).
Qed.

(* Review 11's CatConflict.v, under version 11's bounds. *)
Theorem cat_conflict11 : forall c c' b, Reached W R c -> twin13 R LegalAll c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b ->
  forall Inv same_obs, ~ ObsAdmissible11 W L R Inv same_obs.
Proof.
  intros c c' b Hr Ht Hne Inv so Ha.
  pose proof (inv11_reached Inv so Ha c Hr) as Hi.
  destruct Ha as (_ & _ & _ & H4 & _ & _ & _ & _ & H9 & _ & H11).
  destruct (H11 c c' (H9 c c' Hi (H4 c c' Hr Ht) Ht)) as (_ & _ & _ & _ & _ & Hcat & _).
  exact (Hne (Hcat b)).
Qed.

Theorem cat_conflict11_no_pass_no_kill : forall c c' b, Reached W R c -> twin13 R LegalAll c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b ->
  forall Inv same_obs,
    (forall battery members, ~ ai0c_pass_stmt11 E O W L R Inv same_obs battery members) /\
    (forall d, ~ ai0c_kill_stmt11 E O W L R Inv same_obs d).
Proof.
  intros c c' b Hr Ht Hne Inv so. split.
  - intros battery members [Ha _]. exact (cat_conflict11 c c' b Hr Ht Hne Inv so Ha).
  - intros d [Ha _]. exact (cat_conflict11 c c' b Hr Ht Hne Inv so Ha).
Qed.

(* Version 13: on twinD13 the same premise is unsatisfiable (Proofs.v, catD_conflict_unsat13). *)
Theorem cat_conflictD_unsat : forall lg c c' b, twinD13 L R lg c c' ->
  l_cat L (store R c) b <> l_cat L (store R c') b -> False.
Proof. intros lg c c' b Ht Hne. exact (catD_conflict_unsat13 L R lg c c' b Ht Hne). Qed.
End Conflict.

(* The cq0-shaped toy. The store holds the bit at pc 4 (the page builder has returned and
   the output routine has assigned \catcode64 from the layout): fsp is 14 there on one
   layout and 4 on the other, and everywhere else the program point, as in §G. *)
Definition cq_store (c : SC) : state :=
  mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
       (Z.of_nat (sc_pc c) + (if Nat.eqb (sc_pc c) 4 && sc_bit c then 10 else 0)) (sc_io c).

Definition Rq : Resumable :=
  mkRes SC cq_store (fun x => mkSC 0 false 0 0 x) pstep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun c => match sc_pc c with
                  | 2%nat => Some (EvPush (LvToks tt_parameter 0 []) 2)
                  | 4%nat => Some (EvPop (LvToks tt_parameter 0 []) 2)
                  | _ => None
                  end)
        (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DPage | _ => None end)
        (fun _ c o => match o with DRet c' => pg_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

(* \catcode64 is 11 where the output routine set it (fsp 14), 12 elsewhere; every other
   reader is Lp's. *)
Definition Lq : Layout :=
  mkLayout (fun st => if (fsp st =? 2) || (fsp st =? 3)
                      then Some [LvToks tt_parameter 0 []; LvFile 0 (hp st) (fp st) 0; LvTerminal]
                      else Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => Some [])
           (fun st b => if (b =? 64) && (fsp st =? 14) then Some 11 else Some 12)
           (fun _ => None) (fun _ => Some 0) [].

Lemma q_halts_from_start : forall x, HaltsBefore Rq (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x.
  do 4 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma q_ai7 : ai7_agrees_stmt Esplit Rq.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply q_halts_from_start.
    + intros H.
      destruct (halts_functional Rq _ _ _ _ _ _ _ _ _ H (q_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (q_halts_from_start x) _ _ H).
Qed.

Lemma q_height : forall c c1, step Rq c = SNext c1 -> HeightStep Lq Rq c c1.
Proof.
  intros [[|[|[|[|pc]]]] [|] l co x] c1 Hs; cbn in Hs; try discriminate; injection Hs as <-;
    (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; auto).
Qed.

Lemma q_lev : lev_coherent_stmt Lq Rq.
Proof. intros x c c1 _ Hs. exact (q_height c c1 Hs). Qed.

Lemma q_start_not_body : forall d x, ~ BodyStart Lq Rq d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

(* The first step reaches the body start, a dispatch point at the literal's end. *)
Lemma q_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rq (start Rq (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lq Rq d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma q_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rq (BodyStart Lq Rq d) (fun _ => True) (start Rq (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (q_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma q_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lq Rq d c') ->
  Until Rq P (fun _ => True) (start Rq (pass_io Wtoy d fs)) c ->
  Until Rq P (fun y => ~ BodyStart Lq Rq d y) (start Rq (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (q_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply q_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

(* The kernel of the KILL: it reads the bit at the page builder's entry. *)
Definition K0q : Kernel Lq Rq :=
  mkKernel Lq Rq (bool * bool) unit bool bool bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (false, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None true); (false, Ends 1 true None true)])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => if fst a then 2%nat else 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => if fst a then sc_pc c = 3%nat /\ sc_bit c = snd a
                else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => if sg_kind u then sc_bit c = g else pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 3%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart Rq c /\ PageEnd Rq c')
    (fun d _ c => BodyStart Lq Rq d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma q_hist : forall c, hist_ok Lq Rq c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma k0q_obligations : Obligations Esplit Osplit Wtoy Lq Rq K0q.
Proof.
  constructor.
  - exact split_fuel.
  - exact q_ai7.
  - exact q_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + (* the body's segment: the run reaches the entry, where the bit is the preamble's *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [discriminate|].
      assert (Hr : r = Post true (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply q_hist|split]].
      * eapply until_more; [split; [apply q_hist|intros g' pk en []]|reflexivity| |].
        -- intros [[Hp _]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate.
        -- apply until_one; [split; [apply q_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hb].
    + (* the entry's segment: the run halts with the bit's code *)
      intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk, Hgm. rewrite <- Hsk in Hocc, Hgm.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg, Hgm. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [|discriminate]. subst b.
      assert (Hend : ~ SegEnd Lq Rq K0q [] B u (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[[d [[] _]]|[[k Hk]|[k Hk]]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn.
        exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] u bb B Hge [pc bit l co x] Hg _ [_ Hocc]. injection Hge as <-. cbn in *.
    destruct (sg_kind u); subst pc; destruct ph; destruct Hg as [Hpc Hb]; try discriminate;
      (destruct g, b; cbn; split; intros H; congruence).
  - intros B [ph b] c Hg _. cbn. split; [reflexivity|]. destruct ph; exact (proj1 Hg).
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c Hg. destruct c as [pc bit l co x]. cbn in Hg.
    destruct ph; destruct Hg as [Hpc _]; subst pc; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (q_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply q_hist|]. cbn. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0q_design : DesignRequirements13 Wtoy Lq Rq K0q.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0q_pinned : Pinned Wtoy Lq Rq K0q.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (q_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0q_decides : decide_doc Lq Rq K0q d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* d0's page builder entry, its twin with the other layout, and the configurations after the
   output routine's \catcode assignment. *)
Definition q3 : SC := mkSC 3 true 1 17 x0.
Definition q3b : SC := mkSC 3 false 1 17 x0.
Definition q4 : SC := mkSC 4 true 1 17 x0.
Definition q4b : SC := mkSC 4 false 1 17 x0.

Lemma q_reach_q4 : Reach Rq (start Rq x0) q4.
Proof. do 4 (eapply reach_step; [reflexivity|]). constructor. Qed.

Lemma q4_reached : Reached Wtoy Rq q4.
Proof. exists d0, (io_fs (w_doc_io Wtoy d0)). exact q_reach_q4. Qed.

(* Under version 11's bounds: q4 is reached, q4b is its pg_twin, and their \catcode64
   differ, so no (Inv, same_obs) is admissible, and neither PASS nor KILL holds on any
   document. *)
Theorem cq_no_admissible11 : twin13 Rq LegalAll q4 q4b /\
  l_cat Lq (store Rq q4) 64 <> l_cat Lq (store Rq q4b) 64 /\
  forall Inv same_obs, ~ ObsAdmissible11 Wtoy Lq Rq Inv same_obs.
Proof.
  assert (Ht : twin13 Rq LegalAll q4 q4b) by (repeat split; cbn; lia).
  assert (Hne : l_cat Lq (store Rq q4) 64 <> l_cat Lq (store Rq q4b) 64) by discriminate.
  split; [exact Ht|]. split; [exact Hne|].
  exact (cat_conflict11 Wtoy Lq Rq q4 q4b 64 q4_reached Ht Hne).
Qed.

Theorem cq_no_pass_no_kill11 : forall Inv same_obs,
  (forall battery members, ~ ai0c_pass_stmt11 Esplit Osplit Wtoy Lq Rq Inv same_obs battery members) /\
  (forall d, ~ ai0c_kill_stmt11 Esplit Osplit Wtoy Lq Rq Inv same_obs d).
Proof.
  destruct cq_no_admissible11 as [Ht [Hne _]].
  exact (cat_conflict11_no_pass_no_kill Esplit Osplit Wtoy Lq Rq q4 q4b 64 q4_reached Ht Hne).
Qed.

(* VERSION 13: cq0's shape under pdfTeX_L. The decision return (dret DPage) is the page builder
   entry at pc 3, where layout sets the bit; the \catcode64 the output routine assigns from it is
   in the store from pc 4 on. twinD13 is pg_twin at pc 3 and nowhere else, so after the change no
   configuration has a twinD13 at all (cq_no_twin_after; under twin itself q4b is q4's twin, with
   the other \catcode, which is what version 11's bounds tripped on), before it the entry has
   one (cq_twin_before), the canonical pair is admissible (cq_admissible; version 12 needed the
   keeps clause for it, and Keeps is now part of twinD13: Proofs.v, catD_conflict_unsat13), and the
   graded outcome depends on the decision there (cq_page_split), so the KILL fires with K0q and
   no PASS lists d0 (cq_kill). No abstraction point "before the change" is needed: the decision
   return is a forced fold (SegEnd's DecRet), and the change is downstream of it. *)
Lemma q_twinD : forall lg c c', twinD13 Lq Rq lg c c' <-> pg_twin c c' /\ sc_pc c = 3%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|[|pc]]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DPage. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply q_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem cq_admissible : forall lg, ObsAdmissible13 Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (q_height c c1 Hs). Qed.

Theorem cq_no_twin_after : forall lg c', ~ twinD13 Lq Rq lg q4 c'.
Proof. intros lg c' Ht. destruct (proj1 (q_twinD lg _ _) Ht) as [_ H]. discriminate. Qed.

Theorem cq_twin_before : forall lg, twinD13 Lq Rq lg q3 q3b /\ q3b <> q3 /\ LReached13 Wtoy Lq Rq lg q3b.
Proof.
  intros lg. assert (Ht : twinD13 Lq Rq lg q3 q3b) by (apply q_twinD; split; [repeat split; cbn; lia|reflexivity]).
  split; [exact Ht|]. split; [discriminate|].
  exists d0, (io_fs (w_doc_io Wtoy d0)). eapply rt_trans; [|apply rt_step; right; exact Ht].
  apply reach_lreach13. do 3 (eapply reach_step; [reflexivity|]). constructor.
Qed.

Theorem cq_page_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lq Rq lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Lq Rq lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lq Rq lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lq Rq lg q_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lq Rq lg (start Rq (pass_io Wtoy d0 [])) q3)
    by (apply reach_lreach13; do 3 (eapply reach_step; [reflexivity|]); constructor).
  destruct (cq_twin_before lg) as [Ht _].
  assert (G1 : GradedIn Esplit Osplit Wtoy Rq d0 RConfirm q3 VCompiles None).
  { exists 0, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  assert (G2 : GradedIn Esplit Osplit Wtoy Rq d0 RConfirm q3b (VFails 1 true) None).
  { exists 1, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  split.
  - exists RConfirm, [], q3, q3b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], q3, q3b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

Theorem cq_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)) d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)) d0 /\
  (forall battery members, In d0 members ->
     ~ ai0c_pass13_stmt Esplit Osplit Wtoy Lq Rq lg (LReached13 Wtoy Lq Rq lg) (clos_refl_sym_trans SC (twinD13 Lq Rq lg)) battery members).
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Lq Rq, Obligations Esplit Osplit Wtoy Lq Rq K0 /\
             DesignRequirements13 Wtoy Lq Rq K0 /\ Pinned Wtoy Lq Rq K0 /\
             is_outside (decide_doc Lq Rq K0 d0) = false).
  { exists K0q. split; [exact k0q_obligations|]. split; [exact k0q_design|].
    split; [exact k0q_pinned|]. rewrite k0q_decides. reflexivity. }
  split; [|split].
  - apply kill_iff_decision_split13. split; [exact (cq_admissible lg)|].
    split; [exact HK|exact (proj1 (cq_page_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (cq_admissible lg)|].
    split; [exact HK|exact (proj2 (cq_page_split lg))].
  - intros battery members Hin.
    exact (no_pass_of_split13 Esplit Osplit Wtoy Lq Rq lg _ _ battery members d0 Hin
             (proj1 (cq_page_split lg))).
Qed.

(* ======================================================================= J. a decision before the next entry *)

(* Version 13, part 2b (review 12, R12C-1 = R12W-1; brief §2): a LAYOUT DECISION made in internal
   vertical mode and copied, or turned into a kept item, before the next page builder entry.
   Version 12 forced a fold only at page builder entries, so there was no fold between the
   decision and the copy, and a treatment could read the layout exactly. Review 12 measured the
   shape twice in pdfTeX [M: review 12; re-run with this pdflatex, -interaction=nonstopmode
   -halt-on-error, the same results, ~/.cache/lp-ai0c/v13/p2b/tex/]: closure's cp0/cp1
   (~/.cache/lp-ai0c/review12/closure/tex/cp0, cp1: \looseness=0 against 1 inside
   \setbox0\vbox{..\par \global\count9=\prevgraf}, then \ifnum\count9>4 \errmessage: prevgraf 4,
   rc 0, against prevgraf 5, rc 1) and twinmeaning's ka0/ka1 (twinmeaning/tex/: the paragraph runs
   into $$\halign{..}\global\catcode64=\ifnum\prevgraf>3 11 \else 12 \fi$$, a kept item, with no
   build_page in between); review 12's EscapeK.v proved version 12's PASS on the toy below
   (twinmeaning/coq/EscapeK.v, ported here). The toy: the start (pc 0), the body start (pc 1), the
   push of a parameter level where LAYOUT sets the bit (pc 2, the decision's return: a line_break
   in a \vbox), build_page's entry (pc 3), the pop (pc 4), and a halt with the bit's code. From
   pc 3 on the store COPIES the bit (fsp + 10, cp0's \count9) and the kept \catcode64 shows it
   (ka0's assignment), both before any fold version 12 forced. Twins (e_twin): the same program
   point, position and io, the bit free from pc 2 on; twinD13 is e_twin AT the decision return,
   pc 2, where nothing kept differs yet (e_twinD).
   - VERSION 13: the canonical pair is admissible (e_admissible); d0's graded outcome depends on
     the decision (e_split: e2 grades VCompiles, its twinD13 e2b VFails 1 true, on the confirming
     pass), so the KILL fires at both strengths with K0e, a pinned kernel that folds at pc 2
     (e_kill), and no PASS lists d0 (e_no_pass). Review 12's treatment Ke, which reads the bit at
     the entry, no longer meets the Obligations: its first summary's Post must stop at the first
     SegEnd, the decision return pc 2, where its γ does not hold (ke_not_sound).
   - THE WEAKENING, version 12's fold points (DecRet out of SegEnd, and no dr13_dec; SegEndW to
     ai0c_killW_stmt below, everything else version 13's): Ke meets the weakened Treatment13 and
     decides d0, so PASS holds on [d0] (e_pass_W) and the KILL is refuted (e_no_kill_W), while
     pass_meaning13 is FALSE for it: a pdfTeX_L run of d0's protocol fails where Ke says KReady
     (e_meaning_fails_W). So SegEnd's DecRet is what makes the meaning theorem true here.
   - THE OTHER WEAKENING, γ's closure dropped: K0e meets everything in the Treatment13 but
     ObsClosed13 (Obligations, DesignRequirements13 with dr13_dec, Pinned, DecAfterBody13) and decides d0
     by reading the decided bit at pc 2, and pass_meaning13 is false for it too
     (e_meaning_needs_closed). With §D's reloc_meaning, where every alternative agrees and the
     theorem applies, this is the pass meaning sentinel and its two weakenings.
   - Under version 11's bounds nothing is admissible (e_v11): the reached entry and its e_twin
     with the other bit differ in the kept \catcode. *)
Definition estep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | 3%nat => SNext (mkSC 4 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
  | _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

Definition e_twin (c c' : SC) : Prop :=
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c' /\
  ((sc_pc c < 2)%nat -> sc_bit c = sc_bit c').

(* fsp: the program point, plus 10 at pc 3 and 4 where the bit is set (the copy). *)
Definition e_store (c : SC) : state :=
  mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
       (Z.of_nat (sc_pc c) +
        (if (Nat.eqb (sc_pc c) 3 || Nat.eqb (sc_pc c) 4) && sc_bit c then 10 else 0)) (sc_io c).

Definition Re : Resumable :=
  mkRes SC e_store (fun x => mkSC 0 false 0 0 x) estep
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun c => match sc_pc c with
                  | 2%nat => Some (EvPush (LvToks tt_parameter 0 []) 2)
                  | 4%nat => Some (EvPop (LvToks tt_parameter 0 []) 2)
                  | _ => None
                  end)
        (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => e_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

(* the parameter level is on the stack at pc 2 and 3; \catcode64 is 11 where the bit is set
   from the entry on (fsp 13, 14) *)
Definition Le : Layout :=
  mkLayout (fun st => if (fsp st =? 2) || (fsp st =? 3) || (fsp st =? 13)
                      then Some [LvToks tt_parameter 0 []; LvFile 0 (hp st) (fp st) 0; LvTerminal]
                      else Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => Some [])
           (fun st b => if (b =? 64) && ((fsp st =? 13) || (fsp st =? 14)) then Some 11 else Some 12)
           (fun _ => None) (fun _ => Some 0) [].

Lemma e_halts_from_start : forall x, HaltsBefore Re (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x.
  do 4 (eapply hb_more; [exact I|reflexivity|intros []|]).
  apply hb_now; [exact I|reflexivity].
Qed.

Lemma e_ai7 : ai7_agrees_stmt Esplit Re.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply e_halts_from_start.
    + intros H.
      destruct (halts_functional Re _ _ _ _ _ _ _ _ _ H (e_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (e_halts_from_start x) _ _ H).
Qed.

Lemma e_height : forall c c1, step Re c = SNext c1 -> HeightStep Le Re c c1.
Proof.
  intros [[|[|[|[|pc]]]] [|] l co x] c1 Hs; cbn in Hs; try discriminate; injection Hs as <-;
    (do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; cbn; auto).
Qed.

Lemma e_lev : lev_coherent_stmt Le Re.
Proof. intros x c c1 _ Hs. exact (e_height c c1 Hs). Qed.

Lemma e_hist : forall c, hist_ok Le Re c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma e_start_not_body : forall d x, ~ BodyStart Le Re d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma e_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Re (start Re (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Le Re d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma e_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Re (BodyStart Le Re d) (fun _ => True) (start Re (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (e_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma e_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Le Re d c') ->
  Until Re P (fun _ => True) (start Re (pass_io Wtoy d fs)) c ->
  Until Re P (fun y => ~ BodyStart Le Re d y) (start Re (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (e_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [apply e_start_not_body|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Lemma e_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Le Re d c') ->
  Until Re P (fun _ => True) (start Re (pass_io Wtoy d fs)) c ->
  Until Re P (fun y => ~ DecRet Re y) (start Re (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. destruct (e_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb].
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Lemma e_all_halt : forall c, Halts Re c.
Proof.
  intros [[|[|[|[|pc]]]] b l co x]; eexists; eexists.
  - do 4 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - do 3 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - do 1 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - apply hb_now; [exact I|reflexivity].
Qed.

(* twinD13: e_twin at the decision return pc 2, where nothing kept differs. *)
Lemma e_twinD : forall lg c c', twinD13 Le Re lg c c' <-> e_twin c c' /\ sc_pc c = 2%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|[|pc]]]; try discriminate; reflexivity.
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply e_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem e_admissible : forall lg,
  ObsAdmissible13 Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (e_height c c1 Hs). Qed.

(* d0's decision return on its confirming pass and its twinD13, the other layout. *)
Definition e2 : SC := mkSC 2 true 1 17 x0.
Definition e2b : SC := mkSC 2 false 1 17 x0.

Lemma e2_graded : GradedIn Esplit Osplit Wtoy Re d0 RConfirm e2 VCompiles None /\
                  GradedIn Esplit Osplit Wtoy Re d0 RConfirm e2b (VFails 1 true) None.
Proof.
  split.
  - exists 0, (halt_st x0). split; [|split; reflexivity].
    do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
  - exists 1, (halt_st x0). split; [|split; reflexivity].
    do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
Qed.

Theorem e_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Le Re lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Le Re lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Le Re lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Le Re lg e_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Le Re lg (start Re (pass_io Wtoy d0 [])) e2)
    by (apply reach_lreach13; do 2 (eapply reach_step; [reflexivity|]); constructor).
  assert (Ht : twinD13 Le Re lg e2 e2b) by (apply e_twinD; split; [repeat split; cbn; lia|reflexivity]).
  destruct e2_graded as [G1 G2]. split.
  - exists RConfirm, [], e2, e2b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], e2, e2b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

(* ---- K0e: a pinned kernel for the KILL. It folds at the decision return (pc 2) and at the
   entry (pc 3), reading the bit there, and ends at pc 3 with the bit's code; phase n is at
   pc n+1. *)
Definition K0e : Kernel Le Re :=
  mkKernel Le Re (nat * bool) unit nat nat bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (0%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 0%nat [], [(true, Post 1%nat (fun _ => [])); (false, Post 1%nat (fun _ => []))]);
     (mkKey 1%nat [], [(true, Post 2%nat (fun _ => [])); (false, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(true, Ends 0 true None 2%nat); (false, Ends 1 true None 2%nat)])]
    (fun _ _ => true) Nat.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => match fst a with O => 1%nat | _ => 2%nat end) (fun _ => []) (fun _ => None)
    (fun _ => []) 10%nat
    (fun a c => sc_pc c = S (fst a) /\ (fst a <= 2)%nat /\
                match fst a with O => pre_bit (io_stdin (sc_io c)) = snd a | _ => sc_bit c = snd a end)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => match sg_kind u with O => pre_bit (io_stdin (sc_io c)) = g | _ => sc_bit c = g end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = S (sg_kind u) /\ (sg_kind u <= 2)%nat)
    (fun _ _ c c' => PageStart Re c /\ PageEnd Re c')
    (fun d _ c => BodyStart Le Re d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma k0e_obligations : Obligations Esplit Osplit Wtoy Le Re K0e.
Proof.
  constructor.
  - exact split_fuel.
  - exact e_ai7.
  - exact e_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B [k args] [pc bit l co x] [ph b] r Hsk _ (Hpc & Hle & Hb) _ (Hargs & Hpc' & Hk)
             [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hle, Hb, Hargs, Hpc', Hk, Hgm; subst k;
      rewrite Hpc in Hpc'; injection Hpc' as ->; subst pc.
    + (* phase 0, at pc 1: to the decision return *)
      assert (Hr : r = Post 1%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _. exists (mkSC 2 (pre_bit (io_stdin x)) l co x).
      split; [|split; [apply e_hist|split]].
      * apply until_one; [split; [apply e_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
    + (* phase 1, at pc 2: to the entry *)
      assert (Hr : r = Post 2%nat (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _. exists (mkSC 3 bit l co x).
      split; [|split; [apply e_hist|split]].
      * apply until_one; [split; [apply e_hist|intros g' pk en []]|reflexivity|].
        right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [lia|exact Hb].
    + (* phase 2, at the entry: the halt, through the pop *)
      assert (Hend : ~ SegEnd Le Re K0e [] B (mkSeg 2%nat args) (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[[d [[] _]]|[[k Hk']|[k Hk']]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] [k args] bb B Hge [pc bit l co x] (Hpc & Hle & Hb) _ (_ & Hpc' & Hk).
    injection Hge as <-. cbn in *. rewrite Hpc in Hpc'. injection Hpc' as <-.
    destruct ph as [|ph]; (destruct g, b; cbn; split; intros H; congruence).
  - intros B [ph b] c (Hpc & Hle & _) _. cbn. split; [reflexivity|]. split; [exact Hpc|exact Hle].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [_ Hpe]. right; right; right; left. exists false. exact Hpe.
  - intros [ph b] c (Hpc & Hle & _). destruct c as [pc bit l co x]. cbn in Hpc, Hle. subst pc.
    destruct ph as [|[|[|ph]]]; [| | |lia]; destruct bit; eexists; split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (e_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply e_hist|]. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k0e_design : DesignRequirements13 Wtoy Le Re K0e.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ (Hargs & _) i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' Hp. split; [intros [_ H]; exact H|intros H; split; assumption].
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma k0e_pinned : Pinned Wtoy Le Re K0e.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (e_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0e_after_body : DecAfterBody13 Wtoy Le Re K0e.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (e_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma k0e_decides : decide_doc Le Re K0e d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* VERSION 13: the KILL at both strengths, and no PASS lists d0. *)
Theorem e_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) d0 /\
  ai0c_kill13_v_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) d0.
Proof.
  intros lg.
  assert (HK : exists K0 : Kernel Le Re, Obligations Esplit Osplit Wtoy Le Re K0 /\
             DesignRequirements13 Wtoy Le Re K0 /\ Pinned Wtoy Le Re K0 /\
             is_outside (decide_doc Le Re K0 d0) = false).
  { exists K0e. split; [exact k0e_obligations|]. split; [exact k0e_design|].
    split; [exact k0e_pinned|]. rewrite k0e_decides. reflexivity. }
  split.
  - apply kill_iff_decision_split13. split; [exact (e_admissible lg)|].
    split; [exact HK|exact (proj1 (e_split lg))].
  - apply kill_v_iff_decision_split13. split; [exact (e_admissible lg)|].
    split; [exact HK|exact (proj2 (e_split lg))].
Qed.

Theorem e_no_pass : forall lg Inv same_obs battery members, In d0 members ->
  ~ ai0c_pass13_stmt Esplit Osplit Wtoy Le Re lg Inv same_obs battery members.
Proof.
  intros lg Inv so battery members Hin.
  exact (no_pass_of_split13 Esplit Osplit Wtoy Le Re lg Inv so battery members d0 Hin (proj1 (e_split lg))).
Qed.

(* ---- Ke: review 12's treatment, which reads the bit at the page builder entry (K0q's term). *)
Definition Ke : Kernel Le Re :=
  mkKernel Le Re (bool * bool) unit bool bool bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (false, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]);
     (mkKey true [], [(true, Ends 0 true None true); (false, Ends 1 true None true)])]
    (fun _ _ => true) Bool.eqb (fun g a _ => Some (Bool.eqb g (snd a)))
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun a => if fst a then 2%nat else 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => if fst a then sc_pc c = 3%nat /\ sc_bit c = snd a
                else sc_pc c = 1%nat /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c u => if sg_kind u then sc_bit c = g else pre_bit (io_stdin (sc_io c)) = g)
    (fun _ u c => sg_args u = [] /\ (if sg_kind u then sc_pc c = 3%nat else sc_pc c = 1%nat))
    (fun _ _ c c' => PageStart Re c /\ PageEnd Re c')
    (fun d _ c => BodyStart Le Re d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma ke_decides : decide_doc Le Re Ke d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

(* Version 13 refuses Ke: its first summary's Post must stop at the first SegEnd after the
   body start, the decision return pc 2, where its γ (pc 3) cannot hold. *)
Theorem ke_not_sound : ~ cache_sound_stmt Osplit Le Re Ke.
Proof.
  intros H.
  assert (Hin : In (mkKey false [], [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))])
                   (k_cache Ke)) by (left; reflexivity).
  specialize (H _ _ Hin tt (mkSeg false []) (mkSC 1 false 1 17 x0) (false, true)
                (Post true (fun _ => [])) eq_refl).
  assert (Hkh : KeyHolds Le Re Ke (mkKey false []) (mkSC 1 false 1 17 x0)) by constructor.
  assert (Hg : k_gamma Ke (false, true) (mkSC 1 false 1 17 x0)) by (cbn; split; reflexivity).
  assert (Hb : AtBoundary Le Re (mkSC 1 false 1 17 x0))
    by (left; exists 0, 1, 17, 0, [], None; split; reflexivity).
  assert (Ho : k_occurs Ke tt (mkSeg false []) (mkSC 1 false 1 17 x0)) by (cbn; split; reflexivity).
  assert (Hf : FirstCase Le Re Ke (mkSC 1 false 1 17 x0) (mkSeg false [])
                 [(true, Post true (fun _ => [])); (false, Post true (fun _ => []))]
                 (Post true (fun _ => []))).
  { exists [], true, [(false, Post true (fun _ => []))]. split; [reflexivity|].
    split; [reflexivity|constructor]. }
  destruct (H Hkh Hg Hb Ho Hf (fun g lim H0 => match H0 with end) (fun g pk en H0 => match H0 with end))
    as (c' & Hu & _ & _ & Hg').
  inversion Hu as [c0 c1 _ Hs Hp | c0 c1 c2 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
  - cbn in Hg'. destruct Hg' as [Hpc _]. discriminate.
  - apply Hnp. right; right; right; left. exists DLine. reflexivity.
Qed.

(* ---- THE WEAKENING: version 12's fold points. SegEndW is SegEnd without DecRet; what reads it
   (the cache's soundness, the argument scans) and the Treatment13, PASS and KILL over it are
   written out; dr13_dec, which is about decision returns, is dropped with it. *)
Definition SegEndW (L : Layout) (R : Resumable) (K : Kernel L R) (opens : list nat) (B : kBody K)
    (u : Seg (kSK K)) (c c' : conf R) : Prop :=
  k_segend K B u c c' \/ PageStart R c' \/ (exists d, In d opens /\ HoleEnd R d c').

Definition cache_soundW_stmt (O : Observation) (L : Layout) (R : Resumable) (K : Kernel L R) : Prop :=
  forall key cs, In (key, cs) (k_cache K) ->
    forall B u c a r,
      k_sk_eqb K (key_kind key) (sg_kind u) = true ->
      KeyHolds L R K key c -> k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
      FirstCase L R K c u cs r -> SoundRes O L R K (SegEndW L R K (k_open K a) B u c) u a c r.

Definition ObligationsW (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (K : Kernel L R) : Prop :=
  fuel_monotone_stmt E /\ ai7_agrees_stmt E R /\ lev_coherent_stmt L R /\
  cache_soundW_stmt O L R K /\ key_agrees_sound_stmt L R K /\ guard_sound_stmt L R K /\
  cut_sound_stmt L R K /\ popped_exact_stmt L R K /\ segend_boundary_stmt L R K /\
  depth_sound_stmt L R K /\ cap_ok_sound_stmt L R K /\ a0_sound_stmt W L R K /\
  init_files_sound_stmt W L R K /\ parse_installed_stmt E W L R K.

Definition args_scannedW_stmt (L : Layout) (R : Resumable) (K : Kernel L R) : Prop :=
  forall B u c a, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    forall i arg, nth_error (sg_args u) i = Some arg ->
      match arg_scan arg with
      | Some n => (exists c_s, ArgScanned L R (SegEndW L R K (k_open K a) B u c) n arg c c_s) /\
                  TokScansHold L R (SegEndW L R K (k_open K a) B u c) arg c
      | None => NoTokScan L R (SegEndW L R K (k_open K a) B u c) arg c
      end.

Definition DesignRequirementsW (W : World) (L : Layout) (R : Resumable) (K : Kernel L R) : Prop :=
  av_local_stmt L R K /\ args_scannedW_stmt L R K /\ gamma_copies_stmt L R K /\
  page_segments_stmt L R K /\ world_clears_stmt W.

Definition TreatmentW (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (K : Kernel L R)
    : Prop :=
  ObligationsW E O W L R K /\ DesignRequirementsW W L R K /\ Pinned W L R K /\
  (forall a, ObsClosed13 L R lg Inv same_obs (k_gamma K a)) /\
  (forall B u, ObsClosed13 L R lg Inv same_obs (k_occurs K B u)) /\
  (forall key cs, In (key, cs) (k_cache K) -> ObsClosed13 L R lg Inv same_obs (KeyHolds L R K key)) /\
  DecAfterBody13 W L R K.

Definition ai0c_passW_stmt (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop)
    (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible13 W L R lg Inv same_obs /\
  exists K : Kernel L R,
    TreatmentW E O W L R lg Inv same_obs K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody W L R K d /\ LTwinsHalt13 W L R lg K d /\
                     is_outside (decide_doc L R K d) = false) members.

Definition ai0c_killW_stmt (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
    (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop) (d : Doc) : Prop :=
  ObsAdmissible13 W L R lg Inv same_obs /\
  (exists K0 : Kernel L R, ObligationsW E O W L R K0 /\ DesignRequirementsW W L R K0 /\
                           Pinned W L R K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplit13 E O W L R lg d /\
  (forall K : Kernel L R, TreatmentW E O W L R lg Inv same_obs K -> is_outside (decide_doc L R K d) = true).

Lemma ke_obligations_W : ObligationsW Esplit Osplit Wtoy Le Re Ke.
Proof.
  split; [exact split_fuel|]. split; [exact e_ai7|]. split; [exact e_lev|].
  split.
  { intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-.
    + intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk. rewrite <- Hsk in Hocc.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [discriminate|].
      assert (Hr : r = Post true (fun _ => [])).
      { destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
        - inversion Hcs; subst; reflexivity.
        - inversion Hcs; subst; reflexivity.
        - destruct pre; discriminate. }
      subst r. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply e_hist|split]].
      * eapply until_more; [split; [apply e_hist|intros g' pk en []]|reflexivity| |].
        -- intros [[Hp _]|[Hp|[d [[] _]]]]; discriminate.
        -- apply until_one; [split; [apply e_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hb].
    + intros B u c a r Hsk _ Hg _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
      apply Bool.eqb_prop in Hsk. cbn in Hsk, Hgm. rewrite <- Hsk in Hocc, Hgm.
      destruct c as [pc bit l co x]; destruct a as [ph b]. cbn in Hocc, Hg, Hgm. subst pc.
      destruct ph; destruct Hg as [Hpc Hb]; [|discriminate]. subst b.
      assert (Hend : ~ SegEndW Le Re Ke [] B u (mkSC 3 bit l co x) (mkSC 4 bit l co x)).
      { intros [[_ Hp]|[Hp|[d [[] _]]]]; discriminate. }
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * inversion Hcs; subst. cbn.
        exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * inversion Hcs; subst. cbn. exists (halt_st x). split; [|auto].
        eapply hb_more; [exact I|reflexivity|exact Hend|].
        apply hb_now; [exact I|reflexivity].
      * destruct pre; discriminate. }
  split; [intros a key c _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split.
  { intros g [ph b] u bb B Hge [pc bit l co x] Hg _ [_ Hocc]. injection Hge as <-. cbn in *.
    destruct (sg_kind u); subst pc; destruct ph; destruct Hg as [Hpc Hb]; try discriminate;
      (destruct g, b; cbn; split; intros H; congruence). }
  split; [intros B [ph b] c Hg _; cbn; split; [reflexivity|]; destruct ph; exact (proj1 Hg)|].
  split; [intros a c _; split; [intros d H; discriminate|intros d []]|].
  split; [intros B u c c' [_ Hpe]; right; right; right; left; exists false; exact Hpe|].
  split.
  { intros [ph b] c Hg. destruct c as [pc bit l co x]. cbn in Hg.
    destruct ph; destruct Hg as [Hpc _]; subst pc; destruct bit; eexists; split; reflexivity. }
  split; [intros a dl c Hcap _; destruct dl; [|discriminate]; split; [intros g lim []|intros g pk en []]|].
  split.
  { intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (e_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply e_hist|]. cbn. split; reflexivity. }
  split; [intros d cfg B _; exact I|].
  intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma ke_design_W : DesignRequirementsW Wtoy Le Re Ke.
Proof.
  split; [intros av l s1 s2 _; split; intros _; exact I|].
  split; [intros B [k args] c a _ _ [Hargs _] i arg Hn; cbn in Hargs, Hn; subst args; destruct i; discriminate|].
  split; [intros a c _ cid cv []|].
  split; [split; [intros B u c c' Hp; split; [intros [_ H]; exact H|intros H; split; assumption]|intros a c _ _; split; reflexivity]|].
  intros d fs. reflexivity.
Qed.

Lemma ke_pinned : Pinned Wtoy Le Re Ke.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (e_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma ke_after_body : DecAfterBody13 Wtoy Le Re Ke.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (e_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* Under the weakening Ke is a treatment: its γ holds at pc 1 and 3 only, and twinD13 relates
   configurations at pc 2 only, so every closure holds. *)
Theorem ke_treatment_W : forall lg,
  TreatmentW Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) Ke.
Proof.
  intros lg. pose proof (e_admissible lg) as Ha.
  split; [exact ke_obligations_W|]. split; [exact ke_design_W|]. split; [exact ke_pinned|].
  split; [|split; [|split]].
  - intros [ph b]. apply (obs_closed_of_twinD13 Wtoy Le Re lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (e_twinD lg c c') Ht) as [(H1 & _) Hpc]. rewrite H1 in Hpc.
    destruct ph; cbn; split; intros [Hp _]; congruence.
  - intros B u. apply (obs_closed_of_twinD13 Wtoy Le Re lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (e_twinD lg c c') Ht) as [(H1 & _) Hpc]. cbn. rewrite H1. apply iff_refl.
  - intros key cs _ c c' _ _ _ _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - exact ke_after_body.
Qed.

(* Under the weakening, PASS on [d0] and no KILL... *)
Theorem e_pass_W : forall lg,
  ai0c_passW_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) [] [d0].
Proof.
  intros lg. split; [exact (e_admissible lg)|]. exists Ke. split; [exact (ke_treatment_W lg)|].
  split; [intros w []|]. constructor; [|constructor]. split.
  - split.
    + exists (mkSC 1 false 1 17 (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
      * eapply reach_step; [exact (proj1 (e_c1_body_start d0 _ 1 17 pos_d0))|constructor].
      * exact (proj2 (e_c1_body_start d0 _ 1 17 pos_d0)).
    + intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d0 fs)). split.
      * eapply reach_step; [exact (proj1 (e_c1_body_start d0 fs 1 17 pos_d0))|constructor].
      * exact (proj2 (e_c1_body_start d0 fs 1 17 pos_d0)).
  - split; [intros fs _ c _; exact (e_all_halt c)|rewrite ke_decides; reflexivity].
Qed.

Theorem e_no_kill_W : forall lg,
  ~ ai0c_killW_stmt Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) d0.
Proof.
  intros lg (_ & _ & _ & Hall). pose proof (Hall Ke (ke_treatment_W lg)) as H.
  rewrite ke_decides in H. discriminate.
Qed.

(* ...and the PASS is WRONG: pass_meaning13 fails for Ke, since a pdfTeX_L run of d0's protocol
   (the other decision at e2) fails where Ke says KReady. *)
Theorem e_meaning_fails_W : forall lg,
  TreatmentW Esplit Osplit Wtoy Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) Ke /\
  is_outside (decide_doc Le Re Ke d0) = false /\
  ~ pass_meaning13_stmt Osplit Wtoy Le Re lg Ke d0.
Proof.
  intros lg. split; [exact (ke_treatment_W lg)|]. split; [rewrite ke_decides; reflexivity|].
  intros Hm. destruct (Hm ltac:(rewrite ke_decides; reflexivity)) as [_ [_ Hu]].
  destruct (split_runs13 Esplit Osplit Wtoy Le Re lg e_ai7 d0 (proj1 (e_split lg)))
    as (v & e & v' & e' & Hl1 & Hl2 & Hne).
  exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* ---- THE OTHER WEAKENING, γ's closure dropped: K0e meets everything else in the Treatment13 and
   decides d0, its γ is not closed along twinD13, and pass_meaning13 fails for it. *)
Theorem e_meaning_needs_closed : forall lg,
  Obligations Esplit Osplit Wtoy Le Re K0e /\ DesignRequirements13 Wtoy Le Re K0e /\
  Pinned Wtoy Le Re K0e /\ DecAfterBody13 Wtoy Le Re K0e /\
  is_outside (decide_doc Le Re K0e d0) = false /\
  ~ (forall a, ObsClosed13 Le Re lg (LReached13 Wtoy Le Re lg) (clos_refl_sym_trans SC (twinD13 Le Re lg)) (k_gamma K0e a)) /\
  ~ pass_meaning13_stmt Osplit Wtoy Le Re lg K0e d0.
Proof.
  intros lg. split; [exact k0e_obligations|]. split; [exact k0e_design|].
  split; [exact k0e_pinned|]. split; [exact k0e_after_body|].
  split; [rewrite k0e_decides; reflexivity|]. split.
  - intros Hc.
    assert (Ht : twinD13 Le Re lg e2 e2b) by (apply e_twinD; split; [repeat split; cbn; lia|reflexivity]).
    assert (He2 : LReached13 Wtoy Le Re lg e2).
    { exists d0, (io_fs (w_doc_io Wtoy d0)). apply reach_lreach13.
      do 2 (eapply reach_step; [reflexivity|]). constructor. }
    assert (Hg : k_gamma K0e (1%nat, true) e2) by (cbn; split; [reflexivity|split; [lia|reflexivity]]).
    assert (Hh : LHalts13 Le Re lg e2b).
    { exists (mkSC 4 false 1 17 x0), 1, (halt_st x0). split; [|reflexivity].
      apply reach_lreach13. do 2 (eapply reach_step; [reflexivity|]). constructor. }
    pose proof (Hc (1%nat, true) e2 e2b He2 (lreached_jump13 _ _ _ _ _ _ He2 Ht) (rst_step _ _ _ _ Ht)
                  Hh Hg) as Hg'.
    destruct Hg' as (_ & _ & Hb). discriminate Hb.
  - intros Hm. destruct (Hm ltac:(rewrite k0e_decides; reflexivity)) as [_ [_ Hu]].
    destruct (split_runs13 Esplit Osplit Wtoy Le Re lg e_ai7 d0 (proj1 (e_split lg)))
      as (v & e & v' & e' & Hl1 & Hl2 & Hne).
    exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* Under version 11's bounds nothing is admissible: the reached entry and its e_twin with the
   other bit differ in the kept \catcode. *)
Definition e3 : SC := mkSC 3 true 1 17 x0.
Definition e3b : SC := mkSC 3 false 1 17 x0.
Theorem e_v11 : forall Inv same_obs, ~ ObsAdmissible11 Wtoy Le Re Inv same_obs.
Proof.
  apply (cat_conflict11 Wtoy Le Re e3 e3b 64).
  - exists d0, (io_fs (w_doc_io Wtoy d0)). do 3 (eapply reach_step; [reflexivity|]). constructor.
  - repeat split; cbn; lia.
  - discriminate.
Qed.

(* ======================================================================= K. a decision before the body *)

(* Version 13, part 2b (brief §2: "decisions before a kernel's body start must not escape"):
   DecAfterBody13 discriminates. A layout decision in the PREAMBLE (an \sbox of a \parbox, a
   \settowidth): the start (pc 0), the decision's return in the preamble (pc 1, where layout sets
   the bit; the main file is still before the literal \begin{document}), the body start at the
   literal's end (pc 2), and a halt with the bit's code. Kk starts its body at pc 2, after the
   decision, reads the bit there through γ and ends at once; twinD13 is at pc 1 only, so its γ is
   closed along it, and it meets every conjunct of the Treatment13 BUT DecAfterBody13, which it
   breaks (k_weak_rest), and decides d0. Yet d0's graded outcome depends on the decision at pc 1
   (k_split), so the KILL fires with Kk as the pinned kernel (k_kill) and pass_meaning13 is false
   for Kk (k_meaning_fails): without DecAfterBody13 a kernel could compute a preamble decision in
   its start state and decide by it. *)
Definition kstep (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 (pre_bit (io_stdin (sc_io c))) 0 0 (sc_io c))
  | 1%nat => SNext (mkSC 2 (sc_bit c) (fst (pos_of (io_stdin (sc_io c))))
                         (snd (pos_of (io_stdin (sc_io c)))) (sc_io c))
  | _ => SHalted (code_of (sc_bit c)) (halt_st (sc_io c))
  end.

Definition Rk : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) kstep
        (fun c => match sc_pc c with 2%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 1%nat => Some DLine | _ => None end)
        (fun _ c o => match o with DRet c' => bit_twin c c' | DHalt _ _ => False end)
        (fun _ _ => False).

Lemma k_halts_from_start : forall x, HaltsBefore Rk (fun _ => False) (fun _ => True)
  (mkSC 0 false 0 0 x) (code_of (pre_bit (io_stdin x))) (halt_st x).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). apply hb_now; [exact I|reflexivity].
Qed.

Lemma k_ai7 : ai7_agrees_stmt Esplit Rk.
Proof.
  intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite split_job3 in Hj. injection Hj as <- <-. apply k_halts_from_start.
    + intros H.
      destruct (halts_functional Rk _ _ _ _ _ _ _ _ _ H (k_halts_from_start x)) as [-> ->].
      exists 3%nat. apply split_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite split_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (split_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite split_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (k_halts_from_start x) _ _ H).
Qed.

Lemma k_height : forall c c1, step Rk c = SNext c1 -> HeightStep Lsplit Rk c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma k_lev : lev_coherent_stmt Lsplit Rk.
Proof. intros x c c1 _ Hs. exact (k_height c c1 Hs). Qed.

Lemma k_hist : forall c, hist_ok Lsplit Rk c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

(* No configuration at line 0 is a body start. *)
Lemma k_line0_not_body : forall d pc b co x, ~ BodyStart Lsplit Rk d (mkSC pc b 0 co x).
Proof.
  intros d pc b co x (bl & bc & Hbp & above & m & l & co' & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma k_step0 : forall x, step Rk (start Rk x) = SNext (mkSC 1 (pre_bit (io_stdin x)) 0 0 x).
Proof. reflexivity. Qed.

Lemma k_body_at : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rk (mkSC 1 (pre_bit (io_stdin (pass_io Wtoy d fs))) 0 0 (pass_io Wtoy d fs)) =
    SNext (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit Rk d (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E. reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma k_until : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit Rk d c') ->
  Until Rk P (fun _ => True) (start Rk (pass_io Wtoy d fs)) c ->
  c = mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs).
Proof.
  intros P d fs c bl bc E HP H. destruct (k_body_at d fs bl bc E) as [Hs2 Hb2].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb Hu]; subst; rewrite k_step0 in Hs; injection Hs as <-.
  - exfalso. apply HP in Hb. exact (k_line0_not_body _ _ _ _ _ Hb).
  - inversion Hu as [c2 c3 _ Hs' Hb' | c2 c3 c4 _ Hs' Hnb' _]; subst.
    + assert (E3 : SNext c = SNext (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)))
        by (rewrite <- Hs'; exact Hs2).
      injection E3 as ->. reflexivity.
    + assert (E3 : SNext c3 = SNext (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)))
        by (rewrite <- Hs'; exact Hs2).
      injection E3 as ->. exfalso. apply Hnb'. apply HP. exact Hb2.
Qed.

Definition Kk : Kernel Lsplit Rk :=
  mkKernel Lsplit Rk bool unit unit unit bool unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (pre_bit (d_main d))) (fun a _ => a) (fun _ => tt)
    (fun _ _ => CutSeg (mkSeg tt []))
    [(mkKey tt [], [(true, Ends 0 true None tt); (false, Ends 1 true None tt)])]
    (fun _ _ => true) (fun _ _ => true) (fun g a _ => Some (Bool.eqb g a)) (fun _ _ => false)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = 2%nat /\ sc_bit c = a)                  (* γ reads the decided bit *)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => sc_bit c = g)
    (fun _ u c => u = mkSeg tt [] /\ sc_pc c = 2%nat)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rk d c)
    (fun d => mkInst (e_rev Esplit) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kk_obligations : Obligations Esplit Osplit Wtoy Lsplit Rk Kk.
Proof.
  constructor.
  - exact split_fuel.
  - exact k_ai7.
  - exact k_lev.
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c a r _ _ [Hpc Hbit] _ _ [pre [g [post [Hcs [Hg Hpre]]]]].
    cbn in Hg. destruct c as [pc bit l co x]. cbn in Hpc, Hbit, Hg. subst pc.
    destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
    + injection Hcs as <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|reflexivity]|auto].
    + injection Hcs as <- <- <- _. subst. cbn.
      exists (halt_st x). split; [apply hb_now; [exact I|reflexivity]|auto].
    + destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u b B Hg c [_ Hbit] _ _. injection Hg as <-. cbn.
    destruct g, a; cbn; split; intros H; congruence.
  - intros B a c [Hpc _] _. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a d c H. discriminate.
  - intros d cfg B f fs a Hp _ Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. destruct (k_body_at d fs bl bc E) as [Hs2 Hb2].
    exists (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d fs))) bl bc (pass_io Wtoy d fs)). split.
    + eapply until_more; [exact I|reflexivity|apply k_line0_not_body|].
      apply until_one; [exact I|exact Hs2|exact Hb2].
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply k_hist|]. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kk_design : DesignRequirements13 Wtoy Lsplit Rk Kk.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B u c a _ _ [Hocc _] i arg Hn. subst u. destruct i; discriminate.
  - intros a c _ cid cv [].
  - split; [intros B u c c' Hp; discriminate|intros a c _ Hp; discriminate].
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
Qed.

Lemma kk_pinned : Pinned Wtoy Lsplit Rk Kk.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. rewrite (k_until _ d fs c bl bc E (fun _ => iff_refl _) H).
  destruct (k_body_at d fs bl bc E) as [Hs2 Hb2].
  eapply until_more; [apply k_line0_not_body|reflexivity|apply k_line0_not_body|].
  apply until_one; [apply k_line0_not_body|exact Hs2|exact Hb2].
Qed.

Lemma kk_decides : decide_doc Lsplit Rk Kk d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma k_twinD : forall lg c c', twinD13 Lsplit Rk lg c c' <-> bit_twin c c' /\ sc_pc c = 1%nat.
Proof.
  intros lg [pc b l co x] [pc' b' l' co' x']. split.
  - intros [Ht [[k [Hk _]] _]]. split; [exact Ht|]. cbn in Hk |- *.
    destruct pc as [|[|pc]]; [discriminate|reflexivity|discriminate].
  - intros [Ht Hpc]. cbn in Hpc. subst pc. split; [exact Ht|]. split.
    + destruct Ht as (H1 & _). cbn in H1. subst pc'. exists DLine. split; reflexivity.
    + destruct Ht as (H1 & H2 & H3 & H4). cbn in H1, H2, H3, H4. subst. unfold Keeps. cbn.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [reflexivity|]. split; [split; intros _; apply k_hist|].
      split; [reflexivity|split; [reflexivity|split; reflexivity]].
Qed.

Theorem k_admissible : forall lg,
  ObsAdmissible13 Wtoy Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (k_height c c1 Hs). Qed.

(* d0's preamble decision return on its confirming pass, and its twinD13 *)
Definition k1 : SC := mkSC 1 true 0 0 x0.
Definition k1b : SC := mkSC 1 false 0 0 x0.

Theorem k_split : forall lg,
  DecisionSplit13 Esplit Osplit Wtoy Lsplit Rk lg d0 /\ DecisionSplitV13 Esplit Osplit Wtoy Lsplit Rk lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs13 Osplit Wtoy Lsplit Rk lg d0 RConfirm [])
    by exact (runsas_l13 Esplit Osplit Wtoy Lsplit Rk lg k_ai7 d0 _ _ split_confirm).
  assert (Hl : LReach13 Lsplit Rk lg (start Rk (pass_io Wtoy d0 [])) k1)
    by (apply rt_step; left; reflexivity).
  assert (Ht : twinD13 Lsplit Rk lg k1 k1b) by (apply k_twinD; split; [repeat split|reflexivity]).
  assert (G1 : GradedIn Esplit Osplit Wtoy Rk d0 RConfirm k1 VCompiles None).
  { exists 0, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  assert (G2 : GradedIn Esplit Osplit Wtoy Rk d0 RConfirm k1b (VFails 1 true) None).
  { exists 1, (halt_st x0). split; [|split; reflexivity].
    eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity]. }
  split.
  - exists RConfirm, [], k1, k1b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|].
    intros [H _]. discriminate.
  - exists RConfirm, [], k1, k1b. split; [exact Hr|]. split; [exact Hl|]. split; [exact Ht|].
    exists VCompiles, None, (VFails 1 true), None. split; [exact G1|]. split; [exact G2|]. discriminate.
Qed.

Theorem k_kill : forall lg,
  ai0c_kill13_stmt Esplit Osplit Wtoy Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) d0.
Proof.
  intros lg. apply kill_iff_decision_split13. split; [exact (k_admissible lg)|].
  split; [|exact (proj1 (k_split lg))].
  exists Kk. split; [exact kk_obligations|]. split; [exact kk_design|].
  split; [exact kk_pinned|]. rewrite kk_decides. reflexivity.
Qed.

(* THE WEAKENING: Kk meets every conjunct of the Treatment13 but DecAfterBody13, which it breaks, and
   decides d0. *)
Theorem k_weak_rest : forall lg,
  Obligations Esplit Osplit Wtoy Lsplit Rk Kk /\ DesignRequirements13 Wtoy Lsplit Rk Kk /\
  Pinned Wtoy Lsplit Rk Kk /\
  (forall a, ObsClosed13 Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) (k_gamma Kk a)) /\
  (forall B u, ObsClosed13 Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) (k_occurs Kk B u)) /\
  (forall key cs, In (key, cs) (k_cache Kk) ->
     ObsClosed13 Lsplit Rk lg (LReached13 Wtoy Lsplit Rk lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rk lg)) (KeyHolds Lsplit Rk Kk key)) /\
  is_outside (decide_doc Lsplit Rk Kk d0) = false /\
  ~ DecAfterBody13 Wtoy Lsplit Rk Kk.
Proof.
  intros lg. pose proof (k_admissible lg) as Ha.
  split; [exact kk_obligations|]. split; [exact kk_design|]. split; [exact kk_pinned|].
  split.
  { intros a. apply (obs_closed_of_twinD13 Wtoy Lsplit Rk lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (k_twinD lg c c') Ht) as [(H1 & _) Hpc]. rewrite H1 in Hpc.
    cbn. split; intros [Hp _]; congruence. }
  split.
  { intros B u. apply (obs_closed_of_twinD13 Wtoy Lsplit Rk lg _ _ _ Ha). intros c c' Ht.
    destruct (proj1 (k_twinD lg c c') Ht) as [(H1 & _) Hpc]. rewrite H1 in Hpc.
    cbn. split; intros [_ Hp]; congruence. }
  split; [intros key cs _ c c' _ _ _ _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [rewrite kk_decides; reflexivity|].
  intros Hd. destruct (k_body_at d0 (io_fs (w_doc_io Wtoy d0)) 1 17 pos_d0) as [Hs2 Hb2].
  assert (Hu : Until Rk (k_body_start Kk d0 tt) (fun _ => True)
                 (start Rk (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))
                 (mkSC 2 (pre_bit (io_stdin (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))) 1 17
                       (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))).
  { eapply until_more; [exact I|reflexivity|apply k_line0_not_body|].
    apply until_one; [exact I|exact Hs2|exact Hb2]. }
  pose proof (Hd d0 d0 tt tt _ true _ eq_refl I eq_refl Hu) as Hu'.
  inversion Hu' as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb Hu2]; subst; rewrite k_step0 in Hs.
  - congruence.
  - injection Hs as <-.
    inversion Hu2 as [c2 c3 Hq _ _ | c2 c3 c4 Hq _ _ _]; subst; apply Hq; exists DLine; reflexivity.
Qed.

(* So without DecAfterBody13 pass_meaning13 is false for Kk: a pdfTeX_L run of d0's protocol (the
   other preamble decision) fails where Kk says KReady. *)
Theorem k_meaning_fails : forall lg, ~ pass_meaning13_stmt Osplit Wtoy Lsplit Rk lg Kk d0.
Proof.
  intros lg Hm. destruct (Hm ltac:(rewrite kk_decides; reflexivity)) as [_ [_ Hu]].
  destruct (split_runs13 Esplit Osplit Wtoy Lsplit Rk lg k_ai7 d0 (proj1 (k_split lg)))
    as (v & e & v' & e' & Hl1 & Hl2 & Hne).
  exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

(* ======================================================================= L. decision calls *)

(* VERSION 14, PART 2B (review 13, R13P-1 HIGH, R13T-2, R13K-1, R13K-2, R13C-1; brief §4): THE
   SENTINELS OF VERSION 14's CLASSES, on one family of toys whose decision CALL and RETURN are
   distinct configurations (CToys, below): pc 0 the start; pc 1 the body start at the literal's
   end (a dispatch point); pc 2 a decision CALL (dcall DLine), where pdfTeX's own decision either
   returns with the bit it sets (own) or HALTS inside the span (hout); pc 3 its RETURN (dret
   DLine), whose run halts (cont) or steps to pc 4, build_page's entry (PageStart), which halts
   (pout) or is Stuck. dout gives, at the call, the returns dret_ok allows (pc 3, the call's
   position and io, a bit) and the halts dhalt_ok allows; the call and its return keep
   everything KeepsCall reads (ct_doutD_ret). The engine Ec ends the job with pdfTeX's own run's
   outcome (ct_fin), and ct_ai7 is the generic agreement. The toys' outcomes are instances of
   the abstract relation for their own step*, not pdfTeX's (AI0c.v §3). Each sentinel names its
   WEAKENING, the version 13 definition (or the dropped version 14 conjunct) that loses it, which
   a plant row refuses at that sentinel:
   (a) HaltSpan.v's shape (R13P-1): on d1 pdfTeX's own decision HALTS inside the span and another
       legal decision of the same call returns and its pass compiles; version 14 gives a
       DecisionSplit at both strengths (hl_split_a), the KILL with a K0 (hl_kill) and no PASS
       (hl_no_pass). VERSION 13's RECORD (not a sentinel of one weakening; review 14, R14K-4): under
       version 13's WHOLE statement set (LStep13, LReached13, twinD13, Treatment13 without
       CallsCovered) no pdfTeX_L13 run reaches the other decision, and Khl, which FOLDS INSIDE THE
       SPAN EXACTLY TO THE HALT, is a version 13 treatment, so version 13's PASS holds on d1
       (hl_pass13); version 13's LStep13 ALONE, planted into version 14, has no semantic sentinel
       here (its plant is refused at Proofs.v's lemmas and Check.v's LStep_eq; rg2_meaning, §H (d),
       now refuses its jumps-from-returns form). WEAKENING, CallsCovered dropped: Khl meets every
       other conjunct of version 14's Treatment and decides d1 (hl_weak).
   (b) t0/t1's shape (R13T-2): on d0 pdfTeX's own decision returns and its pass compiles, another
       legal one HALTS inside the span; version 14 gives the KILL (hl_split_b, hl_kill) and no
       PASS. VERSION 13's RECORD, as in (a): with DHalt dropped and version 13's pdfTeX_L the halt
       is in no run, and Khl decides d0 READY and is a version 13 treatment, so version 13's PASS
       holds on d0 although a legal layout fails (hl_pass13); with CallsCovered dropped, hl_weak.
   (c) THE FORCED FOLD AT A CALL (SegEnd's DecCall): a kernel folding across the call from the
       body start to the return reads pdfTeX's own decision and decides d0 READY, and its summary
       is unsound only because the segment from the body start ends at the call
       (hl_cross_not_sound). WEAKENING: DecCall out of SegEnd.
   §M, §H (d) and §A, ported, follow, on the same family. *)

(* The halting run of a call toy ends with [ct_fin x]; the engine's job ends so at fuel 3. *)
Definition Ec (fin : io -> Z * state) : Engine :=
  mkEngine (PArray.make 1%uint63 toy_proc) 0
           (fun _ _ _ st => EHalt (fst (fin (st_io st))) (snd (fin (st_io st)))) 0
           (fun x => mkst (PArray.make 4%uint63 empty_block) 0 0 0 x) [].

(* Version 17 (review 16, R16P-1; brief §2 (b)): the call family's dstuck (AI0c.v §3, Resumable's
   field): the call (pc 2) of a document whose text holds the byte 83 ("S"); no document of the
   earlier sections does (d0, d1: "Z" or "Y" and \begin{document}), so their LTwinsHalt holds as
   before (ct_no_dstuck), and §Q's ds is that sentinel's document. VERSION 18 (review 17, R17C-1 =
   R17K-1 = R17P-5; brief §3): OR the call of a document whose text holds the byte 76 ("L") on a
   pass whose files are not empty, so ONLY ON A PASS AFTER ONE THAT WROTE A FILE (version 19: the
   byte is read from the document's TEXT, io_stdin; of the files only that they are there; review
   18's R18C-8): §R (a)'s dl, whose first pass starts from no file and writes the aux file (rg_pout),
   so its call is dstuck on the confirming pass only (dsl_first_clean, dsl_at_call); d0, d1 and ds hold no "L",
   so where they had no dstuck call they still have none. *)
Definition ct_dstuck (c : SC) : Prop :=
  sc_pc c = 2%nat /\
  (existsb (Z.eqb 83) (io_stdin (sc_io c)) = true \/
   existsb (Z.eqb 76) (io_stdin (sc_io c)) = true /\ io_fs (sc_io c) <> []).

Section CToys.
Variables (own : io -> option bool) (hout : io -> Z * state)
          (cont : bool -> io -> option (Z * state)) (pout : bool -> io -> option (Z * state))
          (dret_ok : io -> bool -> Prop) (dhalt_ok : io -> Z -> state -> Prop).

Definition ct_step (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 false (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => match own (sc_io c) with
             | Some b => SNext (mkSC 3 b (sc_line c) (sc_col c) (sc_io c))
             | None => SHalted (fst (hout (sc_io c))) (snd (hout (sc_io c)))
             end
  | 3%nat => match cont (sc_bit c) (sc_io c) with
             | Some o => SHalted (fst o) (snd o)
             | None => SNext (mkSC 4 (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
             end
  | _ => match pout (sc_bit c) (sc_io c) with
         | Some o => SHalted (fst o) (snd o)
         | None => SStuck StFuel (halt_st (sc_io c))
         end
  end.

Definition ct_dout (_ : Legality) (c : SC) (o : DOut SC) : Prop :=
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => sc_pc c' = 3%nat /\ sc_line c' = sc_line c /\ sc_col c' = sc_col c /\
               sc_io c' = sc_io c /\ dret_ok (sc_io c) (sc_bit c')
  | DHalt rc st => dhalt_ok (sc_io c) rc st
  end.

Definition Rc : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) ct_step
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 4%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | _ => None end)
        ct_dout
        (fun _ c => ct_dstuck c).

Definition ct_fin (x : io) : Z * state :=
  match own x with
  | None => hout x
  | Some b => match cont b x with
              | Some o => o
              | None => match pout b x with Some o => o | None => (0, halt_st x) end
              end
  end.

Lemma ct_job0 : forall x, job (Ec ct_fin) 0 x = EStk StFuel (e_init (Ec ct_fin) x).
Proof. reflexivity. Qed.
Lemma ct_job1 : forall x, exists st, job (Ec ct_fin) 1 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma ct_job2 : forall x, exists st, job (Ec ct_fin) 2 x = EStk (StIn 0 StFuel) st.
Proof. intros x. eexists. reflexivity. Qed.
Lemma ct_job3 : forall f x, job (Ec ct_fin) (S (S (S f))) x = EHalt (fst (ct_fin x)) (snd (ct_fin x)).
Proof. reflexivity. Qed.

Lemma ct_fuel : fuel_monotone_stmt (Ec ct_fin).
Proof.
  intros x f1 f2 Hle Hnf.
  destruct f1 as [|[|[|f1]]].
  - rewrite ct_job0 in Hnf. discriminate.
  - destruct (ct_job1 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct (ct_job2 x) as [st H]. rewrite H in Hnf. discriminate.
  - destruct f2 as [|[|[|f2]]]; try lia. rewrite !ct_job3. reflexivity.
Qed.

(* pdfTeX's own run is never stuck where its own decision's return reaches build_page's entry *)
Definition ct_own_halts : Prop := forall x b, own x = Some b -> cont b x = None -> pout b x <> None.

Lemma ct_halts_from_start : ct_own_halts -> forall x,
  HaltsBefore Rc (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x) (fst (ct_fin x)) (snd (ct_fin x)).
Proof.
  intros Hn x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]). unfold ct_fin.
  destruct (own x) as [b|] eqn:Eo.
  - eapply hb_more; [exact I|cbn; rewrite Eo; reflexivity|intros []|].
    destruct (cont b x) as [o|] eqn:Ec0.
    + apply hb_now; [exact I|cbn; rewrite Ec0; reflexivity].
    + eapply hb_more; [exact I|cbn; rewrite Ec0; reflexivity|intros []|].
      destruct (pout b x) as [o|] eqn:Ep; [|exfalso; exact (Hn x b Eo Ec0 Ep)].
      apply hb_now; [exact I|cbn; rewrite Ep; reflexivity].
  - apply hb_now; [exact I|cbn; rewrite Eo; reflexivity].
Qed.

Lemma ct_ai7 : ct_own_halts -> ai7_agrees_stmt (Ec ct_fin) Rc.
Proof.
  intros Hn x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite ct_job0 in Hj. discriminate.
      * destruct (ct_job1 x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite ct_job3 in Hj. injection Hj as <- <-. exact (ct_halts_from_start Hn x).
    + intros H.
      destruct (halts_functional Rc _ _ _ _ _ _ _ _ _ H (ct_halts_from_start Hn x)) as [-> ->].
      exists 3%nat. apply ct_job3.
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite ct_job0 in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job2 x) as [st' H]. rewrite H in Hj. injection Hj as <- _. discriminate.
      * rewrite ct_job3 in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (ct_halts_from_start Hn x) _ _ H).
Qed.

Lemma ct_height : forall c c1, step Rc c = SNext c1 -> HeightStep Lsplit Rc c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma ct_lev : lev_coherent_stmt Lsplit Rc.
Proof. intros x c c1 _ Hs. exact (ct_height c c1 Hs). Qed.

Lemma ct_hist : forall c, hist_ok Lsplit Rc c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma ct_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit Rc lg (LReached Wtoy Lsplit Rc lg) (clos_refl_sym_trans SC (twinD Lsplit Rc lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (ct_height c c1 Hs). Qed.

Lemma ct_start_not_body : forall d x, ~ BodyStart Lsplit Rc d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma ct_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rc (start Rc (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit Rc d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma ct_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rc (BodyStart Lsplit Rc d) (fun _ => True) (start Rc (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (ct_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

(* the first configuration after the start where the body starts is the toy's pc 1 *)
Lemma ct_body_first : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit Rc d c') ->
  Until Rc P (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros P d fs c bl bc E HP H. destruct (ct_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. apply Hnb. apply HP. exact Hb1.
Qed.

Lemma ct_pinned_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit Rc d c') ->
  Until Rc P (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  Until Rc P (fun y => ~ BodyStart Lsplit Rc d y) (start Rc (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. pose proof (ct_body_first P d fs c bl bc E HP H) as ->.
  destruct (ct_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply ct_start_not_body|exact Hs1|apply HP; exact Hb1].
Qed.

Lemma ct_after_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit Rc d c') ->
  Until Rc P (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  Until Rc P (fun y => ~ DecCall Rc y) (start Rc (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. pose proof (ct_body_first P d fs c bl bc E HP H) as ->.
  destruct (ct_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k Hk]; discriminate|exact Hs1|apply HP; exact Hb1].
Qed.

Lemma ct_after13_gen : forall (P : SC -> Prop) d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  (forall c', P c' <-> BodyStart Lsplit Rc d c') ->
  Until Rc P (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  Until Rc P (fun y => ~ DecRet Rc y) (start Rc (pass_io Wtoy d fs)) c.
Proof.
  intros P d fs c bl bc E HP H. pose proof (ct_body_first P d fs c bl bc E HP H) as ->.
  destruct (ct_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k Hk]; discriminate|exact Hs1|apply HP; exact Hb1].
Qed.

(* A doutD outcome of the toy: at the call (pc 2), a return at pc 3 with the call's position and
   io and a bit dret_ok allows, or a halt dhalt_ok allows. *)
Lemma ct_doutD : forall lg c o, doutD Lsplit Rc lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c) /\ dret_ok (sc_io c) (sc_bit c')
  | DHalt rc st => dhalt_ok (sc_io c) rc st
  end.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & H5). subst. auto.
Qed.

Lemma ct_doutD_ret : forall lg l co x b, dret_ok x b ->
  doutD Lsplit Rc lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b Hb. split; [unfold ct_dout; cbn; repeat split; exact Hb|]. exists DLine. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply ct_hist|]. split; reflexivity.
Qed.

Lemma ct_doutD_halt : forall lg l co x rc st, dhalt_ok x rc st ->
  doutD Lsplit Rc lg (mkSC 2 false l co x) (DHalt rc st).
Proof.
  intros lg l co x rc st Hh. split; [unfold ct_dout; cbn; split; [reflexivity|exact Hh]|].
  exists DLine. split; reflexivity.
Qed.

(* What a pdfTeX_L run from a pass's start reaches: its io, and at each program point the bit
   and the position. *)
Definition RetBit (x : io) (b : bool) : Prop := own x = Some b \/ dret_ok x b.

Definition CR (x : io) (c : SC) : Prop :=
  sc_io c = x /\
  match sc_pc c with
  | O => c = mkSC 0 false 0 0 x
  | 1%nat | 2%nat => sc_bit c = false /\ sc_line c = fst (pos_of (io_stdin x)) /\
                     sc_col c = snd (pos_of (io_stdin x))
  | 3%nat => RetBit x (sc_bit c) /\ sc_line c = fst (pos_of (io_stdin x)) /\
             sc_col c = snd (pos_of (io_stdin x))
  | 4%nat => RetBit x (sc_bit c) /\ cont (sc_bit c) x = None /\
             sc_line c = fst (pos_of (io_stdin x)) /\ sc_col c = snd (pos_of (io_stdin x))
  | _ => False
  end.

Lemma ct_cr_step : forall x c c', CR x c -> step Rc c = SNext c' -> CR x c'.
Proof.
  intros x [[|[|[|[|[|pc]]]]] b l co y] c' [Hio H] Hs; cbn in Hio, H, Hs; subst y.
  - injection H as _ -> ->. injection Hs as <-. cbn. repeat split; reflexivity.
  - destruct H as (-> & -> & ->). injection Hs as <-. cbn. repeat split; reflexivity.
  - destruct H as (-> & -> & ->). destruct (own x) as [b'|] eqn:Eo; [|discriminate].
    injection Hs as <-. cbn. split; [reflexivity|]. split; [left; exact Eo|]. split; reflexivity.
  - destruct H as (Hb & -> & ->). destruct (cont b x) as [o|] eqn:Ec0; [discriminate|].
    injection Hs as <-. cbn. split; [reflexivity|]. split; [exact Hb|]. split; [exact Ec0|].
    split; reflexivity.
  - destruct (pout b x); discriminate.
  - destruct H.
Qed.

Lemma ct_cr_jump : forall lg x c c', CR x c -> doutD Lsplit Rc lg c (DRet c') -> CR x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (ct_doutD lg c (DRet c') Hd) as [Hpc [Hc' Hb]].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hb, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact Hb|]. split; assumption.
Qed.

Lemma ct_cr_lreach : forall lg x c c', LReach Lsplit Rc lg c c' -> CR x c -> CR x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step x a b Hc Hs).
  - exact (ct_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma ct_cr_start : forall x, CR x (start Rc x).
Proof. intros x. split; reflexivity. Qed.

Lemma ct_lreach_cr : forall lg x c, LReach Lsplit Rc lg (start Rc x) c -> CR x c.
Proof. intros lg x c H. exact (ct_cr_lreach lg x _ _ H (ct_cr_start x)). Qed.

(* Version 17: no call a pdfTeX_L run of a document without the byte 83 reaches is dstuck (version
   18: nor the byte 76) *)
Lemma ct_no_dstuck : forall lg d fs c, existsb (Z.eqb 83) (d_main d) = false ->
  existsb (Z.eqb 76) (d_main d) = false ->
  LReach Lsplit Rc lg (start Rc (pass_io Wtoy d fs)) c -> ~ dstuck Rc lg c.
Proof.
  intros lg d fs c Hd Hd' Hl Hs. destruct (ct_lreach_cr lg _ c Hl) as [Hx _].
  unfold dstuck, Rc, ct_dstuck in Hs. rewrite Hx in Hs.
  change (io_stdin (pass_io Wtoy d fs)) with (d_main d) in Hs.
  destruct Hs as [_ [H|[H _]]]; [rewrite Hd in H|rewrite Hd' in H]; discriminate H.
Qed.

(* Version 18: nor on a pass that starts from no file, whatever "L" its text holds *)
Lemma ct_no_dstuck_nofiles : forall lg d c, existsb (Z.eqb 83) (d_main d) = false ->
  LReach Lsplit Rc lg (start Rc (pass_io Wtoy d [])) c -> ~ dstuck Rc lg c.
Proof.
  intros lg d c Hd Hl Hs. destruct (ct_lreach_cr lg _ c Hl) as [Hx _].
  unfold dstuck, Rc, ct_dstuck in Hs. rewrite Hx in Hs.
  change (io_stdin (pass_io Wtoy d [])) with (d_main d) in Hs.
  destruct Hs as [_ [H|[_ H]]]; [rewrite Hd in H; discriminate H|exact (H eq_refl)].
Qed.

(* Where a pdfTeX_L run from a pass's start ENDS: at the call, by pdfTeX's own halt inside the span
   or a dhalt_ok outcome; at the return, by cont; at build_page's entry, by pout. *)
Lemma ct_lends : forall lg x c rc st, CR x c -> LEnds Lsplit Rc lg c rc st ->
  (own x = None /\ hout x = (rc, st)) \/ dhalt_ok x rc st \/
  (exists b, RetBit x b /\ cont b x = Some (rc, st)) \/
  (exists b, RetBit x b /\ cont b x = None /\ pout b x = Some (rc, st)).
Proof.
  intros lg x c rc st Hc [Hh|[_ Hd]].
  - destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H, Hh; subst y;
      try discriminate.
    + destruct (own x) as [b'|] eqn:Eo; [discriminate|]. injection Hh as <- <-.
      left. split; [reflexivity|]. destruct (hout x); reflexivity.
    + destruct H as (Hb & _ & _). destruct (cont b x) as [[rc' st']|] eqn:Ec0; [|discriminate].
      injection Hh as <- <-. right; right; left. exists b. auto.
    + destruct H as (Hb & Hc0 & _ & _). destruct (pout b x) as [[rc' st']|] eqn:Ep; [|discriminate].
      injection Hh as <- <-. right; right; right. exists b. auto.
    + destruct (pout b x) as [[rc' st']|]; [destruct H|discriminate].
  - destruct (ct_doutD lg c (DHalt rc st) Hd) as [Hpc Hh]. destruct Hc as [Hio _].
    rewrite Hio in Hh. right; left. exact Hh.
Qed.

(* a pass's outcomes under pdfTeX_L *)
Lemma ct_lpass : forall O lg d fs po, LPass O Wtoy Lsplit Rc lg d fs po ->
  exists rc st, po = PO rc (ob_pdf O st) (ob_err O st) (ob_files O st) /\
  ((own (pass_io Wtoy d fs) = None /\ hout (pass_io Wtoy d fs) = (rc, st)) \/
   dhalt_ok (pass_io Wtoy d fs) rc st \/
   (exists b, RetBit (pass_io Wtoy d fs) b /\ cont b (pass_io Wtoy d fs) = Some (rc, st)) \/
   (exists b, RetBit (pass_io Wtoy d fs) b /\ cont b (pass_io Wtoy d fs) = None /\
              pout b (pass_io Wtoy d fs) = Some (rc, st))).
Proof.
  intros O lg d fs po (c_e & rc & st & Hl & He & ->). exists rc, st. split; [reflexivity|].
  exact (ct_lends lg _ c_e rc st (ct_lreach_cr lg _ _ Hl) He).
Qed.

(* Every pdfTeX_L run of a pass reaches the call, through pdfTeX's own steps. *)
Lemma ct_reach_call : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Reach Rc (start Rc (pass_io Wtoy d fs)) (mkSC 2 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (ct_c1_body_start d fs bl bc E) as [Hs1 _].
  eapply reach_step; [exact Hs1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

(* A twinD pair of the toy is two returns of one call with the same position and io. *)
Lemma ct_twin_pos : forall lg c c', twinD Lsplit Rc lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[k [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit Rc lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|pc]]] b l co x]; cbn in Hk0; try discriminate.
      inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
      + destruct (own x) as [b'|]; [injection Hs as <-|discriminate]. cbn. auto.
      + destruct (own x) as [b'|]; [injection Hs as <-|discriminate]. exfalso. apply Hnp.
        injection Hk0 as <-. reflexivity.
    - destruct (ct_doutD lg c0 (DRet y) Hd) as [_ [Hy _]]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma ct_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit Rc lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (ct_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

(* ObsClosed of a predicate that reads no bit at the return, under the canonical pair *)
Lemma ct_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit Rc lg (LReached Wtoy Lsplit Rc lg) (clos_refl_sym_trans SC (twinD Lsplit Rc lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (ct_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit Rc lg c c' Hs) as [<-|[[k Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

(* Under version 13's pdfTeX_L the toy has no twinD13: dout is at calls, dret at returns. *)
Lemma ct_no_twinD13 : forall lg c c', ~ twinD13 Lsplit Rc lg c c'.
Proof.
  intros lg [pc b l co x] c' [[Hpc _] [[k [Hk _]] _]]. cbn in Hpc, Hk. subst pc. discriminate.
Qed.

Lemma ct_lreach13 : forall lg c c', LReach13 Lsplit Rc lg c c' -> Reach Rc c c'.
Proof.
  intros lg c c' H. induction H as [a b [Hs|Ht]|a|a y b _ IH1 _ IH2].
  - eapply reach_step; [exact Hs|constructor].
  - exfalso. exact (ct_no_twinD13 lg a b Ht).
  - constructor.
  - exact (reach_trans Rc _ _ _ IH1 IH2).
Qed.

Lemma ct_admissible13 : forall lg,
  ObsAdmissible13 Wtoy Lsplit Rc lg (LReached13 Wtoy Lsplit Rc lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rc lg)).
Proof. intros lg. apply lreached_admissible13. intros c c1 _ Hs. exact (ct_height c c1 Hs). Qed.

Lemma ct_closed13 : forall lg (P : SC -> Prop),
  ObsClosed13 Lsplit Rc lg (LReached13 Wtoy Lsplit Rc lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rc lg)) P.
Proof.
  intros lg P c c' _ _ Hs _ Hc.
  rewrite <- (rst_eq SC (twinD13 Lsplit Rc lg) (fun x y H => False_ind _ (ct_no_twinD13 lg x y H)) c c' Hs).
  exact Hc.
Qed.

Lemma ct_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rc (BodyStart Lsplit Rc cfg) (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until Rc (BodyStart Lsplit Rc cfg) (fun y => ~ BodyStart Lsplit Rc d y) (start Rc (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. exact (ct_pinned_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma ct_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rc (BodyStart Lsplit Rc cfg) (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  Until Rc (BodyStart Lsplit Rc cfg) (fun y => ~ DecCall Rc y) (start Rc (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (ct_after_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

Lemma ct_kparse_after13 : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rc (BodyStart Lsplit Rc cfg) (fun _ => True) (start Rc (pass_io Wtoy d fs)) c ->
  Until Rc (BodyStart Lsplit Rc cfg) (fun y => ~ DecRet Rc y) (start Rc (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  exact (ct_after13_gen _ d fs c bl bc E (fun _ => iff_refl _) H).
Qed.

(* d0 reaches its body start on every pass. *)
Lemma ct_reaches_body : forall (K : Kernel Lsplit Rc), ReachesBody Wtoy Lsplit Rc K d0 /\ ReachesBody Wtoy Lsplit Rc K d1.
Proof.
  intros K. split; split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))). split.
    + eapply reach_step; [exact (proj1 (ct_c1_body_start d0 _ 1 17 pos_d0))|constructor].
    + exact (proj2 (ct_c1_body_start d0 _ 1 17 pos_d0)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d0 fs)). split.
    + eapply reach_step; [exact (proj1 (ct_c1_body_start d0 fs 1 17 pos_d0))|constructor].
    + exact (proj2 (ct_c1_body_start d0 fs 1 17 pos_d0)).
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (ct_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (ct_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (ct_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (ct_c1_body_start d1 fs 1 17 pos_d1)).
Qed.

(* Every configuration a pdfTeX_L run of a pass reaches halts, where every return a run can
   reach goes on to a halt. *)
Lemma ct_cr_halts : (forall x b, RetBit x b -> cont b x = None -> pout b x <> None) ->
  forall x c, CR x c -> Halts Rc c.
Proof.
  intros Hn x c Hc.
  assert (H4 : forall b l co, RetBit x b -> cont b x = None ->
            Halts Rc (mkSC 4 b l co x)).
  { intros b l co Hb Hc0. destruct (pout b x) as [o|] eqn:Ep; [|exfalso; exact (Hn x b Hb Hc0 Ep)].
    exists (fst o), (snd o). apply hb_now; [exact I|cbn; rewrite Ep; reflexivity]. }
  assert (H3 : forall b l co, RetBit x b -> Halts Rc (mkSC 3 b l co x)).
  { intros b l co Hb. destruct (cont b x) as [o|] eqn:Ec0.
    - exists (fst o), (snd o). apply hb_now; [exact I|cbn; rewrite Ec0; reflexivity].
    - destruct (H4 b l co Hb Ec0) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|cbn; rewrite Ec0; reflexivity|intros []|exact Hh]. }
  assert (H2 : forall l co, Halts Rc (mkSC 2 false l co x)).
  { intros l co. destruct (own x) as [b|] eqn:Eo.
    - destruct (H3 b l co (or_introl Eo)) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|cbn; rewrite Eo; reflexivity|intros []|exact Hh].
    - exists (fst (hout x)), (snd (hout x)). apply hb_now; [exact I|cbn; rewrite Eo; reflexivity]. }
  assert (H1 : forall l co, Halts Rc (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - destruct H as (Hb & _ & _). apply H3. exact Hb.
  - destruct H as (Hb & Hc0 & _ & _). apply H4; assumption.
  - destruct H.
Qed.

End CToys.

(* ---------------------------------------------------------------- §L's toy: a halting span *)

(* hl: pdfTeX's own decision returns (bit set) on d0, whose run then compiles, and halts inside
   the span on d1 (rc 1, the error [1], no PDF); at the call, dout gives the return with the bit
   set and that halt, on every document. *)

Definition hl_err : option ErrInfo := Some (mkErr [1] [] None).
Definition hl_own (x : io) : option bool := if pre_bit (io_stdin x) then Some true else None.
Definition hl_hout (x : io) : Z * state := (1, hst 1 false (io_fs x) x).
Definition hl_cont (_ : bool) (x : io) : option (Z * state) := Some (0, hst 0 true (io_fs x) x).
Definition hl_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition hl_ret (_ : io) (b : bool) : Prop := b = true.
Definition hl_halt (x : io) (rc : Z) (st : state) : Prop := rc = 1 /\ st = hst 1 false (io_fs x) x.

Definition Rhl : Resumable := Rc hl_own hl_hout hl_cont hl_pout hl_ret hl_halt.
Definition Ehl : Engine := Ec (ct_fin hl_own hl_hout hl_cont hl_pout).

Lemma hl_own_halts : ct_own_halts hl_own hl_cont hl_pout.
Proof. intros x b _ Hc. unfold hl_cont in Hc. discriminate. Qed.

Lemma hl_ai7 : ai7_agrees_stmt Ehl Rhl.
Proof. exact (ct_ai7 _ _ _ _ _ _ hl_own_halts). Qed.

(* K: the kernel that follows pdfTeX's own decision, reading the preamble's bit (it may see
   everything): Post to the call; at the call, Post to the return where the decision returns
   (the bit set), Ends with the span's halt where it halts (the bit clear); at the return, the
   compiling halt. Its case at the call FOLDS INSIDE THE SPAN EXACTLY TO pdfTeX'S OWN OUTCOME. *)
Definition Khl : Kernel Lsplit Rhl :=
  mkKernel Lsplit Rhl (nat * bool) unit nat nat (option bool) unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (1%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(Some true, Post 3%nat (fun _ => [])); (Some false, Ends 1 false hl_err 2%nat)]);
     (mkKey 3%nat [], [(None, Ends 0 true None 3%nat)])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some b => Some (Bool.eqb b (snd a)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some b => pre_bit (io_stdin (sc_io c)) = b end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rhl d c)
    (fun d => mkInst (e_rev Ehl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma khl_decides : decide_doc Lsplit Rhl Khl d0 = KReady /\
                    decide_doc Lsplit Rhl Khl d1 = KNotReady 1 false hl_err.
Proof. split; vm_compute; reflexivity. Qed.

Lemma khl_obligations : Obligations Ehl Oh Wtoy Lsplit Rhl Khl.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact hl_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c [ph b] r Hsk _ (Hpc & Hrd) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hrd; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Hrd; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hrd].
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. subst b. cbn. intros _ _.
        exists (mkSC 3 true l co x). split; [|split; [apply ct_hist|split]].
        -- apply until_one; [split; [apply ct_hist|intros g' pk en []]|cbn; unfold hl_own; rewrite Hgm; reflexivity|].
           right; right; right; left. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- cbn. split; reflexivity.
      * injection Hcs as <- <- <- _. cbn in Hgm. subst b. cbn.
        exists (hst 1 false (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
        apply hb_now; [exact I|]. cbn. unfold hl_own. rewrite Hgm. reflexivity.
      * destruct pre; discriminate.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn.
      exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] [sk args] bb B Hge [pc bit l co x] (Hpc & Hrd) _ [_ Hocc].
    cbn in Hpc, Hrd, Hocc. destruct g as [b0|]; injection Hge as <-; cbn.
    + rewrite Hrd. destruct b0, b; cbn; split; intros H; congruence.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph b] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma khl_design : DesignRequirements Wtoy Lsplit Rhl Khl.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma khl_pinned : Pinned Wtoy Lsplit Rhl Khl.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Lemma khl_after : DecAfterBody Wtoy Lsplit Rhl Khl.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Lemma khl_after13 : DecAfterBody13 Wtoy Lsplit Rhl Khl.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_after13 _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Lemma hl_halts : forall x c, CR hl_own hl_cont hl_ret x c -> Halts Rhl c.
Proof. apply ct_cr_halts. intros x b _ Hc. discriminate. Qed.

(* d0's call on its first pass (and on every pass: no pass writes a file), and the return
   pdfTeX's own decision reaches; d1's call. *)
Definition hl_c2 : SC := mkSC 2 false 1 17 x0.
Definition hl_c3 : SC := mkSC 3 true 1 17 x0.
Definition hl_c2a : SC := mkSC 2 false 1 17 x1.
Definition hl_c3a : SC := mkSC 3 true 1 17 x1.

Lemma hl_reach_c2 : Reach Rhl (start Rhl x0) hl_c2.
Proof. exact (ct_reach_call hl_own hl_hout hl_cont hl_pout hl_ret hl_halt d0 [] 1 17 pos_d0). Qed.

Lemma hl_reach_c2a : Reach Rhl (start Rhl x1) hl_c2a.
Proof. exact (ct_reach_call hl_own hl_hout hl_cont hl_pout hl_ret hl_halt d1 [] 1 17 pos_d1). Qed.

(* (b): d0's own decision returns and its pass compiles; another legal decision of the same call
   halts inside the span. (a): d1's own decision halts inside the span; another legal decision
   of the same call returns and its pass compiles. Both on the CONFIRMING pass, as Split.v's. *)
Theorem hl_split_b : forall lg,
  DecisionSplit Ehl Oh Wtoy Lsplit Rhl lg d0 /\ DecisionSplitV Ehl Oh Wtoy Lsplit Rhl lg d0.
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lsplit Rhl lg d0 [] (PO 0 true None [])).
  { exists hl_c3, 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact hl_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  assert (Hr : LRunsAs Oh Wtoy Lsplit Rhl lg d0 RConfirm []).
  { exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None. split; [apply llp_first|exact Hp]. }
  assert (Hl : LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d0 [])) hl_c2)
    by exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2).
  assert (Ho : COut Lsplit Rhl lg hl_c2 (DRet hl_c3)).
  { left. exists DLine. split; [reflexivity|]. apply until_one; [exact I|reflexivity|reflexivity]. }
  assert (Ho' : COut Lsplit Rhl lg hl_c2 (DHalt 1 (hst 1 false [] x0))).
  { right. apply (ct_doutD_halt hl_own hl_hout hl_cont hl_pout hl_ret hl_halt).
    split; reflexivity. }
  assert (G1 : GradedOut Ehl Oh Wtoy Rhl d0 RConfirm (DRet hl_c3) VCompiles None).
  { exists 0, (hst 0 true [] x0). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  assert (G2 : GradedOut Ehl Oh Wtoy Rhl d0 RConfirm (DHalt 1 (hst 1 false [] x0)) (VFails 1 false) hl_err).
  { split; reflexivity. }
  split.
  - exists RConfirm, [], hl_c2, (DRet hl_c3), (DHalt 1 (hst 1 false [] x0)).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), hl_err. split; [exact G1|]. split; [exact G2|].
    split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
  - exists RConfirm, [], hl_c2, (DRet hl_c3), (DHalt 1 (hst 1 false [] x0)).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), hl_err. split; [exact G1|]. split; [exact G2|].
    split; [discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
Qed.

Theorem hl_split_a : forall lg,
  DecisionSplit Ehl Oh Wtoy Lsplit Rhl lg d1 /\ DecisionSplitV Ehl Oh Wtoy Lsplit Rhl lg d1.
Proof.
  intros lg.
  assert (Hj : doutD Lsplit Rhl lg hl_c2a (DRet hl_c3a)).
  { apply (ct_doutD_ret hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). reflexivity. }
  assert (Hp : LPass Oh Wtoy Lsplit Rhl lg d1 [] (PO 0 true None [])).
  { exists hl_c3a, 0, (hst 0 true [] x1). split; [|split; [left; reflexivity|reflexivity]].
    eapply rt_trans; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
    exact (jump_lreach Lsplit Rhl lg _ _ Hj). }
  assert (Hr : LRunsAs Oh Wtoy Lsplit Rhl lg d1 RConfirm []).
  { exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|exact Hp]. }
  assert (Hl : LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d1 [])) hl_c2a)
    by exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a).
  assert (Ho : COut Lsplit Rhl lg hl_c2a (DHalt 1 (hst 1 false [] x1))).
  { left. exists DLine. split; [reflexivity|]. apply hb_now; [exact I|reflexivity]. }
  assert (Ho' : COut Lsplit Rhl lg hl_c2a (DRet hl_c3a)) by (right; exact Hj).
  assert (G1 : GradedOut Ehl Oh Wtoy Rhl d1 RConfirm (DHalt 1 (hst 1 false [] x1)) (VFails 1 false) hl_err).
  { split; reflexivity. }
  assert (G2 : GradedOut Ehl Oh Wtoy Rhl d1 RConfirm (DRet hl_c3a) VCompiles None).
  { exists 0, (hst 0 true [] x1). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  split.
  - exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists (VFails 1 false), hl_err, VCompiles, None. split; [exact G1|]. split; [exact G2|].
    split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
  - exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists (VFails 1 false), hl_err, VCompiles, None. split; [exact G1|]. split; [exact G2|].
    split; [discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
Qed.

Theorem hl_kill : forall lg,
  ai0c_kill_v_stmt Ehl Oh Wtoy Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) d0 /\
  ai0c_kill_v_stmt Ehl Oh Wtoy Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) d1.
Proof.
  intros lg. pose proof (ct_admissible hl_own hl_hout hl_cont hl_pout hl_ret hl_halt lg) as Ha.
  split; apply kill_v_iff_decision_split; (split; [exact Ha|]); (split; [exists Khl|]).
  - split; [exact khl_obligations|]. split; [exact khl_design|]. split; [exact khl_pinned|].
    rewrite (proj1 khl_decides). reflexivity.
  - exact (proj2 (hl_split_b lg)).
  - split; [exact khl_obligations|]. split; [exact khl_design|]. split; [exact khl_pinned|].
    rewrite (proj2 khl_decides). reflexivity.
  - exact (proj2 (hl_split_a lg)).
Qed.

(* EQUALITY IS ADMISSIBLE HERE, AND THE KILL STILL FIRES (version 13's kill_never_under_eqL is not
   restated under version 14, Proofs.v): every return a call of the toy has is the return with
   the bit set, so every twinD pair is one configuration twice, and (LReached, eq) is admissible;
   the split of (b) is between a return and a halt and needs no twin pair (hl_kill_under_eq). *)
Lemma hl_cout_ret : forall lg c0 y, COut Lsplit Rhl lg c0 (DRet y) ->
  y = mkSC 3 true (sc_line c0) (sc_col c0) (sc_io c0).
Proof.
  intros lg c0 y [[k [Hk Hu]]|Hd].
  - destruct c0 as [[|[|[|pc]]] b l co x]; cbn in Hk; try discriminate.
    inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; unfold hl_own in Hs;
      destruct (pre_bit (io_stdin x)); try discriminate; injection Hs as <-.
    + reflexivity.
    + exfalso. apply Hnp. injection Hk as <-. reflexivity.
  - destruct (ct_doutD _ _ _ _ _ _ lg c0 (DRet y) Hd) as [_ [Hy Hb]]. unfold hl_ret in Hb.
    rewrite Hy, Hb. reflexivity.
Qed.

Lemma hl_twinD_eq : forall lg c c', twinD Lsplit Rhl lg c c' -> c = c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] _]. rewrite (hl_cout_ret lg c0 c H1), (hl_cout_ret lg c0 c' H2).
  reflexivity.
Qed.

Theorem hl_kill_under_eq : forall lg,
  ObsAdmissible Wtoy Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (@eq SC) /\
  ai0c_kill_v_stmt Ehl Oh Wtoy Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (@eq SC) d0.
Proof.
  intros lg.
  assert (Ha : ObsAdmissible Wtoy Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (@eq SC)).
  { pose proof (ct_admissible hl_own hl_hout hl_cont hl_pout hl_ret hl_halt lg) as Hc.
    constructor.
    - exact (adm_start _ _ _ _ _ _ Hc).
    - exact (adm_step _ _ _ _ _ _ Hc).
    - exact (adm_height _ _ _ _ _ _ Hc).
    - exact (adm_inv_lower _ _ _ _ _ _ Hc).
    - exact (adm_inv_upper _ _ _ _ _ _ Hc).
    - intros c. reflexivity.
    - intros c c' H. symmetry. exact H.
    - intros c1 c2 c3 H1 H2. congruence.
    - intros c c' _ _ Ht. exact (hl_twinD_eq lg c c' Ht).
    - intros c c' _ _ <-. apply rst_refl.
    - intros c c' <-. apply keeps_refl. }
  split; [exact Ha|]. apply kill_v_iff_decision_split. split; [exact Ha|].
  split; [|exact (proj2 (hl_split_b lg))]. exists Khl.
  split; [exact khl_obligations|]. split; [exact khl_design|]. split; [exact khl_pinned|].
  rewrite (proj1 khl_decides). reflexivity.
Qed.

Theorem hl_no_pass : forall lg Inv same_obs battery members, In d0 members \/ In d1 members ->
  ~ ai0c_pass_stmt Ehl Oh Wtoy Lsplit Rhl lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members [Hin|Hin].
  - exact (no_pass_of_split _ _ _ _ _ lg Inv same_obs battery members d0 Hin (proj1 (hl_split_b lg))).
  - exact (no_pass_of_split _ _ _ _ _ lg Inv same_obs battery members d1 Hin (proj1 (hl_split_a lg))).
Qed.

(* THE WEAKENING (CallsCovered dropped): Khl, whose case at the call folds inside the span exactly
   to pdfTeX's own outcome (the halt on d1, the return on d0), meets every conjunct of the
   Treatment but CallsCovered, which it breaks, and decides both documents. *)
Theorem hl_weak : forall lg,
  Obligations Ehl Oh Wtoy Lsplit Rhl Khl /\ DesignRequirements Wtoy Lsplit Rhl Khl /\
  Pinned Wtoy Lsplit Rhl Khl /\
  (forall a, ObsClosed Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) (k_gamma Khl a)) /\
  (forall B u, ObsClosed Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) (k_occurs Khl B u)) /\
  (forall key cs, In (key, cs) (k_cache Khl) ->
     ObsClosed Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) (KeyHolds Lsplit Rhl Khl key)) /\
  DecAfterBody Wtoy Lsplit Rhl Khl /\
  ~ CallsCovered Oh Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) Khl /\
  decide_doc Lsplit Rhl Khl d0 = KReady /\ decide_doc Lsplit Rhl Khl d1 = KNotReady 1 false hl_err.
Proof.
  intros lg. split; [exact khl_obligations|]. split; [exact khl_design|].
  split; [exact khl_pinned|].
  split; [intros a; apply ct_closed; intros c c' H1 _ _ H4 _ [Hp Hb]; split; congruence|].
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [exact khl_after|]. split; [|exact khl_decides].
  intros Hcc.
  assert (Hi : LReached Wtoy Lsplit Rhl lg hl_c2).
  { exists d0, []. exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2). }
  assert (Hd : doutD Lsplit Rhl lg hl_c2 (DHalt 1 (hst 1 false [] x0))).
  { apply (ct_doutD_halt hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). split; reflexivity. }
  destruct (Hcc tt (2%nat, true) hl_c2 (mkSeg 2%nat [])
              [(Some true, Post 3%nat (fun _ => [])); (Some false, Ends 1 false hl_err 2%nat)]
              (Post 3%nat (fun _ => [])) _ Hi (conj eq_refl eq_refl) (ex_intro _ DLine eq_refl)
              eq_refl eq_refl eq_refl Hd) as (br & [<-|[]] & Hout).
  exact Hout.
Qed.

(* Under version 13's pdfTeX_L (jumps from decision RETURNS to twins), the toy has no twin (its
   outcomes are at the call), so pdfTeX_L13 is pdfTeX: Khl is a version 13 treatment and the
   version 13 PASS holds on [d0; d1], although on each a legal layout ends otherwise (hl_split_a,
   hl_split_b): review 13's HaltSpan.v (R13P-1) and t0/t1 (R13T-2), alive under version 13. *)
Theorem hl_pass13 : forall lg,
  ai0c_pass13_stmt Ehl Oh Wtoy Lsplit Rhl lg (LReached13 Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD13 Lsplit Rhl lg)) [] [d0; d1].
Proof.
  intros lg. split; [exact (ct_admissible13 hl_own hl_hout hl_cont hl_pout hl_ret hl_halt lg)|].
  exists Khl. split.
  - split; [exact khl_obligations|].
    split; [destruct khl_design; constructor; assumption|]. split; [exact khl_pinned|].
    split; [intros a; apply ct_closed13|]. split; [intros B u; apply ct_closed13|].
    split; [intros key cs _; apply ct_closed13|]. exact khl_after13.
  - split; [intros w []|].
    assert (Hth : forall d, LTwinsHalt13 Wtoy Lsplit Rhl lg Khl d).
    { intros d fs _ c Hl. apply (hl_halts (pass_io Wtoy d fs)).
      apply (ct_lreach_cr hl_own hl_hout hl_cont hl_pout hl_ret hl_halt lg).
      exact (reach_lreach Lsplit Rhl lg _ _ (ct_lreach13 _ _ _ _ _ _ lg _ _ Hl)). }
    destruct (ct_reaches_body hl_own hl_hout hl_cont hl_pout hl_ret hl_halt Khl) as [Hb0 Hb1].
    constructor; [|constructor; [|constructor]].
    + split; [exact Hb0|]. split; [apply Hth|]. rewrite (proj1 khl_decides). reflexivity.
    + split; [exact Hb1|]. split; [apply Hth|]. rewrite (proj2 khl_decides). reflexivity.
Qed.

(* THE FORCED FOLD AT A CALL (SegEnd's DecCall): a kernel that folds ACROSS the call, from the body
   start straight to the return, reads pdfTeX's own decision there and decides d0 READY although
   another legal decision of the call halts (hl_split_b); its summary is not sound, and only
   because the segment from the body start ends at the call. *)
Definition Khx : Kernel Lsplit Rhl :=
  mkKernel Lsplit Rhl (nat * bool) unit nat nat (option bool) unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (1%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(None, Ends 0 true None 3%nat)])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some b => Some (Bool.eqb b (snd a)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some b => pre_bit (io_stdin (sc_io c)) = b end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rhl d c)
    (fun d => mkInst (e_rev Ehl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Theorem hl_cross_not_sound : decide_doc Lsplit Rhl Khx d0 = KReady /\ ~ cache_sound_stmt Oh Lsplit Rhl Khx.
Proof.
  split; [vm_compute; reflexivity|]. intros Hs.
  set (c1 := mkSC 1 false 1 17 x0).
  assert (HS : SoundRes Oh Lsplit Rhl Khx (SegEnd Lsplit Rhl Khx [] tt (mkSeg 1%nat []) c1)
                 (mkSeg 1%nat []) (1%nat, true) c1 (Post 3%nat (fun _ => []))).
  { apply (Hs (mkKey 1%nat []) [(None, Post 3%nat (fun _ => []))] (or_introl eq_refl) tt
             (mkSeg 1%nat []) c1 (1%nat, true) (Post 3%nat (fun _ => [])) eq_refl).
    - unfold KeyHolds. apply Forall_forall. intros. exact I.
    - split; reflexivity.
    - left. exists 0, 1, 17, 0, [], None. split; reflexivity.
    - split; reflexivity.
    - exists [], None, []. split; [reflexivity|]. split; [exact I|constructor]. }
  destruct (HS (fun g lim H => match H with end) (fun g pk en H => match H with end))
    as (c' & Hu & _ & _ & Hg).
  inversion Hu as [x y _ Hst _|x y z _ Hst Hn _]; subst; cbn in Hst; injection Hst as <-.
  - destruct Hg as [Hpc _]. discriminate Hpc.
  - apply Hn. right; right; right; right. exists DLine. reflexivity.
Qed.

(* ---------------------------------------------------------------- generic: three refutations *)

(* Stated for every World, Layout and Resumable; used by §H (d) and §A below. *)

(* At a call the first pass reaches, under version 13's kernel class (no Branches case cached), a
   treatment's case must hold every return in ONE continuation's γ (CallsCovered), and the case
   it selects there must be sound on every one of them: so two returns, one halting at once and
   the other reaching build_page's entry first, make every such treatment Outside. *)
Theorem nb_outside_gen : forall E O W L R lg Inv same_obs (K : Kernel L R) d c2 rh rp p4 code st,
  ObsAdmissible W L R lg Inv same_obs -> Treatment E O W L R lg Inv same_obs K ->
  CacheNoBranches L R K ->
  Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c2 ->
  doutD L R lg c2 (DRet rh) -> doutD L R lg c2 (DRet rp) ->
  step R rh = SHalted code st -> step R rp = SNext p4 -> PageStart R p4 ->
  is_outside (decide_doc L R K d) = true.
Proof.
  intros E O W L R lg Inv same_obs K d c2 rh rp p4 code st Ha HT Hnb Hr Hdh Hdp Hsh Hsp Hp4.
  destruct (is_outside (decide_doc L R K d)) eqn:Hout; [reflexivity|exfalso].
  destruct HT as (Hob & Hdr & _ & _ & _ & _ & Hdab & Hcc).
  pose proof (dr_dec _ _ _ _ Hdr) as Hdec.
  unfold decide_doc in Hout. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hd).
  unfold max_passes in Hd. rewrite loop_dec_S in Hd.
  destruct (over_alts_decided _ _ _ _ _ Hd) as [Hno _].
  set (r := kpass L R K cfg B (k_init_files K cfg)) in *.
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  pose proof (doutD_call L R lg _ _ Hdh) as Hdc.
  destruct (dec_fold_state E O W L R K Hob Hdec Hdab d cfg B (k_init_files K cfg)
              (io_fs (w_doc_io W d)) r Hp eq_refl Hno Hinit c2 Hr Hdc) as (n' & wl' & acc' & a' & Hg2 & Hf).
  assert (Hi2 : Inv c2).
  { apply (lreached_inv W L R lg Inv same_obs Ha). exists d, (io_fs (w_doc_io W d)).
    exact (reach_lreach L R lg _ _ Hr). }
  destruct (Hdec a' c2 Hg2 (or_intror Hdc)) as [_ Hpop].
  destruct (fold_select L R K n' B [] a' wl' acc' r Hno Hpop Hf)
    as (n'' & u & cs & rr & _ & Hcut & Hlk & Hsel & Hres).
  assert (Hnbs : forall a0 u0 cs0 r0 sk, lookup L R K sk a0 = Some cs0 ->
            select L R K a0 u0 cs0 = SelOk _ r0 -> NoBranches r0).
  { intros a0 u0 cs0 r0 sk Hl Hs. destruct (lookup_some L R K _ _ _ Hl) as (key & Hin & _).
    destruct (select_in L R K _ _ _ _ Hs) as [g Hg]. exact (Hnb key cs0 g r0 Hin Hg). }
  pose proof (Hnbs _ _ _ _ _ Hlk Hsel) as Hnr.
  destruct (Hcc B a' c2 u cs rr (DRet rh) Hi2 Hg2 Hdc Hcut Hlk Hsel Hdh) as (brh & Hinh & Hoh).
  destruct (Hcc B a' c2 u cs rr (DRet rp) Hi2 Hg2 Hdc Hcut Hlk Hsel Hdp) as (brp & Hinp & Hop).
  destruct rr as [w dd|rc pdf err w|rc0 w|alts|b bs|i j w_h k]; cbn in Hinh, Hinp.
  - destruct Hinh as [<-|[]]. destruct Hinp as [<-|[]]. cbn in Hoh, Hop.
    destruct n'' as [|n3]; [cbn in Hres; exact (Hno _ (eq_sym Hres))|].
    cbn in Hres. destruct (k_cap_ok K a' (dd a')); [|exact (Hno _ (eq_sym Hres))].
    set (a3 := k_apply K a' w) in *.
    destruct (Hdec a3 rh Hoh (or_introl (doutD_ret L R lg _ _ Hdh))) as [_ Hpop3].
    destruct (fold_select L R K n3 B [] a3 wl' acc' r Hno Hpop3 Hres)
      as (n4 & u3 & cs3 & rr3 & _ & Hcut3 & Hlk3 & Hsel3 & Hres3).
    pose proof (Hnbs _ _ _ _ _ Hlk3 Hsel3) as Hnr3.
    destruct (lookup_some L R K _ _ _ Hlk3) as (key & Hin & Hsk & Hka).
    assert (HS : forall c, k_gamma K a3 c -> DecRet R c ->
               SoundRes O L R K (SegEnd L R K (k_open K a3) B u3 c) u3 a3 c rr3).
    { intros c Hg Hdr3. assert (Hb : AtBoundary L R c) by (right; right; right; right; left; exact Hdr3).
      pose proof (ob_cut _ _ _ _ _ _ Hob B a3 c Hg Hb) as Ho. rewrite Hcut3 in Ho.
      exact (ob_cache _ _ _ _ _ _ Hob key cs3 Hin B u3 c a3 rr3 Hsk
               (ob_keys _ _ _ _ _ _ Hob a3 key c Hka Hg) Hg Hb Ho
               (select_firstcase L R K (ob_guard _ _ _ _ _ _ Hob) a3 u3 cs3 rr3 B c Hsel3 Hg Hb Ho)). }
    pose proof (HS rh Hoh (doutD_ret L R lg _ _ Hdh)) as HSh.
    pose proof (HS rp Hop (doutD_ret L R lg _ _ Hdp)) as HSp.
    assert (Hend : SegEnd L R K (k_open K a3) B u3 rp p4) by (right; left; exact Hp4).
    destruct rr3 as [w3 dd3|rc pdf err w3|rc0 w3|alts|b bs|i j w_h k].
    + destruct n4 as [|n5]; [cbn in Hres3; exact (Hno _ (eq_sym Hres3))|].
      cbn in Hres3. destruct (k_cap_ok K a3 (dd3 a3)) eqn:Hcap; [|exact (Hno _ (eq_sym Hres3))].
      destruct (ob_caps _ _ _ _ _ _ Hob a3 (dd3 a3) rh Hcap Hoh) as [Hcc' Hcf].
      destruct (HSh Hcc' Hcf) as (c' & Hu & _).
      inversion Hu as [x y _ Hst _|x y z _ Hst _ _]; subst; rewrite Hsh in Hst; discriminate.
    + destruct HSp as (st' & Hhb & _).
      inversion Hhb as [x rc' st'' _ Hst|x y rc' st'' _ Hst Hnp _]; subst;
        rewrite Hsp in Hst; [discriminate|]. injection Hst as <-. exact (Hnp Hend).
    + destruct HSp as (rc1 & st' & Hhb & _).
      inversion Hhb as [x rc' st'' _ Hst|x y rc' st'' _ Hst Hnp _]; subst;
        rewrite Hsp in Hst; [discriminate|]. injection Hst as <-. exact (Hnp Hend).
    + destruct HSp as (rc1 & st' & Hhb & _).
      inversion Hhb as [x rc' st'' _ Hst|x y rc' st'' _ Hst Hnp _]; subst;
        rewrite Hsp in Hst; [discriminate|]. injection Hst as <-. exact (Hnp Hend).
    + exact Hnr3.
    + destruct HSh as (arg & c_h & lv & dd0 & _ & Hnth & _).
      inversion Hnth; subst;
        match goal with H : step R rh = _ |- _ => rewrite Hsh in H; discriminate end.
  - destruct Hinh as [<-|[]]. exact Hoh.
  - destruct Hinh as [<-|[]]. exact Hoh.
  - apply in_map_iff in Hinh. destruct Hinh as [al [<- _]]. exact Hoh.
  - exact Hnr.
  - exact Hinh.
Qed.

(* A doutD return of a call the first pass reaches, from which pdfTeX's run does not halt, makes
   every treatment Outside: CallsCovered puts it in a continuing branch's γ, whose item the fold
   folds, and the fold's soundness (Proofs.v, main) makes the run from it halt. *)
Theorem stuck_outside_gen : forall E O W L R lg Inv same_obs (K : Kernel L R) d c2 rs,
  ObsAdmissible W L R lg Inv same_obs -> Treatment E O W L R lg Inv same_obs K ->
  Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c2 -> doutD L R lg c2 (DRet rs) ->
  ~ Halts R rs -> is_outside (decide_doc L R K d) = true.
Proof.
  intros E O W L R lg Inv same_obs K d c2 rs Ha HT Hr Hd Hnh.
  destruct (is_outside (decide_doc L R K d)) eqn:Hout; [reflexivity|exfalso].
  destruct HT as (Hob & Hdr & _ & _ & _ & _ & Hdab & Hcc).
  pose proof (dr_dec _ _ _ _ Hdr) as Hdec.
  unfold decide_doc in Hout. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hdd).
  unfold max_passes in Hdd. rewrite loop_dec_S in Hdd.
  destruct (over_alts_decided _ _ _ _ _ Hdd) as [Hno _].
  set (r := kpass L R K cfg B (k_init_files K cfg)) in *.
  pose proof (ob_init _ _ _ _ _ _ Hob d cfg B Hp) as Hinit.
  pose proof (doutD_call L R lg _ _ Hd) as Hdc.
  destruct (dec_fold_state E O W L R K Hob Hdec Hdab d cfg B (k_init_files K cfg)
              (io_fs (w_doc_io W d)) r Hp eq_refl Hno Hinit c2 Hr Hdc) as (n' & wl' & acc' & a' & Hg2 & Hf).
  assert (Hl2 : LReached W L R lg c2).
  { exists d, (io_fs (w_doc_io W d)). exact (reach_lreach L R lg _ _ Hr). }
  assert (Hi2 : Inv c2) by exact (lreached_inv W L R lg Inv same_obs Ha c2 Hl2).
  assert (Hb2 : AtBoundary L R c2) by (right; right; right; right; right; exact Hdc).
  destruct (call_case E O W L R lg Inv same_obs K Hob Hdec Ha Hcc B r Hno c2 c2 n'
              (([], a') :: wl') acc' a' Hi2 Hg2 Hb2 (or_introl eq_refl) Hf (reach_refl R c2) _ Hd)
    as (a'' & n'' & wl'' & acc'' & rr & _ & Hres & br & Hbr & Hout').
  destruct br as [w dd|al]; [|destruct Hout'].
  destruct (proj1 (res_branch_cover L R K n'' B wl'' acc'' [] a'' rr r Hno Hres) w dd Hbr)
    as (n1 & wl1 & acc1 & Hin1 & Hf1).
  assert (His : Inv rs) by exact (adm_inv_lower _ _ _ _ _ _ Ha c2 rs Hl2 Hd).
  destruct (proj1 (main E O W L R K Inv (adm_step _ _ _ _ _ _ Ha) (adm_height _ _ _ _ _ _ Ha)
                     Hob B r n1 Hno) wl1 acc1 [] (k_apply K a'' w) rs Hin1 His Hout'
                     (dret_boundary L R lg _ _ Hd) I Hf1) as (rc & st & Hh & _).
  exact (Hnh (ex_intro _ rc (ex_intro _ st Hh))).
Qed.

(* A pdfTeX_L configuration reached by a jump on the first pass, from which pdfTeX's run does not
   halt, breaks LTwinsHalt for every kernel that meets the Obligations and decides d: the first
   pass is one of its passes (KPass). *)
Theorem twins_halt_fails_gen : forall E O W L R lg (K : Kernel L R) d c2 rs,
  Obligations E O W L R K -> is_outside (decide_doc L R K d) = false ->
  Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c2 -> doutD L R lg c2 (DRet rs) ->
  ~ Halts R rs -> ~ LTwinsHalt W L R lg K d.
Proof.
  intros E O W L R lg K d c2 rs Hob Hout Hr Hd Hnh Hth.
  unfold decide_doc in Hout. destruct (k_parse K d) as [[cfg B]|] eqn:Hp; [|discriminate].
  destruct (decide_decided L R K cfg B Hout) as (v & e & Hdd).
  unfold max_passes in Hdd. rewrite loop_dec_S in Hdd.
  destruct (over_alts_decided _ _ _ _ _ Hdd) as [Hno _].
  destruct (k_a0 K cfg (k_init_files K cfg)) as [a|] eqn:Ha0.
  - apply Hnh. apply (Hth (io_fs (w_doc_io W d))).
    + exists cfg, B, (k_init_files K cfg), a. split; [exact Hp|].
      split; [exact (ob_init _ _ _ _ _ _ Hob d cfg B Hp)|exact Ha0].
    + eapply rt_trans; [exact (reach_lreach L R lg _ _ Hr)|exact (jump_lreach L R lg _ _ Hd)].
  - apply (Hno WPreamble). unfold kpass. rewrite Ha0. reflexivity.
Qed.

(* ======================================================================= M. a cause-only split *)

(* §M (review 13, R13K-2): ce0/ce1's shape, on the call family. At d0's call the two legal
   decisions return to runs that fail alike, rc 1 and no PDF, on every pass, with different first
   errors; so d0's graded outcome depends on the decision in its CAUSE only. The KILL holds at the
   cause strength (cm_kill) and fails at the verdict-only strength under every pair (cm_no_kill_v:
   every pdfTeX_L protocol run is VFails 1 false, cm_looprel); every treatment is Outside
   (cm_outside); so under a VERDICT-ONLY ruling d0 is neither PASS nor KILL: GRAY (cm_gray; NOTE.md
   §6). WEAKENING: the strengths conflated (DecisionSplitV's v <> v' replaced by DecisionSplit's
   disjunction), which makes cm_no_kill_v false. *)

Definition cm_err (b : bool) : option ErrInfo := Some (mkErr [if b then 1 else 2] [] None).
Definition cm_own (x : io) : option bool := Some (pre_bit (io_stdin x)).
Definition cm_hout (x : io) : Z * state := (1, hst 1 false (io_fs x) x).
Definition cm_cont (b : bool) (x : io) : option (Z * state) :=
  Some (1, hst (if b then 1 else 2) false (io_fs x) x).
Definition cm_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition cm_ret (_ : io) (_ : bool) : Prop := True.
Definition cm_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rcm : Resumable := Rc cm_own cm_hout cm_cont cm_pout cm_ret cm_halt.
Definition Ecm : Engine := Ec (ct_fin cm_own cm_hout cm_cont cm_pout).

Lemma cm_own_halts : ct_own_halts cm_own cm_cont cm_pout.
Proof. intros x b _ Hc. discriminate. Qed.

Lemma cm_ai7 : ai7_agrees_stmt Ecm Rcm.
Proof. exact (ct_ai7 _ _ _ _ _ _ cm_own_halts). Qed.

(* the kernel that follows pdfTeX's own decision (it may see everything: the preamble's bit) *)
Definition Kcm : Kernel Lsplit Rcm :=
  mkKernel Lsplit Rcm (nat * bool) unit nat nat (option bool) unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (1%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(None, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(Some true, Ends 1 false (cm_err true) 3%nat);
                       (Some false, Ends 1 false (cm_err false) 3%nat)])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some b => Some (Bool.eqb b (snd a)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ pre_bit (io_stdin (sc_io c)) = snd a /\
                (sc_pc c = 3%nat -> sc_bit c = snd a))
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some b => pre_bit (io_stdin (sc_io c)) = b end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rcm d c)
    (fun d => mkInst (e_rev Ecm) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kcm_decides : decide_doc Lsplit Rcm Kcm d0 = KNotReady 1 false (cm_err true).
Proof. vm_compute. reflexivity. Qed.

Lemma kcm_obligations : Obligations Ecm Oh Wtoy Lsplit Rcm Kcm.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact cm_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c [ph b] r Hsk _ (Hpc & Hrd & Hb3) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hrd, Hb3; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Hrd, Hb3; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [exact Hrd|intros H; discriminate].
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [exact Hrd|intros _; exact Hrd].
    + pose proof (Hb3 eq_refl) as Hbit. subst bit.
      destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. cbn.
        exists (hst 1 false (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
        apply hb_now; [exact I|]. cbn. try rewrite <- Hrd. rewrite Hgm. reflexivity.
      * injection Hcs as <- <- <- _. inversion Hpre as [|x1 l1 Hn _]; subst. cbn in Hn, Hgm. cbn.
        exists (hst 2 false (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
        apply hb_now; [exact I|]. cbn. try rewrite <- Hrd. rewrite Hgm. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] [sk args] bb B Hge [pc bit l co x] (Hpc & Hrd & _) _ [_ Hocc].
    cbn in Hpc, Hrd, Hocc. destruct g as [b0|]; injection Hge as <-; cbn.
    + rewrite Hrd. destruct b0, b; cbn; split; intros H; congruence.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph b] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; [reflexivity|]. split; [reflexivity|intros H; discriminate].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kcm_design : DesignRequirements Wtoy Lsplit Rcm Kcm.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kcm_pinned : Pinned Wtoy Lsplit Rcm Kcm.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Definition cm_c2 : SC := mkSC 2 false 1 17 x0.

Lemma cm_reach_c2 : Reach Rcm (start Rcm x0) cm_c2.
Proof. exact (ct_reach_call cm_own cm_hout cm_cont cm_pout cm_ret cm_halt d0 [] 1 17 pos_d0). Qed.

(* every pdfTeX_L pass of d0 fails with rc 1 and no PDF; only its first error moves *)
Lemma cm_lpass : forall lg fs po, LPass Oh Wtoy Lsplit Rcm lg d0 fs po ->
  exists err fs', po = PO 1 false err fs'.
Proof.
  intros lg fs po H.
  destruct (ct_lpass _ _ _ _ _ _ Oh lg d0 fs po H) as (rc & st & -> & [[Ho _]|[[]|[(b & _ & Hc)|(b & _ & _ & Hp)]]]).
  - discriminate Ho.
  - unfold cm_cont in Hc. injection Hc as <- <-. destruct b; do 2 eexists; reflexivity.
  - discriminate Hp.
Qed.

Lemma cm_looprel : forall lg k s v e, LoopRel (LPass Oh Wtoy Lsplit Rcm lg d0) k s v e -> v = VFails 1 false.
Proof.
  intros lg k s v e H. induction H as [k s rc pdf err s' Hp _ _|k s rc pdf err s' v e _ _ _ _ IH
                                      |k s pdf err s' rc2 pdf2 err2 s'' Hp _].
  - destruct (cm_lpass lg _ _ Hp) as (err' & fs' & Heq). injection Heq as -> -> _ _. reflexivity.
  - exact IH.
  - destruct (cm_lpass lg _ _ Hp) as (err' & fs' & Heq). discriminate Heq.
Qed.

(* d0's graded outcome depends on the decision at the call ONLY IN ITS CAUSE: on the last pass of
   the loop, the two returns' runs fail alike (rc 1, no PDF) with different first errors. *)
Theorem cm_split : forall lg, DecisionSplit Ecm Oh Wtoy Lsplit Rcm lg d0.
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lsplit Rcm lg d0 [] (PO 1 false (cm_err true) [])).
  { exists (mkSC 3 true 1 17 x0), 1, (hst 1 false [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact cm_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  assert (Hr : LRunsAs Oh Wtoy Lsplit Rcm lg d0 (RLoop 2) []).
  { cbn. eapply llp_next; [|exact Hp|discriminate|unfold max_passes; lia].
    eapply llp_next; [apply llp_first|exact Hp|discriminate|unfold max_passes; lia]. }
  exists (RLoop 2), [], cm_c2, (DRet (mkSC 3 true 1 17 x0)), (DRet (mkSC 3 false 1 17 x0)).
  split; [exact Hr|]. split; [exact (reach_lreach Lsplit Rcm lg _ _ cm_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply (ct_doutD_ret cm_own cm_hout cm_cont cm_pout cm_ret cm_halt); exact I|].
  exists (VFails 1 false), (cm_err true), (VFails 1 false), (cm_err false).
  split; [exists 1, (hst 1 false [] x0); split; [apply hb_now; [exact I|reflexivity]|];
          apply la_fail_last; [discriminate|reflexivity]|].
  split; [exists 1, (hst 2 false [] x0); split; [apply hb_now; [exact I|reflexivity]|];
          apply la_fail_last; [discriminate|reflexivity]|].
  split; [intros [_ H]; discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
Qed.

Theorem cm_no_split_v : forall lg, ~ DecisionSplitV Ecm Oh Wtoy Lsplit Rcm lg d0.
Proof.
  intros lg (ro & fs & c & o & o' & Hruns & Hl & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & _).
  pose proof (graded_out_lprotocol Ecm Oh Wtoy Lsplit Rcm lg cm_ai7 d0 ro fs c o v e Hruns Hl Hc G1) as H1.
  pose proof (graded_out_lprotocol Ecm Oh Wtoy Lsplit Rcm lg cm_ai7 d0 ro fs c o' v' e' Hruns Hl Hc' G2) as H2.
  apply Hne. rewrite (cm_looprel lg _ _ _ _ H1), (cm_looprel lg _ _ _ _ H2). reflexivity.
Qed.

(* §M (review 13, R13K-2): THE TWO KILL STRENGTHS APART. On d0 the KILL holds at the cause
   strength (ai0c_kill_stmt) and fails at the verdict-only strength (ai0c_kill_v_stmt), under every
   pair; every treatment is Outside; so under a verdict-only ruling d0 is neither PASS nor KILL:
   GRAY (cm_gray). *)
Theorem cm_kill : forall lg,
  ai0c_kill_stmt Ecm Oh Wtoy Lsplit Rcm lg (LReached Wtoy Lsplit Rcm lg) (clos_refl_sym_trans SC (twinD Lsplit Rcm lg)) d0.
Proof.
  intros lg. apply kill_iff_decision_split.
  split; [exact (ct_admissible cm_own cm_hout cm_cont cm_pout cm_ret cm_halt lg)|].
  split; [|exact (cm_split lg)]. exists Kcm.
  split; [exact kcm_obligations|]. split; [exact kcm_design|]. split; [exact kcm_pinned|].
  rewrite kcm_decides. reflexivity.
Qed.

Theorem cm_no_kill_v : forall lg Inv same_obs, ~ ai0c_kill_v_stmt Ecm Oh Wtoy Lsplit Rcm lg Inv same_obs d0.
Proof. intros lg Inv same_obs (_ & _ & Hs & _). exact (cm_no_split_v lg Hs). Qed.

Theorem cm_outside : forall lg Inv same_obs (K : Kernel Lsplit Rcm),
  ObsAdmissible Wtoy Lsplit Rcm lg Inv same_obs -> Treatment Ecm Oh Wtoy Lsplit Rcm lg Inv same_obs K ->
  is_outside (decide_doc Lsplit Rcm K d0) = true.
Proof.
  intros lg Inv same_obs K Ha HT. exact (kill_of_decision_split _ _ _ _ _ lg Inv same_obs d0 Ha (cm_split lg) K HT).
Qed.

Theorem cm_gray : forall lg Inv same_obs battery members, In d0 members ->
  ~ ai0c_pass_stmt Ecm Oh Wtoy Lsplit Rcm lg Inv same_obs battery members /\
  ~ ai0c_kill_v_stmt Ecm Oh Wtoy Lsplit Rcm lg Inv same_obs d0.
Proof.
  intros lg Inv same_obs battery members Hin. split; [|exact (cm_no_kill_v lg Inv same_obs)].
  exact (no_pass_of_split _ _ _ _ _ lg Inv same_obs battery members d0 Hin (cm_split lg)).
Qed.

(* ======================================================================= H (d). rg0/rg1's shape *)

(* §H (d) (review 13, R13K-1): review 13's RG.v and RG2.v, ported to calls. RG: at d0's call the
   bit-clear return halts at once (rc 1, the aux file written: rg1) and the bit-set return, pdfTeX's
   own, steps to build_page's entry and compiles (rg0); from the aux file every pass compiles.
   Every pdfTeX_L protocol run is VCompiles with no cause (rg_lprotocol), so there is no
   DecisionSplit (rg_no_split). VERSION 14's CLASS DECIDES d0: Krg's case at the return BRANCHES
   (an rc-bit end that writes the aux file, or a continuation to the entry), and Krg is a treatment
   (krg_treatment, with CallsCovered: its γ at the return reads no bit), so PASS holds on [d0]
   (rg_pass). WEAKENING, the class back to one-segment ends (version 13's: no Branches case
   cached, CacheNoBranches): every treatment is Outside on d0 under every admissible pair
   (rg_outside13, through nb_outside_gen), so the KILL WITHOUT ITS SPLIT CONJUNCT holds
   (rg_kill_without_split13), the GRAY of review 13. RG2: every pass compiles under both
   decisions, one of which only adds a build_page entry before the halt; the same two results
   (rg2_pass, rg2_outside13, rg2_no_split), and, version 14's PASS MEANING SENTINEL (§D's
   reloc_meaning ported), two different pdfTeX_L runs of d0's pass that end, graded alike as
   pass_meaning says (rg2_meaning). *)

Definition rg_own (x : io) : option bool := Some (pre_bit (io_stdin x)).
Definition rg_hout (x : io) : Z * state := (1, hst 1 false (io_fs x) x).
Definition rg_cont (b : bool) (x : io) : option (Z * state) :=
  match io_fs x, b with [], false => Some (1, hst 1 false [aux1] x) | _, _ => None end.
Definition rg_pout (_ : bool) (x : io) : option (Z * state) := Some (0, hst 0 true [aux1] x).
Definition rg_ret (_ : io) (_ : bool) : Prop := True.
Definition rg_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rrg : Resumable := Rc rg_own rg_hout rg_cont rg_pout rg_ret rg_halt.
Definition Erg : Engine := Ec (ct_fin rg_own rg_hout rg_cont rg_pout).

Lemma rg_own_halts : ct_own_halts rg_own rg_cont rg_pout.
Proof. intros x b _ _ Hp. discriminate. Qed.

Lemma rg_ai7 : ai7_agrees_stmt Erg Rrg.
Proof. exact (ct_ai7 _ _ _ _ _ _ rg_own_halts). Qed.

(* A TREATMENT OF VERSION 14's CLASS that decides d0: Post to the call; at the call, Post to the
   return, whose γ holds BOTH returns (it reads no bit: CallsCovered); at the return, with no aux
   file, a BRANCHING case: an rc-bit end that writes the aux file (rg1's halt) or a continuation to
   build_page's entry (rg0's), ONE of which describes each return's run; with the aux file, Post
   to the entry; at the entry the compiling halt. State: (phase, aux file present). *)
Definition Krg : Kernel Lsplit Rrg :=
  mkKernel Lsplit Rrg (nat * bool) bool nat nat (option bool) unit Doc unit unit
    kparse (fun _ => false) (fun _ f => Some (1%nat, f))
    (fun a w => match w with 2%nat | 3%nat | 4%nat => (w, snd a) | _ => (fst a, true) end)
    (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(None, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(Some false, Branches (BEnd (ARc false 9%nat)) [BPost 4%nat (fun _ => [])]);
                       (Some true, Post 4%nat (fun _ => []))]);
     (mkKey 4%nat [], [(None, Ends 0 true None 9%nat)])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some h => Some (Bool.eqb h (snd a)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some h => io_fs (sc_io c) = files_lo h end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rrg d c)
    (fun d => mkInst (e_rev Erg) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krg_decides : decide_doc Lsplit Rrg Krg d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma krg_obligations : Obligations Erg Oh Wtoy Lsplit Rrg Krg.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rg_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c [ph h] r Hsk _ (Hpc & Hf) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hf; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Hf; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. rewrite Hgm in Hf. destruct h; [discriminate Hf|clear Hf].
        cbn. intros _. destruct bit.
        -- exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
           exists (mkSC 4 true l co x). split; [|split; [apply ct_hist|split]].
           ++ apply until_one; [split; [apply ct_hist|intros g' pk en []]|cbn; unfold rg_cont; rewrite Hgm; reflexivity|].
              right; left. reflexivity.
           ++ intros g' pk en [].
           ++ cbn. split; [reflexivity|exact Hgm].
        -- exists (BEnd (ARc false 9%nat)). split; [left; reflexivity|].
           exists 1, (hst 1 false [aux1] x). split; [|split; reflexivity].
           apply hb_now; [exact I|]. cbn. unfold rg_cont. rewrite Hgm. reflexivity.
      * injection Hcs as <- <- <- _. inversion Hpre as [|x1 l1 Hn _]; subst. cbn in Hn, Hgm.
        cbn. intros _ _. exists (mkSC 4 bit l co x). split; [|split; [apply ct_hist|split]].
        -- apply until_one; [split; [apply ct_hist|intros g' pk en []]| |right; left; reflexivity].
           cbn. unfold rg_cont. rewrite Hgm. reflexivity.
        -- intros g' pk en [].
        -- cbn. split; [reflexivity|exact Hf].
      * destruct pre; discriminate.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn.
      exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; reflexivity]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph h] [sk args] bb B Hge [pc bit l co x] (Hpc & Hf) _ [_ Hocc].
    cbn in Hpc, Hf, Hocc. destruct g as [h0|]; injection Hge as <-; cbn.
    + rewrite Hf. split.
      * intros H. apply files_lo_inj in H. subst. apply Bool.eqb_reflx.
      * intros H. apply Bool.eqb_prop in H. subst. reflexivity.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph h] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; [reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krg_design : DesignRequirements Wtoy Lsplit Rrg Krg.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma krg_pinned : Pinned Wtoy Lsplit Rrg Krg.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Lemma krg_calls : forall lg, CallsCovered Oh Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) Krg.
Proof.
  intros lg B [ph h] c u cs r o _ (Hpc & Hf) [k Hk] Hcut Hlk Hsel Hd.
  destruct c as [pc b l co x]. cbn in Hpc, Hf, Hk. subst ph.
  destruct pc as [|[|[|pc]]]; try discriminate. cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct (ct_doutD _ _ _ _ _ _ lg _ o Hd) as [_ Ho]. destruct o as [c'|rc st]; [|destruct Ho].
  destruct Ho as [Hc' _]. exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Hc'. cbn. split; [reflexivity|exact Hf].
Qed.

Theorem krg_treatment : forall lg,
  Treatment Erg Oh Wtoy Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg lg)) Krg.
Proof.
  intros lg. split; [exact krg_obligations|]. split; [exact krg_design|].
  split; [exact krg_pinned|].
  split; [intros a; apply ct_closed; intros c c' H1 _ _ H4 _ [Hp Hf]; split; congruence|].
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H)|].
  exact (krg_calls lg).
Qed.

Definition rg_c2 : SC := mkSC 2 false 1 17 x0.
Definition rg_r0 : SC := mkSC 3 true 1 17 x0.    (* pdfTeX's own return: rg0's layout *)
Definition rg_r1 : SC := mkSC 3 false 1 17 x0.   (* the other legal decision: rg1's layout *)

Lemma rg_reach_c2 : Reach Rrg (start Rrg x0) rg_c2.
Proof. exact (ct_reach_call rg_own rg_hout rg_cont rg_pout rg_ret rg_halt d0 [] 1 17 pos_d0). Qed.

Lemma rg_lpass : forall lg fs po, LPass Oh Wtoy Lsplit Rrg lg d0 fs po ->
  po = PO 0 true None [aux1] \/ (fs = [] /\ po = PO 1 false hl_err [aux1]).
Proof.
  intros lg fs po H.
  destruct (ct_lpass _ _ _ _ _ _ Oh lg d0 fs po H) as (rc & st & -> & [[Ho _]|[[]|[(b & _ & Hc)|(b & _ & _ & Hp)]]]).
  - discriminate Ho.
  - unfold rg_cont in Hc. change (io_fs (pass_io Wtoy d0 fs)) with fs in Hc.
    destruct fs as [|f fs']; [|discriminate]. destruct b; [discriminate|].
    injection Hc as <- <-. right. split; reflexivity.
  - unfold rg_pout in Hp. injection Hp as <- <-. left. reflexivity.
Qed.

Lemma rg_loop_aux : forall lg k v e, LoopRel (LPass Oh Wtoy Lsplit Rrg lg d0) k [aux1] v e ->
  v = VCompiles /\ e = None.
Proof.
  intros lg k v e H. inversion H as [k0 s rc pdf err s' Hp Hrc Hk|k0 s rc pdf err s' v0 e0 Hp Hrc Hk Hl
                                    |k0 s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; subst.
  - destruct (rg_lpass lg _ _ Hp) as [Heq|[Heq _]]; [injection Heq as -> _ _ _; contradiction|discriminate].
  - destruct (rg_lpass lg _ _ Hp) as [Heq|[Heq _]]; [injection Heq as -> _ _ _; contradiction|discriminate].
  - destruct (rg_lpass lg _ _ Hp) as [Heq|[Heq _]]; [|discriminate]. injection Heq as _ _ ->.
    destruct (rg_lpass lg _ _ Hp2) as [Heq2|[Heq2 _]]; [|discriminate].
    injection Heq2 as -> -> -> _. auto.
Qed.

(* every pdfTeX_L run of d0's protocol compiles, with no cause *)
Theorem rg_lprotocol : forall lg v e, LProtocol Oh Wtoy Lsplit Rrg lg d0 v e -> v = VCompiles /\ e = None.
Proof.
  intros lg v e H. unfold LProtocol in H. change (io_fs (w_doc_io Wtoy d0)) with (@nil (list Z * list Z)) in H.
  inversion H as [k0 s rc pdf err s' Hp Hrc Hk|k0 s rc pdf err s' v0 e0 Hp Hrc Hk Hl
                 |k0 s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; subst.
  - unfold max_passes in Hk. lia.
  - destruct (rg_lpass lg _ _ Hp) as [Heq|[_ Heq]]; injection Heq as -> _ _ ->; [contradiction|].
    exact (rg_loop_aux lg 1 v e Hl).
  - destruct (rg_lpass lg _ _ Hp) as [Heq|[_ Heq]]; [injection Heq as _ _ ->|discriminate].
    destruct (rg_lpass lg _ _ Hp2) as [Heq2|[Heq2 _]]; [|discriminate].
    injection Heq2 as -> -> -> _. auto.
Qed.

Theorem rg_no_split : forall lg, ~ DecisionSplit Erg Oh Wtoy Lsplit Rrg lg d0.
Proof.
  intros lg Hs. destruct (split_runs Erg Oh Wtoy Lsplit Rrg lg rg_ai7 d0 Hs)
    as (v & e & v' & e' & H1 & H2 & Hne).
  destruct (rg_lprotocol lg _ _ H1) as [-> ->]. destruct (rg_lprotocol lg _ _ H2) as [-> ->].
  exact (Hne (conj eq_refl eq_refl)).
Qed.

(* §H (d) (review 13, R13K-1): rg0/rg1's shape. Version 14's class DECIDES d0 (Krg, a branching
   case at the return), so PASS holds on [d0]; under version 13's class (no Branches case cached)
   every treatment is Outside, under every admissible pair, and the KILL without its split
   conjunct holds (rg_kill_without_split13), the split conjunct being false (rg_no_split). *)
Theorem rg_pass : forall lg,
  ai0c_pass_stmt Erg Oh Wtoy Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg lg)) [] [d0].
Proof.
  intros lg. split; [exact (ct_admissible rg_own rg_hout rg_cont rg_pout rg_ret rg_halt lg)|].
  exists Krg. split; [exact (krg_treatment lg)|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (proj1 (ct_reaches_body rg_own rg_hout rg_cont rg_pout rg_ret rg_halt Krg))|].
  split; [|rewrite krg_decides; reflexivity].
  intros fs _ c Hl. split; [|exact (ct_no_dstuck rg_own rg_hout rg_cont rg_pout rg_ret rg_halt lg d0 fs c eq_refl eq_refl Hl)].
  apply (ct_cr_halts rg_own rg_hout rg_cont rg_pout rg_ret rg_halt)
    with (x := pass_io Wtoy d0 fs); [intros x b _ _ Hp; discriminate|].
  exact (ct_lreach_cr _ _ _ _ _ _ lg _ _ Hl).
Qed.

Theorem rg_outside13 : forall lg Inv same_obs (K : Kernel Lsplit Rrg),
  ObsAdmissible Wtoy Lsplit Rrg lg Inv same_obs -> Treatment Erg Oh Wtoy Lsplit Rrg lg Inv same_obs K ->
  CacheNoBranches Lsplit Rrg K -> is_outside (decide_doc Lsplit Rrg K d0) = true.
Proof.
  intros lg Inv same_obs K Ha HT Hnb.
  apply (nb_outside_gen Erg Oh Wtoy Lsplit Rrg lg Inv same_obs K d0 rg_c2 rg_r1 rg_r0
           (mkSC 4 true 1 17 x0) 1 (hst 1 false [aux1] x0) Ha HT Hnb rg_reach_c2).
  - apply (ct_doutD_ret rg_own rg_hout rg_cont rg_pout rg_ret rg_halt). exact I.
  - apply (ct_doutD_ret rg_own rg_hout rg_cont rg_pout rg_ret rg_halt). exact I.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Theorem rg_kill_without_split13 : forall lg,
  ObsAdmissible Wtoy Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg lg)) /\
  (exists K0 : Kernel Lsplit Rrg,
     Obligations Erg Oh Wtoy Lsplit Rrg K0 /\ DesignRequirements Wtoy Lsplit Rrg K0 /\
     Pinned Wtoy Lsplit Rrg K0 /\ is_outside (decide_doc Lsplit Rrg K0 d0) = false) /\
  (forall K : Kernel Lsplit Rrg,
     Treatment Erg Oh Wtoy Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg lg)) K ->
     CacheNoBranches Lsplit Rrg K -> is_outside (decide_doc Lsplit Rrg K d0) = true) /\
  ~ DecisionSplit Erg Oh Wtoy Lsplit Rrg lg d0.
Proof.
  intros lg. pose proof (ct_admissible rg_own rg_hout rg_cont rg_pout rg_ret rg_halt lg) as Ha.
  split; [exact Ha|]. split.
  - exists Krg. split; [exact krg_obligations|]. split; [exact krg_design|].
    split; [exact krg_pinned|rewrite krg_decides; reflexivity].
  - split; [|exact (rg_no_split lg)]. intros K HT Hnb. exact (rg_outside13 lg _ _ K Ha HT Hnb).
Qed.

(* RG2.v: every pass compiles under every layout; the decision only adds one build_page entry
   before the halt. Version 14's class decides it (a branching case: an exact end or a
   continuation to the entry); version 13's makes every treatment Outside. And THE PASS MEANING
   SENTINEL of version 14 (§D's, ported): two DIFFERENT pdfTeX_L runs of d0's pass, one through
   the entry and one halting at the return, are graded alike, as pass_meaning says. *)
Definition rg2_cont (b : bool) (x : io) : option (Z * state) :=
  if b then None else Some (0, hst 0 true (io_fs x) x).
Definition rg2_pout (_ : bool) (x : io) : option (Z * state) := Some (0, hst 0 true (io_fs x) x).

Definition Rrg2 : Resumable := Rc rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt.
Definition Erg2 : Engine := Ec (ct_fin rg_own rg_hout rg2_cont rg2_pout).

Lemma rg2_own_halts : ct_own_halts rg_own rg2_cont rg2_pout.
Proof. intros x b _ _ Hp. discriminate. Qed.

Lemma rg2_ai7 : ai7_agrees_stmt Erg2 Rrg2.
Proof. exact (ct_ai7 _ _ _ _ _ _ rg2_own_halts). Qed.

Definition Krg2 : Kernel Lsplit Rrg2 :=
  mkKernel Lsplit Rrg2 nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rrg2 d c)
    (fun d => mkInst (e_rev Erg2) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krg2_decides : decide_doc Lsplit Rrg2 Krg2 d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma krg2_obligations : Obligations Erg2 Oh Wtoy Lsplit Rrg2 Krg2.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rg2_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply ct_hist|split]].
        -- apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true (io_fs x) x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krg2_design : DesignRequirements Wtoy Lsplit Rrg2 Krg2.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma krg2_calls : forall lg, CallsCovered Oh Lsplit Rrg2 lg (LReached Wtoy Lsplit Rrg2 lg) Krg2.
Proof.
  intros lg B ph c u cs r o _ Hpc [k Hk] Hcut Hlk Hsel Hd.
  destruct c as [pc b l co x]. cbn in Hpc, Hk. subst ph.
  destruct pc as [|[|[|pc]]]; try discriminate. cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct (ct_doutD _ _ _ _ _ _ lg _ o Hd) as [_ Ho]. destruct o as [c'|rc st]; [|destruct Ho].
  destruct Ho as [Hc' _]. exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Hc'. reflexivity.
Qed.

Theorem krg2_treatment : forall lg,
  Treatment Erg2 Oh Wtoy Lsplit Rrg2 lg (LReached Wtoy Lsplit Rrg2 lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg2 lg)) Krg2.
Proof.
  intros lg. split; [exact krg2_obligations|]. split; [exact krg2_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H)|].
  split; [intros a; apply ct_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H)|].
  exact (krg2_calls lg).
Qed.

Definition rg2_r0 : SC := mkSC 3 true 1 17 x0.
Definition rg2_r1 : SC := mkSC 3 false 1 17 x0.

Lemma rg2_reach_c2 : Reach Rrg2 (start Rrg2 x0) rg_c2.
Proof. exact (ct_reach_call rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt d0 [] 1 17 pos_d0). Qed.

Lemma rg2_lpass : forall lg fs po, LPass Oh Wtoy Lsplit Rrg2 lg d0 fs po -> po = PO 0 true None fs.
Proof.
  intros lg fs po H.
  destruct (ct_lpass _ _ _ _ _ _ Oh lg d0 fs po H) as (rc & st & -> & [[Ho _]|[[]|[(b & _ & Hc)|(b & _ & _ & Hp)]]]).
  - discriminate Ho.
  - unfold rg2_cont in Hc. destruct b; [discriminate|]. injection Hc as <- <-. reflexivity.
  - unfold rg2_pout in Hp. injection Hp as <- <-. reflexivity.
Qed.

Theorem rg2_lprotocol : forall lg v e, LProtocol Oh Wtoy Lsplit Rrg2 lg d0 v e -> v = VCompiles /\ e = None.
Proof.
  intros lg v e H. unfold LProtocol in H.
  inversion H as [k0 s rc pdf err s' Hp Hrc Hk|k0 s rc pdf err s' v0 e0 Hp Hrc Hk Hl
                 |k0 s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; subst.
  - unfold max_passes in Hk. lia.
  - apply rg2_lpass in Hp. injection Hp as -> _ _ _. contradiction.
  - apply rg2_lpass in Hp2. injection Hp2 as -> -> -> _. auto.
Qed.

Theorem rg2_no_split : forall lg, ~ DecisionSplit Erg2 Oh Wtoy Lsplit Rrg2 lg d0.
Proof.
  intros lg Hs. destruct (split_runs Erg2 Oh Wtoy Lsplit Rrg2 lg rg2_ai7 d0 Hs)
    as (v & e & v' & e' & H1 & H2 & Hne).
  destruct (rg2_lprotocol lg _ _ H1) as [-> ->]. destruct (rg2_lprotocol lg _ _ H2) as [-> ->].
  exact (Hne (conj eq_refl eq_refl)).
Qed.

Theorem rg2_pass : forall lg,
  ai0c_pass_stmt Erg2 Oh Wtoy Lsplit Rrg2 lg (LReached Wtoy Lsplit Rrg2 lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg2 lg)) [] [d0].
Proof.
  intros lg. split; [exact (ct_admissible rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt lg)|].
  exists Krg2. split; [exact (krg2_treatment lg)|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (proj1 (ct_reaches_body rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt Krg2))|].
  split; [|rewrite krg2_decides; reflexivity].
  intros fs _ c Hl. split; [|exact (ct_no_dstuck rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt lg d0 fs c eq_refl eq_refl Hl)].
  apply (ct_cr_halts rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt)
    with (x := pass_io Wtoy d0 fs); [intros x b _ _ Hp; discriminate|].
  exact (ct_lreach_cr _ _ _ _ _ _ lg _ _ Hl).
Qed.

Theorem rg2_outside13 : forall lg Inv same_obs (K : Kernel Lsplit Rrg2),
  ObsAdmissible Wtoy Lsplit Rrg2 lg Inv same_obs -> Treatment Erg2 Oh Wtoy Lsplit Rrg2 lg Inv same_obs K ->
  CacheNoBranches Lsplit Rrg2 K -> is_outside (decide_doc Lsplit Rrg2 K d0) = true.
Proof.
  intros lg Inv same_obs K Ha HT Hnb.
  apply (nb_outside_gen Erg2 Oh Wtoy Lsplit Rrg2 lg Inv same_obs K d0 rg_c2 rg2_r1 rg2_r0
           (mkSC 4 true 1 17 x0) 0 (hst 0 true [] x0) Ha HT Hnb rg2_reach_c2).
  - apply (ct_doutD_ret rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt). exact I.
  - apply (ct_doutD_ret rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt). exact I.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

(* THE PASS MEANING SENTINEL (version 14; §D's reloc_meaning ported): d0's first pass has two
   DIFFERENT pdfTeX_L runs that end, one through build_page's entry (pdfTeX's own) and one halting
   at the other return; Krg2 is a treatment that decides d0; and, as pass_meaning says, every
   pdfTeX_L run of d0's protocol has Krg2's verdict and cause. Version 15, part 2 (review 14,
   R14C-1): each jump is LStep's own disjunct, written out (rt_step, right, the call's dcall, the
   doutD return), not through Proofs.v's jump_lreach, so a pdfTeX_L whose jump also needs a
   decision RETURN (version 13's, review 14's jumpret plant) is refused here, at this sentinel:
   rg_c2 is a call and no return. *)
Theorem rg2_meaning : forall lg,
  rg2_r0 <> rg2_r1 /\
  LReach Lsplit Rrg2 lg (start Rrg2 x0) rg2_r0 /\ LReach Lsplit Rrg2 lg (start Rrg2 x0) rg2_r1 /\
  LEnds Lsplit Rrg2 lg (mkSC 4 true 1 17 x0) 0 (hst 0 true [] x0) /\
  LEnds Lsplit Rrg2 lg rg2_r1 0 (hst 0 true [] x0) /\
  pass_meaning_stmt Oh Wtoy Lsplit Rrg2 lg Krg2 d0.
Proof.
  intros lg. split; [discriminate|].
  assert (Hj : forall b, doutD Lsplit Rrg2 lg rg_c2 (DRet (mkSC 3 b 1 17 x0))).
  { intros b. apply (ct_doutD_ret rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt). exact I. }
  split; [eapply rt_trans; [exact (reach_lreach Lsplit Rrg2 lg _ _ rg2_reach_c2)|];
          apply rt_step; right; split; [cbn; discriminate|exact (Hj true)]|].
  split; [eapply rt_trans; [exact (reach_lreach Lsplit Rrg2 lg _ _ rg2_reach_c2)|];
          apply rt_step; right; split; [cbn; discriminate|exact (Hj false)]|].
  split; [left; reflexivity|]. split; [left; reflexivity|].
  exact (pass_meaning _ _ _ _ _ lg _ _ Krg2 d0 (ct_admissible rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt lg)
           (krg2_treatment lg)).
Qed.

(* ======================================================================= A, ported. a Stuck return *)

Definition sa_own (_ : io) : option bool := Some true.
Definition sa_hout (x : io) : Z * state := (1, hst 1 false (io_fs x) x).
Definition sa_cont (b : bool) (x : io) : option (Z * state) :=
  if b then Some (0, hst 0 true (io_fs x) x) else None.
Definition sa_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition sa_ret (_ : io) (_ : bool) : Prop := True.
Definition sa_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rsa : Resumable := Rc sa_own sa_hout sa_cont sa_pout sa_ret sa_halt.
Definition Esa : Engine := Ec (ct_fin sa_own sa_hout sa_cont sa_pout).

Lemma sa_own_halts : ct_own_halts sa_own sa_cont sa_pout.
Proof. intros x b Ho Hc. injection Ho as <-. discriminate. Qed.

Lemma sa_ai7 : ai7_agrees_stmt Esa Rsa.
Proof. exact (ct_ai7 _ _ _ _ _ _ sa_own_halts). Qed.

(* the kernel that follows pdfTeX's own run (review 7's K0s shape): at the return, the
   compiling halt; its γ there holds pdfTeX's own return only *)
Definition Ksa : Kernel Lsplit Rsa :=
  mkKernel Lsplit Rsa nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a /\ (sc_pc c = 3%nat -> sc_bit c = true))
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rsa d c)
    (fun d => mkInst (e_rev Esa) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma ksa_decides : decide_doc Lsplit Rsa Ksa d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma ksa_obligations : Obligations Esa Oh Wtoy Lsplit Rsa Ksa.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact sa_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ [Hpc Hb3] _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hb3; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Hb3; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * split; [reflexivity|intros H; discriminate].
    + intros _ _. exists (mkSC 3 true l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * split; reflexivity.
    + rewrite (Hb3 eq_refl).
      exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c [Hpc _] _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. split; [reflexivity|intros H; discriminate].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma ksa_design : DesignRequirements Wtoy Lsplit Rsa Ksa.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma ksa_pinned : Pinned Wtoy Lsplit Rsa Ksa.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Definition sa_c2 : SC := mkSC 2 false 1 17 x0.
Definition sa_r1 : SC := mkSC 3 false 1 17 x0.   (* the other legal decision's return: Stuck *)

Lemma sa_reach_c2 : Reach Rsa (start Rsa x0) sa_c2.
Proof. exact (ct_reach_call sa_own sa_hout sa_cont sa_pout sa_ret sa_halt d0 [] 1 17 pos_d0). Qed.

Lemma sa_jump : forall lg, doutD Lsplit Rsa lg sa_c2 (DRet sa_r1).
Proof. intros lg. apply (ct_doutD_ret sa_own sa_hout sa_cont sa_pout sa_ret sa_halt). exact I. Qed.

(* from the other return the run is STUCK at build_page's entry, and no pdfTeX_L run ends *)
Lemma sa_r1_stuck : forall l co x, ~ Halts Rsa (mkSC 3 false l co x).
Proof.
  intros l co x (code & st & H).
  inversion H as [c rc st' _ Hs|c c1 rc st' _ Hs _ H1]; subst; cbn in Hs; [discriminate|].
  injection Hs as <-.
  inversion H1 as [c rc st' _ Hs|c c1' rc st' _ Hs _ _]; subst; cbn in Hs; discriminate.
Qed.

Lemma sa_r1_lhalts : forall lg l co x, ~ LHalts Lsplit Rsa lg (mkSC 3 false l co x).
Proof.
  intros lg l co x (c_e & code & st & Hl & He).
  assert (Hin : forall a y, LReach Lsplit Rsa lg a y ->
            (a = mkSC 3 false l co x \/ a = mkSC 4 false l co x) ->
            y = mkSC 3 false l co x \/ y = mkSC 4 false l co x).
  { intros a y Hy. induction Hy as [a b [Hs|[Hc _]]|a|a b z _ IH1 _ IH2]; intros Ha.
    - destruct Ha as [->| ->]; cbn in Hs; [injection Hs as <-; right; reflexivity|discriminate].
    - destruct Ha as [->| ->]; exfalso; apply Hc; reflexivity.
    - exact Ha.
    - exact (IH2 (IH1 Ha)). }
  destruct (Hin _ _ Hl (or_introl eq_refl)) as [->| ->];
    destruct He as [Hh|[Hc _]]; try discriminate Hh; apply Hc; reflexivity.
Qed.

Lemma sa_lreached_r1 : forall lg, LReached Wtoy Lsplit Rsa lg sa_r1.
Proof.
  intros lg. exists d0, []. eapply rt_trans; [exact (reach_lreach Lsplit Rsa lg _ _ sa_reach_c2)|].
  exact (jump_lreach Lsplit Rsa lg _ _ (sa_jump lg)).
Qed.

(* §A, PORTED (review 13, R13C-1): on d0's first pass the call's other legal decision returns to
   a configuration from which pdfTeX's run is STUCK (sa_r1), and pdfTeX_L reaches it by the jump.
   Version 14 refutes every PASS listing d0 TWICE: through LTwinsHalt, which every kernel that
   decides d0 breaks (sa_twins_halt_fails: review 7's R7C-1 guard), and through CallsCovered, which
   makes every treatment Outside on d0 (sa_outside: the return is in a continuing branch's γ, and
   the fold's soundness makes the run from it halt). So review 13's lt2 weakening of LTwinsHalt
   (pdfTeX's own reached configurations only) ALONE does not bring the PASS back; with CallsCovered
   dropped too it does (sa_weak). *)
Theorem sa_twins_halt_fails : forall lg (K : Kernel Lsplit Rsa),
  Obligations Esa Oh Wtoy Lsplit Rsa K -> is_outside (decide_doc Lsplit Rsa K d0) = false ->
  ~ LTwinsHalt Wtoy Lsplit Rsa lg K d0.
Proof.
  intros lg K Hob Hout. exact (twins_halt_fails_gen Esa Oh Wtoy Lsplit Rsa lg K d0 sa_c2 sa_r1 Hob Hout
                                 sa_reach_c2 (sa_jump lg) (sa_r1_stuck 1 17 x0)).
Qed.

Theorem sa_outside : forall lg Inv same_obs (K : Kernel Lsplit Rsa),
  ObsAdmissible Wtoy Lsplit Rsa lg Inv same_obs -> Treatment Esa Oh Wtoy Lsplit Rsa lg Inv same_obs K ->
  is_outside (decide_doc Lsplit Rsa K d0) = true.
Proof.
  intros lg Inv same_obs K Ha HT.
  exact (stuck_outside_gen Esa Oh Wtoy Lsplit Rsa lg Inv same_obs K d0 sa_c2 sa_r1 Ha HT
           sa_reach_c2 (sa_jump lg) (sa_r1_stuck 1 17 x0)).
Qed.

Theorem sa_no_pass : forall lg Inv same_obs battery members, In d0 members ->
  ~ ai0c_pass_stmt Esa Oh Wtoy Lsplit Rsa lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin [_ [K [[Hob _] [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d0 Hin) as [_ [Hth Hd]].
  exact (sa_twins_halt_fails lg K Hob Hd Hth).
Qed.

(* THE WEAKENINGS: Ksa meets every conjunct of the Treatment but CallsCovered, which it breaks,
   decides d0, and every configuration pdfTeX's OWN run of a pass reaches halts (review 13's lt2
   form of LTwinsHalt), while version 14's LTwinsHalt fails. *)
Theorem sa_weak : forall lg,
  Obligations Esa Oh Wtoy Lsplit Rsa Ksa /\ DesignRequirements Wtoy Lsplit Rsa Ksa /\
  Pinned Wtoy Lsplit Rsa Ksa /\
  (forall a, ObsClosed Lsplit Rsa lg (LReached Wtoy Lsplit Rsa lg) (clos_refl_sym_trans SC (twinD Lsplit Rsa lg)) (k_gamma Ksa a)) /\
  (forall B u, ObsClosed Lsplit Rsa lg (LReached Wtoy Lsplit Rsa lg) (clos_refl_sym_trans SC (twinD Lsplit Rsa lg)) (k_occurs Ksa B u)) /\
  (forall key cs, In (key, cs) (k_cache Ksa) ->
     ObsClosed Lsplit Rsa lg (LReached Wtoy Lsplit Rsa lg) (clos_refl_sym_trans SC (twinD Lsplit Rsa lg)) (KeyHolds Lsplit Rsa Ksa key)) /\
  DecAfterBody Wtoy Lsplit Rsa Ksa /\
  ~ CallsCovered Oh Lsplit Rsa lg (LReached Wtoy Lsplit Rsa lg) Ksa /\
  decide_doc Lsplit Rsa Ksa d0 = KReady /\
  (forall fs, KPass Lsplit Rsa Ksa d0 fs ->
     forall c, Reach Rsa (start Rsa (pass_io Wtoy d0 fs)) c -> Halts Rsa c) /\
  ~ LTwinsHalt Wtoy Lsplit Rsa lg Ksa d0.
Proof.
  intros lg. split; [exact ksa_obligations|]. split; [exact ksa_design|].
  split; [exact ksa_pinned|].
  split.
  { intros a c c' _ _ Hs Hh [Hpc Hb]. destruct (ct_rst_pos _ _ _ _ _ _ lg c c' Hs) as (H1 & H2 & H3 & H4).
    split; [congruence|]. intros H3'. destruct c' as [pc' b' l' co' x']. cbn in H1, H2, H3, H4, H3' |- *.
    subst pc'. rewrite H3' in Hh. destruct b'; [reflexivity|]. exfalso. exact (sa_r1_lhalts lg l' co' x' Hh). }
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H)|].
  split.
  { intros Hcc.
    assert (Hi : LReached Wtoy Lsplit Rsa lg sa_c2).
    { exists d0, []. exact (reach_lreach Lsplit Rsa lg _ _ sa_reach_c2). }
    assert (Hg : k_gamma Ksa 2%nat sa_c2) by (split; [reflexivity|intros H; discriminate]).
    destruct (Hcc tt 2%nat sa_c2 (mkSeg 2%nat []) [(tt, Post 3%nat (fun _ => []))]
                (Post 3%nat (fun _ => [])) _ Hi Hg
                (ex_intro _ DLine eq_refl) eq_refl eq_refl eq_refl (sa_jump lg)) as (br & [<-|[]] & Hout).
    destruct Hout as [_ Hb]. cbn in Hb. specialize (Hb eq_refl). discriminate Hb. }
  split; [exact ksa_decides|].
  split; [|exact (sa_twins_halt_fails lg Ksa ksa_obligations ltac:(rewrite ksa_decides; reflexivity))].
  intros fs _ c Hr.
  destruct (hb_reach Rsa _ _ _ _ _ (ct_halts_from_start sa_own sa_hout sa_cont sa_pout sa_ret sa_halt
                                       sa_own_halts (pass_io Wtoy d0 fs))) as [x [Hx Hx']].
  exists (fst (ct_fin sa_own sa_hout sa_cont sa_pout (pass_io Wtoy d0 fs))),
         (snd (ct_fin sa_own sa_hout sa_cont sa_pout (pass_io Wtoy d0 fs))).
  exact (reach_hb Rsa _ _ _ _ (reach_halt_after Rsa _ _ Hr _ _ _ Hx Hx') Hx').
Qed.

(* And the KILL's SPLIT CONJUNCT is load-bearing under version 14: on d0 every pdfTeX_L run that
   ends compiles (the Stuck one never ends), so there is no DecisionSplit, while every treatment is
   Outside (sa_outside) and Ksa, a pinned kernel meeting the Obligations and the DesignRequirements,
   decides d0: the KILL WITHOUT ITS SPLIT CONJUNCT holds (sa_kill_without_split). WEAKENING: the
   split conjunct made True, under which d0, whose graded outcome no layout changes, is a KILL. *)
Lemma sa_lpass : forall lg fs po, LPass Oh Wtoy Lsplit Rsa lg d0 fs po -> po = PO 0 true None fs.
Proof.
  intros lg fs po H.
  destruct (ct_lpass _ _ _ _ _ _ Oh lg d0 fs po H) as (rc & st & -> & [[Ho _]|[[]|[(b & _ & Hc)|(b & _ & _ & Hp)]]]).
  - discriminate Ho.
  - unfold sa_cont in Hc. destruct b; [|discriminate]. injection Hc as <- <-. reflexivity.
  - discriminate Hp.
Qed.

Theorem sa_lprotocol : forall lg v e, LProtocol Oh Wtoy Lsplit Rsa lg d0 v e -> v = VCompiles /\ e = None.
Proof.
  intros lg v e H. unfold LProtocol in H.
  inversion H as [k0 s rc pdf err s' Hp Hrc Hk|k0 s rc pdf err s' v0 e0 Hp Hrc Hk Hl
                 |k0 s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; subst.
  - unfold max_passes in Hk. lia.
  - apply sa_lpass in Hp. injection Hp as -> _ _ _. contradiction.
  - apply sa_lpass in Hp2. injection Hp2 as -> -> -> _. auto.
Qed.

Theorem sa_no_split : forall lg, ~ DecisionSplit Esa Oh Wtoy Lsplit Rsa lg d0.
Proof.
  intros lg Hs. destruct (split_runs Esa Oh Wtoy Lsplit Rsa lg sa_ai7 d0 Hs)
    as (v & e & v' & e' & H1 & H2 & Hne).
  destruct (sa_lprotocol lg _ _ H1) as [-> ->]. destruct (sa_lprotocol lg _ _ H2) as [-> ->].
  exact (Hne (conj eq_refl eq_refl)).
Qed.

Theorem sa_kill_without_split : forall lg,
  ObsAdmissible Wtoy Lsplit Rsa lg (LReached Wtoy Lsplit Rsa lg) (clos_refl_sym_trans SC (twinD Lsplit Rsa lg)) /\
  (exists K0 : Kernel Lsplit Rsa,
     Obligations Esa Oh Wtoy Lsplit Rsa K0 /\ DesignRequirements Wtoy Lsplit Rsa K0 /\
     Pinned Wtoy Lsplit Rsa K0 /\ is_outside (decide_doc Lsplit Rsa K0 d0) = false) /\
  (forall K : Kernel Lsplit Rsa,
     Treatment Esa Oh Wtoy Lsplit Rsa lg (LReached Wtoy Lsplit Rsa lg) (clos_refl_sym_trans SC (twinD Lsplit Rsa lg)) K ->
     is_outside (decide_doc Lsplit Rsa K d0) = true) /\
  ~ DecisionSplit Esa Oh Wtoy Lsplit Rsa lg d0.
Proof.
  intros lg. pose proof (ct_admissible sa_own sa_hout sa_cont sa_pout sa_ret sa_halt lg) as Ha.
  split; [exact Ha|]. split.
  - exists Ksa. split; [exact ksa_obligations|]. split; [exact ksa_design|].
    split; [exact ksa_pinned|rewrite ksa_decides; reflexivity].
  - split; [|exact (sa_no_split lg)]. intros K HT. exact (sa_outside lg _ _ K Ha HT).
Qed.

(* ======================================================================= B, C and F under version 14 *)

(* VERSION 14, PART 2B: §B's, §C's and §F's discriminations restated over version 14's statements.
   §B's and §C's toys have no decision call (dcall None), so version 14's pdfTeX_L is pdfTeX there
   (Proofs.v's nocall lemmas): ReachesBody's every-pass clause still refutes the two-pass PASS
   (two_pass_refuted14) while K2 is a version 14 treatment deciding d2 with halting pdfTeX_L
   configurations and a body start on its first pass (only_every_pass_fails14); Kill68's
   no-layout KILL is refuted by either upper bound (kill68_refuted14, kill68_not_admissible14) and,
   with no call, by its split conjunct (kill68_no_split14), K0b meeting version 14's
   DesignRequirements (kill68_rest14). §F on Split.v's toy under version 14: obs_wide relates d0's
   body start to d1's, which no chain of version 14's twinD joins (twinD keeps the io:
   split_twin_io14), so adm_obs_upper refutes the KILL stated under it (wide_refuted14), while
   obs_wide contains twinD on LReached, keeps what adm_keeps asks, K0 decides d0 and d0's
   DecisionSplit holds (wide_rest14). *)

Lemma i2_admissible14 : forall lg, ObsAdmissible Wtoy L2 Rtoy lg I2 (@eq (conf Rtoy)).
Proof.
  intros lg. constructor.
  - intros d fs. exists d, fs. constructor.
  - intros c c1 [d [fs Hr]] Hs. exists d, fs. exact (reach_snoc _ _ _ _ Hr Hs).
  - intros c c1 _ Hs. apply (deep_height Etoy L2 2%nat); [|exact Hs].
    intros st. eexists. split; reflexivity.
  - intros c c' _ Hd. exfalso. exact (nocall_doutD L2 Rtoy lg (fun _ => eq_refl) _ _ Hd).
  - intros c [d [fs Hr]]. exists d, fs. exact (reach_lreach L2 Rtoy lg _ _ Hr).
  - intros c; reflexivity.
  - intros c c' H; symmetry; exact H.
  - intros c1 c2 c3 H1 H2; congruence.
  - intros c c' _ _ Ht. exfalso. exact (nocall_twinD L2 Rtoy lg (fun _ => eq_refl) _ _ Ht).
  - intros c c' _ _ <-. apply rst_refl.
  - intros c c' <-. apply keeps_refl.
Qed.

Theorem k2_treatment14 : forall lg, Treatment Etoy O2 Wtoy L2 Rtoy lg I2 (@eq (conf Rtoy)) K2.
Proof.
  intros lg. split; [exact k2_obligations|].
  split; [destruct k2_design; constructor; try assumption; exact (nocall_call_segments L2 Rtoy K2 (fun _ => eq_refl))|].
  split; [exact k2_pinned|].
  split; [intros a c c' _ _ <- _ H; exact H|]. split; [intros B u c c' _ _ <- _ H; exact H|].
  split; [intros key cs _ c c' _ _ <- _ H; exact H|].
  split; [exact (nocall_after_body Wtoy L2 Rtoy K2 (fun _ => eq_refl))|].
  exact (nocall_calls_covered O2 L2 Rtoy lg I2 K2 (fun _ => eq_refl)).
Qed.

Theorem two_pass_refuted14 : forall lg Inv same_obs battery,
  ~ ai0c_pass_stmt Etoy O2 Wtoy L2 Rtoy lg Inv same_obs battery [d2].
Proof.
  intros lg Inv same_obs battery [_ [K [[Hob _] [_ Hm]]]].
  destruct (Forall_inv Hm) as [[_ Hall] [_ Ho]].
  destruct (decided_kpass_next Etoy O2 Wtoy L2 Rtoy K Hob d2 Ho) as (rc & pdf & err & fs & Hpass & Hk).
  assert (Hfs : fs = fs1).
  { destruct Hpass as (fuel & code & st & _ & Heq). injection Heq as _ _ _ ->. reflexivity. }
  subst fs. destruct (Hall fs1 Hk) as [c [Hr Hb]].
  pose proof (rtoy_reach_fst _ _ Hr) as Hf. destruct c as [x n]. cbn in Hf. subst x.
  exact (l2_no_body_from_fs1 d2 n Hb).
Qed.

Theorem only_every_pass_fails14 : forall lg,
  ObsAdmissible Wtoy L2 Rtoy lg I2 (@eq (conf Rtoy)) /\
  Treatment Etoy O2 Wtoy L2 Rtoy lg I2 (@eq (conf Rtoy)) K2 /\
  is_outside (decide_doc L2 Rtoy K2 d2) = false /\
  LTwinsHalt Wtoy L2 Rtoy lg K2 d2 /\
  (exists c, Reach Rtoy (start Rtoy (pass_io Wtoy d2 (io_fs (w_doc_io Wtoy d2)))) c /\
             BodyStart L2 Rtoy d2 c) /\
  ~ (forall fs, KPass L2 Rtoy K2 d2 fs ->
       exists c, Reach Rtoy (start Rtoy (pass_io Wtoy d2 fs)) c /\ BodyStart L2 Rtoy d2 c).
Proof.
  intros lg. split; [exact (i2_admissible14 lg)|]. split; [exact (k2_treatment14 lg)|].
  split; [rewrite k2_decides; reflexivity|]. split.
  - intros fs _ [x n] _. split; [|intros []]. exists 0, (toy_halt_state x). apply toy_halts_from. intros _ [].
  - exact (proj2 (proj2 (proj2 (proj2 only_every_pass_fails)))).
Qed.

Theorem kill68_obs_upper_fails14 : forall lg,
  ~ (forall c c', Iloose c -> Iloose c' -> same_obs_b c c' ->
       clos_refl_sym_trans (conf Rb) (twinD Ltoy Rb lg) c c').
Proof.
  intros lg H.
  destruct (rst_twinD_dec Ltoy Rb lg _ _ (H ((io0, 1%nat), true) ((io0, 1%nat), false) I I eq_refl))
    as [E|[[k Hk] _]]; discriminate.
Qed.

Theorem kill68_inv_upper_fails14 : forall lg, ~ (forall c, Iloose c -> LReached Wtoy Ltoy Rb lg c).
Proof.
  intros lg H. destruct (H ((io0, O), false) I) as [d [fs Hl]].
  pose proof (reach_true _ _ (nocall_lreach Ltoy Rb lg (fun _ => eq_refl) _ _ Hl) eq_refl) as E.
  discriminate E.
Qed.

Theorem kill68_refuted14 : forall lg d, ~ ai0c_kill_stmt Etoy Otoy Wtoy Ltoy Rb lg Iloose same_obs_b d.
Proof. intros lg d [Ha _]. exact (kill68_obs_upper_fails14 lg (adm_obs_upper _ _ _ _ _ _ Ha)). Qed.

Theorem kill68_not_admissible14 : forall lg, ~ ObsAdmissible Wtoy Ltoy Rb lg Iloose same_obs_b.
Proof. intros lg Ha. exact (kill68_inv_upper_fails14 lg (adm_inv_upper _ _ _ _ _ _ Ha)). Qed.

Theorem kill68_no_split14 : forall lg d, ~ DecisionSplit Etoy Otoy Wtoy Ltoy Rb lg d.
Proof.
  intros lg d (ro & fs & c & o & o' & _ & _ & Hc & _).
  exact (nocall_cout Ltoy Rb lg (fun _ => eq_refl) c o Hc).
Qed.

Theorem kill68_rest14 : forall d, body_pos (d_main d) <> None ->
  Obligations Etoy Otoy Wtoy Ltoy Rb K0b /\ DesignRequirements Wtoy Ltoy Rb K0b /\
  Pinned Wtoy Ltoy Rb K0b /\ is_outside (decide_doc Ltoy Rb K0b d) = false.
Proof.
  intros d Hd. split; [exact k0b_obligations|].
  split; [destruct k0b_design; constructor; try assumption; exact (nocall_call_segments Ltoy Rb K0b (fun _ => eq_refl))|].
  split; [exact k0b_pinned|]. rewrite (k0b_ready d Hd). reflexivity.
Qed.

Lemma split_twin_bit14 : forall lg c c', twinD Lsplit Rsplit lg c c' -> bit_twin c c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] _].
  assert (Hr : forall y, COut Lsplit Rsplit lg c0 (DRet y) -> bit_twin c0 y).
  { intros y [[k [Hk Hu]]|[Ht _]].
    - destruct c0 as [[|pc] b l co x]; cbn in Hk; [discriminate|].
      inversion Hu as [c1 c2 _ Hs _|c1 c2 c3 _ Hs _ _]; subst; cbn in Hs; discriminate.
    - exact Ht. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma split_twin_io14 : forall lg c c', twinD Lsplit Rsplit lg c c' -> sc_io c = sc_io c'.
Proof. intros lg c c' Ht. exact (proj2 (proj2 (proj2 (split_twin_bit14 lg c c' Ht)))). Qed.

Lemma rst_twin_io14 : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit Rsplit lg) c c' ->
  sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2];
    [exact (split_twin_io14 lg x y Ht)|reflexivity|symmetry; exact IH|congruence].
Qed.

Lemma body1_lreached : forall lg, LReached Wtoy Lsplit Rsplit lg body1.
Proof. intros lg. exists d1, (io_fs (w_doc_io Wtoy d1)). apply rt_step. left. reflexivity. Qed.

Theorem wide_obs_upper_fails14 : forall lg,
  ~ (forall c c', LReached Wtoy Lsplit Rsplit lg c -> LReached Wtoy Lsplit Rsplit lg c' -> obs_wide c c' ->
       clos_refl_sym_trans SC (twinD Lsplit Rsplit lg) c c').
Proof.
  intros lg H.
  pose proof (rst_twin_io14 lg _ _ (H body0 body1 (body0_lreached lg) (body1_lreached lg)
                                      (conj eq_refl (conj eq_refl eq_refl)))) as E.
  cbn in E. discriminate E.
Qed.

Theorem wide_refuted14 : forall lg d,
  ~ ai0c_kill_stmt Esplit Osplit Wtoy Lsplit Rsplit lg (LReached Wtoy Lsplit Rsplit lg) obs_wide d.
Proof. intros lg d [Ha _]. exact (wide_obs_upper_fails14 lg (adm_obs_upper _ _ _ _ _ _ Ha)). Qed.

Theorem wide_rest14 : forall lg,
  (forall c c', LReached Wtoy Lsplit Rsplit lg c -> LReached Wtoy Lsplit Rsplit lg c' ->
     twinD Lsplit Rsplit lg c c' -> obs_wide c c') /\
  (forall c c', obs_wide c c' -> Keeps Lsplit Rsplit c c') /\
  (exists K0 : Kernel Lsplit Rsplit,
     Obligations Esplit Osplit Wtoy Lsplit Rsplit K0 /\ DesignRequirements Wtoy Lsplit Rsplit K0 /\
     Pinned Wtoy Lsplit Rsplit K0 /\ is_outside (decide_doc Lsplit Rsplit K0 d0) = false) /\
  DecisionSplit Esplit Osplit Wtoy Lsplit Rsplit lg d0.
Proof.
  intros lg. split.
  - intros c c' _ _ Ht. destruct (split_twin_bit14 lg c c' Ht) as (H1 & H2 & H3 & _).
    repeat split; assumption.
  - split; [exact wide_keeps|]. split; [|exact (proj1 (split_decision14 lg))].
    exists K0. split; [exact k0_obligations|]. split; [exact k0_design14|].
    split; [exact k0_pinned|]. rewrite k0_decides. reflexivity.
Qed.

(* ======================================================================= K, ported. a call before the body *)

(* §K, PORTED (brief §4: DecAfterBody at calls, review 13's dab): §L's toy hl under a Layout whose
   main file's level stays at line 0 until the RETURN (pc 3), so on d0 the body starts at the
   return and the decision CALL (pc 2) comes strictly before it. Kk14, whose body starts there and
   which ends the pass with pdfTeX's own outcome, meets every conjunct of version 14's Treatment
   but DecAfterBody, which it breaks; it meets DecAfterBody13 (no decision RETURN before the body
   start); it decides d0 READY, while d0's graded outcome depends on that call (k14_split: the
   halt inside the span). So under the WEAKENING DecAfterBody on returns only (version 13's
   DecAfterBody13), Kk14 is a treatment for which pass_meaning fails (k14_meaning_fails). *)
Definition Lk14 : Layout :=
  mkLayout (fun st => Some [LvFile 0 (if fsp st <? 3 then 0 else hp st)
                                       (if fsp st <? 3 then 0 else fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None)
           (fun _ => Some 0) [].

Lemma k14_height : forall c c1, step Rhl c = SNext c1 -> HeightStep Lk14 Rhl c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma k14_hist : forall c, hist_ok Lk14 Rhl c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma k14_not_body : forall d c, (sc_pc c < 3)%nat -> ~ BodyStart Lk14 Rhl d c.
Proof.
  intros d [pc b l co x] Hpc (bl & bc & Hbp & above & m & l' & co' & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hpc, Hst.
  assert (E : (Z.of_nat pc <? 3) = true) by (apply Z.ltb_lt; lia). rewrite E in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma k14_body : forall d fs bl bc b, body_pos (d_main d) = Some (bl, bc) ->
  BodyStart Lk14 Rhl d (mkSC 3 b bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc b E. exists bl, bc. split; [exact E|].
  exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

(* on a document whose preamble sets the bit, the run to the return, and the body starts there *)
Lemma k14_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) -> pre_bit (d_main d) = true ->
  Until Rhl (BodyStart Lk14 Rhl d) (fun y => ~ BodyStart Lk14 Rhl d y /\ ~ DecRet Rhl y)
        (start Rhl (pass_io Wtoy d fs)) (mkSC 3 true bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E Hb. destruct (ct_c1_body_start hl_own hl_hout hl_cont hl_pout hl_ret hl_halt d fs bl bc E) as [Hs1 _].
  eapply until_more; [split; [apply k14_not_body; cbn; lia|intros [k Hk]; discriminate]|exact Hs1|apply k14_not_body; cbn; lia|].
  eapply until_more; [split; [apply k14_not_body; cbn; lia|intros [k Hk]; discriminate]|reflexivity|apply k14_not_body; cbn; lia|].
  apply until_one; [split; [apply k14_not_body; cbn; lia|intros [k Hk]; discriminate]| |exact (k14_body d fs bl bc true E)].
  assert (Hown : hl_own (pass_io Wtoy d fs) = Some true).
  { unfold hl_own. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite Hb. reflexivity. }
  cbn -[hl_own]. change (with_fs (doc_io d) fs) with (pass_io Wtoy d fs). rewrite Hown. reflexivity.
Qed.

Lemma k14_until_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) -> pre_bit (d_main d) = true ->
  Until Rhl (BodyStart Lk14 Rhl d) (fun _ => True) (start Rhl (pass_io Wtoy d fs)) c ->
  c = mkSC 3 true bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E Hb H. pose proof (k14_until d fs bl bc E Hb) as Hu.
  assert (Hdet : forall a c1 c2, Until Rhl (BodyStart Lk14 Rhl d) (fun _ => True) a c1 ->
            Until Rhl (BodyStart Lk14 Rhl d) (fun y => ~ BodyStart Lk14 Rhl d y /\ ~ DecRet Rhl y) a c2 -> c1 = c2).
  { intros a c1 c2 H1. induction H1 as [a a1 _ Hs Hp|a a1 c1 _ Hs Hnp _ IH]; intros H2;
      inversion H2 as [a' a2 _ Hs2 Hp2|a' a2 c2' _ Hs2 Hnp2 H2']; subst; rewrite Hs in Hs2; injection Hs2 as <-.
    - reflexivity.
    - contradiction.
    - contradiction.
    - exact (IH H2'). }
  exact (Hdet _ _ _ H Hu).
Qed.

Definition k14_parse (d : Doc) : option (Doc * unit) := if pre_bit (d_main d) then kparse d else None.

Lemma k14_parse_some : forall d cfg B, k14_parse d = Some (cfg, B) ->
  cfg = d /\ pre_bit (d_main d) = true /\ exists bl bc, body_pos (d_main d) = Some (bl, bc).
Proof.
  intros d cfg B H. unfold k14_parse in H. destruct (pre_bit (d_main d)) eqn:Hb; [|discriminate].
  destruct (kparse_some _ _ _ H) as [-> HE]. auto.
Qed.

(* the kernel whose body starts at the return and ends the pass with pdfTeX's own outcome *)
Definition Kk14 : Kernel Lk14 Rhl :=
  mkKernel Lk14 Rhl nat unit nat nat unit unit Doc unit unit
    k14_parse (fun _ => tt) (fun _ _ => Some 3%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 3%nat [], [(tt, Ends 0 true None 3%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lk14 Rhl d c)
    (fun d => mkInst (e_rev Ehl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kk14_decides : decide_doc Lk14 Rhl Kk14 d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma kk14_obligations : Obligations Ehl Oh Wtoy Lk14 Rhl Kk14.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact hl_ai7.
  - intros x c c1 _ Hs. exact (k14_height c c1 Hs).
  - intros key cs Hin. destruct Hin as [Heq|[]]. injection Heq as <- <-.
    intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]].
    apply Nat.eqb_eq in Hsk. cbn in Hsk, Hpc. rewrite <- Hsk in Hocc.
    destruct c as [pc bit l co x]. cbn in Hocc, Hpc. subst pc. subst ph.
    destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
    injection Hcs as <- <- _. cbn.
    exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
    apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp _ Ha0. destruct (k14_parse_some _ _ _ Hp) as [-> [Hb [bl [bc E]]]].
    injection Ha0 as <-. exists (mkSC 3 true bl bc (pass_io Wtoy d fs)). split.
    + eapply until_q; [|exact (k14_until d fs bl bc E Hb)]. intros _. exact I.
    + split; [right; right; right; right; left; exists DLine; reflexivity|].
      split; [apply k14_hist|reflexivity].
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (k14_parse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kk14_design : DesignRequirements Wtoy Lk14 Rhl Kk14.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma k14_until_mono : forall (P Q Q' : SC -> Prop) a b, (forall y, Q y -> Q' y) ->
  Until Rhl P Q a b -> Until Rhl P Q' a b.
Proof.
  intros P Q Q' a b HQ H. induction H as [a a1 Hq Hs Hp|a a1 b Hq Hs Hnp _ IH].
  - apply until_one; [exact (HQ _ Hq)|exact Hs|exact Hp].
  - eapply until_more; [exact (HQ _ Hq)|exact Hs|exact Hnp|exact IH].
Qed.

Lemma kk14_pinned : Pinned Wtoy Lk14 Rhl Kk14.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (k14_parse_some _ _ _ Hp) as [-> [Hb [bl [bc E]]]].
  split; [congruence|]. rewrite (k14_until_first d fs c bl bc E Hb H).
  exact (k14_until_mono _ _ _ _ _ (fun y Hy => proj1 Hy) (k14_until d fs bl bc E Hb)).
Qed.

Lemma kk14_after13 : DecAfterBody13 Wtoy Lk14 Rhl Kk14.
Proof.
  intros d cfg B f fs a c Hp _ _ H. destruct (k14_parse_some _ _ _ Hp) as [-> [Hb [bl [bc E]]]].
  rewrite (k14_until_first d fs c bl bc E Hb H).
  exact (k14_until_mono _ _ _ _ _ (fun y Hy => proj2 Hy) (k14_until d fs bl bc E Hb)).
Qed.

Lemma kk14_calls : forall lg, CallsCovered Oh Lk14 Rhl lg (LReached Wtoy Lk14 Rhl lg) Kk14.
Proof.
  intros lg B a c u cs r o _ Hpc [k Hk] Hcut Hlk _ _. cbn in Hpc. subst a.
  destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate.
  cbn in Hcut. injection Hcut as <-. cbn in Hlk. discriminate.
Qed.

Lemma kk14_not_after : ~ DecAfterBody Wtoy Lk14 Rhl Kk14.
Proof.
  intros Hd.
  assert (Hu : Until Rhl (k_body_start Kk14 d0 tt) (fun _ => True)
                 (start Rhl (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0)))) (mkSC 3 true 1 17 x0)).
  { exact (k14_until_mono _ _ _ _ _ (fun _ _ => I) (k14_until d0 _ 1 17 pos_d0 eq_refl)). }
  pose proof (Hd d0 d0 tt tt _ 3%nat _ eq_refl I eq_refl Hu) as Hu'.
  destruct (until_before Rhl _ _ _ _ Hu' hl_c2 hl_reach_c2) as [Hr|Hq].
  - inversion Hr; subst; try discriminate;
      match goal with H : step _ _ = SNext _ |- _ => cbn in H; discriminate end.
  - apply Hq. exists DLine. reflexivity.
Qed.

Theorem k14_split : forall lg, DecisionSplit Ehl Oh Wtoy Lk14 Rhl lg d0.
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lk14 Rhl lg d0 [] (PO 0 true None [])).
  { exists hl_c3, 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact hl_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  exists RConfirm, [], hl_c2, (DRet hl_c3), (DHalt 1 (hst 1 false [] x0)).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lk14 Rhl lg _ _ hl_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; split; [split; [reflexivity|split; reflexivity]|exists DLine; split; [reflexivity|exact I]]|].
  exists VCompiles, None, (VFails 1 false), hl_err.
  split; [exists 0, (hst 0 true [] x0); split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]|].
  split; [split; reflexivity|]. split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
Qed.

Theorem k14_weak : forall lg,
  Obligations Ehl Oh Wtoy Lk14 Rhl Kk14 /\ DesignRequirements Wtoy Lk14 Rhl Kk14 /\
  Pinned Wtoy Lk14 Rhl Kk14 /\
  (forall a, ObsClosed Lk14 Rhl lg (LReached Wtoy Lk14 Rhl lg) (clos_refl_sym_trans SC (twinD Lk14 Rhl lg)) (k_gamma Kk14 a)) /\
  (forall B u, ObsClosed Lk14 Rhl lg (LReached Wtoy Lk14 Rhl lg) (clos_refl_sym_trans SC (twinD Lk14 Rhl lg)) (k_occurs Kk14 B u)) /\
  (forall key cs, In (key, cs) (k_cache Kk14) ->
     ObsClosed Lk14 Rhl lg (LReached Wtoy Lk14 Rhl lg) (clos_refl_sym_trans SC (twinD Lk14 Rhl lg)) (KeyHolds Lk14 Rhl Kk14 key)) /\
  CallsCovered Oh Lk14 Rhl lg (LReached Wtoy Lk14 Rhl lg) Kk14 /\
  DecAfterBody13 Wtoy Lk14 Rhl Kk14 /\ ~ DecAfterBody Wtoy Lk14 Rhl Kk14 /\
  decide_doc Lk14 Rhl Kk14 d0 = KReady.
Proof.
  intros lg.
  assert (Hpc : forall c c', clos_refl_sym_trans SC (twinD Lk14 Rhl lg) c c' -> sc_pc c = sc_pc c').
  { intros c c' Hs. destruct (rst_twinD_dec Lk14 Rhl lg c c' Hs) as [->|[[k Hk] [k' Hk']]]; [reflexivity|].
    destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate.
    destruct c' as [[|[|[|[|pc']]]] b' l' co' x']; cbn in Hk'; try discriminate. reflexivity. }
  split; [exact kk14_obligations|]. split; [exact kk14_design|]. split; [exact kk14_pinned|].
  split; [intros a c c' _ _ Hs _ H; cbn in H |- *; rewrite <- (Hpc c c' Hs); exact H|].
  split; [intros B u c c' _ _ Hs _ [Ha H]; split; [exact Ha|rewrite <- (Hpc c c' Hs); exact H]|].
  split; [intros key cs _ c c' _ _ _ _ _; unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [exact (kk14_calls lg)|]. split; [exact kk14_after13|]. split; [exact kk14_not_after|].
  exact kk14_decides.
Qed.

Theorem k14_meaning_fails : forall lg, ~ pass_meaning_stmt Oh Wtoy Lk14 Rhl lg Kk14 d0.
Proof.
  intros lg Hm. destruct (Hm ltac:(rewrite kk14_decides; reflexivity)) as [_ [_ Hu]].
  destruct (split_runs Ehl Oh Wtoy Lk14 Rhl lg hl_ai7 d0 (k14_split lg))
    as (v & e & v' & e' & Hl1 & Hl2 & Hne).
  exact (Hne (Hu _ _ _ _ Hl1 Hl2)).
Qed.

Theorem k14_kill : forall lg,
  ai0c_kill_stmt Ehl Oh Wtoy Lk14 Rhl lg (LReached Wtoy Lk14 Rhl lg) (clos_refl_sym_trans SC (twinD Lk14 Rhl lg)) d0.
Proof.
  intros lg. apply kill_iff_decision_split.
  split; [apply lreached_admissible; intros c c1 _ Hs; exact (k14_height c c1 Hs)|].
  split; [|exact (k14_split lg)]. exists Kk14.
  split; [exact kk14_obligations|]. split; [exact kk14_design|]. split; [exact kk14_pinned|].
  rewrite kk14_decides. reflexivity.
Qed.

(* ======================================================================= H (c), ported *)

(* §H (c), PORTED (version 15, part 2; review 14, R14C-2; brief §2): review 12's Rc.v shape
   (R12K-1, HIGH), rebuilt by review 14 on the call family (its
   ~/.cache/lp-ai0c/review14/closure/repro/RcPort14.v, taken here as it is, its Print Assumptions
   lines left out). At d0's call the return's bit decides pass 0's rc (rc 0 with a PDF, or rc 1
   with the error [1]), the aux file written either way, and from the aux file every pass
   compiles: every pdfTeX_L protocol run is (VCompiles, None) (rc14_lprotocol). Under version 14's
   statements: no DecisionSplit (rc14_no_split), so no KILL at either strength, under every
   (Inv, same_obs) and either legality (rc14_no_kill: R12K-1's wrong KILL stays refused); and a
   version 14 TREATMENT with NO Branches case (krc14_no_branches: version 13's EndsAlt, one
   segment, at the return, [AExact 0 ...; AExact 1 ...]) decides d0 (krc14_treatment,
   krc14_decides), so PASS holds on [d0] (rc14_pass: R12K-1's "every treatment Outside" stays
   refuted). This replaces version 14's "§H (c) superseded by §H (d)": §H (d)'s kernels all use a
   Branches case, so R12K-1's one-segment shape had no version 14 sentinel (carriers14.txt's GAP
   line). WEAKENING: the version 12 class whose every pass's (rc, pdf, err) must be exact (§H (c)'s
   version 13 record, rc_v12_outside, rc_kill12) loses rc14_pass. *)
Definition rc_cont (b : bool) (x : io) : option (Z * state) :=
  match io_fs x with
  | [] => Some (if b then (0, hst 0 true [aux1] x) else (1, hst 1 false [aux1] x))
  | _ :: _ => Some (0, hst 0 true [aux1] x)
  end.

Definition Rrc : Resumable := Rc rg_own rg_hout rc_cont rg_pout rg_ret rg_halt.
Definition Erc : Engine := Ec (ct_fin rg_own rg_hout rc_cont rg_pout).

Lemma rc_own_halts : ct_own_halts rg_own rc_cont rg_pout.
Proof. intros x b _ _ Hp. discriminate. Qed.

Lemma rc_ai7 : ai7_agrees_stmt Erc Rrc.
Proof. exact (ct_ai7 _ _ _ _ _ _ rc_own_halts). Qed.

Definition Krc14 : Kernel Lsplit Rrc :=
  mkKernel Lsplit Rrc (nat * bool) bool nat nat (option bool) unit Doc unit unit
    kparse (fun _ => false) (fun _ f => Some (1%nat, f))
    (fun a w => match w with 2%nat | 3%nat | 4%nat => (w, snd a) | _ => (fst a, true) end)
    (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(None, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(Some false, EndsAlt [AExact 0 true None 9%nat; AExact 1 false hl_err 9%nat]);
                       (Some true, Ends 0 true None 9%nat)])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some h => Some (Bool.eqb h (snd a)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ io_fs (sc_io c) = files_lo (snd a))
    (fun f fs => fs = files_lo f) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some h => io_fs (sc_io c) = files_lo h end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rrc d c)
    (fun d => mkInst (e_rev Erc) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krc14_decides : decide_doc Lsplit Rrc Krc14 d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma krc14_no_branches : CacheNoBranches Lsplit Rrc Krc14.
Proof.
  intros key cs g r Hk Hg. cbn in Hk.
  destruct Hk as [Hk|[Hk|[Hk|[]]]]; injection Hk as <- <-; cbn in Hg;
    repeat (destruct Hg as [Hg|Hg]; [injection Hg as <- <-; exact I|]); destruct Hg.
Qed.

Lemma krc14_obligations : Obligations Erc Oh Wtoy Lsplit Rrc Krc14.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rc_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c [ph h] r Hsk _ (Hpc & Hf) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hf; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Hf; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hf].
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. rewrite Hgm in Hf. destruct h; [discriminate Hf|clear Hf].
        cbn. destruct bit.
        -- exists 0, (hst 0 true [aux1] x). split.
           ++ apply hb_now; [exact I|]. cbn. unfold rc_cont. rewrite Hgm. reflexivity.
           ++ exists (AExact 0 true None 9%nat). split; [left; reflexivity|].
              cbn. repeat split.
        -- exists 1, (hst 1 false [aux1] x). split.
           ++ apply hb_now; [exact I|]. cbn. unfold rc_cont. rewrite Hgm. reflexivity.
           ++ exists (AExact 1 false hl_err 9%nat). split; [right; left; reflexivity|].
              cbn. repeat split.
      * injection Hcs as <- <- <- _. inversion Hpre as [|x1 l1 Hn _]; subst. cbn in Hn, Hgm.
        cbn. exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; reflexivity]].
        apply hb_now; [exact I|]. cbn. unfold rc_cont.
        destruct (io_fs x) as [|f0 fs0]; [exfalso; exact (Hn eq_refl)|reflexivity].
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph h] [sk args] bb B Hge [pc bit l co x] (Hpc & Hf) _ [_ Hocc].
    cbn in Hpc, Hf, Hocc. destruct g as [h0|]; injection Hge as <-; cbn.
    + rewrite Hf. split.
      * intros H. apply files_lo_inj in H. subst. apply Bool.eqb_reflx.
      * intros H. apply Bool.eqb_prop in H. subst. reflexivity.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph h] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; [reflexivity|exact Hgf].
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krc14_design : DesignRequirements Wtoy Lsplit Rrc Krc14.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma krc14_pinned : Pinned Wtoy Lsplit Rrc Krc14.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Lemma krc14_calls : forall lg, CallsCovered Oh Lsplit Rrc lg (LReached Wtoy Lsplit Rrc lg) Krc14.
Proof.
  intros lg B [ph h] c u cs r o _ (Hpc & Hf) [k Hk] Hcut Hlk Hsel Hd.
  destruct c as [pc b l co x]. cbn in Hpc, Hf, Hk. subst ph.
  destruct pc as [|[|[|pc]]]; try discriminate. cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct (ct_doutD _ _ _ _ _ _ lg _ o Hd) as [_ Ho]. destruct o as [c'|rc st]; [|destruct Ho].
  destruct Ho as [Hc' _]. exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Hc'. cbn. split; [reflexivity|exact Hf].
Qed.

Theorem krc14_treatment : forall lg,
  Treatment Erc Oh Wtoy Lsplit Rrc lg (LReached Wtoy Lsplit Rrc lg) (clos_refl_sym_trans SC (twinD Lsplit Rrc lg)) Krc14.
Proof.
  intros lg. split; [exact krc14_obligations|]. split; [exact krc14_design|].
  split; [exact krc14_pinned|].
  split; [intros a; apply ct_closed; intros c c' H1 _ _ H4 _ [Hp Hf]; split; congruence|].
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H)|].
  exact (krc14_calls lg).
Qed.

Lemma rc14_lpass : forall lg fs po, LPass Oh Wtoy Lsplit Rrc lg d0 fs po ->
  po = PO 0 true None [aux1] \/ (fs = [] /\ po = PO 1 false hl_err [aux1]).
Proof.
  intros lg fs po H.
  destruct (ct_lpass _ _ _ _ _ _ Oh lg d0 fs po H) as (rc & st & -> & [[Ho _]|[[]|[(b & _ & Hc)|(b & _ & Hc & _)]]]).
  - discriminate Ho.
  - unfold rc_cont in Hc. change (io_fs (pass_io Wtoy d0 fs)) with fs in Hc.
    destruct fs as [|f fs']; [destruct b|]; injection Hc as <- <-; [left|right; split|left]; reflexivity.
  - unfold rc_cont in Hc. destruct (io_fs (pass_io Wtoy d0 fs)); discriminate.
Qed.

Lemma rc14_loop_aux : forall lg k v e, LoopRel (LPass Oh Wtoy Lsplit Rrc lg d0) k [aux1] v e ->
  v = VCompiles /\ e = None.
Proof.
  intros lg k v e H. inversion H as [k0 s rc pdf err s' Hp Hrc Hk|k0 s rc pdf err s' v0 e0 Hp Hrc Hk Hl
                                    |k0 s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; subst.
  - destruct (rc14_lpass lg _ _ Hp) as [Heq|[Heq _]]; [injection Heq as -> _ _ _; contradiction|discriminate].
  - destruct (rc14_lpass lg _ _ Hp) as [Heq|[Heq _]]; [injection Heq as -> _ _ _; contradiction|discriminate].
  - destruct (rc14_lpass lg _ _ Hp) as [Heq|[Heq _]]; [|discriminate]. injection Heq as _ _ ->.
    destruct (rc14_lpass lg _ _ Hp2) as [Heq2|[Heq2 _]]; [|discriminate].
    injection Heq2 as -> -> -> _. auto.
Qed.

Theorem rc14_lprotocol : forall lg v e, LProtocol Oh Wtoy Lsplit Rrc lg d0 v e -> v = VCompiles /\ e = None.
Proof.
  intros lg v e H. unfold LProtocol in H. change (io_fs (w_doc_io Wtoy d0)) with (@nil (list Z * list Z)) in H.
  inversion H as [k0 s rc pdf err s' Hp Hrc Hk|k0 s rc pdf err s' v0 e0 Hp Hrc Hk Hl
                 |k0 s pdf err s' rc2 pdf2 err2 s'' Hp Hp2]; subst.
  - unfold max_passes in Hk. lia.
  - destruct (rc14_lpass lg _ _ Hp) as [Heq|[_ Heq]]; injection Heq as -> _ _ ->; [contradiction|].
    exact (rc14_loop_aux lg 1 v e Hl).
  - destruct (rc14_lpass lg _ _ Hp) as [Heq|[_ Heq]]; [injection Heq as _ _ ->|discriminate].
    destruct (rc14_lpass lg _ _ Hp2) as [Heq2|[Heq2 _]]; [|discriminate].
    injection Heq2 as -> -> -> _. auto.
Qed.

Theorem rc14_no_split : forall lg, ~ DecisionSplit Erc Oh Wtoy Lsplit Rrc lg d0.
Proof.
  intros lg Hs. destruct (split_runs Erc Oh Wtoy Lsplit Rrc lg rc_ai7 d0 Hs)
    as (v & e & v' & e' & H1 & H2 & Hne).
  destruct (rc14_lprotocol lg _ _ H1) as [-> ->]. destruct (rc14_lprotocol lg _ _ H2) as [-> ->].
  exact (Hne (conj eq_refl eq_refl)).
Qed.

(* R12K-1's wrong KILL: refused under every pair, at either legality, at both strengths. *)
Theorem rc14_no_kill : forall lg Inv same_obs,
  ~ ai0c_kill_stmt Erc Oh Wtoy Lsplit Rrc lg Inv same_obs d0 /\
  ~ ai0c_kill_v_stmt Erc Oh Wtoy Lsplit Rrc lg Inv same_obs d0.
Proof.
  intros lg Inv same_obs. split.
  - intros (_ & _ & Hs & _). exact (rc14_no_split lg Hs).
  - intros (_ & _ & Hs & _). apply (rc14_no_split lg).
    destruct Hs as (ro & fs & c & o & o' & H1 & H2 & H3 & H4 & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exists ro, fs, c, o, o'. repeat split; try assumption.
    exists v, e, v', e'. split; [exact G1|]. split; [exact G2|].
    split; [intros [Hv _]; exact (Hne Hv)|]. split; [exact Hk|exact Hk'].
Qed.

(* and a version 14 treatment decides d0: PASS on [d0] *)
Theorem rc14_pass : forall lg,
  ai0c_pass_stmt Erc Oh Wtoy Lsplit Rrc lg (LReached Wtoy Lsplit Rrc lg) (clos_refl_sym_trans SC (twinD Lsplit Rrc lg)) [] [d0].
Proof.
  intros lg. split; [exact (ct_admissible rg_own rg_hout rc_cont rg_pout rg_ret rg_halt lg)|].
  exists Krc14. split; [exact (krc14_treatment lg)|]. split; [intros w []|].
  constructor; [|constructor]. split; [exact (proj1 (ct_reaches_body rg_own rg_hout rc_cont rg_pout rg_ret rg_halt Krc14))|].
  split; [|rewrite krc14_decides; reflexivity].
  intros fs _ c Hl. split; [|exact (ct_no_dstuck rg_own rg_hout rc_cont rg_pout rg_ret rg_halt lg d0 fs c eq_refl eq_refl Hl)].
  apply (ct_cr_halts rg_own rg_hout rc_cont rg_pout rg_ret rg_halt)
    with (x := pass_io Wtoy d0 fs); [intros x b _ Hc; unfold rc_cont in Hc; destruct (io_fs x); discriminate|].
  exact (ct_lreach_cr _ _ _ _ _ _ lg _ _ Hl).
Qed.


(* ======================================================================= N. version 15 *)

(* §N (version 15, part 2; review 14, R14C-1, R14K-4; brief §1 (i), §2): on the call family.
   (a) THE SUBSET PREMISE'S INSTANCE: every CToys toy's dout ignores the legality, so ChosenSub
       (AI0c.v §10e) holds on each (ct_chosen_sub), and Proofs.v's *_mono theorems apply to every
       toy here.
   (b) A RETURN THAT DOES NOT KEEP WHAT KeepsCall KEEPS (R14C-1: "doutD without KeepsCall" had no
       semantic sentinel). Lkc is Lsplit with a \catcode that reads the program point (the
       store's fsp), so every return of the call (pc 3) differs from its call (pc 2) in
       KeepsCall's l_cat item. On d0 pdfTeX's own decision returns with the bit set and its pass
       compiles; dout also gives the return with the bit clear, whose pass fails. doutD's KeepsCall
       conjunct removes that return, so the call's one outcome is pdfTeX's own (OwnOut, from R,
       needs no KeepsCall) and no split holds (kc_no_split). WEAKENING, doutD without its kept
       items: the clear-bit return is then a doutD outcome and the split holds
       (kc_split_without_keeps, which states that split with doutD's dret but no KeepsCall), so
       kc_no_split's statement is false.
   (c) A dout LACKING pdfTeX's OWN OUTCOME (R14K-4 (b): "COut := doutD" had no sentinel). On d0
       pdfTeX's own decision returns with the bit set and compiles, and dout gives only the return
       with the bit clear, which fails (oo_dout_lacks_own). COut has both, so the split holds
       (oo_split, at both strengths). WEAKENING, COut := doutD: the call's one outcome is the
       clear-bit return and oo_split's statement is false.
   (d) VACUOUS HALT COVERAGE (R14K-4 (c): "OutHolds BEnd/DHalt := True" had no sentinel): Khv,
       Khl with a Branches case at the call whose END branch says rc 0 on d0, meets every
       Treatment conjunct but CallsCovered and decides d0 READY, while a legal decision of d0's
       call halts with rc 1, which no branch holds (hv_vacuous). WEAKENING, that case made True:
       CallsCovered holds and hv_vacuous's statement is false.
   R14K-4's remaining weakening, DecisionSplit's LReach made Reach, has no sentinel here (NOTE.md
   §6): it needs a pass whose split call is reached only after an earlier alternative decision,
   two calls in one pass, which the call family has not. Version 16, part 2: §P (b)'s two-call toy
   is that sentinel (tc_split). *)

Lemma ct_chosen_sub : forall own hout cont pout dret_ok dhalt_ok,
  ChosenSub (Rc own hout cont pout dret_ok dhalt_ok).
Proof. intros own hout cont pout dret_ok dhalt_ok. split; [intros c o H; exact H|intros c H; exact H]. Qed.

(* ---------------------------------------------------------------- §N (b): kept items *)

Definition Lkc : Layout :=
  mkLayout (fun st => Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun st _ => Some (fsp st)) (fun _ => None)
           (fun _ => Some 0) [].

Definition kc_own (_ : io) : option bool := Some true.
Definition kc_hout (x : io) : Z * state := (1, hst 1 false (io_fs x) x).
Definition kc_cont (b : bool) (x : io) : option (Z * state) :=
  Some (if b then (0, hst 0 true (io_fs x) x) else (1, hst 1 false (io_fs x) x)).
Definition kc_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition kc_ret (_ : io) (_ : bool) : Prop := True.
Definition kc_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rkc : Resumable := Rc kc_own kc_hout kc_cont kc_pout kc_ret kc_halt.
Definition Ekc : Engine := Ec (ct_fin kc_own kc_hout kc_cont kc_pout).

Lemma kc_no_doutD : forall lg c o, ~ doutD Lkc Rkc lg c o.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] [k [_ Hr]]]. cbn in Hpc. subst pc.
  destruct o as [[pc' b' l' co' x']|rc st].
  - destruct Ho as [Hpc' _]. cbn in Hpc'. subst pc'.
    destruct Hr as [_ (_ & _ & _ & _ & _ & Hcat & _)]. specialize (Hcat 0). cbn in Hcat.
    discriminate Hcat.
  - exact Ho.
Qed.

Lemma kc_cout : forall lg c o, COut Lkc Rkc lg c o ->
  o = DRet (mkSC 3 true (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd]; [|exfalso; exact (kc_no_doutD lg _ _ Hd)].
  destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
  destruct o as [c'|rc st].
  - inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs.
    + injection Hs as <-. reflexivity.
    + injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs.
    + discriminate.
    + injection Hs as <-. exfalso. apply Hnp. reflexivity.
Qed.

Theorem kc_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lkc Rkc lg d0.
Proof.
  intros lg (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & _).
  rewrite (kc_cout lg c o Hc) in G1. rewrite (kc_cout lg c o' Hc') in G2.
  destruct (graded_out_functional Ekc Oh Wtoy Rkc (ct_fuel _ _ _ _) d0 ro _ v e v' e' G1 G2)
    as [-> ->].
  apply Hne. auto.
Qed.

Lemma kc_reach_c2 : Reach Rkc (start Rkc x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call kc_own kc_hout kc_cont kc_pout kc_ret kc_halt d0 _ 1 17 pos_d0). Qed.

Theorem kc_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lkc Rkc lg d0 ro fs /\
    LReach Lkc Rkc lg (start Rkc (pass_io Wtoy d0 fs)) c /\ OwnOut Rkc c o /\
    (dout Rkc lg c o' /\ exists k, dcall Rkc c = Some k /\
       match o' with DRet c' => dret Rkc c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lkc Rkc c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy Rkc d0 ro o v e /\ GradedOut Ekc Oh Wtoy Rkc d0 ro o' v' e' /\
      ~ (v = v' /\ e = e').
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lkc Rkc lg d0 [] (PO 0 true None [])).
  { exists (mkSC 3 true 1 17 x0), 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact kc_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  exists RConfirm, [], (mkSC 2 false 1 17 x0), (DRet (mkSC 3 true 1 17 x0)), (DRet (mkSC 3 false 1 17 x0)).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lkc Rkc lg _ _ kc_reach_c2)|].
  split; [exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [split; [cbn; repeat split|exists DLine; split; reflexivity]|].
  split; [intros c' Hc' (_ & _ & _ & _ & _ & Hcat & _); injection Hc' as <-; specialize (Hcat 0);
          cbn in Hcat; discriminate Hcat|].
  exists VCompiles, None, (VFails 1 false), hl_err.
  split; [exists 0, (hst 0 true [] x0); split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]|].
  split; [exists 1, (hst 1 false [] x0); split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]|].
  intros [H _]. discriminate.
Qed.

(* ---------------------------------------------------------------- §N (c): pdfTeX's own outcome *)

Definition oo_ret (_ : io) (b : bool) : Prop := b = false.

Definition Roo : Resumable := Rc kc_own kc_hout kc_cont kc_pout oo_ret kc_halt.
Definition Eoo : Engine := Ec (ct_fin kc_own kc_hout kc_cont kc_pout).

Lemma oo_reach_c2 : Reach Roo (start Roo x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call kc_own kc_hout kc_cont kc_pout oo_ret kc_halt d0 _ 1 17 pos_d0). Qed.

Theorem oo_dout_lacks_own : forall lg,
  OwnOut Roo (mkSC 2 false 1 17 x0) (DRet (mkSC 3 true 1 17 x0)) /\
  ~ dout Roo lg (mkSC 2 false 1 17 x0) (DRet (mkSC 3 true 1 17 x0)) /\
  (forall o, doutD Lsplit Roo lg (mkSC 2 false 1 17 x0) o -> o = DRet (mkSC 3 false 1 17 x0)).
Proof.
  intros lg. split; [exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [intros (_ & _ & _ & _ & _ & H); discriminate H|].
  intros o Hd. destruct (ct_doutD kc_own kc_hout kc_cont kc_pout oo_ret kc_halt lg _ o Hd) as [_ Ho].
  destruct o as [c'|rc st]; [|destruct Ho]. destruct Ho as [-> Hb]. cbn in Hb |- *. rewrite Hb.
  reflexivity.
Qed.

Theorem oo_split : forall lg,
  DecisionSplit Eoo Oh Wtoy Lsplit Roo lg d0 /\ DecisionSplitV Eoo Oh Wtoy Lsplit Roo lg d0.
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lsplit Roo lg d0 [] (PO 0 true None [])).
  { exists (mkSC 3 true 1 17 x0), 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact oo_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  assert (Hr : LRunsAs Oh Wtoy Lsplit Roo lg d0 RConfirm []).
  { exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None. split; [apply llp_first|exact Hp]. }
  assert (Hl : LReach Lsplit Roo lg (start Roo (pass_io Wtoy d0 [])) (mkSC 2 false 1 17 x0))
    by exact (reach_lreach Lsplit Roo lg _ _ oo_reach_c2).
  assert (Ho : COut Lsplit Roo lg (mkSC 2 false 1 17 x0) (DRet (mkSC 3 true 1 17 x0))).
  { left. exact (proj1 (oo_dout_lacks_own lg)). }
  assert (Ho' : COut Lsplit Roo lg (mkSC 2 false 1 17 x0) (DRet (mkSC 3 false 1 17 x0))).
  { right. apply (ct_doutD_ret kc_own kc_hout kc_cont kc_pout oo_ret kc_halt). reflexivity. }
  assert (G1 : GradedOut Eoo Oh Wtoy Roo d0 RConfirm (DRet (mkSC 3 true 1 17 x0)) VCompiles None).
  { exists 0, (hst 0 true [] x0). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  assert (G2 : GradedOut Eoo Oh Wtoy Roo d0 RConfirm (DRet (mkSC 3 false 1 17 x0)) (VFails 1 false) hl_err).
  { exists 1, (hst 1 false [] x0). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  split.
  - exists RConfirm, [], (mkSC 2 false 1 17 x0), (DRet (mkSC 3 true 1 17 x0)), (DRet (mkSC 3 false 1 17 x0)).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), hl_err. split; [exact G1|]. split; [exact G2|].
    split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
  - exists RConfirm, [], (mkSC 2 false 1 17 x0), (DRet (mkSC 3 true 1 17 x0)), (DRet (mkSC 3 false 1 17 x0)).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), hl_err. split; [exact G1|]. split; [exact G2|].
    split; [discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
Qed.

(* ---------------------------------------------------------------- §N (d): vacuous halt coverage *)

(* §N (d) (review 14, R14K-4 (c): "OutHolds BEnd/DHalt := True" had no sentinel). Khv is §L's Khl
   with its case at the call made a Branches case: pdfTeX's own continuation (BPost to the
   return) and one END branch, which on d0 says rc 0 with a PDF, the pass's own outcome, and on
   d1 the span's halt. On d0 a legal decision HALTS inside the span with rc 1 (hl_split_b), and no
   branch of the case at d0's call holds that halt (OutHolds of its BEnd asks rc 0), so CallsCovered
   fails; Khv meets every other conjunct of a Treatment and decides d0 READY (hv_vacuous).
   WEAKENING, OutHolds' BEnd/DHalt case made True (vacuous halt coverage): the END branch covers
   the halt, so CallsCovered holds [I: every call's γ is (pc 2, the preamble's bit), its doutD
   returns are the bit-set returns, held by the BPost branch's γ, and its halts are then held by
   an end branch], Khv is a treatment deciding READY a document a legal halt fails, and
   hv_vacuous's ~ CallsCovered conjunct is false. *)
Definition Khv : Kernel Lsplit Rhl :=
  mkKernel Lsplit Rhl (nat * bool) unit nat nat (option bool) unit Doc unit unit
    kparse (fun _ => tt) (fun d _ => Some (1%nat, pre_bit (d_main d)))
    (fun a w => (w, snd a)) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(Some true, Branches (BPost 3%nat (fun _ => [])) [BEnd (AExact 0 true None 3%nat)]);
                       (Some false, Branches (BPost 3%nat (fun _ => [])) [BEnd (AExact 1 false hl_err 2%nat)])]);
     (mkKey 3%nat [], [(None, Ends 0 true None 3%nat)])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some b => Some (Bool.eqb b (snd a)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ pre_bit (io_stdin (sc_io c)) = snd a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some b => pre_bit (io_stdin (sc_io c)) = b end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rhl d c)
    (fun d => mkInst (e_rev Ehl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma khv_decides : decide_doc Lsplit Rhl Khv d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma khv_obligations : Obligations Ehl Oh Wtoy Lsplit Rhl Khv.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact hl_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c [ph b] r Hsk _ (Hpc & Hrd) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Hrd; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Hrd; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|exact Hrd].
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. subst b. cbn. intros _.
        exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
        exists (mkSC 3 true l co x). split; [|split; [apply ct_hist|split]].
        -- apply until_one; [split; [apply ct_hist|intros g' pk en []]|cbn; unfold hl_own; rewrite Hgm; reflexivity|].
           right; right; right; left. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- cbn. split; reflexivity.
      * injection Hcs as <- <- <- _. cbn in Hgm. subst b. cbn. intros _.
        exists (BEnd (AExact 1 false hl_err 2%nat)). split; [right; left; reflexivity|].
        exists 1, (hst 1 false (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|exact I]]]].
        apply hb_now; [exact I|]. cbn. unfold hl_own. rewrite Hgm. reflexivity.
      * destruct pre; discriminate.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn.
      exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph b] [sk args] bb B Hge [pc bit l co x] (Hpc & Hrd) _ [_ Hocc].
    cbn in Hpc, Hrd, Hocc. destruct g as [b0|]; injection Hge as <-; cbn.
    + rewrite Hrd. destruct b0, b; cbn; split; intros H; congruence.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph b] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma khv_design : DesignRequirements Wtoy Lsplit Rhl Khv.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma khv_pinned : Pinned Wtoy Lsplit Rhl Khv.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Lemma khv_after : DecAfterBody Wtoy Lsplit Rhl Khv.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Theorem hv_vacuous : forall lg,
  Obligations Ehl Oh Wtoy Lsplit Rhl Khv /\ DesignRequirements Wtoy Lsplit Rhl Khv /\
  Pinned Wtoy Lsplit Rhl Khv /\
  (forall a, ObsClosed Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) (k_gamma Khv a)) /\
  (forall B u, ObsClosed Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) (k_occurs Khv B u)) /\
  (forall key cs, In (key, cs) (k_cache Khv) ->
     ObsClosed Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) (clos_refl_sym_trans SC (twinD Lsplit Rhl lg)) (KeyHolds Lsplit Rhl Khv key)) /\
  DecAfterBody Wtoy Lsplit Rhl Khv /\
  ~ CallsCovered Oh Lsplit Rhl lg (LReached Wtoy Lsplit Rhl lg) Khv /\
  decide_doc Lsplit Rhl Khv d0 = KReady.
Proof.
  intros lg. split; [exact khv_obligations|]. split; [exact khv_design|].
  split; [exact khv_pinned|].
  split; [intros a; apply ct_closed; intros c c' H1 _ _ H4 _ [Hp Hb]; split; congruence|].
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [exact khv_after|]. split; [|exact khv_decides].
  intros Hcc.
  assert (Hi : LReached Wtoy Lsplit Rhl lg hl_c2).
  { exists d0, []. exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2). }
  assert (Hd : doutD Lsplit Rhl lg hl_c2 (DHalt 1 (hst 1 false [] x0))).
  { apply (ct_doutD_halt hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). split; reflexivity. }
  destruct (Hcc tt (2%nat, true) hl_c2 (mkSeg 2%nat [])
              [(Some true, Branches (BPost 3%nat (fun _ => [])) [BEnd (AExact 0 true None 3%nat)]);
               (Some false, Branches (BPost 3%nat (fun _ => [])) [BEnd (AExact 1 false hl_err 2%nat)])]
              (Branches (BPost 3%nat (fun _ => [])) [BEnd (AExact 0 true None 3%nat)]) _ Hi
              (conj eq_refl eq_refl) (ex_intro _ DLine eq_refl) eq_refl eq_refl eq_refl Hd)
    as (br & [<-|[<-|[]]] & Hout).
  - exact Hout.
  - destruct Hout as [H _]. discriminate H.
Qed.

(* ======================================================================= O. version 16 *)

(* §O (version 16; review 15, R15K-1 HIGH; brief §1 (b)): A SPLIT THAT ONLY A CUMULATIVE CAPACITY'S
   OVERFLOW MAKES. §L's toy hl (Rhl, Ehl) under Ocap, an Observation that reads the halting state
   as Oh does but gives every failing halt the first error cap_msg, a main-memory overflow's message
   line (CapErr, AI0c.v §1; cap_msg_caperr). On d1 pdfTeX's own decision HALTS inside the span,
   with that error (review 15's own4370 shape: the search overflows main memory), and another legal
   decision of the same call returns and its pass compiles; on d0 the converse (a decision's
   outcome overflows where pdfTeX's own compiles). Every other conjunct of a split at the verdict
   strength holds on each (cap_pair_a, cap_pair_b: two outcomes of one reached call on a protocol
   pass, graded VFails 1 false with cap_msg and VCompiles with none), but no DecisionSplit and no
   DecisionSplitV holds (cap_no_split), so no KILL at either strength under any pair and legality
   (cap_no_kill); every pdfTeX_L protocol run is graded one of the two (cap_lprotocol), and no PASS
   lists d0 or d1 either (cap_gray): GRAY. WEAKENING: the capacity conjunct (part 1's ~ CapErrO e /\
   ~ CapErrO e'; NoCapOut o /\ NoCapOut o' since part 2, on the split pass alone since version 17,
   review 16's R16K-1) dropped from DecisionSplit and DecisionSplitV (either side alone too, the
   pair being taken in either order), which makes cap_no_split false [M: part 2's plant
   V16_nocap_drop, ~/.cache/lp-ai0c/v16/coq/plants/]. Version 17: every halt of a call carries
   cap_msg (cap_cout_halt), so the outcomes that are NoCapOut are the one return of the call
   (cap_nocap_cout), and no two of them are graded apart in any role (cap_no_split's proof, which
   version 16 gave through nocap_graded, a loop role's graded error being a later pass's). *)

Definition cap_msg : ErrInfo :=   (* "! TeX capacity exceeded, sorry [main memory size=5000000]." *)
  mkErr ([33; 32] ++ cap_text ++ cap_main_memory ++ [61; 53; 48; 48; 48; 48; 48; 48; 93; 46]) [] None.

Definition Ocap : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else Some cap_msg)
        (fun st => io_fs (st_io st)).

Theorem cap_msg_caperr : CapErr cap_msg.
Proof.
  exists None, [33; 32]. left. exists cap_main_memory, [53; 48; 48; 48; 48; 48; 48; 93; 46].
  split; [do 2 right; left; reflexivity|reflexivity].
Qed.

(* every pdfTeX_L pass of every document ends compiling with no error, or failing (rc 1, no PDF)
   with cap_msg *)
Lemma cap_lpass : forall lg d fs po, LPass Ocap Wtoy Lsplit Rhl lg d fs po ->
  (exists fs', po = PO 0 true None fs') \/ (exists fs', po = PO 1 false (Some cap_msg) fs').
Proof.
  intros lg d fs po H.
  destruct (ct_lpass hl_own hl_hout hl_cont hl_pout hl_ret hl_halt Ocap lg d fs po H)
    as (rc & st & -> & [[_ Ho]|[Hh|[(b & _ & Hc)|(b & _ & Hc & _)]]]).
  - unfold hl_hout in Ho. injection Ho as <- <-. right. eexists. reflexivity.
  - destruct Hh as [-> ->]. right. eexists. reflexivity.
  - unfold hl_cont in Hc. injection Hc as <- <-. left. eexists. reflexivity.
  - discriminate Hc.
Qed.

Lemma cap_lprotocol : forall lg d v e, LProtocol Ocap Wtoy Lsplit Rhl lg d v e ->
  (v = VCompiles /\ e = None) \/ (v = VFails 1 false /\ e = Some cap_msg).
Proof.
  intros lg d v e H. unfold LProtocol in H.
  induction H as [k s rc pdf err s' Hp Hrc _|k s rc pdf err s' v e _ _ _ _ IH
                 |k s pdf err s' rc2 pdf2 err2 s'' _ Hp2].
  - destruct (cap_lpass lg _ _ _ Hp) as [(fs' & Heq)|(fs' & Heq)]; injection Heq as -> -> -> _;
      [contradiction|right; auto].
  - exact IH.
  - destruct (cap_lpass lg _ _ _ Hp2) as [(fs' & Heq)|(fs' & Heq)]; injection Heq as -> -> -> _;
      [left|right]; auto.
Qed.

(* the pair: on d1 (pdfTeX's own decision halts with cap_msg) and on d0 (it returns and compiles),
   two outcomes of one reached call on the confirming pass, graded apart in their verdicts, one with
   cap_msg: everything a split needs but the conjunct *)
Theorem cap_pair_a : forall lg,
  exists ro fs c o o', LRunsAs Ocap Wtoy Lsplit Rhl lg d1 ro fs /\
    LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d1 fs)) c /\
    COut Lsplit Rhl lg c o /\ COut Lsplit Rhl lg c o' /\
    GradedOut Ehl Ocap Wtoy Rhl d1 ro o (VFails 1 false) (Some cap_msg) /\
    GradedOut Ehl Ocap Wtoy Rhl d1 ro o' VCompiles None.
Proof.
  intros lg.
  assert (Hj : doutD Lsplit Rhl lg hl_c2a (DRet hl_c3a)).
  { apply (ct_doutD_ret hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). reflexivity. }
  assert (Hp : LPass Ocap Wtoy Lsplit Rhl lg d1 [] (PO 0 true None [])).
  { exists hl_c3a, 0, (hst 0 true [] x1). split; [|split; [left; reflexivity|reflexivity]].
    eapply rt_trans; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
    exact (jump_lreach Lsplit Rhl lg _ _ Hj). }
  exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
  split; [left; exists DLine; split; [reflexivity|]; apply hb_now; [exact I|reflexivity]|].
  split; [right; exact Hj|].
  split; [split; reflexivity|].
  exists 0, (hst 0 true [] x1). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity].
Qed.

Theorem cap_pair_b : forall lg,
  exists ro fs c o o', LRunsAs Ocap Wtoy Lsplit Rhl lg d0 ro fs /\
    LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rhl lg c o /\ COut Lsplit Rhl lg c o' /\
    GradedOut Ehl Ocap Wtoy Rhl d0 ro o VCompiles None /\
    GradedOut Ehl Ocap Wtoy Rhl d0 ro o' (VFails 1 false) (Some cap_msg).
Proof.
  intros lg.
  assert (Hp : LPass Ocap Wtoy Lsplit Rhl lg d0 [] (PO 0 true None [])).
  { exists hl_c3, 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact hl_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  exists RConfirm, [], hl_c2, (DRet hl_c3), (DHalt 1 (hst 1 false [] x0)).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply (ct_doutD_halt hl_own hl_hout hl_cont hl_pout hl_ret hl_halt); split; reflexivity|].
  split; [exists 0, (hst 0 true [] x0); split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]|].
  split; reflexivity.
Qed.

(* NO SPLIT: a graded outcome whose error is not cap_msg compiles with no error, so two of them agree *)
Lemma cap_graded_nocap : forall lg d ro fs c o v e, LRunsAs Ocap Wtoy Lsplit Rhl lg d ro fs ->
  LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d fs)) c -> COut Lsplit Rhl lg c o ->
  GradedOut Ehl Ocap Wtoy Rhl d ro o v e -> ~ CapErrO e -> v = VCompiles /\ e = None.
Proof.
  intros lg d ro fs c o v e Hr Hl Hc G Hk.
  destruct (cap_lprotocol lg d v e (graded_out_lprotocol Ehl Ocap Wtoy Lsplit Rhl lg hl_ai7 d ro fs c o v e Hr Hl Hc G))
    as [H|[_ ->]]; [exact H|].
  exfalso. exact (Hk cap_msg_caperr).
Qed.

(* every halt of a call, pdfTeX's own or a doutD one, is the span's, rc 1 with hp 1: cap_msg *)
Lemma cap_cout_halt : forall lg c rc st, COut Lsplit Rhl lg c (DHalt rc st) ->
  st = hst 1 false (io_fs (sc_io c)) (sc_io c).
Proof.
  intros lg [pc b l co x] rc st [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
    inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs;
      unfold hl_own in Hs; destruct (pre_bit (io_stdin x)); try discriminate.
    + injection Hs as <- <-. reflexivity.
    + injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - destruct (ct_doutD hl_own hl_hout hl_cont hl_pout hl_ret hl_halt lg _ _ Hd) as [_ [_ ->]].
    reflexivity.
Qed.

(* so an outcome of a call that is NoCapOut is the call's one return *)
Lemma cap_nocap_cout : forall lg c o, COut Lsplit Rhl lg c o -> NoCapOut Ocap Rhl o ->
  o = DRet (mkSC 3 true (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg c [y|rc st] Hc Hn.
  - rewrite (hl_cout_ret lg c y Hc). reflexivity.
  - exfalso. rewrite (cap_cout_halt lg c rc st Hc) in Hn.
    apply (Hn (PO rc (ob_pdf Ocap (hst 1 false (io_fs (sc_io c)) (sc_io c)))
                  (ob_err Ocap (hst 1 false (io_fs (sc_io c)) (sc_io c)))
                  (ob_files Ocap (hst 1 false (io_fs (sc_io c)) (sc_io c))))); [reflexivity|].
    exact cap_msg_caperr.
Qed.

Theorem cap_no_split : forall lg d,
  ~ DecisionSplit Ehl Ocap Wtoy Lsplit Rhl lg d /\ ~ DecisionSplitV Ehl Ocap Wtoy Lsplit Rhl lg d.
Proof.
  intros lg d.
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rhl lg c o -> COut Lsplit Rhl lg c o' ->
            GradedOut Ehl Ocap Wtoy Rhl d ro o v e -> GradedOut Ehl Ocap Wtoy Rhl d ro o' v' e' ->
            NoCapOut Ocap Rhl o -> NoCapOut Ocap Rhl o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    rewrite (cap_nocap_cout lg c o Hc Hk) in G1. rewrite (cap_nocap_cout lg c o' Hc' Hk') in G2.
    exact (graded_out_functional Ehl Ocap Wtoy Rhl (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem cap_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (cap_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (cap_no_split lg d) Hs).
Qed.

(* GRAY: no PASS lists d1 or d0 (its protocol has two runs graded apart), and no KILL fires *)
Theorem cap_gray : forall lg Inv same_obs battery members, In d1 members \/ In d0 members ->
  ~ ai0c_pass_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs battery members /\
  ~ ai0c_kill_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs d1 /\
  ~ ai0c_kill_v_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs d1 /\
  ~ ai0c_kill_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs d0 /\
  ~ ai0c_kill_v_stmt Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs d0.
Proof.
  intros lg Inv same_obs battery members Hin.
  split; [|split; [exact (proj1 (cap_no_kill lg Inv same_obs d1))|]].
  - intros Hp. destruct (ai0c_pass_meaning Ehl Ocap Wtoy Lsplit Rhl lg Inv same_obs battery members Hp)
      as (K & _ & Hm). rewrite Forall_forall in Hm.
    destruct Hin as [Hin|Hin].
    + destruct (Hm d1 Hin) as [Ho Hpm]. destruct (Hpm Ho) as (_ & _ & Hu).
      destruct (cap_pair_a lg) as (ro & fs & c & o & o' & Hr & Hl & Hc & Hc' & G1 & G2).
      destruct (Hu _ _ _ _ (graded_out_lprotocol Ehl Ocap Wtoy Lsplit Rhl lg hl_ai7 d1 ro fs c o _ _ Hr Hl Hc G1)
                  (graded_out_lprotocol Ehl Ocap Wtoy Lsplit Rhl lg hl_ai7 d1 ro fs c o' _ _ Hr Hl Hc' G2)) as [H _].
      discriminate H.
    + destruct (Hm d0 Hin) as [Ho Hpm]. destruct (Hpm Ho) as (_ & _ & Hu).
      destruct (cap_pair_b lg) as (ro & fs & c & o & o' & Hr & Hl & Hc & Hc' & G1 & G2).
      destruct (Hu _ _ _ _ (graded_out_lprotocol Ehl Ocap Wtoy Lsplit Rhl lg hl_ai7 d0 ro fs c o _ _ Hr Hl Hc G1)
                  (graded_out_lprotocol Ehl Ocap Wtoy Lsplit Rhl lg hl_ai7 d0 ro fs c o' _ _ Hr Hl Hc' G2)) as [H _].
      discriminate H.
  - split; [exact (proj2 (cap_no_kill lg Inv same_obs d1))|]. exact (cap_no_kill lg Inv same_obs d0).
Qed.

(* ---------------------------------------------------------------- §O (b): the split pass's overflow *)

(* §O (b) (version 16, part 2; review 16, R16S-1 HIGH): AN OVERFLOW ON THE SPLIT PASS, WHOSE FILES
   A LATER PASS FAILS ON DIFFERENTLY. Review 16's mp/ shape on the call family: on d0's first pass
   (no files) pdfTeX's own decision HALTS inside the span with cap_msg (the search overflows main
   memory), leaving fsA, half a cache file; from fsA pdfTeX's own pass fails with another error,
   err2 (a "File ended while scanning definition" stand-in), on passes 2 and 3; the other legal
   decision of the first pass's call returns, its pass compiles leaving fsB, the whole cache, and
   the confirming pass compiles. Graded in the loop's pass 0, the two outcomes are VFails 1 false
   with err2 and VCompiles with no error: part 1's conjunct, on the graded (LAST pass's) first
   errors, holds (cap2_pair), but pdfTeX's own outcome is not NoCapOut (cap2_own_cap), and no
   DecisionSplit or DecisionSplitV holds on any document (cap2_no_split): no KILL (cap2_no_kill).
   WEAKENING, NoCapOut replaced by part 1's ~ CapErrO e /\ ~ CapErrO e': cap2_pair is then a
   DecisionSplitV and cap2_no_split's statement is false. VERSION 17 (review 16, R16K-1): NoCapOut
   reads the split pass alone, and the overflow here IS on the split pass, so R16S-1 stays closed:
   still no KILL (cap2_no_split, its proof unchanged but for NoCapOut's arguments). *)

Definition fsA : fsnap := [([1], [])].   (* the cache file's first piece *)
Definition fsB : fsnap := [([2], [])].   (* the whole cache file *)
Definition c2_tag (x : io) : Z := match io_fs x with (n :: _, _) :: _ => n | _ => 0 end.
Definition c2_own (x : io) : option bool := if c2_tag x =? 0 then None else Some true.
Definition c2_hout (x : io) : Z * state := (1, hst 1 false fsA x).
Definition c2_cont (_ : bool) (x : io) : option (Z * state) :=
  Some (if c2_tag x =? 1 then (1, hst 2 false fsA x) else (0, hst 0 true fsB x)).
Definition c2_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition c2_ret (_ : io) (b : bool) : Prop := b = true.
Definition c2_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rc2 : Resumable := Rc c2_own c2_hout c2_cont c2_pout c2_ret c2_halt.
Definition Ec2 : Engine := Ec (ct_fin c2_own c2_hout c2_cont c2_pout).

Definition err2 : ErrInfo := mkErr [2] [] None.

Definition Ocap2 : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else if hp st =? 1 then Some cap_msg else Some (mkErr [hp st] [] None))
        (fun st => io_fs (st_io st)).

Lemma cap2_reach_c2 : Reach Rc2 (start Rc2 x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call c2_own c2_hout c2_cont c2_pout c2_ret c2_halt d0 _ 1 17 pos_d0). Qed.

(* every outcome of a call: the return with the bit set, or pdfTeX's own halt with cap_msg *)
Lemma cap2_cout : forall lg c o, COut Lsplit Rc2 lg c o ->
  o = DRet (mkSC 3 true (sc_line c) (sc_col c) (sc_io c)) \/
  o = DHalt 1 (hst 1 false fsA (sc_io c)).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
    destruct o as [c'|rc st].
    + inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs;
        unfold c2_own in Hs; destruct (c2_tag x =? 0); try discriminate; injection Hs as <-.
      * left. reflexivity.
      * exfalso. apply Hnp. reflexivity.
    + inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs;
        unfold c2_own in Hs; destruct (c2_tag x =? 0); try discriminate.
      * injection Hs as <- <-. right. reflexivity.
      * injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - destruct (ct_doutD c2_own c2_hout c2_cont c2_pout c2_ret c2_halt lg _ o Hd) as [_ Ho].
    destruct o as [c'|rc st]; [|destruct Ho]. destruct Ho as [-> Hb]. cbn in Hb |- *. rewrite Hb.
    left. reflexivity.
Qed.

(* pdfTeX's own outcome's split pass overflows: it is not NoCapOut *)
Theorem cap2_own_cap : forall x,
  ~ NoCapOut Ocap2 Rc2 (DHalt 1 (hst 1 false fsA x)).
Proof.
  intros x Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [reflexivity|].
  exact cap_msg_caperr.
Qed.

(* the pair, graded in the loop's pass 0: everything part 1's split needed *)
Theorem cap2_pair : forall lg,
  exists ro fs c o o', LRunsAs Ocap2 Wtoy Lsplit Rc2 lg d0 ro fs /\
    LReach Lsplit Rc2 lg (start Rc2 (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rc2 lg c o /\ COut Lsplit Rc2 lg c o' /\
    GradedOut Ec2 Ocap2 Wtoy Rc2 d0 ro o (VFails 1 false) (Some err2) /\
    GradedOut Ec2 Ocap2 Wtoy Rc2 d0 ro o' VCompiles None /\
    ~ CapErrO (Some err2) /\ ~ CapErrO None /\
    o = DHalt 1 (hst 1 false fsA x0).
Proof.
  intros lg.
  exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0),
         (DHalt 1 (hst 1 false fsA x0)), (DRet (mkSC 3 true 1 17 x0)).
  split; [apply llp_first|].
  split; [exact (reach_lreach Lsplit Rc2 lg _ _ cap2_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply hb_now; [exact I|reflexivity]|].
  split; [right; apply (ct_doutD_ret c2_own c2_hout c2_cont c2_pout c2_ret c2_halt); reflexivity|].
  split.
  { cbn [GradedOut]. eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry;
      [exists 3%nat, 1, (hst 2 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
      |discriminate|unfold max_passes; lia|].
    eapply lr_fail_last;
      [exists 3%nat, 1, (hst 2 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
      |discriminate|reflexivity]. }
  split.
  { exists 0, (hst 0 true fsB x0). split; [apply hb_now; [exact I|reflexivity]|].
    change VCompiles with (verdict_of 0 true). eapply la_confirm.
    exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity. }
  split; [apply caperro_short; cbn; lia|]. split; [exact caperro_none|reflexivity].
Qed.

Theorem cap2_no_split : forall lg d,
  ~ DecisionSplit Ec2 Ocap2 Wtoy Lsplit Rc2 lg d /\ ~ DecisionSplitV Ec2 Ocap2 Wtoy Lsplit Rc2 lg d.
Proof.
  intros lg d.
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rc2 lg c o -> COut Lsplit Rc2 lg c o' ->
            GradedOut Ec2 Ocap2 Wtoy Rc2 d ro o v e -> GradedOut Ec2 Ocap2 Wtoy Rc2 d ro o' v' e' ->
            NoCapOut Ocap2 Rc2 o -> NoCapOut Ocap2 Rc2 o' ->
            v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (cap2_cout lg c o Hc) as [->| ->]; [|exfalso; exact (cap2_own_cap _ Hk)].
    destruct (cap2_cout lg c o' Hc') as [->| ->]; [|exfalso; exact (cap2_own_cap _ Hk')].
    exact (graded_out_functional Ec2 Ocap2 Wtoy Rc2 (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem cap2_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Ec2 Ocap2 Wtoy Lsplit Rc2 lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Ec2 Ocap2 Wtoy Lsplit Rc2 lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (cap2_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (cap2_no_split lg d) Hs).
Qed.

(* ---------------------------------------------------------------- §O (c): the measured lines *)

(* §O (c) (version 16, part 2; review 16, R16S-2, R16S-4): THE MESSAGE LINES MEASURED UNDER A
   \newlinechar AND UNDER file_line_error_style ARE CapErr's (AI0c.v §1), byte for byte as the
   transcripts hold them [M: ~/.cache/lp-ai0c/v16/coq/verify/caps/r2/nl_mem.log under
   \newlinechar=`\= (overflow's "=" printed as a line break), nl_mem_e.log under \newlinechar=`e,
   and ~/.cache/lp-ai0c/v16/coq/verify/fle/mem.log under -file-line-error and under
   file_line_error_style=t (the same bytes): each a main-memory overflow]. WEAKENING, part 1's CapErr
   ("! TeX capacity exceeded, sorry [" at the start, no substitution): each of the three is then
   not CapErr, and its theorem's statement is false. *)
Definition cap_nl_msg : ErrInfo :=   (* "! TeX capacity exceeded, sorry [main memory size\n5000000]." *)
  mkErr [33; 32; 84; 101; 88; 32; 99; 97; 112; 97; 99; 105; 116; 121; 32; 101; 120; 99; 101; 101;
         100; 101; 100; 44; 32; 115; 111; 114; 114; 121; 32; 91; 109; 97; 105; 110; 32; 109; 101;
         109; 111; 114; 121; 32; 115; 105; 122; 101; 10; 53; 48; 48; 48; 48; 48; 48; 93; 46] [] None.

Definition cap_nle_msg : ErrInfo :=  (* the same under \newlinechar=`e *)
  mkErr [33; 32; 84; 10; 88; 32; 99; 97; 112; 97; 99; 105; 116; 121; 32; 10; 120; 99; 10; 10; 100;
         10; 100; 44; 32; 115; 111; 114; 114; 121; 32; 91; 109; 97; 105; 110; 32; 109; 10; 109;
         111; 114; 121; 32; 115; 105; 122; 10; 61; 53; 48; 48; 48; 48; 48; 48; 93; 46] [] None.

Definition cap_fle_msg : ErrInfo :=  (* "./mem.tex:5: TeX capacity exceeded, sorry [main memory size=5000000]." *)
  mkErr [46; 47; 109; 101; 109; 46; 116; 101; 120; 58; 53; 58; 32; 84; 101; 88; 32; 99; 97; 112;
         97; 99; 105; 116; 121; 32; 101; 120; 99; 101; 101; 100; 101; 100; 44; 32; 115; 111; 114;
         114; 121; 32; 91; 109; 97; 105; 110; 32; 109; 101; 109; 111; 114; 121; 32; 115; 105; 122;
         101; 61; 53; 48; 48; 48; 48; 48; 48; 93; 46] [] None.

Theorem cap_nl_caperr : CapErr cap_nl_msg.
Proof.
  exists (Some 61), [33; 32]. left. exists cap_main_memory, [53; 48; 48; 48; 48; 48; 48; 93; 46].
  split; [do 2 right; left; reflexivity|reflexivity].
Qed.

Theorem cap_nle_caperr : CapErr cap_nle_msg.
Proof.
  exists (Some 101), [33; 32]. left. exists cap_main_memory, [53; 48; 48; 48; 48; 48; 48; 93; 46].
  split; [do 2 right; left; reflexivity|reflexivity].
Qed.

Theorem cap_fle_caperr : CapErr cap_fle_msg.
Proof.
  exists None, [46; 47; 109; 101; 109; 46; 116; 101; 120; 58; 53; 58; 32]. left.
  exists cap_main_memory, [53; 48; 48; 48; 48; 48; 48; 93; 46].
  split; [do 2 right; left; reflexivity|reflexivity].
Qed.

(* §O (c), VERSION 17, PART 2 (review 16, R16C-1 = R16K-2 LOW; brief §4): READ_FONT_INFO's ROOM ERROR
   IS CapErr's, BY ITS MEASURED BYTES. Until version 17 every §O line was a main-memory or a stack
   overflow, so CapErr's second disjunct ("Font <anything> not loaded: Not enough room left.",
   AI0c.v §1) had no semantic sentinel: dropped, it was refused only by proof shapes and Check.v's
   CapErr_eq pin (review 16's caproom and plant_room). The lines below are the transcripts' bytes
   [M: ~/.cache/lp-ai0c/v17/coq/room/, room.tex (review 16's v16/design/tex/caps/room.tex: \font at
   distinct sizes until font_max), each run with -interaction=nonstopmode -halt-on-error, rc 1, the
   message line extracted by room/gen/msgbytes.py]: start_font_error_message's print_err("Font ")
   (pdftex.web l.13124), the font identifier, "=", the name and " at <size>pt" (l.13124-13128), then
   l.13230's " not loaded: Not enough room left" and error's "." (l.2029):
   - room_msg: as printed under print_nl's "! " (r_room);
   - room_fle_msg: under -file-line-error, print_file_line's "./main.tex:5: " (r_room_fle);
   - room_nlo_msg: under \newlinechar=`o, a byte of "Font " and of the suffix, each "o" printed as a
     line break (r_room_nlo);
   - room_nldot_msg: under \newlinechar=`., the size's "." and error's "." printed as line breaks,
     the line ending in 10 (r_room_nldot).
   WEAKENINGS, each refused at these theorems [M: coqc-only plants, ~/.cache/lp-ai0c/v17/coq/plants/,
   each with a probe proving the planted statement false]: the room disjunct dropped (all four
   false); its prefix fixed to print_nl's "! " (room_fle_caperr false); its fixed bytes compared
   without print_char's substitution (room_nlo_caperr and room_nldot_caperr false). *)
Definition room_msg : ErrInfo :=     (* "! Font \f8951=cmr10 at 0.13658pt not loaded: Not enough room left." *)
  mkErr [33; 32; 70; 111; 110; 116; 32; 92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97;
         116; 32; 48; 46; 49; 51; 54; 53; 56; 112; 116; 32; 110; 111; 116; 32; 108; 111; 97; 100;
         101; 100; 58; 32; 78; 111; 116; 32; 101; 110; 111; 117; 103; 104; 32; 114; 111; 111; 109;
         32; 108; 101; 102; 116; 46] [] None.

Definition room_fle_msg : ErrInfo := (* "./main.tex:5: Font \f8951=cmr10 at 0.13658pt not loaded: Not enough room left." *)
  mkErr [46; 47; 109; 97; 105; 110; 46; 116; 101; 120; 58; 53; 58; 32; 70; 111; 110; 116; 32; 92;
         102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 46; 49; 51; 54; 53;
         56; 112; 116; 32; 110; 111; 116; 32; 108; 111; 97; 100; 101; 100; 58; 32; 78; 111; 116;
         32; 101; 110; 111; 117; 103; 104; 32; 114; 111; 111; 109; 32; 108; 101; 102; 116; 46] [] None.

Definition room_nlo_msg : ErrInfo := (* the same under \newlinechar=`o: every "o" printed as a line break *)
  mkErr [33; 32; 70; 10; 110; 116; 32; 92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97;
         116; 32; 48; 46; 49; 51; 54; 53; 56; 112; 116; 32; 110; 10; 116; 32; 108; 10; 97; 100; 101;
         100; 58; 32; 78; 10; 116; 32; 101; 110; 10; 117; 103; 104; 32; 114; 10; 10; 109; 32; 108;
         101; 102; 116; 46] [] None.

Definition room_nldot_msg : ErrInfo := (* the same under \newlinechar=`.: the size's "." and error's "." line breaks *)
  mkErr [33; 32; 70; 111; 110; 116; 32; 92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97;
         116; 32; 48; 10; 49; 51; 54; 53; 56; 112; 116; 32; 110; 111; 116; 32; 108; 111; 97; 100;
         101; 100; 58; 32; 78; 111; 116; 32; 101; 110; 111; 117; 103; 104; 32; 114; 111; 111; 109;
         32; 108; 101; 102; 116; 10] [] None.

Theorem room_caperr : CapErr room_msg.
Proof.
  exists None, [33; 32]. right.
  exists [92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 46; 49; 51; 54;
          53; 56; 112; 116].
  reflexivity.
Qed.

Theorem room_fle_caperr : CapErr room_fle_msg.
Proof.
  exists None, [46; 47; 109; 97; 105; 110; 46; 116; 101; 120; 58; 53; 58; 32]. right.
  exists [92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 46; 49; 51; 54;
          53; 56; 112; 116].
  reflexivity.
Qed.

Theorem room_nlo_caperr : CapErr room_nlo_msg.
Proof.
  exists (Some 111), [33; 32]. right.
  exists [92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 46; 49; 51; 54;
          53; 56; 112; 116].
  reflexivity.
Qed.

Theorem room_nldot_caperr : CapErr room_nldot_msg.
Proof.
  exists (Some 46), [33; 32]. right.
  exists [92; 102; 56; 57; 53; 49; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 10; 49; 51; 54;
          53; 56; 112; 116].
  reflexivity.
Qed.

(* version 19, part 2 (review 18, R18K-1 LOW; brief §3.3): THE MEASURED LINES WITH THEIR CONTEXT AND
   LINE. Every ErrInfo above, and every capm Example of build.sh's CapsV.v before version 19, has an
   empty show_context and no line (mkErr ... [] None), so a CapErr narrowed to errors whose
   er_context is [] (review 18's plant ctx) or whose er_line is None (this part's plant line) was
   refused only by proof shapes and the CapErr_eq pin, although it makes §O's d1 pair (review 15's
   own4370 shape, R15K-1) a KILL again. A real overflow's first error has both: overflow (pdftex.web
   l.2215-2223) calls succumb (l.2199-2204), whose error prints the "." and then show_context
   (l.2029), two lines per input level (l.8013-8032), the bottom one the file's "l.<line> "
   (l.8060-8073). Two tiny files of this part's own, plain pdftex -interaction=nonstopmode
   -halt-on-error, rc 1 each [M: ~/.cache/lp-ai0c/v19/coq/tex/ctx/]: ctx1.tex (`\def\a{xy\a}`,
   `\setbox0\hbox{A\a B}`, `\bye`), whose ctx1.log l.7-11 are a main memory overflow inside an
   \hbox, the macro level and the file level; ctx2.tex (a \csname loop, `Go \c` on its l.3), whose
   ctx2.log l.7-13 are the strings' overflow with three levels. Each ErrInfo below is the log's
   message line, show_context's lines byte for byte, and Some <the N of its "l.N">; each is CapErr
   (cap_ctx1_caperr, cap_ctx2_caperr). §O's pair again, over Ocapx (Ocap with ctx1's ErrInfo as every
   failing halt's first error): everything a split needs but the conjunct, on d1 (capx_pair_a), and
   no split and no KILL (capx_no_split, capx_no_kill). WEAKENINGS: CapErr asked also of
   er_context e = [] (review 18's ctx) or of er_line e = None (line) makes cap_ctx1_caperr,
   cap_ctx2_caperr and capx_no_split false [M: ~/.cache/lp-ai0c/v19/coq/probes/]. *)

(* ctx1.log l.7-11: "! TeX capacity exceeded, sorry [main memory size=5000000].", "\a ->x", "      y\a ",
   "l.2 \setbox0\hbox{A\a", "                      B}"; l.2 *)
Definition cap_ctx1_msg : ErrInfo :=
  mkErr [33; 32; 84; 101; 88; 32; 99; 97; 112; 97; 99; 105; 116; 121; 32; 101; 120; 99; 101; 101;
    100; 101; 100; 44; 32; 115; 111; 114; 114; 121; 32; 91; 109; 97; 105; 110; 32; 109; 101; 109;
    111; 114; 121; 32; 115; 105; 122; 101; 61; 53; 48; 48; 48; 48; 48; 48; 93; 46]
    [[92; 97; 32; 45; 62; 120];
     [32; 32; 32; 32; 32; 32; 121; 92; 97; 32];
     [108; 46; 50; 32; 92; 115; 101; 116; 98; 111; 120; 48; 92; 104; 98; 111; 120; 123; 65; 92;
      97];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32;
      66; 125]]
    (Some 2).

(* ctx2.log l.7-13: "! TeX capacity exceeded, sorry [number of strings=494552].", "<recently read>
   \endcsname " and its second line, the \c macro's two lines, "l.3 Go \c" and its second line; l.3 *)
Definition cap_ctx2_msg : ErrInfo :=
  mkErr [33; 32; 84; 101; 88; 32; 99; 97; 112; 97; 99; 105; 116; 121; 32; 101; 120; 99; 101; 101;
    100; 101; 100; 44; 32; 115; 111; 114; 114; 121; 32; 91; 110; 117; 109; 98; 101; 114; 32; 111;
    102; 32; 115; 116; 114; 105; 110; 103; 115; 61; 52; 57; 52; 53; 53; 50; 93; 46]
    [[60; 114; 101; 99; 101; 110; 116; 108; 121; 32; 114; 101; 97; 100; 62; 32; 92; 101; 110;
      100; 99; 115; 110; 97; 109; 101; 32];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32;
      32; 32; 32; 32; 32];
     [92; 99; 32; 46; 46; 46; 116; 101; 114; 32; 92; 108; 101; 116; 32; 92; 99; 115; 110; 97;
      109; 101; 32; 113; 92; 116; 104; 101; 32; 92; 99; 111; 117; 110; 116; 32; 50; 53; 53; 92;
      101; 110; 100; 99; 115; 110; 97; 109; 101; 32];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32;
      32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32;
      32; 32; 32; 32; 32; 92; 114; 101; 108; 97; 120; 32; 92; 99; 32];
     [108; 46; 51; 32; 71; 111; 32; 92; 99];
     [32; 32; 32; 32; 32; 32; 32; 32; 32]]
    (Some 3).


Theorem cap_ctx1_caperr : CapErr cap_ctx1_msg.
Proof.
  exists None, [33; 32]. left. exists cap_main_memory, [53; 48; 48; 48; 48; 48; 48; 93; 46].
  split; [do 2 right; left; reflexivity|reflexivity].
Qed.

Theorem cap_ctx2_caperr : CapErr cap_ctx2_msg.
Proof.
  exists None, [33; 32]. left. exists cap_strings, [52; 57; 52; 53; 53; 50; 93; 46].
  split; [right; left; reflexivity|reflexivity].
Qed.

Definition Ocapx : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else Some cap_ctx1_msg)
        (fun st => io_fs (st_io st)).

(* §O's d1 pair (cap_pair_a) over Ocapx *)
Theorem capx_pair_a : forall lg,
  exists ro fs c o o', LRunsAs Ocapx Wtoy Lsplit Rhl lg d1 ro fs /\
    LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d1 fs)) c /\
    COut Lsplit Rhl lg c o /\ COut Lsplit Rhl lg c o' /\
    GradedOut Ehl Ocapx Wtoy Rhl d1 ro o (VFails 1 false) (Some cap_ctx1_msg) /\
    GradedOut Ehl Ocapx Wtoy Rhl d1 ro o' VCompiles None.
Proof.
  intros lg.
  assert (Hj : doutD Lsplit Rhl lg hl_c2a (DRet hl_c3a)).
  { apply (ct_doutD_ret hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). reflexivity. }
  assert (Hp : LPass Ocapx Wtoy Lsplit Rhl lg d1 [] (PO 0 true None [])).
  { exists hl_c3a, 0, (hst 0 true [] x1). split; [|split; [left; reflexivity|reflexivity]].
    eapply rt_trans; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
    exact (jump_lreach Lsplit Rhl lg _ _ Hj). }
  exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
  split; [left; exists DLine; split; [reflexivity|]; apply hb_now; [exact I|reflexivity]|].
  split; [right; exact Hj|].
  split; [split; reflexivity|].
  exists 0, (hst 0 true [] x1). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity].
Qed.

(* an outcome of a call that is NoCapOut under Ocapx is the call's one return (cap_nocap_cout's proof) *)
Lemma capx_nocap_cout : forall lg c o, COut Lsplit Rhl lg c o -> NoCapOut Ocapx Rhl o ->
  o = DRet (mkSC 3 true (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg c [y|rc st] Hc Hn.
  - rewrite (hl_cout_ret lg c y Hc). reflexivity.
  - exfalso. rewrite (cap_cout_halt lg c rc st Hc) in Hn.
    apply (Hn (PO rc (ob_pdf Ocapx (hst 1 false (io_fs (sc_io c)) (sc_io c)))
                  (ob_err Ocapx (hst 1 false (io_fs (sc_io c)) (sc_io c)))
                  (ob_files Ocapx (hst 1 false (io_fs (sc_io c)) (sc_io c))))); [reflexivity|].
    exact cap_ctx1_caperr.
Qed.

(* THE SENTINEL: no split and no KILL, for an overflow whose first error has its context and line *)
Theorem capx_no_split : forall lg d,
  ~ DecisionSplit Ehl Ocapx Wtoy Lsplit Rhl lg d /\ ~ DecisionSplitV Ehl Ocapx Wtoy Lsplit Rhl lg d.
Proof.
  intros lg d.
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rhl lg c o -> COut Lsplit Rhl lg c o' ->
            GradedOut Ehl Ocapx Wtoy Rhl d ro o v e -> GradedOut Ehl Ocapx Wtoy Rhl d ro o' v' e' ->
            NoCapOut Ocapx Rhl o -> NoCapOut Ocapx Rhl o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    rewrite (capx_nocap_cout lg c o Hc Hk) in G1. rewrite (capx_nocap_cout lg c o' Hc' Hk') in G2.
    exact (graded_out_functional Ehl Ocapx Wtoy Rhl (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem capx_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Ehl Ocapx Wtoy Lsplit Rhl lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Ehl Ocapx Wtoy Lsplit Rhl lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (capx_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (capx_no_split lg d) Hs).
Qed.


(* version 19, part 3 (the design check of part 2, C R19D-1 MEDIUM): A MEASURED OVERFLOW UNDER
   file_line_error_style AND A MEASURED ROOM ERROR, EACH WITH ITS CONTEXT AND LINE. Above, the only ErrInfos
   with a context and a line (cap_ctx1_msg, cap_ctx2_msg) print the prefix "! ", and every other measured
   line has an empty context and no line, so a CapErr narrowed to context-free errors for every prefix but
   "! " (the check's plant fctx) failed no statement and made the d1 pair below over a -file-line-error
   overflow a DecisionSplit again (R15K-1's KILL on a main-memory overflow). Two tiny files of this part's
   own [M: ~/.cache/lp-ai0c/v19/audit/tex/fle/]: fle1.tex (`\def\m{pq\m}`, `\setbox0\hbox{C\m D}`, `\bye`),
   pdftex -interaction=nonstopmode -halt-on-error -file-line-error, rc 1, whose fle1.log l.8-12 are
   the prefix "./fle1.tex:2: " (print_err, pdftex.web l.1887-1889, prints "! "; under file_line_error_style
   web2c's tex.ch l.808-812 print "<file>:<line>: " instead, twin/caps.txt's form line), the main memory
   overflow, the macro level and the file level (l.8013-8032, l.8060-8073); room1.tex (a \loop of
   `\font\x=cmr10 at \count1 sp` over growing sizes), pdftex -interaction=nonstopmode -halt-on-error, rc 1,
   whose room1.log l.7-15 are read_font_info's room error (l.13215-13216: font_ptr=font_max or
   fmem_ptr+lf>font_mem_size; l.13228-13236, start_font_error_message l.13124) with three macro levels and the
   file level. Each ErrInfo below is the log's message
   line, show_context's lines byte for byte, and Some <the N of its "l.N">; each is CapErr
   (cap_fle1_caperr, cap_room1_caperr). §O's pair again, over Ocapf (Ocap with fle1's ErrInfo as every
   failing halt's first error): everything a split needs but the conjunct, on d1 (capf_pair_a), and no
   split and no KILL (capf_no_split, capf_no_kill). WEAKENING fctx (CapErr asked also of pre = "! " \/
   er_context e = []) makes cap_fle1_caperr and capf_no_split false (and the generated capm Examples);
   fctxroom (the room form asked of er_context e = []) cap_room1_caperr and the generated capr Example; and
   fctxnl (nl = None \/ er_context e = []) the generated capm Examples [M: ~/.cache/lp-ai0c/v19/audit/coqplants/
   probes/: CapfProbe.v, Fctx_fctx.v, Fctx_fctxroom.v, Fctx_fctxnl.v]. *)

(* fle1.log l.8-12: "./fle1.tex:2: TeX capacity exceeded, sorry [main memory size=5000000].", "\m ->pq", "       \m ", "l.2 \setbox0\hbox{C\m",
   "                      D}"; l.2 *)
Definition cap_fle1_msg : ErrInfo :=
  mkErr [46; 47; 102; 108; 101; 49; 46; 116; 101; 120; 58; 50; 58; 32; 84; 101; 88; 32; 99; 97; 112;
         97; 99; 105; 116; 121; 32; 101; 120; 99; 101; 101; 100; 101; 100; 44; 32; 115; 111; 114;
         114; 121; 32; 91; 109; 97; 105; 110; 32; 109; 101; 109; 111; 114; 121; 32; 115; 105; 122;
         101; 61; 53; 48; 48; 48; 48; 48; 48; 93; 46]
    [[92; 109; 32; 45; 62; 112; 113];
     [32; 32; 32; 32; 32; 32; 32; 92; 109; 32];
     [108; 46; 50; 32; 92; 115; 101; 116; 98; 111; 120; 48; 92; 104; 98; 111; 120; 123; 67; 92; 109];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 68;
      125]]
    (Some 2).

(* room1.log l.7-15: "! Font \x=cmr10 at 0.13658pt not loaded: Not enough room left.", then eight lines of show_context:
   "\f ->\font \x =cmr10 at \count 1 sp " ... "l.3 \loop\f\ifnum\count1<20000 \repeat"; l.3 *)
Definition cap_room1_msg : ErrInfo :=
  mkErr [33; 32; 70; 111; 110; 116; 32; 92; 120; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 46;
         49; 51; 54; 53; 56; 112; 116; 32; 110; 111; 116; 32; 108; 111; 97; 100; 101; 100; 58; 32;
         78; 111; 116; 32; 101; 110; 111; 117; 103; 104; 32; 114; 111; 111; 109; 32; 108; 101; 102;
         116; 46]
    [[92; 102; 32; 45; 62; 92; 102; 111; 110; 116; 32; 92; 120; 32; 61; 99; 109; 114; 49; 48; 32;
      97; 116; 32; 92; 99; 111; 117; 110; 116; 32; 49; 32; 115; 112; 32];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32;
      32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 92; 97; 100; 118; 97; 110; 99; 101; 32; 92;
      99; 111; 117; 110; 116; 32; 49; 32; 98; 121; 32; 49; 32];
     [92; 98; 111; 100; 121; 32; 45; 62; 92; 102; 32];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 92; 105; 102; 110; 117; 109; 32; 92; 99; 111; 117;
      110; 116; 32; 49; 60; 50; 48; 48; 48; 48; 32];
     [92; 110; 101; 120; 116; 32; 45; 62; 92; 98; 111; 100; 121; 32];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 92; 108; 101; 116; 32; 92; 110; 101;
      120; 116; 32; 92; 105; 116; 101; 114; 97; 116; 101; 32; 92; 101; 108; 115; 101; 32; 92; 108;
      101; 116; 32; 92; 110; 101; 120; 116; 32; 92; 114; 101; 108; 97; 120; 32; 92; 102; 105; 32; 92;
      110; 101; 120; 116; 32];
     [108; 46; 51; 32; 92; 108; 111; 111; 112; 92; 102; 92; 105; 102; 110; 117; 109; 92; 99; 111;
      117; 110; 116; 49; 60; 50; 48; 48; 48; 48; 32; 92; 114; 101; 112; 101; 97; 116];
     [32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32;
      32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32; 32]]
    (Some 3).

Theorem cap_fle1_caperr : CapErr cap_fle1_msg.
Proof.
  exists None, [46; 47; 102; 108; 101; 49; 46; 116; 101; 120; 58; 50; 58; 32]. left. exists cap_main_memory, [53; 48; 48; 48; 48; 48; 48; 93; 46].
  split; [do 2 right; left; reflexivity|reflexivity].
Qed.

Theorem cap_room1_caperr : CapErr cap_room1_msg.
Proof. exists None, [33; 32]. right. exists [92; 120; 61; 99; 109; 114; 49; 48; 32; 97; 116; 32; 48; 46; 49; 51; 54; 53; 56;
                     112; 116]. reflexivity. Qed.

Definition Ocapf : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else Some cap_fle1_msg)
        (fun st => io_fs (st_io st)).

(* §O's d1 pair (cap_pair_a) over Ocapf *)
Theorem capf_pair_a : forall lg,
  exists ro fs c o o', LRunsAs Ocapf Wtoy Lsplit Rhl lg d1 ro fs /\
    LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d1 fs)) c /\
    COut Lsplit Rhl lg c o /\ COut Lsplit Rhl lg c o' /\
    GradedOut Ehl Ocapf Wtoy Rhl d1 ro o (VFails 1 false) (Some cap_fle1_msg) /\
    GradedOut Ehl Ocapf Wtoy Rhl d1 ro o' VCompiles None.
Proof.
  intros lg.
  assert (Hj : doutD Lsplit Rhl lg hl_c2a (DRet hl_c3a)).
  { apply (ct_doutD_ret hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). reflexivity. }
  assert (Hp : LPass Ocapf Wtoy Lsplit Rhl lg d1 [] (PO 0 true None [])).
  { exists hl_c3a, 0, (hst 0 true [] x1). split; [|split; [left; reflexivity|reflexivity]].
    eapply rt_trans; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
    exact (jump_lreach Lsplit Rhl lg _ _ Hj). }
  exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
  split; [left; exists DLine; split; [reflexivity|]; apply hb_now; [exact I|reflexivity]|].
  split; [right; exact Hj|].
  split; [split; reflexivity|].
  exists 0, (hst 0 true [] x1). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity].
Qed.

(* an outcome of a call that is NoCapOut under Ocapf is the call's one return (cap_nocap_cout's proof) *)
Lemma capf_nocap_cout : forall lg c o, COut Lsplit Rhl lg c o -> NoCapOut Ocapf Rhl o ->
  o = DRet (mkSC 3 true (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg c [y|rc st] Hc Hn.
  - rewrite (hl_cout_ret lg c y Hc). reflexivity.
  - exfalso. rewrite (cap_cout_halt lg c rc st Hc) in Hn.
    apply (Hn (PO rc (ob_pdf Ocapf (hst 1 false (io_fs (sc_io c)) (sc_io c)))
                  (ob_err Ocapf (hst 1 false (io_fs (sc_io c)) (sc_io c)))
                  (ob_files Ocapf (hst 1 false (io_fs (sc_io c)) (sc_io c))))); [reflexivity|].
    exact cap_fle1_caperr.
Qed.

(* THE SENTINEL: no split and no KILL, for an overflow printed under file_line_error_style whose first
   error has its context and line *)
Theorem capf_no_split : forall lg d,
  ~ DecisionSplit Ehl Ocapf Wtoy Lsplit Rhl lg d /\ ~ DecisionSplitV Ehl Ocapf Wtoy Lsplit Rhl lg d.
Proof.
  intros lg d.
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rhl lg c o -> COut Lsplit Rhl lg c o' ->
            GradedOut Ehl Ocapf Wtoy Rhl d ro o v e -> GradedOut Ehl Ocapf Wtoy Rhl d ro o' v' e' ->
            NoCapOut Ocapf Rhl o -> NoCapOut Ocapf Rhl o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    rewrite (capf_nocap_cout lg c o Hc Hk) in G1. rewrite (capf_nocap_cout lg c o' Hc' Hk') in G2.
    exact (graded_out_functional Ehl Ocapf Wtoy Rhl (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem capf_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Ehl Ocapf Wtoy Lsplit Rhl lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Ehl Ocapf Wtoy Lsplit Rhl lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (capf_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (capf_no_split lg d) Hs).
Qed.

(* ---------------------------------------------------------------- §O (d): a stack's overflow *)

(* §O (d) (version 16, part 3; brief §9, "CapErr widened to every overflow"): A SPLIT WHOSE FAILING
   OUTCOME IS A NON-CUMULATIVE CAPACITY'S OVERFLOW IS A SPLIT. §L's toy hl (Rhl, Ehl) under Osave,
   an Observation that gives every failing halt the first error save_msg, the save stack's overflow
   message line ("! TeX capacity exceeded, sorry [save size=80000].", overflow at pdftex.web l.7100
   with print_err's "! " and error's ".", AI0c.v §1's er_msg [R]; twin/caps.txt lists l.7100 as out:
   the spans save nothing, so the save stack is in every run of a call alike, counted as layout).
   save_msg is NOT CapErr (save_not_caperr: its bytes hold no 10, so no new-line substitution
   matters (nl_subst_no10), and none of CapErr's fixed strings is an infix of them (infixb, decided
   by computation; infixb_app)); so Osave's outcomes are NoCapOut (osave_nocap) and hl_split_a's
   pair is a DecisionSplit and a DecisionSplitV under Osave (save_split), as under Oh, whose KILL
   follows by kill_v_iff_decision_split under an admissible pair and a kernel as hl_kill's.
   WEAKENING: CapErr widened to every overflow (any name after cap_text) makes save_msg CapErr, so
   save_not_caperr's statement is false and save_split's conjunct fails: the widening would exclude
   a split that rests on a stack's overflow, which is layout (GRAY where a KILL is owed; never a
   wrong KILL) [M: ~/.cache/lp-ai0c/v16/plants/, V16_caperr_wide]. *)
Definition save_msg : ErrInfo :=  (* "! TeX capacity exceeded, sorry [save size=80000]." *)
  mkErr ([33; 32] ++ cap_text ++ [115; 97; 118; 101; 32; 115; 105; 122; 101] ++
         [61; 56; 48; 48; 48; 48; 93; 46]) [] None.

Definition Osave : Observation :=
  mkObs (fun st => fp st =? 1)
        (fun st => if hp st =? 0 then None else Some save_msg)
        (fun st => io_fs (st_io st)).

Fixpoint prefixb (x m : list Z) : bool :=
  match x, m with
  | [], _ => true
  | a :: x', b :: m' => (a =? b) && prefixb x' m'
  | _ :: _, [] => false
  end.

Fixpoint infixb (x m : list Z) {struct m} : bool :=
  prefixb x m || match m with [] => false | _ :: m' => infixb x m' end.

Lemma prefixb_app : forall x r, prefixb x (x ++ r) = true.
Proof.
  induction x as [|a x IH]; intros r; [destruct r; reflexivity|].
  cbn. rewrite Z.eqb_refl, IH. reflexivity.
Qed.

Lemma infixb_unfold : forall x m,
  infixb x m = prefixb x m || match m with [] => false | _ :: m' => infixb x m' end.
Proof. intros x m. destruct m; reflexivity. Qed.

Lemma infixb_app : forall pre x r, infixb x (pre ++ x ++ r) = true.
Proof.
  induction pre as [|a pre IH]; intros x r.
  - cbn [app]. rewrite infixb_unfold, prefixb_app. reflexivity.
  - cbn [app]. rewrite infixb_unfold, IH. apply orb_true_r.
Qed.

Lemma nl_subst_no10 : forall nl p, existsb (Z.eqb 10) (nl_subst nl p) = false -> nl_subst nl p = p.
Proof.
  intros [c|] p H; [|reflexivity]. cbn in *. induction p as [|a p IH]; [reflexivity|].
  cbn in H |- *. destruct (a =? c).
  - discriminate H.
  - apply orb_false_elim in H as [_ H]. rewrite (IH H). reflexivity.
Qed.

Theorem save_not_caperr : ~ CapErr save_msg.
Proof.
  assert (Hm : existsb (Z.eqb 10) (er_msg save_msg) = false) by reflexivity.
  intros (nl & pre & [(nm & rest & Hin & Heq)|(mid & Heq)]).
  - rewrite Heq, !existsb_app in Hm. apply orb_false_elim in Hm as [_ Hm].
    apply orb_false_elim in Hm as [Hm _]. rewrite (nl_subst_no10 _ _ Hm) in Heq.
    pose proof (infixb_app pre (cap_text ++ nm ++ [61]) rest) as Hb. rewrite <- Heq in Hb.
    unfold cap_names in Hin. cbn [In] in Hin.
    destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; vm_compute in Hb; discriminate Hb.
  - assert (Heq' : er_msg save_msg =
                   (pre ++ nl_subst nl cap_room_text ++ mid) ++ nl_subst nl cap_room_suffix ++ []).
    { rewrite Heq, app_nil_r, <- !app_assoc. reflexivity. }
    rewrite Heq', !existsb_app in Hm. apply orb_false_elim in Hm as [_ Hm].
    apply orb_false_elim in Hm as [Hm _]. rewrite (nl_subst_no10 _ _ Hm) in Heq'.
    pose proof (infixb_app (pre ++ nl_subst nl cap_room_text ++ mid) cap_room_suffix []) as Hb.
    rewrite <- Heq' in Hb. vm_compute in Hb. discriminate Hb.
Qed.

Lemma osave_nocap : forall st, ~ CapErrO (ob_err Osave st).
Proof.
  intros st. cbn. destruct (hp st =? 0); [exact caperro_none|exact save_not_caperr].
Qed.

Theorem save_split : forall lg,
  DecisionSplit Ehl Osave Wtoy Lsplit Rhl lg d1 /\ DecisionSplitV Ehl Osave Wtoy Lsplit Rhl lg d1.
Proof.
  intros lg.
  assert (Hj : doutD Lsplit Rhl lg hl_c2a (DRet hl_c3a)).
  { apply (ct_doutD_ret hl_own hl_hout hl_cont hl_pout hl_ret hl_halt). reflexivity. }
  assert (Hp : LPass Osave Wtoy Lsplit Rhl lg d1 [] (PO 0 true None [])).
  { exists hl_c3a, 0, (hst 0 true [] x1). split; [|split; [left; reflexivity|reflexivity]].
    eapply rt_trans; [exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a)|].
    exact (jump_lreach Lsplit Rhl lg _ _ Hj). }
  assert (Hr : LRunsAs Osave Wtoy Lsplit Rhl lg d1 RConfirm []).
  { exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|exact Hp]. }
  assert (Hl : LReach Lsplit Rhl lg (start Rhl (pass_io Wtoy d1 [])) hl_c2a)
    by exact (reach_lreach Lsplit Rhl lg _ _ hl_reach_c2a).
  assert (Ho : COut Lsplit Rhl lg hl_c2a (DHalt 1 (hst 1 false [] x1))).
  { left. exists DLine. split; [reflexivity|]. apply hb_now; [exact I|reflexivity]. }
  assert (Ho' : COut Lsplit Rhl lg hl_c2a (DRet hl_c3a)) by (right; exact Hj).
  assert (G1 : GradedOut Ehl Osave Wtoy Rhl d1 RConfirm (DHalt 1 (hst 1 false [] x1))
                 (VFails 1 false) (Some save_msg)).
  { split; reflexivity. }
  assert (G2 : GradedOut Ehl Osave Wtoy Rhl d1 RConfirm (DRet hl_c3a) VCompiles None).
  { exists 0, (hst 0 true [] x1). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  split.
  - exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists (VFails 1 false), (Some save_msg), VCompiles, None. split; [exact G1|]. split; [exact G2|].
    split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; exact osave_nocap.
  - exists RConfirm, [], hl_c2a, (DHalt 1 (hst 1 false [] x1)), (DRet hl_c3a).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists (VFails 1 false), (Some save_msg), VCompiles, None. split; [exact G1|]. split; [exact G2|].
    split; [discriminate|]. split; apply nocap_of_obs; exact osave_nocap.
Qed.

(* ---------------------------------------------------------------- §O (e): a later pass's overflow *)

(* §O (e) (version 17; review 16, R16K-1 MEDIUM; brief §1): A LATER PASS's OVERFLOW IS THE LAYOUT's,
   AND A KILL. Review 16's LP.v (~/.cache/lp-ai0c/review16/killmeaning/coq/LP.v), ported: Rc's toy
   family under Ocap2. On d0's first pass (no files) pdfTeX's own decision returns with the bit set
   and dout also gives the bit clear; both continuations COMPILE on pass 1, leaving fsA (bit set) or
   fsB (bit clear); a pass from fsA compiles, and a pass from fsB, pdfTeX's own fresh run, halts at
   once with a main-memory overflow (hp 1, cap_msg). Review 16's lp_own.tex and lp_fire.tex are its
   pdfTeX shape [M: ~/.cache/lp-ai0c/v17/design/cases.md, re-run: layout A, pdfTeX's own page
   break, pass 1 rc 0 writing \markpage{1}, confirming pass rc 0; layout B, the page builder firing
   at the parskip glue before the marker paragraph, pass 1 rc 0 writing \markpage{2}, confirming
   pass rc 1 at "! TeX capacity exceeded, sorry [main memory size=5000000]."]. Graded in the loop's
   pass 0 the two outcomes are VCompiles and VFails 1 false with cap_msg (lp_graded); BOTH SPLIT
   PASSES end rc 0 with no error (lp_split_pass_clean), so both are NoCapOut, and the pair is a
   DecisionSplit and a DecisionSplitV on d0 (lp_split), and with Klp, a pinned kernel that reads the
   pass's input files and follows pdfTeX's own decision (klp_obligations, klp_design, klp_pinned,
   klp_decides: READY), the KILL holds at both strengths under (LReached, closure of twinD) at every
   legality (lp_kill). WEAKENING, version 16's every-pass NoCapOut (its GradedPass and LaterPass:
   the split pass and every pass the protocol runs after it): the bit-clear outcome's confirming
   pass, which LaterPass's lap_confirm lists, has cap_msg as its first error (lp_graded's second
   conjunct, cap_msg_caperr), so that outcome is not NoCapOut, no DecisionSplit holds on any
   document, and lp_split and lp_kill are false [M: review 16's lp_no_split and lp_gray in LP.v,
   compiled against version 16; the plant V17_every_pass, ~/.cache/lp-ai0c/v17/design/plants/]. *)

Definition lp_own (x : io) : option bool := if c2_tag x =? 2 then None else Some true.
Definition lp_hout (x : io) : Z * state := (1, hst 1 false fsB x).
Definition lp_cont (b : bool) (x : io) : option (Z * state) :=
  Some (if c2_tag x =? 0 then (if b then (0, hst 0 true fsA x) else (0, hst 0 true fsB x))
        else (0, hst 0 true fsA x)).
Definition lp_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition lp_ret (x : io) (_ : bool) : Prop := c2_tag x = 0.
Definition lp_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rlp : Resumable := Rc lp_own lp_hout lp_cont lp_pout lp_ret lp_halt.
Definition Elp : Engine := Ec (ct_fin lp_own lp_hout lp_cont lp_pout).

Definition olpA : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition olpB : DOut SC := DRet (mkSC 3 false 1 17 x0).

(* both graded outcomes, in the loop's pass 0: the bit-clear one's confirming pass overflows *)
Theorem lp_graded :
  GradedOut Elp Ocap2 Wtoy Rlp d0 (RLoop 0) olpA VCompiles None /\
  GradedOut Elp Ocap2 Wtoy Rlp d0 (RLoop 0) olpB (VFails 1 false) (Some cap_msg).
Proof.
  split.
  - exists 0, (hst 0 true fsA x0). split; [apply hb_now; [exact I|reflexivity]|].
    change VCompiles with (verdict_of 0 true). eapply la_confirm.
    exists 3%nat, 0, (hst 0 true fsA (pass_io Wtoy d0 fsA)). split; reflexivity.
  - exists 0, (hst 0 true fsB x0). split; [apply hb_now; [exact I|reflexivity]|].
    change (VFails 1 false) with (verdict_of 1 false). eapply la_confirm.
    exists 3%nat, 1, (hst 1 false fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
Qed.

(* the SPLIT pass of each outcome ends rc 0 with no error: both are NoCapOut *)
Theorem lp_split_pass_clean : forall o, o = olpA \/ o = olpB -> NoCapOut Ocap2 Rlp o.
Proof.
  intros o [->| ->] po (rc & st & Hh & ->);
    inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs;
    try discriminate; injection Hs as <- <-; exact caperro_none.
Qed.

Lemma lp_reach_c2 : Reach Rlp (start Rlp x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call lp_own lp_hout lp_cont lp_pout lp_ret lp_halt d0 _ 1 17 pos_d0). Qed.

Lemma lp_ai7 : ai7_agrees_stmt Elp Rlp.
Proof. apply (ct_ai7 lp_own lp_hout lp_cont lp_pout lp_ret lp_halt). intros x b _ Hc. discriminate Hc. Qed.

(* THE SPLIT: pdfTeX's own outcome and a doutD one of d0's first call, graded apart *)
Theorem lp_split : forall lg,
  DecisionSplit Elp Ocap2 Wtoy Lsplit Rlp lg d0 /\ DecisionSplitV Elp Ocap2 Wtoy Lsplit Rlp lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs Ocap2 Wtoy Lsplit Rlp lg d0 (RLoop 0) (io_fs (w_doc_io Wtoy d0))) by apply llp_first.
  assert (Hl : LReach Lsplit Rlp lg (start Rlp (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))
                 (mkSC 2 false 1 17 x0))
    by exact (reach_lreach Lsplit Rlp lg _ _ lp_reach_c2).
  assert (Ho : COut Lsplit Rlp lg (mkSC 2 false 1 17 x0) olpA).
  { left. exists DLine. split; [reflexivity|]. apply until_one; [exact I|reflexivity|reflexivity]. }
  assert (Ho' : COut Lsplit Rlp lg (mkSC 2 false 1 17 x0) olpB).
  { right. apply (ct_doutD_ret lp_own lp_hout lp_cont lp_pout lp_ret lp_halt). reflexivity. }
  destruct lp_graded as [G1 G2].
  pose proof (lp_split_pass_clean olpA (or_introl eq_refl)) as Hk.
  pose proof (lp_split_pass_clean olpB (or_intror eq_refl)) as Hk'.
  split.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), olpA, olpB.
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), (Some cap_msg).
    split; [exact G1|]. split; [exact G2|]. split; [intros [H _]; discriminate|].
    split; [exact Hk|exact Hk'].
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), olpA, olpB.
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), (Some cap_msg).
    split; [exact G1|]. split; [exact G2|]. split; [discriminate|].
    split; [exact Hk|exact Hk'].
Qed.

(* K: the kernel of the KILL. It reads the tag of the pass's input files (kF; lp_tagf, the first
   piece of the first file, c2_tag's) and follows pdfTeX's own decision: Post to the call; at the
   call, the span's halt with cap_msg leaving fsB where the tag is 2, else Post to the return with the
   bit set; at that return, the compiling halt leaving fsA. γ ties the abstract (pc, tag) to the
   configuration, with the bit set at the return. *)
Definition lp_tagf (fs : fsnap) : Z := match fs with (n :: _, _) :: _ => n | _ => 0 end.

Definition Klp : Kernel Lsplit Rlp :=
  mkKernel Lsplit Rlp (nat * Z) Z (nat * option Z) nat (option bool) unit Doc unit unit
    kparse (fun _ => 0) (fun _ f => Some (1%nat, f))
    (fun a w => (fst w, match snd w with None => snd a | Some t => t end)) (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post (2%nat, None) (fun _ => []))]);
     (mkKey 2%nat [], [(Some true, Ends 1 false (Some cap_msg) (2%nat, Some 2));
                       (Some false, Post (3%nat, None) (fun _ => []))]);
     (mkKey 3%nat [], [(None, Ends 0 true None (3%nat, Some 1))])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some b => Some (Bool.eqb b (snd a =? 2)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ c2_tag (sc_io c) = snd a /\ (sc_pc c = 3%nat -> sc_bit c = true))
    (fun f fs => lp_tagf fs = f) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some b => (c2_tag (sc_io c) =? 2) = b end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rlp d c)
    (fun d => mkInst (e_rev Elp) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma klp_decides : decide_doc Lsplit Rlp Klp d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma klp_obligations : Obligations Elp Ocap2 Wtoy Lsplit Rlp Klp.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact lp_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c [ph t] r Hsk _ (Hpc & Htag & Hbit) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Htag, Hbit; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Htag, Hbit; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [exact Htag|]. intros H; discriminate.
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. cbn.
        exists (hst 1 false fsB x). split; [|split; [reflexivity|split; reflexivity]].
        apply hb_now; [exact I|]. cbn. unfold lp_own. rewrite Hgm. reflexivity.
      * injection Hcs as <- <- <- _. cbn in Hgm. cbn. intros _ _.
        exists (mkSC 3 true l co x). split; [|split; [apply ct_hist|split]].
        -- apply until_one; [split; [apply ct_hist|intros g' pk en []]|cbn; unfold lp_own; rewrite Hgm; reflexivity|].
           right; right; right; left. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- cbn. split; [reflexivity|]. split; [exact Htag|]. intros _; reflexivity.
      * destruct pre; discriminate.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. rewrite (Hbit eq_refl).
      exists (hst 0 true fsA x). split; [|split; [reflexivity|split; reflexivity]].
      apply hb_now; [exact I|]. cbn. unfold lp_cont. destruct (c2_tag x =? 0); reflexivity.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph t] [sk args] bb B Hge [pc bit l co x] (Hpc & Htag & _) _ [_ Hocc].
    cbn in Hpc, Htag, Hocc. destruct g as [b0|]; injection Hge as <-; cbn.
    + rewrite Htag. destruct b0, (t =? 2); cbn; split; intros H; congruence.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph t] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; [reflexivity|]. split; [exact Hgf|]. intros H; discriminate.
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma klp_design : DesignRequirements Wtoy Lsplit Rlp Klp.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma klp_pinned : Pinned Wtoy Lsplit Rlp Klp.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

(* THE KILL, at both strengths, on d0, under (LReached, closure of twinD) at every legality *)
Theorem lp_kill : forall lg,
  ai0c_kill_stmt Elp Ocap2 Wtoy Lsplit Rlp lg (LReached Wtoy Lsplit Rlp lg) (clos_refl_sym_trans SC (twinD Lsplit Rlp lg)) d0 /\
  ai0c_kill_v_stmt Elp Ocap2 Wtoy Lsplit Rlp lg (LReached Wtoy Lsplit Rlp lg) (clos_refl_sym_trans SC (twinD Lsplit Rlp lg)) d0.
Proof.
  intros lg. pose proof (ct_admissible lp_own lp_hout lp_cont lp_pout lp_ret lp_halt lg) as Ha.
  split.
  - apply kill_iff_decision_split. split; [exact Ha|]. split; [exists Klp|exact (proj1 (lp_split lg))].
    split; [exact klp_obligations|]. split; [exact klp_design|]. split; [exact klp_pinned|].
    rewrite klp_decides. reflexivity.
  - apply kill_v_iff_decision_split. split; [exact Ha|]. split; [exists Klp|exact (proj2 (lp_split lg))].
    split; [exact klp_obligations|]. split; [exact klp_design|]. split; [exact klp_pinned|].
    rewrite klp_decides. reflexivity.
Qed.

(* ---------------------------------------------------------------- §O (f): a retry pass's overflow *)

(* §O (f) (version 17, part 2; review 17's design checks, R17SP-2 LOW): A RETRY PASS's OVERFLOW IS THE
   LAYOUT's, AND A KILL. §O (e)'s later pass is the CONFIRMING pass; this is its twin on a RETRY pass,
   the loop's next pass after a failing split pass (la_retry, lr_retry), so that a NoCapOut reading the
   split pass and every retry pass after it (version 16's LaterPass without lap_confirm) is refused by
   a semantic sentinel, not only by Check.v's DecisionSplit_eq pin (review 17's
   ~/.cache/lp-ai0c/v17/dcheck/pass/plant_retry_only.py, which compiled through LoopTable.v). Rc's toy
   family under Ocap2. On d0's first pass (no files) pdfTeX's own decision returns with the bit set and
   dout also gives the bit clear; both continuations FAIL on pass 1 with rc 1 and err2, a one-byte
   error that is not CapErr's (caperro_short), leaving fsA (bit set) or fsB (bit clear); the loop
   retries: a pass from fsA compiles (and so does the confirming pass), and a pass from fsB, pdfTeX's
   own fresh run, halts at once at the call with a main-memory overflow (hp 1, cap_msg), on passes 2
   and 3. Graded in the loop's pass 0 the two outcomes are VCompiles and VFails 1 false with cap_msg
   (rty_graded); BOTH SPLIT PASSES end rc 1 with err2 (rty_split_pass_clean), so both are NoCapOut,
   and the pair is a DecisionSplit and a DecisionSplitV on d0 (rty_split); with Krty, a pinned kernel
   that reads the pass's input files and follows pdfTeX's own decision (its guards (t, b) read "the
   files' tag is t" as b: at the call, the span's halt with cap_msg leaving fsB where the tag is 2,
   else Post to the return; at the return, the failing halt with err2 leaving fsA where the tag is 0,
   else the compiling halt leaving fsA; krty_obligations, krty_design, krty_pinned, krty_decides:
   READY), the KILL holds at both strengths under (LReached, closure of twinD) at every legality
   (rty_kill). Its pdfTeX shape: a document whose first pass fails without a capacity overflow under
   either layout, writing a file that differs by layout, which the next pass, pdfTeX's own fresh run,
   reads and overflows on under one of them [I: §O (e)'s lp_own/lp_fire with a non-capacity error on
   pass 1; not run]. WEAKENING, NoCapOut over the split pass and every retry pass after it: the
   bit-clear outcome's second pass has cap_msg as its first error, so rty_split_pass_clean's
   statement is false for orty_B, and rty_split and rty_kill are false [M: the plant V17_retry_only,
   ~/.cache/lp-ai0c/v17/coq/plants/, refused at rty_split_pass_clean, its probe proving the planted
   statement false]. Part 1's last-pass form refuses it too (the graded error is cap_msg), and so
   does version 16's every-pass form (its LaterPass lists the retry pass) [R]. *)

Definition rty_own (x : io) : option bool := if c2_tag x =? 2 then None else Some true.
Definition rty_hout (x : io) : Z * state := (1, hst 1 false fsB x).
Definition rty_cont (b : bool) (x : io) : option (Z * state) :=
  Some (if c2_tag x =? 0 then (1, hst 2 false (if b then fsA else fsB) x) else (0, hst 0 true fsA x)).
Definition rty_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition rty_ret (x : io) (_ : bool) : Prop := c2_tag x = 0.
Definition rty_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rrty : Resumable := Rc rty_own rty_hout rty_cont rty_pout rty_ret rty_halt.
Definition Erty : Engine := Ec (ct_fin rty_own rty_hout rty_cont rty_pout).

Definition orty_A : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition orty_B : DOut SC := DRet (mkSC 3 false 1 17 x0).

Theorem rty_graded :
  GradedOut Erty Ocap2 Wtoy Rrty d0 (RLoop 0) orty_A VCompiles None /\
  GradedOut Erty Ocap2 Wtoy Rrty d0 (RLoop 0) orty_B (VFails 1 false) (Some cap_msg).
Proof.
  split.
  - exists 1, (hst 2 false fsA x0). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    change VCompiles with (verdict_of 0 true). eapply lr_confirm.
    + exists 3%nat, 0, (hst 0 true fsA (pass_io Wtoy d0 fsA)). split; reflexivity.
    + exists 3%nat, 0, (hst 0 true fsA (pass_io Wtoy d0 fsA)). split; reflexivity.
  - exists 1, (hst 2 false fsB x0). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry;
      [exists 3%nat, 1, (hst 1 false fsB (pass_io Wtoy d0 fsB)); split; reflexivity
      |discriminate|unfold max_passes; lia|].
    eapply lr_fail_last;
      [exists 3%nat, 1, (hst 1 false fsB (pass_io Wtoy d0 fsB)); split; reflexivity
      |discriminate|reflexivity].
Qed.

Theorem rty_split_pass_clean : forall o, o = orty_A \/ o = orty_B -> NoCapOut Ocap2 Rrty o.
Proof.
  intros o [->| ->] po (rc & st & Hh & ->);
    inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs;
    try discriminate; injection Hs as <- <-; apply caperro_short; cbn; lia.
Qed.

Lemma rty_reach_c2 : Reach Rrty (start Rrty x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call rty_own rty_hout rty_cont rty_pout rty_ret rty_halt d0 _ 1 17 pos_d0). Qed.

Lemma rty_ai7 : ai7_agrees_stmt Erty Rrty.
Proof. apply (ct_ai7 rty_own rty_hout rty_cont rty_pout rty_ret rty_halt). intros x b _ Hc. discriminate Hc. Qed.

Theorem rty_split : forall lg,
  DecisionSplit Erty Ocap2 Wtoy Lsplit Rrty lg d0 /\ DecisionSplitV Erty Ocap2 Wtoy Lsplit Rrty lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs Ocap2 Wtoy Lsplit Rrty lg d0 (RLoop 0) (io_fs (w_doc_io Wtoy d0))) by apply llp_first.
  assert (Hl : LReach Lsplit Rrty lg (start Rrty (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))
                 (mkSC 2 false 1 17 x0))
    by exact (reach_lreach Lsplit Rrty lg _ _ rty_reach_c2).
  assert (Ho : COut Lsplit Rrty lg (mkSC 2 false 1 17 x0) orty_A).
  { left. exists DLine. split; [reflexivity|]. apply until_one; [exact I|reflexivity|reflexivity]. }
  assert (Ho' : COut Lsplit Rrty lg (mkSC 2 false 1 17 x0) orty_B).
  { right. apply (ct_doutD_ret rty_own rty_hout rty_cont rty_pout rty_ret rty_halt). reflexivity. }
  destruct rty_graded as [G1 G2].
  pose proof (rty_split_pass_clean orty_A (or_introl eq_refl)) as Hk.
  pose proof (rty_split_pass_clean orty_B (or_intror eq_refl)) as Hk'.
  split.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), orty_A, orty_B.
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), (Some cap_msg).
    split; [exact G1|]. split; [exact G2|]. split; [intros [H _]; discriminate|].
    split; [exact Hk|exact Hk'].
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), orty_A, orty_B.
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), (Some cap_msg).
    split; [exact G1|]. split; [exact G2|]. split; [discriminate|].
    split; [exact Hk|exact Hk'].
Qed.

Definition Krty : Kernel Lsplit Rrty :=
  mkKernel Lsplit Rrty (nat * Z) Z (nat * option Z) nat (option (Z * bool)) unit Doc unit unit
    kparse (fun _ => 0) (fun _ f => Some (1%nat, f))
    (fun a w => (fst w, match snd w with None => snd a | Some t => t end)) (fun a => snd a)
    (fun _ a => CutSeg (mkSeg (fst a) []))
    [(mkKey 1%nat [], [(None, Post (2%nat, None) (fun _ => []))]);
     (mkKey 2%nat [], [(Some (2, true), Ends 1 false (Some cap_msg) (2%nat, Some 2));
                       (Some (2, false), Post (3%nat, None) (fun _ => []))]);
     (mkKey 3%nat [], [(Some (0, true), Ends 1 false (Some err2) (3%nat, Some 1));
                       (Some (0, false), Ends 0 true None (3%nat, Some 1))])]
    (fun _ _ => true) Nat.eqb
    (fun g a _ => match g with None => Some true | Some (t, b) => Some (Bool.eqb b (snd a =? t)) end)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = fst a /\ c2_tag (sc_io c) = snd a /\ (sc_pc c = 3%nat -> sc_bit c = true))
    (fun f fs => lp_tagf fs = f) (fun _ _ _ => True)
    (fun g c _ => match g with None => True | Some (t, b) => (c2_tag (sc_io c) =? t) = b end)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rrty d c)
    (fun d => mkInst (e_rev Erty) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krty_decides : decide_doc Lsplit Rrty Krty d0 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma krty_obligations : Obligations Erty Ocap2 Wtoy Lsplit Rrty Krty.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rty_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[]]]]; injection Heq as <- <-;
      intros B u c [ph t] r Hsk _ (Hpc & Htag & Hbit) _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc, Htag, Hbit; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc, Htag, Hbit; subst pc; subst ph.
    + destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate].
      injection Hcs as <- <- _. cbn. intros _ _.
      exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * cbn. split; [reflexivity|]. split; [exact Htag|]. intros H; discriminate.
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. cbn.
        exists (hst 1 false fsB x). split; [|split; [reflexivity|split; reflexivity]].
        apply hb_now; [exact I|]. cbn. unfold rty_own. rewrite Hgm. reflexivity.
      * injection Hcs as <- <- <- _. cbn in Hgm. cbn. intros _ _.
        exists (mkSC 3 true l co x). split; [|split; [apply ct_hist|split]].
        -- apply until_one; [split; [apply ct_hist|intros g' pk en []]|cbn; unfold rty_own; rewrite Hgm; reflexivity|].
           right; right; right; left. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- cbn. split; [reflexivity|]. split; [exact Htag|]. intros _; reflexivity.
      * destruct pre; discriminate.
    + destruct pre as [|e1 [|e2 pre]]; cbn in Hcs.
      * injection Hcs as <- <- _. cbn in Hgm. cbn. rewrite (Hbit eq_refl).
        exists (hst 2 false fsA x). split; [|split; [reflexivity|split; reflexivity]].
        apply hb_now; [exact I|]. cbn. unfold rty_cont. rewrite Hgm. reflexivity.
      * injection Hcs as <- <- <- _. cbn in Hgm. cbn. rewrite (Hbit eq_refl).
        exists (hst 0 true fsA x). split; [|split; [reflexivity|split; reflexivity]].
        apply hb_now; [exact I|]. cbn. unfold rty_cont. rewrite Hgm. reflexivity.
      * destruct pre; discriminate.
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g [ph t] [sk args] bb B Hge [pc bit l co x] (Hpc & Htag & _) _ [_ Hocc].
    cbn in Hpc, Htag, Hocc. destruct g as [[t0 b0]|]; injection Hge as <-; cbn.
    + rewrite Htag. destruct b0, (t =? t0); cbn; split; intros H; congruence.
    + split; intros _; [reflexivity|exact I].
  - intros B [ph t] c (Hpc & _) _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. cbn. split; [reflexivity|]. split; [exact Hgf|]. intros H; discriminate.
  - intros d cfg B _. reflexivity.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krty_design : DesignRequirements Wtoy Lsplit Rrty Krty.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma krty_pinned : Pinned Wtoy Lsplit Rrty Krty.
Proof. intros d cfg B f fs a c Hp _ _ H. exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H). Qed.

Theorem rty_kill : forall lg,
  ai0c_kill_stmt Erty Ocap2 Wtoy Lsplit Rrty lg (LReached Wtoy Lsplit Rrty lg) (clos_refl_sym_trans SC (twinD Lsplit Rrty lg)) d0 /\
  ai0c_kill_v_stmt Erty Ocap2 Wtoy Lsplit Rrty lg (LReached Wtoy Lsplit Rrty lg) (clos_refl_sym_trans SC (twinD Lsplit Rrty lg)) d0.
Proof.
  intros lg. pose proof (ct_admissible rty_own rty_hout rty_cont rty_pout rty_ret rty_halt lg) as Ha.
  split.
  - apply kill_iff_decision_split. split; [exact Ha|]. split; [exists Krty|exact (proj1 (rty_split lg))].
    split; [exact krty_obligations|]. split; [exact krty_design|]. split; [exact krty_pinned|].
    rewrite krty_decides. reflexivity.
  - apply kill_v_iff_decision_split. split; [exact Ha|]. split; [exists Krty|exact (proj2 (rty_split lg))].
    split; [exact krty_obligations|]. split; [exact krty_design|]. split; [exact krty_pinned|].
    rewrite krty_decides. reflexivity.
Qed.

(* ---------------------------------------------------------------- §O (g): an overflow after the return *)

(* §O (g) (version 20, part 2; review 19, R19K-1 LOW; brief §4.1): AN OVERFLOW ON THE SPLIT PASS AFTER THE SPAN
   HAS RETURNED. Review 15's ao70 shape (the overflow in a later \edef of the same run, after the decision's
   return), on Rc's toy family under Ocap2, from review 19's ~/.cache/lp-ai0c/review19/killmeaning/probes/AoProbe.v:
   on d0's first pass (no files) pdfTeX's own decision RETURNS with the bit set, and the same pass then halts at
   once with a main-memory overflow (rc 1, cap_msg, leaving fsA: SplitPass's DRet case); dout also gives the bit
   clear, whose pass compiles leaving fsB; from fsA every pass overflows again, and from fsB the confirming pass
   compiles. Graded in the loop's pass 0 the two outcomes are VFails 1 false with cap_msg and VCompiles
   (ao_graded): every conjunct of a split but the capacity one holds (ao_pair), and pdfTeX's own outcome is not
   NoCapOut (ao_own_cap, from ao_ret_cap: a return with the bit set where the files' tag is not 2). Where the tag
   is 2 both returns halt alike (ao_halts3), so a NoCapOut return is graded as the bit-clear one, no two NoCapOut
   outcomes of a call are graded apart, and no DecisionSplit or DecisionSplitV holds on any document at any
   legality (ao_no_split, whose proof states the capacity step itself, not through ao_ret_cap): no KILL (ao_no_kill). §O, (b) and (c) put the overflow inside the
   span (a DHalt) and (e) and (f) on a later pass; this is the remaining direction. WEAKENING, SplitPass's DRet
   case False, so that NoCapOut reads only halts inside the span (review 19's plant K1): ao_pair is then a
   DecisionSplit and a DecisionSplitV, so ao_no_split's statement is false [M: ~/.cache/lp-ai0c/v20/coq/plants/K1,
   its probe ~/.cache/lp-ai0c/v20/coq/probes/AoK1Probe20.v]. *)

Definition ao_own (_ : io) : option bool := Some true.
Definition ao_hout (x : io) : Z * state := (1, hst 1 false (io_fs x) x).
Definition ao_cont (b : bool) (x : io) : option (Z * state) :=
  Some (if c2_tag x =? 2 then (0, hst 0 true fsB x)
        else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)).
Definition ao_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition ao_ret (_ : io) (_ : bool) : Prop := True.
Definition ao_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rao : Resumable := Rc ao_own ao_hout ao_cont ao_pout ao_ret ao_halt.
Definition Eao : Engine := Ec (ct_fin ao_own ao_hout ao_cont ao_pout).

Definition oaoA : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition oaoB : DOut SC := DRet (mkSC 3 false 1 17 x0).

Lemma ao_reach_c2 : Reach Rao (start Rao x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call ao_own ao_hout ao_cont ao_pout ao_ret ao_halt d0 _ 1 17 pos_d0). Qed.

Theorem ao_graded :
  GradedOut Eao Ocap2 Wtoy Rao d0 (RLoop 0) oaoA (VFails 1 false) (Some cap_msg) /\
  GradedOut Eao Ocap2 Wtoy Rao d0 (RLoop 0) oaoB VCompiles None.
Proof.
  split.
  - exists 1, (hst 1 false fsA x0). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                     |discriminate|unfold max_passes; lia|].
    eapply lr_fail_last; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                         |discriminate|reflexivity].
  - exists 0, (hst 0 true fsB x0). split; [apply hb_now; [exact I|reflexivity]|].
    change VCompiles with (verdict_of 0 true). eapply la_confirm.
    exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
Qed.

Theorem ao_pair : forall lg,
  exists ro fs c o o', LRunsAs Ocap2 Wtoy Lsplit Rao lg d0 ro fs /\
    LReach Lsplit Rao lg (start Rao (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rao lg c o /\ COut Lsplit Rao lg c o' /\
    GradedOut Eao Ocap2 Wtoy Rao d0 ro o (VFails 1 false) (Some cap_msg) /\
    GradedOut Eao Ocap2 Wtoy Rao d0 ro o' VCompiles None /\
    o = oaoA /\ NoCapOut Ocap2 Rao o'.
Proof.
  intros lg. destruct ao_graded as [G1 G2].
  exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), oaoA, oaoB.
  split; [apply llp_first|].
  split; [exact (reach_lreach Lsplit Rao lg _ _ ao_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply (ct_doutD_ret ao_own ao_hout ao_cont ao_pout ao_ret ao_halt); exact I|].
  split; [exact G1|]. split; [exact G2|]. split; [reflexivity|].
  intros po (rc & st & Hh & ->).
  inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs;
    try discriminate; injection Hs as <- <-; exact caperro_none.
Qed.

(* the run from a return with the bit set, where the files' tag is not 2, overflows on the same pass *)
Theorem ao_ret_cap : forall l co x, c2_tag x <> 2 ->
  ~ NoCapOut Ocap2 Rao (DRet (mkSC 3 true l co x)).
Proof.
  intros l co x Ht Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
  exists 1, (hst 1 false fsA x). split; [|reflexivity].
  apply hb_now; [exact I|]. cbn -[c2_tag]. unfold ao_cont. rewrite (proj2 (Z.eqb_neq _ _) Ht).
  reflexivity.
Qed.

Lemma ao_own_cap : ~ NoCapOut Ocap2 Rao oaoA.
Proof. apply ao_ret_cap. discriminate. Qed.

(* every outcome of a call is a return with some bit *)
Lemma ao_cout : forall lg c o, COut Lsplit Rao lg c o ->
  exists b, o = DRet (mkSC 3 b (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
    destruct o as [c'|rc st].
    + inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
      * exists true. reflexivity.
      * exfalso. apply Hnp. reflexivity.
    + inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; try discriminate.
      injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - destruct (ct_doutD ao_own ao_hout ao_cont ao_pout ao_ret ao_halt lg _ o Hd) as [_ Ho].
    destruct o as [c'|rc st]; [|destruct Ho]. destruct Ho as [-> _]. exists (sc_bit c'). reflexivity.
Qed.

(* the run from a return halts at once with ao_cont's outcome *)
Lemma ao_halts3 : forall (P Q : SC -> Prop) b l co x rc st,
  HaltsBefore Rao P Q (mkSC 3 b l co x) rc st ->
  (rc, st) = (if c2_tag x =? 2 then (0, hst 0 true fsB x)
              else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)).
Proof.
  intros P Q b l co x rc st H.
  inversion H as [c0 rc0 st0 _ Hs|c0 c1 rc0 st0 _ Hs _ _]; subst; cbn -[c2_tag] in Hs; [|discriminate].
  unfold ao_cont in Hs. injection Hs as <- <-.
  destruct (c2_tag x =? 2), b; reflexivity.
Qed.

(* THE SENTINEL. Its proof states the capacity step itself (the bit-set return's run overflows where the files'
   tag is not 2) and, where the tag is 2, that both returns halt alike (ao_halts3), so a weakened SplitPass is
   refused here and not only at ao_ret_cap *)
Theorem ao_no_split : forall lg d,
  ~ DecisionSplit Eao Ocap2 Wtoy Lsplit Rao lg d /\ ~ DecisionSplitV Eao Ocap2 Wtoy Lsplit Rao lg d.
Proof.
  intros lg d.
  assert (Hn : forall ro l co x b v e, NoCapOut Ocap2 Rao (DRet (mkSC 3 b l co x)) ->
            GradedOut Eao Ocap2 Wtoy Rao d ro (DRet (mkSC 3 b l co x)) v e ->
            GradedOut Eao Ocap2 Wtoy Rao d ro (DRet (mkSC 3 false l co x)) v e).
  { intros ro l co x b v e Hk G. destruct (c2_tag x =? 2) eqn:Et.
    - destruct G as (rc & st & Hh & Hm). pose proof (ao_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
      rewrite Et in Heq. injection Heq as -> ->.
      exists 0, (hst 0 true fsB x). split; [|exact Hm].
      apply hb_now; [exact I|]. cbn -[c2_tag]. unfold ao_cont. rewrite Et. reflexivity.
    - destruct b; [|exact G]. exfalso. apply (Hk (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
      exists 1, (hst 1 false fsA x). split; [|reflexivity].
      apply hb_now; [exact I|]. cbn -[c2_tag]. unfold ao_cont. rewrite Et. reflexivity. }
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rao lg c o -> COut Lsplit Rao lg c o' ->
            GradedOut Eao Ocap2 Wtoy Rao d ro o v e -> GradedOut Eao Ocap2 Wtoy Rao d ro o' v' e' ->
            NoCapOut Ocap2 Rao o -> NoCapOut Ocap2 Rao o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (ao_cout lg c o Hc) as [b ->]. destruct (ao_cout lg c o' Hc') as [b' ->].
    exact (graded_out_functional Eao Ocap2 Wtoy Rao (ct_fuel _ _ _ _) d ro _ v e v' e'
             (Hn ro _ _ _ b v e Hk G1) (Hn ro _ _ _ b' v' e' Hk' G2)). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem ao_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Eao Ocap2 Wtoy Lsplit Rao lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Eao Ocap2 Wtoy Lsplit Rao lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (ao_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (ao_no_split lg d) Hs).
Qed.

(* ======================================================================= P. version 16, part 2 *)

(* §P (version 16, part 2; review 15, R15K-2, R15K-3 LOW; brief §6).
   (a) EACH OF KeepsCall's KEPT ITEMS IN TURN (R15K-2: only the \catcode item had a semantic
       sentinel, §N (b)'s kc_no_split; review 15's plants W6a-W6e left the hist_ok, input-stack
       shape, pb, dispatch and lev items to Check.v's KeepsCall_eq pin and proof shapes, and the
       \endlinechar item to Proofs.v's endlineCall_conflict_unsat). Section KeptItems is §N (b)'s
       toy (pdfTeX's own decision returns with the bit set and its pass compiles; dout also gives
       the return with the bit clear, whose pass fails) over any Layout and any dispatch, lev and pb:
       where the call and every return differ in some kept item (Hdiff), doutD has no outcome
       (kx_no_doutD), the call's one outcome is pdfTeX's own (kx_cout) and no split holds
       (kx_no_split); without KeepsCall the clear-bit return splits (kx_split_without_keeps). The
       six instances make ONE item read the program point (the store's fsp, or the configuration's
       pc), every other item agreeing at the call and its return: the input stack's shape (Lks:
       the terminal alone at the return), \endlinechar (Lke), hist_ok (Lkh: history 2 at the
       return), the dispatch shape (Rkd: a dispatch point at the return), the lev shape (Rkv: a push
       event at the return) and pb (Rkp: "just returned from build_page" at the return). Each
       instance's ?_no_split proves its Hdiff inline, so a plant dropping that ONE item from
       KeepsCall is refused at ks_no_split, ke_no_split, kh_no_split, kd_no_split, kv_no_split or
       kp_no_split, whose statement it makes false (?_split_without_keeps: the split then holds).
   (b) TWO CALLS OF ONE KIND IN ONE PASS (R15K-3; R14K-4 (a)). Rtc: the body start (pc 1), call 1
       (pc 2), its return (pc 3) carrying bit b1, then call 2 at pc 4 if b1 is set and at pc 6 if
       not, their returns at pc 5 and pc 7, and the halt: compiling everywhere but at pc 7 with
       its bit clear (rc 1). pdfTeX's own decisions set every bit; dout gives call 1's returns with
       either bit, call 2's at pc 4 the set bit only and at pc 6 either bit. So pdfTeX's own run
       is pc 0-5 and compiles; the split is at call 2 under b1 clear, which only a pdfTeX_L run
       reaches, after the jump at call 1 (tc_split, at both strengths), while no call that
       pdfTeX's own run reaches has two outcomes graded apart (tc_no_split_reach). WEAKENING,
       DecisionSplit's LReach made Reach (version 15's "LReach -> Reach" row, with no semantic
       sentinel until now): tc_split's statement is then false. OwnOut's FIRST RETURN: the own
       outcome of call 1 is its return alone, not call 2's (tc_own_first), so a twin pair is two
       returns of one call, at one program point (tc_twin_same_pc), and an admissible same_obs
       relates no configurations of two program points (tc_adm_same_pc). WEAKENING, OwnOut's
       Until made "any later return of the kind" (review 15's W5): call 2's return is then an own
       outcome of call 1 and a twin of call 1's, and each of the three statements is false. *)

(* ---------------------------------------------------------------- §P (a): the kept items *)

Section KeptItems.
Variables (Lx : Layout) (dsp : SC -> option (option (Z * Z * Z))) (lvx : SC -> option LevelEvent)
          (pbx : SC -> option bool).

Definition Rkx : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step kc_own kc_hout kc_cont kc_pout)
        dsp lvx (fun _ => None) pbx
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | _ => None end)
        (ct_dout kc_ret kc_halt)
        (fun _ _ => False).

Hypothesis Hdiff : forall b b' l co x, ~ KeepsCall Lx Rkx (mkSC 2 b l co x) (mkSC 3 b' l co x).

Lemma kx_no_doutD : forall lg c o, ~ doutD Lx Rkx lg c o.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] [k [_ Hr]]]. cbn in Hpc. subst pc.
  destruct o as [[pc' b' l' co' x']|rc st].
  - destruct Ho as (Hpc' & Hl & Hco & Hx & _). cbn in Hpc', Hl, Hco, Hx. subst.
    destruct Hr as [_ Hk]. exact (Hdiff _ _ _ _ _ Hk).
  - exact Ho.
Qed.

Lemma kx_cout : forall lg c o, COut Lx Rkx lg c o ->
  o = DRet (mkSC 3 true (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd]; [|exfalso; exact (kx_no_doutD lg _ _ Hd)].
  destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
  destruct o as [c'|rc st].
  - inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs.
    + injection Hs as <-. reflexivity.
    + injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs.
    + discriminate.
    + injection Hs as <-. exfalso. apply Hnp. reflexivity.
Qed.

Lemma kx_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lx Rkx lg d0.
Proof.
  intros lg (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & _).
  rewrite (kx_cout lg c o Hc) in G1. rewrite (kx_cout lg c o' Hc') in G2.
  destruct (graded_out_functional Ekc Oh Wtoy Rkx (ct_fuel _ _ _ _) d0 ro _ v e v' e' G1 G2)
    as [-> ->].
  apply Hne. auto.
Qed.

Lemma kx_reach_c2 : Reach Rkx (start Rkx x0) (mkSC 2 false 1 17 x0).
Proof.
  destruct (ct_c1_body_start kc_own kc_hout kc_cont kc_pout kc_ret kc_halt d0 (io_fs (w_doc_io Wtoy d0))
              1 17 pos_d0) as [Hs1 _].
  eapply reach_step; [exact Hs1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

Lemma kx_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lx Rkx lg d0 ro fs /\
    LReach Lx Rkx lg (start Rkx (pass_io Wtoy d0 fs)) c /\ OwnOut Rkx c o /\
    (dout Rkx lg c o' /\ exists k, dcall Rkx c = Some k /\
       match o' with DRet c' => dret Rkx c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lx Rkx c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy Rkx d0 ro o v e /\ GradedOut Ekc Oh Wtoy Rkx d0 ro o' v' e' /\
      ~ (v = v' /\ e = e').
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lx Rkx lg d0 [] (PO 0 true None [])).
  { exists (mkSC 3 true 1 17 x0), 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact kx_reach_c2|].
    eapply reach_step; [reflexivity|constructor]. }
  exists RConfirm, [], (mkSC 2 false 1 17 x0), (DRet (mkSC 3 true 1 17 x0)), (DRet (mkSC 3 false 1 17 x0)).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None; split; [apply llp_first|exact Hp]|].
  split; [exact (reach_lreach Lx Rkx lg _ _ kx_reach_c2)|].
  split; [exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [split; [cbn; repeat split|exists DLine; split; reflexivity]|].
  split; [intros c' Hc'; injection Hc' as <-; apply Hdiff|].
  exists VCompiles, None, (VFails 1 false), hl_err.
  split; [exists 0, (hst 0 true [] x0); split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]|].
  split; [exists 1, (hst 1 false [] x0); split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]|].
  intros [H _]. discriminate.
Qed.

End KeptItems.

(* Rc's dispatch, lev and pb (no dispatch point, event or page builder state at a call or its
   return), and the layouts: one item reads the program point (fsp), the others Lsplit's *)
Definition kd0 (c : SC) : option (option (Z * Z * Z)) := match sc_pc c with 1%nat => Some None | _ => None end.
Definition kv0 (_ : SC) : option LevelEvent := None.
Definition kp0 (c : SC) : option bool := match sc_pc c with 4%nat => Some true | _ => None end.

Definition Lks : Layout :=
  mkLayout (fun st => Some (if fsp st =? 3 then [LvTerminal] else [LvFile 0 (hp st) (fp st) 0; LvTerminal]))
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None) (fun _ => Some 0) [].
Definition Lke : Layout :=
  mkLayout (fun st => Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun st => Some (fsp st)) (fun _ => Some 0) [].
Definition Lkh : Layout :=
  mkLayout (fun st => Some [LvFile 0 (hp st) (fp st) 0; LvTerminal])
           (fun _ _ => None) (fun _ _ => None) (fun _ _ => None) (fun _ => None)
           (fun st => Some (if fsp st =? 3 then 2 else 0)) [].
Definition kd1 (c : SC) : option (option (Z * Z * Z)) :=
  match sc_pc c with 1%nat | 3%nat => Some None | _ => None end.
Definition kv1 (c : SC) : option LevelEvent :=
  match sc_pc c with 3%nat => Some (EvPush LvTerminal 0) | _ => None end.
Definition kp1 (c : SC) : option bool :=
  match sc_pc c with 3%nat => Some false | 4%nat => Some true | _ => None end.

(* the input stack's shape *)
Theorem ks_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lks (Rkx kd0 kv0 kp0) lg d0.
Proof.
  intros lg. apply (kx_no_split Lks kd0 kv0 kp0).
  intros b b' l co x (_ & _ & _ & H & _). discriminate H.
Qed.

Theorem ks_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lks (Rkx kd0 kv0 kp0) lg d0 ro fs /\
    LReach Lks (Rkx kd0 kv0 kp0) lg (start (Rkx kd0 kv0 kp0) (pass_io Wtoy d0 fs)) c /\
    OwnOut (Rkx kd0 kv0 kp0) c o /\
    (dout (Rkx kd0 kv0 kp0) lg c o' /\ exists k, dcall (Rkx kd0 kv0 kp0) c = Some k /\
       match o' with DRet c' => dret (Rkx kd0 kv0 kp0) c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lks (Rkx kd0 kv0 kp0) c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp0) d0 ro o v e /\
      GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp0) d0 ro o' v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros lg. apply (kx_split_without_keeps Lks kd0 kv0 kp0).
  intros b b' l co x (_ & _ & _ & H & _). discriminate H.
Qed.

(* \endlinechar *)
Theorem ke_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lke (Rkx kd0 kv0 kp0) lg d0.
Proof.
  intros lg. apply (kx_no_split Lke kd0 kv0 kp0).
  intros b b' l co x (_ & _ & _ & _ & _ & _ & H). discriminate H.
Qed.

Theorem ke_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lke (Rkx kd0 kv0 kp0) lg d0 ro fs /\
    LReach Lke (Rkx kd0 kv0 kp0) lg (start (Rkx kd0 kv0 kp0) (pass_io Wtoy d0 fs)) c /\
    OwnOut (Rkx kd0 kv0 kp0) c o /\
    (dout (Rkx kd0 kv0 kp0) lg c o' /\ exists k, dcall (Rkx kd0 kv0 kp0) c = Some k /\
       match o' with DRet c' => dret (Rkx kd0 kv0 kp0) c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lke (Rkx kd0 kv0 kp0) c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp0) d0 ro o v e /\
      GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp0) d0 ro o' v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros lg. apply (kx_split_without_keeps Lke kd0 kv0 kp0).
  intros b b' l co x (_ & _ & _ & _ & _ & _ & H). discriminate H.
Qed.

(* hist_ok *)
Theorem kh_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lkh (Rkx kd0 kv0 kp0) lg d0.
Proof.
  intros lg. apply (kx_no_split Lkh kd0 kv0 kp0).
  intros b b' l co x (_ & _ & _ & _ & [H _] & _).
  destruct H as (h & Hh & Hle); [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
  injection Hh as <-. unfold warning_issued in Hle. lia.
Qed.

Theorem kh_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lkh (Rkx kd0 kv0 kp0) lg d0 ro fs /\
    LReach Lkh (Rkx kd0 kv0 kp0) lg (start (Rkx kd0 kv0 kp0) (pass_io Wtoy d0 fs)) c /\
    OwnOut (Rkx kd0 kv0 kp0) c o /\
    (dout (Rkx kd0 kv0 kp0) lg c o' /\ exists k, dcall (Rkx kd0 kv0 kp0) c = Some k /\
       match o' with DRet c' => dret (Rkx kd0 kv0 kp0) c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lkh (Rkx kd0 kv0 kp0) c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp0) d0 ro o v e /\
      GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp0) d0 ro o' v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros lg. apply (kx_split_without_keeps Lkh kd0 kv0 kp0).
  intros b b' l co x (_ & _ & _ & _ & [H _] & _).
  destruct H as (h & Hh & Hle); [exists 0; split; [reflexivity|unfold warning_issued; lia]|].
  injection Hh as <-. unfold warning_issued in Hle. lia.
Qed.

(* the dispatch shape *)
Theorem kd_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lsplit (Rkx kd1 kv0 kp0) lg d0.
Proof.
  intros lg. apply (kx_no_split Lsplit kd1 kv0 kp0).
  intros b b' l co x (H & _). discriminate H.
Qed.

Theorem kd_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lsplit (Rkx kd1 kv0 kp0) lg d0 ro fs /\
    LReach Lsplit (Rkx kd1 kv0 kp0) lg (start (Rkx kd1 kv0 kp0) (pass_io Wtoy d0 fs)) c /\
    OwnOut (Rkx kd1 kv0 kp0) c o /\
    (dout (Rkx kd1 kv0 kp0) lg c o' /\ exists k, dcall (Rkx kd1 kv0 kp0) c = Some k /\
       match o' with DRet c' => dret (Rkx kd1 kv0 kp0) c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lsplit (Rkx kd1 kv0 kp0) c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy (Rkx kd1 kv0 kp0) d0 ro o v e /\
      GradedOut Ekc Oh Wtoy (Rkx kd1 kv0 kp0) d0 ro o' v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros lg. apply (kx_split_without_keeps Lsplit kd1 kv0 kp0).
  intros b b' l co x (H & _). discriminate H.
Qed.

(* the lev shape *)
Theorem kv_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lsplit (Rkx kd0 kv1 kp0) lg d0.
Proof.
  intros lg. apply (kx_no_split Lsplit kd0 kv1 kp0).
  intros b b' l co x (_ & H & _). discriminate H.
Qed.

Theorem kv_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lsplit (Rkx kd0 kv1 kp0) lg d0 ro fs /\
    LReach Lsplit (Rkx kd0 kv1 kp0) lg (start (Rkx kd0 kv1 kp0) (pass_io Wtoy d0 fs)) c /\
    OwnOut (Rkx kd0 kv1 kp0) c o /\
    (dout (Rkx kd0 kv1 kp0) lg c o' /\ exists k, dcall (Rkx kd0 kv1 kp0) c = Some k /\
       match o' with DRet c' => dret (Rkx kd0 kv1 kp0) c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lsplit (Rkx kd0 kv1 kp0) c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy (Rkx kd0 kv1 kp0) d0 ro o v e /\
      GradedOut Ekc Oh Wtoy (Rkx kd0 kv1 kp0) d0 ro o' v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros lg. apply (kx_split_without_keeps Lsplit kd0 kv1 kp0).
  intros b b' l co x (_ & H & _). discriminate H.
Qed.

(* pb *)
Theorem kp_no_split : forall lg, ~ DecisionSplit Ekc Oh Wtoy Lsplit (Rkx kd0 kv0 kp1) lg d0.
Proof.
  intros lg. apply (kx_no_split Lsplit kd0 kv0 kp1).
  intros b b' l co x (_ & _ & H & _). discriminate H.
Qed.

Theorem kp_split_without_keeps : forall lg,
  exists ro fs c o o', LRunsAs Oh Wtoy Lsplit (Rkx kd0 kv0 kp1) lg d0 ro fs /\
    LReach Lsplit (Rkx kd0 kv0 kp1) lg (start (Rkx kd0 kv0 kp1) (pass_io Wtoy d0 fs)) c /\
    OwnOut (Rkx kd0 kv0 kp1) c o /\
    (dout (Rkx kd0 kv0 kp1) lg c o' /\ exists k, dcall (Rkx kd0 kv0 kp1) c = Some k /\
       match o' with DRet c' => dret (Rkx kd0 kv0 kp1) c' = Some k | DHalt _ _ => True end) /\
    (forall c', o' = DRet c' -> ~ KeepsCall Lsplit (Rkx kd0 kv0 kp1) c c') /\
    exists v e v' e', GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp1) d0 ro o v e /\
      GradedOut Ekc Oh Wtoy (Rkx kd0 kv0 kp1) d0 ro o' v' e' /\ ~ (v = v' /\ e = e').
Proof.
  intros lg. apply (kx_split_without_keeps Lsplit kd0 kv0 kp1).
  intros b b' l co x (_ & _ & H & _). discriminate H.
Qed.

(* ---------------------------------------------------------------- §P (b): two calls in one pass *)

Definition tc_step (c : SC) : StepRes SC :=
  let l := sc_line c in let co := sc_col c in let x := sc_io c in
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))) x)
  | 1%nat => SNext (mkSC 2 false l co x)
  | 2%nat => SNext (mkSC 3 true l co x)
  | 3%nat => SNext (mkSC (if sc_bit c then 4 else 6) false l co x)
  | 4%nat => SNext (mkSC 5 true l co x)
  | 5%nat => SHalted 0 (hst 0 true (io_fs x) x)
  | 6%nat => SNext (mkSC 7 true l co x)
  | 7%nat => if sc_bit c then SHalted 0 (hst 0 true (io_fs x) x) else SHalted 1 (hst 1 false (io_fs x) x)
  | _ => SStuck StFuel (halt_st x)
  end.

Definition tc_dout (_ : Legality) (c : SC) (o : DOut SC) : Prop :=
  match o with
  | DRet c' => (sc_pc c = 2%nat /\ sc_pc c' = 3%nat \/
                sc_pc c = 4%nat /\ sc_pc c' = 5%nat /\ sc_bit c' = true \/
                sc_pc c = 6%nat /\ sc_pc c' = 7%nat) /\
               sc_line c' = sc_line c /\ sc_col c' = sc_col c /\ sc_io c' = sc_io c
  | DHalt _ _ => False
  end.

Definition Rtc : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) tc_step
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat | 5%nat | 7%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat | 4%nat | 6%nat => Some DLine | _ => None end)
        tc_dout
        (fun _ _ => False).

(* a return of a call is one step after it, at the next program point *)
Lemma tc_cout_ret : forall lg c0 c, COut Lsplit Rtc lg c0 (DRet c) ->
  sc_pc c = S (sc_pc c0) /\ sc_line c = sc_line c0 /\ sc_col c = sc_col c0 /\ sc_io c = sc_io c0.
Proof.
  intros lg [pc b l co x] c [(k & Hk & Hu)|((Hd & Hl & Hco & Hx) & _)].
  - destruct pc as [|[|[|[|[|[|[|pc]]]]]]]; cbn in Hk; try discriminate; injection Hk as <-;
      inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs;
      injection Hs as <-; try (exfalso; apply Hnp; reflexivity); cbn; auto.
  - cbn in Hd, Hl, Hco, Hx |- *. subst. destruct Hd as [[-> ->]|[[-> [-> _]]|[-> ->]]]; auto.
Qed.

Lemma tc_cout_halt : forall lg c0 rc st, ~ COut Lsplit Rtc lg c0 (DHalt rc st).
Proof.
  intros lg [pc b l co x] rc st [(k & Hk & Hh)|(Hd & _)]; [|exact Hd].
  destruct pc as [|[|[|[|[|[|[|pc]]]]]]]; cbn in Hk; try discriminate; injection Hk as <-;
    inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs;
    try discriminate; injection Hs as <-; apply Hnp; reflexivity.
Qed.

(* OwnOut's FIRST RETURN: pdfTeX's own outcome of call 1 is call 1's return, not call 2's *)
Theorem tc_own_first : forall c', OwnOut Rtc (mkSC 2 false 1 17 x0) (DRet c') -> c' = mkSC 3 true 1 17 x0.
Proof.
  intros c' (k & Hk & Hu). cbn in Hk. injection Hk as <-.
  inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. apply Hnp. reflexivity.
Qed.

Theorem tc_twin_same_pc : forall lg c c', twin Lsplit Rtc lg c c' -> sc_pc c = sc_pc c'.
Proof.
  intros lg c c' (c0 & H1 & H2).
  destruct (tc_cout_ret lg c0 c H1) as [-> _]. destruct (tc_cout_ret lg c0 c' H2) as [-> _].
  reflexivity.
Qed.

Theorem tc_adm_same_pc : forall lg Inv same_obs, ObsAdmissible Wtoy Lsplit Rtc lg Inv same_obs ->
  forall c c', Inv c -> Inv c' -> same_obs c c' -> sc_pc c = sc_pc c'.
Proof.
  intros lg Inv same_obs Ha c c' Hi Hi' Hs.
  pose proof (adm_obs_upper _ _ _ _ _ _ Ha c c' Hi Hi' Hs) as Hr. clear Hi Hi' Hs.
  induction Hr as [a b [Ht _]|a|a b _ IH|a b y _ IH1 _ IH2].
  - exact (tc_twin_same_pc lg a b Ht).
  - reflexivity.
  - symmetry. exact IH.
  - rewrite IH1. exact IH2.
Qed.

(* what pdfTeX's own run from a pass's start reaches: no call at pc 6, every bit set after call 1 *)
Definition TCo (x : io) (c : SC) : Prop :=
  sc_io c = x /\
  match sc_pc c with
  | O => c = mkSC 0 false 0 0 x
  | 1%nat | 2%nat => sc_bit c = false
  | 3%nat | 5%nat => sc_bit c = true
  | 4%nat => sc_bit c = false
  | _ => False
  end.

Lemma tc_reach_own : forall x c, Reach Rtc (start Rtc x) c -> TCo x c.
Proof.
  intros x c H. remember (start Rtc x) as s eqn:Es.
  assert (Hs : TCo x s) by (subst; split; reflexivity). clear Es.
  induction H as [a|a a1 a' Hst _ IH]; [exact Hs|]. apply IH.
  destruct a as [[|[|[|[|[|[|[|pc]]]]]]] b l co y]; destruct Hs as [Hio Hb]; cbn in Hio, Hb, Hst;
    subst y; try contradiction; try discriminate; try (rewrite Hb in Hst);
    injection Hst as <-; split; cbn; auto.
Qed.

(* every return a call that pdfTeX's own run reaches has halts where pdfTeX's own run halts *)
Lemma tc_halt_own : forall x b l co rc st pc,
  (pc = 3%nat \/ (pc = 5%nat /\ b = true)) ->
  HaltsBefore Rtc (fun _ => False) (fun _ => True) (mkSC pc b l co x) rc st ->
  rc = 0 /\ st = hst 0 true (io_fs x) x.
Proof.
  intros x b l co rc st pc [->|[-> ->]] H.
  - inversion H as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ H1]; subst; cbn in Hs; [discriminate|].
    injection Hs as <-. destruct b.
    + inversion H1 as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ H2]; subst; cbn in Hs; [discriminate|].
      injection Hs as <-.
      inversion H2 as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs; [|discriminate].
      injection Hs as <- <-. auto.
    + inversion H1 as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ H2]; subst; cbn in Hs; [discriminate|].
      injection Hs as <-.
      inversion H2 as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs; [|discriminate].
      injection Hs as <- <-. auto.
  - inversion H as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs; [|discriminate].
    injection Hs as <- <-. auto.
Qed.

(* WEAKENING's form: no split at a call that pdfTeX's OWN run reaches *)
Theorem tc_no_split_reach : forall lg d,
  ~ exists ro fs c o o', LRunsAs Oh Wtoy Lsplit Rtc lg d ro fs /\
      Reach Rtc (start Rtc (pass_io Wtoy d fs)) c /\
      COut Lsplit Rtc lg c o /\ COut Lsplit Rtc lg c o' /\
      exists v e v' e', GradedOut Ekc Oh Wtoy Rtc d ro o v e /\ GradedOut Ekc Oh Wtoy Rtc d ro o' v' e' /\
        ~ (v = v' /\ e = e').
Proof.
  intros lg d (ro & fs & c & o & o' & _ & Hr & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne).
  pose proof (tc_reach_own _ _ Hr) as [Hio Hb].
  assert (Hret : forall c1 v1 e1, COut Lsplit Rtc lg c (DRet c1) ->
            GradedOut Ekc Oh Wtoy Rtc d ro (DRet c1) v1 e1 ->
            exists rc st, rc = 0 /\ st = hst 0 true (io_fs (sc_io c)) (sc_io c) /\
              match ro with
              | RLoop k => LoopAfter (Pass Ekc Oh Wtoy d) k (PO rc (ob_pdf Oh st) (ob_err Oh st) (ob_files Oh st)) v1 e1
              | RConfirm => v1 = verdict_of rc (ob_pdf Oh st) /\ e1 = ob_err Oh st
              end).
  { intros c1 v1 e1 Hc1 (rc & st & Hh & Hm). exists rc, st.
    destruct (tc_cout_ret lg c c1 Hc1) as (Hpc & Hl & Hco & Hx).
    destruct c1 as [pc1 b1 l1 co1 x1]. cbn in Hpc, Hl, Hco, Hx. subst x1.
    destruct c as [[|[|[|[|[|[|[|pc]]]]]]] b l co y]; cbn in Hpc, Hb; try contradiction;
      try (destruct Hc as [(k & Hk & _)|(_ & k & Hk & _)]; discriminate Hk).
    - subst pc1. destruct (tc_halt_own (sc_io (mkSC 2 b l co y)) b1 l1 co1 rc st 3 (or_introl eq_refl) Hh) as [-> ->].
      auto.
    - subst pc1.
      assert (Hb1 : b1 = true).
      { destruct Hc1 as [(k & Hk & Hu)|((Hd & _) & _)].
        - cbn in Hk. injection Hk as <-.
          inversion Hu as [c2 c3 _ Hs _|c2 c3 c4 _ Hs Hnp _]; subst; cbn in Hs.
          + injection Hs. intros. subst. reflexivity.
          + injection Hs as <-. exfalso. apply Hnp. reflexivity.
        - cbn in Hd. destruct Hd as [[H _]|[[_ [_ H]]|[H _]]]; [discriminate H|exact H|discriminate H]. }
      subst b1. destruct (tc_halt_own (sc_io (mkSC 4 b l co y)) true l1 co1 rc st 5 (or_intror (conj eq_refl eq_refl)) Hh)
        as [-> ->]. auto. }
  destruct o as [c1|rc st]; [|exact (tc_cout_halt lg c rc st Hc)].
  destruct o' as [c2|rc st]; [|exact (tc_cout_halt lg c rc st Hc')].
  destruct (Hret c1 v e Hc G1) as (rc & st & -> & -> & M1).
  destruct (Hret c2 v' e' Hc' G2) as (rc' & st' & -> & -> & M2).
  apply Hne. destruct ro as [k|].
  - exact (loopafter_functional _ (pass_functional Ekc Oh Wtoy (ct_fuel _ _ _ _) d) _ _ _ _ _ _ M1 M2).
  - destruct M1 as [-> ->]. destruct M2 as [-> ->]. auto.
Qed.

(* THE SPLIT, at call 2 under b1 clear, which only the jump at call 1 reaches *)
Lemma tc_reach_c2 : Reach Rtc (start Rtc x0) (mkSC 2 false 1 17 x0).
Proof.
  destruct (ct_c1_body_start kc_own kc_hout kc_cont kc_pout kc_ret kc_halt d0 (io_fs (w_doc_io Wtoy d0))
              1 17 pos_d0) as [Hs1 _].
  eapply reach_step; [exact Hs1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

Theorem tc_split : forall lg,
  DecisionSplit Ekc Oh Wtoy Lsplit Rtc lg d0 /\ DecisionSplitV Ekc Oh Wtoy Lsplit Rtc lg d0.
Proof.
  intros lg.
  assert (Hp : LPass Oh Wtoy Lsplit Rtc lg d0 [] (PO 0 true None [])).
  { exists (mkSC 5 true 1 17 x0), 0, (hst 0 true [] x0). split; [|split; [left; reflexivity|reflexivity]].
    apply reach_lreach. eapply reach_trans; [exact tc_reach_c2|].
    eapply reach_step; [reflexivity|]. eapply reach_step; [reflexivity|].
    eapply reach_step; [reflexivity|constructor]. }
  assert (Hr : LRunsAs Oh Wtoy Lsplit Rtc lg d0 RConfirm []).
  { exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None. split; [apply llp_first|exact Hp]. }
  assert (Hj : doutD Lsplit Rtc lg (mkSC 2 false 1 17 x0) (DRet (mkSC 3 false 1 17 x0))).
  { split; [cbn; split; [left; split; reflexivity|repeat split]|].
    exists DLine. split; [reflexivity|]. split; [reflexivity|].
    unfold KeepsCall. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; (split; [reflexivity|unfold warning_issued; lia])|].
    split; reflexivity. }
  assert (Hl : LReach Lsplit Rtc lg (start Rtc (pass_io Wtoy d0 [])) (mkSC 6 false 1 17 x0)).
  { eapply rt_trans; [exact (reach_lreach Lsplit Rtc lg _ _ tc_reach_c2)|].
    eapply rt_trans; [apply rt_step; right; split; [discriminate|exact Hj]|].
    apply rt_step. left. reflexivity. }
  assert (Ho : COut Lsplit Rtc lg (mkSC 6 false 1 17 x0) (DRet (mkSC 7 true 1 17 x0))).
  { left. exists DLine. split; [reflexivity|]. apply until_one; [exact I|reflexivity|reflexivity]. }
  assert (Ho' : COut Lsplit Rtc lg (mkSC 6 false 1 17 x0) (DRet (mkSC 7 false 1 17 x0))).
  { right. split; [cbn; split; [right; right; split; reflexivity|repeat split]|].
    exists DLine. split; [reflexivity|]. split; [reflexivity|].
    unfold KeepsCall. cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    split; [split; intros _; exists 0; (split; [reflexivity|unfold warning_issued; lia])|].
    split; reflexivity. }
  assert (G1 : GradedOut Ekc Oh Wtoy Rtc d0 RConfirm (DRet (mkSC 7 true 1 17 x0)) VCompiles None).
  { exists 0, (hst 0 true [] x0). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  assert (G2 : GradedOut Ekc Oh Wtoy Rtc d0 RConfirm (DRet (mkSC 7 false 1 17 x0)) (VFails 1 false) hl_err).
  { exists 1, (hst 1 false [] x0). split; [apply hb_now; [exact I|reflexivity]|split; reflexivity]. }
  split.
  - exists RConfirm, [], (mkSC 6 false 1 17 x0), (DRet (mkSC 7 true 1 17 x0)), (DRet (mkSC 7 false 1 17 x0)).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), hl_err. split; [exact G1|]. split; [exact G2|].
    split; [intros [H _]; discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
  - exists RConfirm, [], (mkSC 6 false 1 17 x0), (DRet (mkSC 7 true 1 17 x0)), (DRet (mkSC 7 false 1 17 x0)).
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), hl_err. split; [exact G1|]. split; [exact G2|].
    split; [discriminate|]. split; apply nocap_of_obs; exact oh_nocap.
Qed.

(* ======================================================================= Q. version 17 *)

(* §Q (version 17; review 16, R16P-1 MEDIUM; brief §2 (b), option 2): A dstuck CALL HAS NO PASS. §H
   (d)'s rg2 toy (Rrg2 and Krg2, a treatment that decides d0 READY: rg2_pass) on ds, d0's text with
   the byte 83 ("S") after its \begin{document}: the call family's dstuck (ct_dstuck, AI0c.v §3's
   field) holds at ds's first call (dst_at_call), which pdfTeX's own run reaches (dst_reach),
   standing for a call where a legal layout that is not absurd has a dictated run Stuck in R
   (review 16's tex/cs/: cs_whole's insertion call, where every legal split is Stuck at l.28368).
   No PASS lists ds, under every pair and at every legality (dst_no_pass, by Proofs.v's
   no_pass_of_dstuck on ds's first pass). WEAKENING, LTwinsHalt's dstuck conjunct dropped (AI0c.v
   §10c; version 18, review 17's R17K-2: version 17 said §10b): Krg2 meets
   every other conjunct of the PASS on [ds], LTwinsHalt's halting clause included (dst_weak), so
   dst_no_pass's statement is then false [M: the plant V17_ltwins_nodstuck,
   ~/.cache/lp-ai0c/v17/design/plants/]. *)

Definition ds : Doc := mkDoc [] ([90] ++ begin_document ++ [83]).   (* Z...\begin{document}S *)
Definition xs : io := pass_io Wtoy ds (io_fs (w_doc_io Wtoy ds)).

Lemma pos_ds : body_pos (d_main ds) = Some (1, 17).
Proof. reflexivity. Qed.

Lemma dst_reach : Reach Rrg2 (start Rrg2 xs) (mkSC 2 false 1 17 xs).
Proof. exact (ct_reach_call rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt ds _ 1 17 pos_ds). Qed.

Lemma dst_at_call : forall lg, dstuck Rrg2 lg (mkSC 2 false 1 17 xs).
Proof. intros lg. split; [reflexivity|left; reflexivity]. Qed.

(* THE SENTINEL *)
Theorem dst_no_pass : forall lg Inv same_obs battery members, In ds members ->
  ~ ai0c_pass_stmt Erg2 Oh Wtoy Lsplit Rrg2 lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin.
  exact (no_pass_of_dstuck Erg2 Oh Wtoy Lsplit Rrg2 lg Inv same_obs battery members ds (RLoop 0) _ _
           Hin (llp_first _ _ _ _ _ _) (reach_lreach Lsplit Rrg2 lg _ _ dst_reach) (dst_at_call lg)).
Qed.

Lemma krg2_decides_ds : decide_doc Lsplit Rrg2 Krg2 ds = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma dst_reaches_body : ReachesBody Wtoy Lsplit Rrg2 Krg2 ds.
Proof.
  split.
  - exists (mkSC 1 false 1 17 xs). split.
    + eapply reach_step;
        [exact (proj1 (ct_c1_body_start rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt ds _ 1 17 pos_ds))
        |constructor].
    + exact (proj2 (ct_c1_body_start rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt ds _ 1 17 pos_ds)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy ds fs)). split.
    + eapply reach_step;
        [exact (proj1 (ct_c1_body_start rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt ds fs 1 17 pos_ds))
        |constructor].
    + exact (proj2 (ct_c1_body_start rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt ds fs 1 17 pos_ds)).
Qed.

(* THE WEAKENING's witness: every conjunct of the PASS on [ds], with LTwinsHalt's halting clause,
   but its dstuck conjunct *)
Theorem dst_weak : forall lg,
  ObsAdmissible Wtoy Lsplit Rrg2 lg (LReached Wtoy Lsplit Rrg2 lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg2 lg)) /\
  Treatment Erg2 Oh Wtoy Lsplit Rrg2 lg (LReached Wtoy Lsplit Rrg2 lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg2 lg)) Krg2 /\
  ai0c_no_contradiction_stmt Lsplit Rrg2 Krg2 [] /\
  ReachesBody Wtoy Lsplit Rrg2 Krg2 ds /\
  (forall fs, KPass Lsplit Rrg2 Krg2 ds fs ->
     forall c, LReach Lsplit Rrg2 lg (start Rrg2 (pass_io Wtoy ds fs)) c -> Halts Rrg2 c) /\
  is_outside (decide_doc Lsplit Rrg2 Krg2 ds) = false.
Proof.
  intros lg. split; [exact (ct_admissible rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt lg)|].
  split; [exact (krg2_treatment lg)|]. split; [intros w []|].
  split; [exact dst_reaches_body|]. split.
  - intros fs _ c Hl. apply (ct_cr_halts rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt)
      with (x := pass_io Wtoy ds fs); [intros x b _ _ Hp; discriminate|].
    exact (ct_lreach_cr _ _ _ _ _ _ lg _ _ Hl).
  - rewrite krg2_decides_ds. reflexivity.
Qed.

(* ======================================================================= R. version 18 *)

(* §R (version 18; review 17, R17C-1 = R17K-1 = R17P-5 LOW; brief §3): A dstuck CALL HAS NO PASS ON
   EVERY PASS A PROTOCOL RUN REACHES, not on the first pass alone, and wherever a pdfTeX_L run reaches
   it, not on pdfTeX's own path alone. §Q's dstuck call is on the first pass and on pdfTeX's own path,
   so it held under both review 17 weakenings (dst1: LTwinsHalt's dstuck conjunct asked of the first
   pass only; dstown: of the configurations pdfTeX's own steps reach only), which Check.v's
   LTwinsHalt_eq pin alone refused. Each sentinel below is a statement those weakenings make false:
   (a) A LATER PASS. §H (d)'s RG toy (Rrg, Erg, Krg: a treatment that decides every document with a
       body start READY, krg_treatment) on dl, d0's text with the byte 76 ("L") after its
       \begin{document}: pdfTeX's own first pass starts from no file and compiles, writing the aux
       file (dsl_pass1); the confirming pass starts from it, and its call is dstuck (dsl_at_call:
       ct_dstuck's version 18 disjunct, dl's byte 76 on a pass whose files are not empty), which
       pdfTeX's own steps reach (dsl_reach); no configuration a pdfTeX_L run of the FIRST pass
       reaches is dstuck (dsl_first_clean). No PASS lists dl, under every pair and at every
       legality (dsl_no_pass, proved from LTwinsHalt and Proofs.v's kpass_of_lruns directly, not
       through no_pass_of_dstuck, so a plant that weakens both is refused here too). WEAKENING dst1:
       Krg meets every other conjunct of the PASS on [dl], LTwinsHalt's halting clause on every
       pass and its dstuck clause on the first pass (dsl_weak, dsl_first_clean), so dsl_no_pass's
       statement and no_pass_of_dstuck's are then false [M: ~/.cache/lp-ai0c/v18/coq/plants/dst1/,
       its probe proves both negations].
   (b) A JUMP. Rj: the call family's steps with rg2's functions, a SECOND decision call at pc 4 (the
       return's continuation when its bit is set, where rg2's own run reaches build_page's entry),
       at which no legal decision but pdfTeX's own has an outcome (dout gives none) and dstuck holds;
       on d1 ("Y": pdfTeX's own decision at pc 2 clears the bit, and the return halts at once,
       compiling) pc 4 is reached only after the jump to the return with the bit set
       (dsj_jump_reach), never by pdfTeX's own steps on any pass (dsj_own_clean). Kj, Krg2's
       kernel over Rj, is a treatment that decides d1 READY (kj_treatment, kj_decides). No PASS
       lists d1 under Rj (dsj_no_pass). WEAKENING dstown: Kj meets every other conjunct of the
       PASS on [d1], LTwinsHalt's halting clause and its dstuck clause on pdfTeX's own path
       (dsj_weak, dsj_own_clean), so dsj_no_pass's statement and no_pass_of_dstuck's are then false
       [M: ~/.cache/lp-ai0c/v18/coq/plants/dstown/].
   Version 19 adds (c), a later pass AND a jump (review 18's wunion), and (d), two jumps (wjump1),
   below. *)

(* ---------------------------------------------------------------- §R (a): a later pass *)

Definition dl : Doc := mkDoc [] ([90] ++ begin_document ++ [76]).   (* Z...\begin{document}L *)
Definition xl : io := pass_io Wtoy dl [aux1].

Lemma pos_dl : body_pos (d_main dl) = Some (1, 17).
Proof. reflexivity. Qed.

(* pdfTeX's own first pass of dl, from no file, compiles and writes the aux file *)
Lemma dsl_pass1 : Pass Erg Oh Wtoy dl (io_fs (w_doc_io Wtoy dl)) (PO 0 true None [aux1]).
Proof.
  exists 3%nat, 0, (hst 0 true [aux1] (pass_io Wtoy dl [])). split; reflexivity.
Qed.

(* so the confirming pass starts from the aux file, on pdfTeX's own protocol and on pdfTeX_L's *)
Lemma dsl_runs : forall lg, LRunsAs Oh Wtoy Lsplit Rrg lg dl RConfirm [aux1].
Proof.
  intros lg. exists 0%nat, (io_fs (w_doc_io Wtoy dl)), true, None. split; [apply llp_first|].
  exact (pass_lpass Erg Oh Wtoy Lsplit Rrg lg rg_ai7 dl _ _ dsl_pass1).
Qed.

Lemma dsl_reach : Reach Rrg (start Rrg xl) (mkSC 2 false 1 17 xl).
Proof. exact (ct_reach_call rg_own rg_hout rg_cont rg_pout rg_ret rg_halt dl [aux1] 1 17 pos_dl). Qed.

Lemma dsl_at_call : forall lg, dstuck Rrg lg (mkSC 2 false 1 17 xl).
Proof. intros lg. split; [reflexivity|right; split; [reflexivity|discriminate]]. Qed.

(* no configuration a pdfTeX_L run of dl's first pass reaches is dstuck *)
Lemma dsl_first_clean : forall lg c,
  LReach Lsplit Rrg lg (start Rrg (pass_io Wtoy dl (io_fs (w_doc_io Wtoy dl)))) c -> ~ dstuck Rrg lg c.
Proof.
  intros lg c Hl. exact (ct_no_dstuck_nofiles rg_own rg_hout rg_cont rg_pout rg_ret rg_halt lg dl c eq_refl Hl).
Qed.

(* THE SENTINEL *)
Theorem dsl_no_pass : forall lg Inv same_obs battery members, In dl members ->
  ~ ai0c_pass_stmt Erg Oh Wtoy Lsplit Rrg lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm dl Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Erg Oh Wtoy Lsplit Rrg lg Inv same_obs K dl Ha HT Ho _ _ (dsl_runs lg)) as Hk.
  exact (proj2 (Ht _ Hk _ (reach_lreach Lsplit Rrg lg _ _ dsl_reach)) (dsl_at_call lg)).
Qed.

Lemma krg_decides_dl : decide_doc Lsplit Rrg Krg dl = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma dsl_reaches_body : ReachesBody Wtoy Lsplit Rrg Krg dl.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy dl (io_fs (w_doc_io Wtoy dl)))). split.
    + eapply reach_step;
        [exact (proj1 (ct_c1_body_start rg_own rg_hout rg_cont rg_pout rg_ret rg_halt dl _ 1 17 pos_dl))
        |constructor].
    + exact (proj2 (ct_c1_body_start rg_own rg_hout rg_cont rg_pout rg_ret rg_halt dl _ 1 17 pos_dl)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy dl fs)). split.
    + eapply reach_step;
        [exact (proj1 (ct_c1_body_start rg_own rg_hout rg_cont rg_pout rg_ret rg_halt dl fs 1 17 pos_dl))
        |constructor].
    + exact (proj2 (ct_c1_body_start rg_own rg_hout rg_cont rg_pout rg_ret rg_halt dl fs 1 17 pos_dl)).
Qed.

(* THE WEAKENING dst1's witness: every conjunct of the PASS on [dl], LTwinsHalt's halting clause on
   every pass (its dstuck clause on the first pass is dsl_first_clean) *)
Theorem dsl_weak : forall lg,
  ObsAdmissible Wtoy Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg lg)) /\
  Treatment Erg Oh Wtoy Lsplit Rrg lg (LReached Wtoy Lsplit Rrg lg) (clos_refl_sym_trans SC (twinD Lsplit Rrg lg)) Krg /\
  ai0c_no_contradiction_stmt Lsplit Rrg Krg [] /\
  ReachesBody Wtoy Lsplit Rrg Krg dl /\
  (forall fs, KPass Lsplit Rrg Krg dl fs ->
     forall c, LReach Lsplit Rrg lg (start Rrg (pass_io Wtoy dl fs)) c -> Halts Rrg c) /\
  is_outside (decide_doc Lsplit Rrg Krg dl) = false.
Proof.
  intros lg. split; [exact (ct_admissible rg_own rg_hout rg_cont rg_pout rg_ret rg_halt lg)|].
  split; [exact (krg_treatment lg)|]. split; [intros w []|].
  split; [exact dsl_reaches_body|]. split.
  - intros fs _ c Hl. apply (ct_cr_halts rg_own rg_hout rg_cont rg_pout rg_ret rg_halt)
      with (x := pass_io Wtoy dl fs); [intros x b _ _ Hp; discriminate|].
    exact (ct_lreach_cr _ _ _ _ _ _ lg _ _ Hl).
  - rewrite krg_decides_dl. reflexivity.
Qed.

(* ---------------------------------------------------------------- §R (b): a jump *)

(* the call family's steps and dout with rg2's functions, and a SECOND decision call at pc 4 (no
   page builder entry), where dout gives no outcome and dstuck holds *)
Definition Rj : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step rg_own rg_hout rg2_cont rg2_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat | 4%nat => Some DLine | _ => None end)
        (ct_dout rg_ret rg_halt)
        (fun _ c => sc_pc c = 4%nat).

Lemma rj_halts_from_start : forall x,
  HaltsBefore Rj (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rg2_cont rg2_pout x)) (snd (ct_fin rg_own rg_hout rg2_cont rg2_pout x)).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rg2_cont, rg2_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
Qed.

Lemma rj_ai7 : ai7_agrees_stmt Erg2 Rj.
Proof.
  unfold Erg2. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rg2_cont rg2_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rg2_cont rg2_pout) in Hj. injection Hj as <- <-.
        exact (rj_halts_from_start x).
    + intros H.
      destruct (halts_functional Rj _ _ _ _ _ _ _ _ _ H (rj_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rg2_cont rg2_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rg2_cont rg2_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rg2_cont rg2_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (rj_halts_from_start x) _ _ H).
Qed.

Lemma rj_height : forall c c1, step Rj c = SNext c1 -> HeightStep Lsplit Rj c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma rj_lev : lev_coherent_stmt Lsplit Rj.
Proof. intros x c c1 _ Hs. exact (rj_height c c1 Hs). Qed.

Lemma rj_hist : forall c, hist_ok Lsplit Rj c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma rj_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit Rj lg (LReached Wtoy Lsplit Rj lg) (clos_refl_sym_trans SC (twinD Lsplit Rj lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (rj_height c c1 Hs). Qed.

Lemma rj_start_not_body : forall d x, ~ BodyStart Lsplit Rj d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma rj_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rj (start Rj (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit Rj d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma rj_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rj (BodyStart Lsplit Rj d) (fun _ => True) (start Rj (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (rj_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma rj_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rj (BodyStart Lsplit Rj d) (fun _ => True) (start Rj (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (rj_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma rj_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rj (BodyStart Lsplit Rj cfg) (fun _ => True) (start Rj (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until Rj (BodyStart Lsplit Rj cfg) (fun y => ~ BodyStart Lsplit Rj d y) (start Rj (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (rj_body_first d fs c bl bc E H) as ->.
  destruct (rj_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply rj_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma rj_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rj (BodyStart Lsplit Rj cfg) (fun _ => True) (start Rj (pass_io Wtoy d fs)) c ->
  Until Rj (BodyStart Lsplit Rj cfg) (fun y => ~ DecCall Rj y) (start Rj (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (rj_body_first d fs c bl bc E H) as ->.
  destruct (rj_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of Rj: at the first call (pc 2), a return at pc 3 with the call's position and io;
   the second call (pc 4) has none *)
Lemma rj_doutD : forall lg c o, doutD Lsplit Rj lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & _). subst. reflexivity.
Qed.

Lemma rj_doutD_ret : forall lg l co x b,
  doutD Lsplit Rj lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b. split; [unfold ct_dout; cbn; repeat split|]. exists DLine. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply rj_hist|]. split; reflexivity.
Qed.

(* what a pdfTeX_L run of Rj from a pass's start reaches: the call family's CR, for rg2's functions *)
Lemma rj_cr_jump : forall lg x c c', CR rg_own rg2_cont rg_ret x c -> doutD Lsplit Rj lg c (DRet c') ->
  CR rg_own rg2_cont rg_ret x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (rj_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact I|]. split; assumption.
Qed.

Lemma rj_cr_lreach : forall lg x c c', LReach Lsplit Rj lg c c' -> CR rg_own rg2_cont rg_ret x c ->
  CR rg_own rg2_cont rg_ret x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt x a b Hc Hs).
  - exact (rj_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma rj_lreach_cr : forall lg x c, LReach Lsplit Rj lg (start Rj x) c -> CR rg_own rg2_cont rg_ret x c.
Proof. intros lg x c H. exact (rj_cr_lreach lg x _ _ H (ct_cr_start rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt x)). Qed.

(* every configuration a pdfTeX_L run of Rj reaches halts *)
Lemma rj_cr_halts : forall x c, CR rg_own rg2_cont rg_ret x c -> Halts Rj c.
Proof.
  intros x c Hc.
  assert (H4 : forall b l co, Halts Rj (mkSC 4 b l co x)).
  { intros b l co. exists 0, (hst 0 true (io_fs x) x). apply hb_now; [exact I|reflexivity]. }
  assert (H3 : forall b l co, Halts Rj (mkSC 3 b l co x)).
  { intros b l co. destruct b.
    - destruct (H4 true l co) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true (io_fs x) x). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall l co, Halts Rj (mkSC 2 false l co x)).
  { intros l co. destruct (H3 (pre_bit (io_stdin x)) l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall l co, Halts Rj (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - apply H3.
  - apply H4.
  - destruct H.
Qed.

(* a twinD pair of Rj is two returns of the first call with the same position and io *)
Lemma rj_twin_pos : forall lg c c', twinD Lsplit Rj lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[k [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit Rj lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|pc]]]]] b l co x]; cbn in Hk0; try discriminate.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
        * injection Hs as <-. cbn. auto.
        * injection Hs as <-. exfalso. apply Hnp. injection Hk0 as <-. reflexivity.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs; discriminate.
    - destruct (rj_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma rj_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit Rj lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (rj_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma rj_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit Rj lg (LReached Wtoy Lsplit Rj lg) (clos_refl_sym_trans SC (twinD Lsplit Rj lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (rj_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit Rj lg c c' Hs) as [<-|[[k Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

(* Krg2's kernel over Rj: Post to the first call; at it, Post to the return, whose γ holds both
   returns (it reads no bit); at the return a branching case, the compiling halt (the bit clear) or
   a continuation to the second call (the bit set); at the second call the compiling halt *)
Definition Kj : Kernel Lsplit Rj :=
  mkKernel Lsplit Rj nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rj d c)
    (fun d => mkInst (e_rev Erg2) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kj_decides : decide_doc Lsplit Rj Kj d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma kj_obligations : Obligations Erg2 Oh Wtoy Lsplit Rj Kj.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rj_ai7.
  - exact rj_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply rj_hist|split]].
      * apply until_one; [split; [apply rj_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply rj_hist|split]].
      * apply until_one; [split; [apply rj_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply rj_hist|split]].
        -- apply until_one; [split; [apply rj_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true (io_fs x) x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (rj_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply rj_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kj_design : DesignRequirements Wtoy Lsplit Rj Kj.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kj_calls : forall lg, CallsCovered Oh Lsplit Rj lg (LReached Wtoy Lsplit Rj lg) Kj.
Proof.
  intros lg B ph c u cs r o _ Hpc [k Hk] Hcut Hlk Hsel Hd.
  destruct (rj_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph pc.
  cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Ho. reflexivity.
Qed.

Theorem kj_treatment : forall lg,
  Treatment Erg2 Oh Wtoy Lsplit Rj lg (LReached Wtoy Lsplit Rj lg) (clos_refl_sym_trans SC (twinD Lsplit Rj lg)) Kj.
Proof.
  intros lg. split; [exact kj_obligations|]. split; [exact kj_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rj_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply rj_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply rj_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply rj_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rj_kparse_after d cfg B fs c Hp H)|].
  exact (kj_calls lg).
Qed.

(* on d1, pdfTeX's own decision at the first call clears the bit and the return halts compiling:
   pdfTeX's own steps never reach the second call, on any pass *)
Lemma dsj_own_clean : forall lg fs c, Reach Rj (start Rj (pass_io Wtoy d1 fs)) c -> ~ dstuck Rj lg c.
Proof.
  intros lg fs c H.
  assert (Hinv : forall x, pre_bit (io_stdin x) = false -> forall a b, Reach Rj a b ->
            (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
            (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat).
  { intros x Hb a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    - destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    - destruct Hp as [Hp|[Hp _]]; lia. }
  destruct (Hinv (pass_io Wtoy d1 fs) eq_refl _ _ H (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [_ Hp].
  unfold dstuck, Rj. cbn. intros H4. rewrite H4 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
Qed.

(* the jump at the first call to the return with the bit set reaches the second call, on every pass *)
Lemma dsj_jump_reach : forall lg fs,
  LReach Lsplit Rj lg (start Rj (pass_io Wtoy d1 fs)) (mkSC 4 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros lg fs. destruct (rj_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split; [cbn; discriminate|apply (rj_doutD_ret lg 1 17 _ true)]|].
  apply rt_step. left. reflexivity.
Qed.

Lemma dsj_at_call : forall lg x, dstuck Rj lg (mkSC 4 true 1 17 x).
Proof. intros lg x. reflexivity. Qed.

(* THE SENTINEL *)
Theorem dsj_no_pass : forall lg Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Erg2 Oh Wtoy Lsplit Rj lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d1 Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Erg2 Oh Wtoy Lsplit Rj lg Inv same_obs K d1 Ha HT Ho (RLoop 0) _
                (llp_first _ _ _ _ _ _)) as Hk.
  exact (proj2 (Ht _ Hk _ (dsj_jump_reach lg _)) (dsj_at_call lg _)).
Qed.

Lemma dsj_reaches_body : ReachesBody Wtoy Lsplit Rj Kj d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (rj_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (rj_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (rj_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (rj_c1_body_start d1 fs 1 17 pos_d1)).
Qed.

(* THE WEAKENING dstown's witness: every conjunct of the PASS on [d1], LTwinsHalt's halting clause on
   every pass (its dstuck clause on pdfTeX's own path is dsj_own_clean) *)
Theorem dsj_weak : forall lg,
  ObsAdmissible Wtoy Lsplit Rj lg (LReached Wtoy Lsplit Rj lg) (clos_refl_sym_trans SC (twinD Lsplit Rj lg)) /\
  Treatment Erg2 Oh Wtoy Lsplit Rj lg (LReached Wtoy Lsplit Rj lg) (clos_refl_sym_trans SC (twinD Lsplit Rj lg)) Kj /\
  ai0c_no_contradiction_stmt Lsplit Rj Kj [] /\
  ReachesBody Wtoy Lsplit Rj Kj d1 /\
  (forall fs, KPass Lsplit Rj Kj d1 fs ->
     forall c, LReach Lsplit Rj lg (start Rj (pass_io Wtoy d1 fs)) c -> Halts Rj c) /\
  is_outside (decide_doc Lsplit Rj Kj d1) = false.
Proof.
  intros lg. split; [exact (rj_admissible lg)|].
  split; [exact (kj_treatment lg)|]. split; [intros w []|].
  split; [exact dsj_reaches_body|]. split.
  - intros fs _ c Hl. exact (rj_cr_halts _ c (rj_lreach_cr lg _ c Hl)).
  - rewrite kj_decides. reflexivity.
Qed.

(* ---------------------------------------------------------------- §R (c): a later pass AND a jump *)

(* §R (c) (version 18, part 3, verified and kept by version 19, part 2; review 18, R18C-6 = C R18D-1 LOW;
   brief §3.1): A dstuck CALL REACHED ONLY ON A LATER PASS AND ONLY THROUGH A JUMP. (a)'s call is on
   pdfTeX's own path and (b)'s on the first pass, so the union of review 17's two weakenings,
   LTwinsHalt's dstuck conjunct asked where the pass is the first OR the configuration is on pdfTeX's
   own path (review 18's wunion), keeps both sentinels true and met only no_pass_of_dstuck among the
   theorems it makes false. Rjl: (b)'s Rj whose returns and halts WRITE the aux file (rgl_cont,
   rgl_pout: the halt's files are [aux1]) and whose dstuck holds at the second call (pc 4) on a pass
   whose files are not empty; Kjl, Krg2's kernel over Rjl, a treatment that decides d1 READY
   (kjl_treatment, kjl_decides). On d1 pc 4 is reached only through the jump (dsjl_jump_reach,
   dsjl_own_clean) and is dstuck only on a pass after the first (dsjl_first_clean, dsjl_at_call); the
   confirming pass starts from [aux1] (dsjl_runs). No PASS lists d1 under Rjl (dsjl_no_pass, proved
   from LTwinsHalt and kpass_of_lruns directly). WEAKENING wunion: Kjl meets every other conjunct of the
   PASS on [d1] (dsjl_weak), and the planted conjunct by dsjl_first_clean and dsjl_own_clean, so
   dsjl_no_pass's statement is false [M: ~/.cache/lp-ai0c/v19/coq/probes/WunionProbe19.v]. The Rjl and
   Kjl lemmas are (b)'s with rgl_ for rg2_, generated by review 18's
   ~/.cache/lp-ai0c/v18/dcheck/coq/tools/mkrjl.py (its probes/WunionProbe.v holds the same text). *)

Definition rgl_cont (b : bool) (x : io) : option (Z * state) :=
  if b then None else Some (0, hst 0 true [aux1] x).
Definition rgl_pout (_ : bool) (x : io) : option (Z * state) := Some (0, hst 0 true [aux1] x).
Definition Ergl : Engine := Ec (ct_fin rg_own rg_hout rgl_cont rgl_pout).

Definition Rjl : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step rg_own rg_hout rgl_cont rgl_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat | 4%nat => Some DLine | _ => None end)
        (ct_dout rg_ret rg_halt)
        (fun _ c => sc_pc c = 4%nat /\ io_fs (sc_io c) <> []).

Lemma rjl_halts_from_start : forall x,
  HaltsBefore Rjl (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rgl_cont rgl_pout x)) (snd (ct_fin rg_own rg_hout rgl_cont rgl_pout x)).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rgl_cont, rgl_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
Qed.

Lemma rjl_ai7 : ai7_agrees_stmt Ergl Rjl.
Proof.
  unfold Ergl. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- <-.
        exact (rjl_halts_from_start x).
    + intros H.
      destruct (halts_functional Rjl _ _ _ _ _ _ _ _ _ H (rjl_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rgl_cont rgl_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (rjl_halts_from_start x) _ _ H).
Qed.

Lemma rjl_height : forall c c1, step Rjl c = SNext c1 -> HeightStep Lsplit Rjl c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma rjl_lev : lev_coherent_stmt Lsplit Rjl.
Proof. intros x c c1 _ Hs. exact (rjl_height c c1 Hs). Qed.

Lemma rjl_hist : forall c, hist_ok Lsplit Rjl c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma rjl_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit Rjl lg (LReached Wtoy Lsplit Rjl lg) (clos_refl_sym_trans SC (twinD Lsplit Rjl lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (rjl_height c c1 Hs). Qed.

Lemma rjl_start_not_body : forall d x, ~ BodyStart Lsplit Rjl d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma rjl_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step Rjl (start Rjl (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit Rjl d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma rjl_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rjl (BodyStart Lsplit Rjl d) (fun _ => True) (start Rjl (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (rjl_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma rjl_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until Rjl (BodyStart Lsplit Rjl d) (fun _ => True) (start Rjl (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (rjl_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma rjl_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rjl (BodyStart Lsplit Rjl cfg) (fun _ => True) (start Rjl (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until Rjl (BodyStart Lsplit Rjl cfg) (fun y => ~ BodyStart Lsplit Rjl d y) (start Rjl (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (rjl_body_first d fs c bl bc E H) as ->.
  destruct (rjl_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply rjl_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma rjl_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until Rjl (BodyStart Lsplit Rjl cfg) (fun _ => True) (start Rjl (pass_io Wtoy d fs)) c ->
  Until Rjl (BodyStart Lsplit Rjl cfg) (fun y => ~ DecCall Rjl y) (start Rjl (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (rjl_body_first d fs c bl bc E H) as ->.
  destruct (rjl_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of Rjl: at the first call (pc 2), a return at pc 3 with the call's position and io;
   the second call (pc 4) has none *)
Lemma rjl_doutD : forall lg c o, doutD Lsplit Rjl lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & _). subst. reflexivity.
Qed.

Lemma rjl_doutD_ret : forall lg l co x b,
  doutD Lsplit Rjl lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b. split; [unfold ct_dout; cbn; repeat split|]. exists DLine. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply rjl_hist|]. split; reflexivity.
Qed.

(* what a pdfTeX_L run of Rjl from a pass's start reaches: the call family's CR, for rg2's functions *)
Lemma rjl_cr_jump : forall lg x c c', CR rg_own rgl_cont rg_ret x c -> doutD Lsplit Rjl lg c (DRet c') ->
  CR rg_own rgl_cont rg_ret x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (rjl_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact I|]. split; assumption.
Qed.

Lemma rjl_cr_lreach : forall lg x c c', LReach Lsplit Rjl lg c c' -> CR rg_own rgl_cont rg_ret x c ->
  CR rg_own rgl_cont rg_ret x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step rg_own rg_hout rgl_cont rgl_pout rg_ret rg_halt x a b Hc Hs).
  - exact (rjl_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma rjl_lreach_cr : forall lg x c, LReach Lsplit Rjl lg (start Rjl x) c -> CR rg_own rgl_cont rg_ret x c.
Proof. intros lg x c H. exact (rjl_cr_lreach lg x _ _ H (ct_cr_start rg_own rg_hout rgl_cont rgl_pout rg_ret rg_halt x)). Qed.

(* every configuration a pdfTeX_L run of Rjl reaches halts *)
Lemma rjl_cr_halts : forall x c, CR rg_own rgl_cont rg_ret x c -> Halts Rjl c.
Proof.
  intros x c Hc.
  assert (H4 : forall b l co, Halts Rjl (mkSC 4 b l co x)).
  { intros b l co. exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H3 : forall b l co, Halts Rjl (mkSC 3 b l co x)).
  { intros b l co. destruct b.
    - destruct (H4 true l co) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall l co, Halts Rjl (mkSC 2 false l co x)).
  { intros l co. destruct (H3 (pre_bit (io_stdin x)) l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall l co, Halts Rjl (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - apply H3.
  - apply H4.
  - destruct H.
Qed.

(* a twinD pair of Rjl is two returns of the first call with the same position and io *)
Lemma rjl_twin_pos : forall lg c c', twinD Lsplit Rjl lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[k [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit Rjl lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|pc]]]]] b l co x]; cbn in Hk0; try discriminate.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
        * injection Hs as <-. cbn. auto.
        * injection Hs as <-. exfalso. apply Hnp. injection Hk0 as <-. reflexivity.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs; discriminate.
    - destruct (rjl_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma rjl_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit Rjl lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (rjl_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma rjl_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit Rjl lg (LReached Wtoy Lsplit Rjl lg) (clos_refl_sym_trans SC (twinD Lsplit Rjl lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (rjl_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit Rjl lg c c' Hs) as [<-|[[k Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

(* Krg2's kernel over Rjl: Post to the first call; at it, Post to the return, whose γ holds both
   returns (it reads no bit); at the return a branching case, the compiling halt (the bit clear) or
   a continuation to the second call (the bit set); at the second call the compiling halt *)
Definition Kjl : Kernel Lsplit Rjl :=
  mkKernel Lsplit Rjl nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rjl d c)
    (fun d => mkInst (e_rev Ergl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kjl_decides : decide_doc Lsplit Rjl Kjl d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma kjl_obligations : Obligations Ergl Oh Wtoy Lsplit Rjl Kjl.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rjl_ai7.
  - exact rjl_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply rjl_hist|split]].
      * apply until_one; [split; [apply rjl_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply rjl_hist|split]].
      * apply until_one; [split; [apply rjl_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply rjl_hist|split]].
        -- apply until_one; [split; [apply rjl_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true [aux1] x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (rjl_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply rjl_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kjl_design : DesignRequirements Wtoy Lsplit Rjl Kjl.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kjl_calls : forall lg, CallsCovered Oh Lsplit Rjl lg (LReached Wtoy Lsplit Rjl lg) Kjl.
Proof.
  intros lg B ph c u cs r o _ Hpc [k Hk] Hcut Hlk Hsel Hd.
  destruct (rjl_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph pc.
  cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Ho. reflexivity.
Qed.

Theorem kjl_treatment : forall lg,
  Treatment Ergl Oh Wtoy Lsplit Rjl lg (LReached Wtoy Lsplit Rjl lg) (clos_refl_sym_trans SC (twinD Lsplit Rjl lg)) Kjl.
Proof.
  intros lg. split; [exact kjl_obligations|]. split; [exact kjl_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjl_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply rjl_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply rjl_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply rjl_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjl_kparse_after d cfg B fs c Hp H)|].
  exact (kjl_calls lg).
Qed.


Lemma dsjl_reaches_body : ReachesBody Wtoy Lsplit Rjl Kjl d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (rjl_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (rjl_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (rjl_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (rjl_c1_body_start d1 fs 1 17 pos_d1)).
Qed.


(* on d1, pdfTeX's own steps never reach the second call, on any pass *)
Lemma dsjl_own_clean : forall lg fs c, Reach Rjl (start Rjl (pass_io Wtoy d1 fs)) c -> ~ dstuck Rjl lg c.
Proof.
  intros lg fs c H.
  assert (Hinv : forall x, pre_bit (io_stdin x) = false -> forall a b, Reach Rjl a b ->
            (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
            (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat).
  { intros x Hb a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    - destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    - destruct Hp as [Hp|[Hp _]]; lia. }
  destruct (Hinv (pass_io Wtoy d1 fs) eq_refl _ _ H (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [_ Hp].
  unfold dstuck, Rjl. cbn. intros [H4 _]. rewrite H4 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
Qed.

(* on the first pass (no file), no configuration a pdfTeX_L run reaches is dstuck *)
Lemma dsjl_first_clean : forall lg c,
  LReach Lsplit Rjl lg (start Rjl (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))) c -> ~ dstuck Rjl lg c.
Proof.
  intros lg c Hl. pose proof (rjl_lreach_cr lg _ c Hl) as [Hio _].
  unfold dstuck, Rjl. cbn. intros [_ Hf]. apply Hf. rewrite Hio. reflexivity.
Qed.

(* pdfTeX's own first pass of d1, from no file, compiles and writes the aux file *)
Lemma dsjl_pass1 : Pass Ergl Oh Wtoy d1 (io_fs (w_doc_io Wtoy d1)) (PO 0 true None [aux1]).
Proof.
  exists 3%nat, 0, (hst 0 true [aux1] (pass_io Wtoy d1 [])). split; reflexivity.
Qed.

Lemma dsjl_runs : forall lg, LRunsAs Oh Wtoy Lsplit Rjl lg d1 RConfirm [aux1].
Proof.
  intros lg. exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|].
  exact (pass_lpass Ergl Oh Wtoy Lsplit Rjl lg rjl_ai7 d1 _ _ dsjl_pass1).
Qed.

Lemma dsjl_at_call : forall lg, dstuck Rjl lg (mkSC 4 true 1 17 (pass_io Wtoy d1 [aux1])).
Proof. intros lg. split; [reflexivity|discriminate]. Qed.


(* the jump at the first call to the return with the bit set reaches the second call, on every pass *)
Lemma dsjl_jump_reach : forall lg fs,
  LReach Lsplit Rjl lg (start Rjl (pass_io Wtoy d1 fs)) (mkSC 4 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros lg fs. destruct (rjl_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split; [cbn; discriminate|apply (rjl_doutD_ret lg 1 17 _ true)]|].
  apply rt_step. left. reflexivity.
Qed.

(* THE SENTINEL *)
Theorem dsjl_no_pass : forall lg Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Ergl Oh Wtoy Lsplit Rjl lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d1 Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Ergl Oh Wtoy Lsplit Rjl lg Inv same_obs K d1 Ha HT Ho _ _ (dsjl_runs lg)) as Hk.
  exact (proj2 (Ht _ Hk _ (dsjl_jump_reach lg _)) (dsjl_at_call lg)).
Qed.

(* THE WEAKENING wunion's witness: every conjunct of the PASS on [d1], LTwinsHalt's halting clause on
   every pass (its dstuck clause on the first pass is dsjl_first_clean, on pdfTeX's own path
   dsjl_own_clean) *)
Theorem dsjl_weak : forall lg,
  ObsAdmissible Wtoy Lsplit Rjl lg (LReached Wtoy Lsplit Rjl lg) (clos_refl_sym_trans SC (twinD Lsplit Rjl lg)) /\
  Treatment Ergl Oh Wtoy Lsplit Rjl lg (LReached Wtoy Lsplit Rjl lg) (clos_refl_sym_trans SC (twinD Lsplit Rjl lg)) Kjl /\
  ai0c_no_contradiction_stmt Lsplit Rjl Kjl [] /\
  ReachesBody Wtoy Lsplit Rjl Kjl d1 /\
  (forall fs, KPass Lsplit Rjl Kjl d1 fs ->
     forall c, LReach Lsplit Rjl lg (start Rjl (pass_io Wtoy d1 fs)) c -> Halts Rjl c) /\
  is_outside (decide_doc Lsplit Rjl Kjl d1) = false.
Proof.
  intros lg. split; [exact (rjl_admissible lg)|].
  split; [exact (kjl_treatment lg)|]. split; [intros w []|].
  split; [exact dsjl_reaches_body|]. split.
  - intros fs _ c Hl. exact (rjl_cr_halts _ c (rjl_lreach_cr lg _ c Hl)).
  - rewrite kjl_decides. reflexivity.
Qed.

(* ---------------------------------------------------------------- §R (d): two jumps *)

(* §R (d) (version 19, part 2; review 18, R18C-6 = C R18D-1 LOW; brief §3.1): A dstuck CALL REACHED ONLY
   AFTER TWO doutD JUMPS. (b)'s and (c)'s calls are reached after one jump, so LTwinsHalt's dstuck
   conjunct asked only of the configurations pdfTeX's own steps reach with at most one doutD jump
   between them (review 18's wjump1) keeps (a), (b) and (c) true. R2j, its own steps (r2_step) and dout
   (r2_dout), pdfTeX's own run's outcome Erg2's: pc 2 a first decision call, pc 3 its return, which
   halts compiling with the bit clear and steps to pc 4 with it set; pc 4 a second call, whose own
   decision clears the bit, pc 5 its return, likewise; pc 6 a third call, where no decision but
   pdfTeX's own has an outcome and dstuck holds. K2j, Kj's kernel with one call and return more, is a
   treatment that decides d1 READY (k2j_treatment, k2j_decides). On d1 ("Y": pdfTeX's own decision
   at the first call clears the bit) pc 6 is reached by the jumps at both calls to the returns with
   the bit set (dsj2_jump_reach), on every pass, and never by pdfTeX's own steps with at most one
   jump (dsj2_one_jump_clean). No PASS lists d1 under R2j (dsj2_no_pass, proved from LTwinsHalt and
   kpass_of_lruns directly). WEAKENING wjump1: K2j meets every other conjunct of the PASS on [d1]
   (dsj2_weak), and the planted conjunct by dsj2_one_jump_clean, so dsj2_no_pass's statement is
   false [M: ~/.cache/lp-ai0c/v19/coq/probes/Jump1Probe19.v]. A conjunct asked after at most n jumps
   for a fixed n > 1 is not refused by a sentinel here: n + 1 calls in a row would be [I]. *)

(* the two calls' toy: pc 2 a first decision call (pdfTeX's own decision sets the bit to the
   document's preamble bit, pre_bit: clear on d1), pc 3 its return, which halts compiling with the
   bit clear and steps to pc 4 with it set; pc 4 a second decision call (pdfTeX's own decision clears
   the bit), pc 5 its return, likewise; pc 6 a third decision call, where no decision but pdfTeX's own
   has an outcome and dstuck holds *)
Definition r2_step (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 false (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | 3%nat => if sc_bit c then SNext (mkSC 4 true (sc_line c) (sc_col c) (sc_io c))
             else SHalted 0 (hst 0 true (io_fs (sc_io c)) (sc_io c))
  | 4%nat => SNext (mkSC 5 false (sc_line c) (sc_col c) (sc_io c))
  | 5%nat => if sc_bit c then SNext (mkSC 6 true (sc_line c) (sc_col c) (sc_io c))
             else SHalted 0 (hst 0 true (io_fs (sc_io c)) (sc_io c))
  | _ => SHalted 0 (hst 0 true (io_fs (sc_io c)) (sc_io c))
  end.

(* dout: at the first and the second call, a return at the next pc with the call's position and io
   and either bit; no halt; no outcome at the third call *)
Definition r2_dout (_ : Legality) (c : SC) (o : DOut SC) : Prop :=
  (sc_pc c = 2%nat \/ sc_pc c = 4%nat) /\
  match o with
  | DRet c' => sc_pc c' = S (sc_pc c) /\ sc_line c' = sc_line c /\ sc_col c' = sc_col c /\
               sc_io c' = sc_io c
  | DHalt _ _ => False
  end.

Definition R2j : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) r2_step
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat | 5%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat | 4%nat | 6%nat => Some DLine | _ => None end)
        r2_dout
        (fun _ c => sc_pc c = 6%nat).

(* pdfTeX's own run of R2j ends as Erg2's job does: compiling, the files unchanged *)
Lemma r2j_halts_from_start : forall x,
  HaltsBefore R2j (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rg2_cont rg2_pout x)) (snd (ct_fin rg_own rg_hout rg2_cont rg2_pout x)).
Proof.
  intros x. do 3 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rg2_cont, rg2_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - apply hb_now; [exact I|cbn; rewrite E; reflexivity].
Qed.

Lemma r2j_ai7 : ai7_agrees_stmt Erg2 R2j.
Proof.
  unfold Erg2. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rg2_cont rg2_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rg2_cont rg2_pout) in Hj. injection Hj as <- <-.
        exact (r2j_halts_from_start x).
    + intros H.
      destruct (halts_functional R2j _ _ _ _ _ _ _ _ _ H (r2j_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rg2_cont rg2_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rg2_cont rg2_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rg2_cont rg2_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (r2j_halts_from_start x) _ _ H).
Qed.

Lemma r2j_height : forall c c1, step R2j c = SNext c1 -> HeightStep Lsplit R2j c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma r2j_lev : lev_coherent_stmt Lsplit R2j.
Proof. intros x c c1 _ Hs. exact (r2j_height c c1 Hs). Qed.

Lemma r2j_hist : forall c, hist_ok Lsplit R2j c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma r2j_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit R2j lg (LReached Wtoy Lsplit R2j lg) (clos_refl_sym_trans SC (twinD Lsplit R2j lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (r2j_height c c1 Hs). Qed.

Lemma r2j_start_not_body : forall d x, ~ BodyStart Lsplit R2j d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma r2j_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step R2j (start R2j (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit R2j d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma r2j_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until R2j (BodyStart Lsplit R2j d) (fun _ => True) (start R2j (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (r2j_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma r2j_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until R2j (BodyStart Lsplit R2j d) (fun _ => True) (start R2j (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (r2j_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma r2j_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until R2j (BodyStart Lsplit R2j cfg) (fun _ => True) (start R2j (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until R2j (BodyStart Lsplit R2j cfg) (fun y => ~ BodyStart Lsplit R2j d y) (start R2j (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (r2j_body_first d fs c bl bc E H) as ->.
  destruct (r2j_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply r2j_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma r2j_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until R2j (BodyStart Lsplit R2j cfg) (fun _ => True) (start R2j (pass_io Wtoy d fs)) c ->
  Until R2j (BodyStart Lsplit R2j cfg) (fun y => ~ DecCall R2j y) (start R2j (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (r2j_body_first d fs c bl bc E H) as ->.
  destruct (r2j_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of R2j: at the first or the second call, a return at the next pc with the call's
   position and io; the third call has none *)
Lemma r2j_doutD : forall lg c o, doutD Lsplit R2j lg c o ->
  (sc_pc c = 2%nat \/ sc_pc c = 4%nat) /\
  match o with
  | DRet c' => c' = mkSC (S (sc_pc c)) (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4). subst. reflexivity.
Qed.

Lemma r2j_doutD_ret : forall lg pc l co x b, (pc = 2%nat \/ pc = 4%nat) ->
  doutD Lsplit R2j lg (mkSC pc false l co x) (DRet (mkSC (S pc) b l co x)).
Proof.
  intros lg pc l co x b Hpc. split; [unfold r2_dout; cbn; split; [exact Hpc|repeat split]|].
  exists DLine. destruct Hpc as [->| ->]; (split; [reflexivity|]);
    (split; [reflexivity|]); unfold KeepsCall; cbn;
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [split; intros _; apply r2j_hist|]); split; reflexivity.
Qed.

(* what a pdfTeX_L run of R2j from a pass's start reaches: its io; past the start, a pc up to 6 and
   the body start's position *)
Definition CR2 (x : io) (c : SC) : Prop :=
  sc_io c = x /\
  match sc_pc c with
  | O => c = mkSC 0 false 0 0 x
  | _ => (sc_pc c <= 6)%nat /\ sc_line c = fst (pos_of (io_stdin x)) /\
         sc_col c = snd (pos_of (io_stdin x))
  end.

Lemma r2j_cr_step : forall x c c', CR2 x c -> step R2j c = SNext c' -> CR2 x c'.
Proof.
  intros x [[|[|[|[|[|[|[|pc]]]]]]] b l co y] c' [Hio H] Hs; cbn in Hio, H, Hs; subst y.
  - injection H as _ -> ->. injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). destruct b; [|discriminate]. injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). destruct b; [|discriminate]. injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - discriminate.
  - destruct H as [H _]. lia.
Qed.

Lemma r2j_cr_jump : forall lg x c c', CR2 x c -> doutD Lsplit R2j lg c (DRet c') -> CR2 x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (r2j_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. simpl in Hpc, Hio, Hc'. subst y.
  rewrite Hc'. destruct Hpc as [->| ->]; simpl in H; destruct H as (_ & Hl & Hco);
    unfold CR2; simpl; repeat split; try lia; assumption.
Qed.

Lemma r2j_cr_lreach : forall lg x c c', LReach Lsplit R2j lg c c' -> CR2 x c -> CR2 x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (r2j_cr_step x a b Hc Hs).
  - exact (r2j_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma r2j_lreach_cr : forall lg x c, LReach Lsplit R2j lg (start R2j x) c -> CR2 x c.
Proof. intros lg x c H. apply (r2j_cr_lreach lg x _ _ H). split; reflexivity. Qed.

(* every configuration a pdfTeX_L run of R2j reaches halts *)
Lemma r2j_cr_halts : forall x c, CR2 x c -> Halts R2j c.
Proof.
  intros x c Hc.
  assert (H6 : forall b l co y, Halts R2j (mkSC 6 b l co y)).
  { intros b l co y. exists 0, (hst 0 true (io_fs y) y). apply hb_now; [exact I|reflexivity]. }
  assert (H5 : forall b l co y, Halts R2j (mkSC 5 b l co y)).
  { intros b l co y. destruct b.
    - destruct (H6 true l co y) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true (io_fs y) y). apply hb_now; [exact I|reflexivity]. }
  assert (H4 : forall b l co y, Halts R2j (mkSC 4 b l co y)).
  { intros b l co y. destruct (H5 false l co y) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H3 : forall b l co y, Halts R2j (mkSC 3 b l co y)).
  { intros b l co y. destruct b.
    - destruct (H4 true l co y) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true (io_fs y) y). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall b l co y, Halts R2j (mkSC 2 b l co y)).
  { intros b l co y. destruct (H3 (pre_bit (io_stdin y)) l co y) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall b l co y, Halts R2j (mkSC 1 b l co y)).
  { intros b l co y. destruct (H2 false l co y) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|[|[|pc]]]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 false (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))) x)
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - apply H1.
  - apply H2.
  - apply H3.
  - apply H4.
  - apply H5.
  - apply H6.
  - destruct H as [H _]. lia.
Qed.

(* a twinD pair of R2j is two returns of one call with the same pc, position and io *)
Lemma r2j_twin_pos : forall lg c c', twinD Lsplit R2j lg c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] _].
  assert (Hr : forall y, COut Lsplit R2j lg c0 (DRet y) ->
            sc_pc y = S (sc_pc c0) /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|[|[|pc]]]]]]] b l co x]; cbn in Hk0; try discriminate;
        inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs;
        try discriminate; injection Hs as <-; cbn; auto;
        exfalso; apply Hnp; injection Hk0 as <-; reflexivity.
    - destruct (r2j_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma r2j_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit R2j lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - exact (r2j_twin_pos lg x y Ht).
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma r2j_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_pc c <> 5%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit R2j lg (LReached Wtoy Lsplit R2j lg) (clos_refl_sym_trans SC (twinD Lsplit R2j lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (r2j_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn3 Hn5.
  destruct (rst_twinD_dec Lsplit R2j lg c c' Hs) as [<-|[[k Hk] _]]; [reflexivity|].
  exfalso. destruct c as [[|[|[|[|[|[|pc]]]]]] b l co x]; cbn in Hk; try discriminate;
    [apply Hn3|apply Hn5]; reflexivity.
Qed.

(* Kj's kernel over R2j, one call and one return more: Post to the first call; at it, Post to its
   return, whose γ holds both returns (it reads no bit); at that return a branching case, the
   compiling halt (the bit clear) or a continuation to the second call (the bit set); the same for
   the second call and its return; at the third call the compiling halt *)
Definition K2j : Kernel Lsplit R2j :=
  mkKernel Lsplit R2j nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Post 5%nat (fun _ => []))]);
     (mkKey 5%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 6%nat (fun _ => [])])]);
     (mkKey 6%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 20%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit R2j d c)
    (fun d => mkInst (e_rev Erg2) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma k2j_decides : decide_doc Lsplit R2j K2j d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma k2j_obligations : Obligations Erg2 Oh Wtoy Lsplit R2j K2j.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact r2j_ai7.
  - exact r2j_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[Heq|[Heq|[]]]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply r2j_hist|split]].
      * apply until_one; [split; [apply r2j_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply r2j_hist|split]].
      * apply until_one; [split; [apply r2j_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply r2j_hist|split]].
        -- apply until_one; [split; [apply r2j_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true (io_fs x) x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + intros _ _. exists (mkSC 5 false l co x). split; [|split; [apply r2j_hist|split]].
      * apply until_one; [split; [apply r2j_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 6%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 6 true l co x). split; [|split; [apply r2j_hist|split]].
        -- apply until_one; [split; [apply r2j_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true (io_fs x) x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (r2j_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply r2j_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k2j_design : DesignRequirements Wtoy Lsplit R2j K2j.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma k2j_calls : forall lg, CallsCovered Oh Lsplit R2j lg (LReached Wtoy Lsplit R2j lg) K2j.
Proof.
  intros lg B ph c u cs r o _ Hpc [k Hk] Hcut Hlk Hsel Hd.
  destruct (r2j_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph.
  cbn in Hcut. injection Hcut as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  destruct Hc2 as [->| ->]; cbn in Hlk; injection Hlk as <-; cbn in Hsel; injection Hsel as <-.
  - exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|]. rewrite Ho. reflexivity.
  - exists (BPost 5%nat (fun _ => [])). split; [left; reflexivity|]. rewrite Ho. reflexivity.
Qed.

Theorem k2j_treatment : forall lg,
  Treatment Erg2 Oh Wtoy Lsplit R2j lg (LReached Wtoy Lsplit R2j lg) (clos_refl_sym_trans SC (twinD Lsplit R2j lg)) K2j.
Proof.
  intros lg. split; [exact k2j_obligations|]. split; [exact k2j_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (r2j_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply r2j_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply r2j_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply r2j_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (r2j_kparse_after d cfg B fs c Hp H)|].
  exact (k2j_calls lg).
Qed.

(* on d1, pdfTeX's own steps, then at most one doutD jump, then pdfTeX's own steps again, never
   reach the third call, on any pass: pdfTeX's own decision at the first call clears the bit, so
   its return halts; a jump there to the return with the bit set reaches the second call, whose
   own decision clears it again, and its return halts; the second call is not reached without a
   jump *)
Lemma dsj2_one_jump_clean : forall lg fs c1 c2 c,
  Reach R2j (start R2j (pass_io Wtoy d1 fs)) c1 ->
  (c2 = c1 \/ (dcall R2j c1 <> None /\ doutD Lsplit R2j lg c1 (DRet c2))) ->
  Reach R2j c2 c -> ~ dstuck R2j lg c.
Proof.
  intros lg fs c1 c2 c H1 Hj H2.
  (* before any jump: pc up to 2, or the first return with the bit clear *)
  assert (I0 : forall x, pre_bit (io_stdin x) = false -> forall a b, Reach R2j a b ->
            (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
            (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat).
  { intros x Hb a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; simpl in Hy, Hp, Hs; subst y.
    - injection Hs as <-. simpl. split; [reflexivity|left; lia].
    - injection Hs as <-. simpl. split; [reflexivity|left; lia].
    - injection Hs as <-. simpl. rewrite Hb. split; [reflexivity|right; split; reflexivity].
    - destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    - destruct Hp as [Hp|[Hp _]]; lia. }
  (* after one jump: the first return, the second call, or its return with the bit clear *)
  assert (I1 : forall a b, Reach R2j a b ->
            (sc_pc a = 3 \/ sc_pc a = 4 \/ (sc_pc a = 5 /\ sc_bit a = false))%nat ->
            (sc_pc b = 3 \/ sc_pc b = 4 \/ (sc_pc b = 5 /\ sc_bit b = false))%nat).
  { intros a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|[|[|pc]]]]]] bit l co y]; simpl in Ha, Hs;
      try (destruct Ha as [Ha|[Ha|[Ha _]]]; discriminate Ha).
    - destruct bit; [|discriminate Hs]. injection Hs as <-. simpl. right; left; reflexivity.
    - injection Hs as <-. simpl. right; right; split; reflexivity.
    - destruct Ha as [Ha|[Ha|[_ ->]]]; [discriminate Ha|discriminate Ha|discriminate Hs]. }
  destruct (I0 (pass_io Wtoy d1 fs) eq_refl _ _ H1 (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [Hx1 Hp1].
  unfold dstuck, R2j. simpl. intros H6.
  destruct Hj as [->|[_ Hd]].
  - destruct (I0 (pass_io Wtoy d1 fs) eq_refl _ _ H2 (conj Hx1 Hp1)) as [_ Hp]. rewrite H6 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
  - destruct (r2j_doutD lg c1 (DRet c2) Hd) as [Hc1 Hc2].
    assert (E : sc_pc c1 = 2%nat) by (destruct Hp1 as [Hp1|[Hp1 _]]; destruct Hc1; lia).
    assert (Hp2 : sc_pc c2 = 3%nat) by (rewrite Hc2; simpl; rewrite E; reflexivity).
    destruct (I1 _ _ H2 (or_introl Hp2)) as [Hp|[Hp|[Hp _]]]; rewrite H6 in Hp; discriminate Hp.
Qed.

(* the jumps at the first call and at the second, each to the return with the bit set, reach the third
   call, on every pass *)
Lemma dsj2_jump_reach : forall lg fs,
  LReach Lsplit R2j lg (start R2j (pass_io Wtoy d1 fs)) (mkSC 6 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros lg fs. destruct (r2j_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split;
                    [cbn; discriminate|apply (r2j_doutD_ret lg 2 1 17 _ true); left; reflexivity]|].
  eapply rt_trans; [apply rt_step; left; reflexivity|].
  eapply rt_trans; [apply rt_step; right; split;
                    [cbn; discriminate|apply (r2j_doutD_ret lg 4 1 17 _ true); right; reflexivity]|].
  apply rt_step. left. reflexivity.
Qed.

Lemma dsj2_at_call : forall lg x, dstuck R2j lg (mkSC 6 true 1 17 x).
Proof. intros lg x. reflexivity. Qed.

(* THE SENTINEL *)
Theorem dsj2_no_pass : forall lg Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Erg2 Oh Wtoy Lsplit R2j lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d1 Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Erg2 Oh Wtoy Lsplit R2j lg Inv same_obs K d1 Ha HT Ho (RLoop 0) _
                (llp_first _ _ _ _ _ _)) as Hk.
  exact (proj2 (Ht _ Hk _ (dsj2_jump_reach lg _)) (dsj2_at_call lg _)).
Qed.

Lemma dsj2_reaches_body : ReachesBody Wtoy Lsplit R2j K2j d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (r2j_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (r2j_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (r2j_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (r2j_c1_body_start d1 fs 1 17 pos_d1)).
Qed.

(* THE WEAKENING wjump1's witness: every conjunct of the PASS on [d1], LTwinsHalt's halting clause on
   every pass (its dstuck clause after at most one jump is dsj2_one_jump_clean) *)
Theorem dsj2_weak : forall lg,
  ObsAdmissible Wtoy Lsplit R2j lg (LReached Wtoy Lsplit R2j lg) (clos_refl_sym_trans SC (twinD Lsplit R2j lg)) /\
  Treatment Erg2 Oh Wtoy Lsplit R2j lg (LReached Wtoy Lsplit R2j lg) (clos_refl_sym_trans SC (twinD Lsplit R2j lg)) K2j /\
  ai0c_no_contradiction_stmt Lsplit R2j K2j [] /\
  ReachesBody Wtoy Lsplit R2j K2j d1 /\
  (forall fs, KPass Lsplit R2j K2j d1 fs ->
     forall c, LReach Lsplit R2j lg (start R2j (pass_io Wtoy d1 fs)) c -> Halts R2j c) /\
  is_outside (decide_doc Lsplit R2j K2j d1) = false.
Proof.
  intros lg. split; [exact (r2j_admissible lg)|].
  split; [exact (k2j_treatment lg)|]. split; [intros w []|].
  split; [exact dsj2_reaches_body|]. split.
  - intros fs _ c Hl. exact (r2j_cr_halts _ c (r2j_lreach_cr lg _ c Hl)).
  - rewrite k2j_decides. reflexivity.
Qed.
(* ---------------------------------------------------------------- §R (e): a later pass, two jumps, LegalAll *)

(* §R (e) (version 19, part 3; the design check of part 2, C R19D-2 LOW and C R19D-3 LOW): A dstuck CALL
   REACHED ONLY ON A LATER PASS, ONLY AFTER TWO doutD JUMPS AND ONLY AT LegalAll. (b) and (d) have their
   call on the first pass and (c) after one jump, so LTwinsHalt's dstuck conjunct asked where the pass is
   the first OR after at most one jump (the check's wfj1, the union of dst1 and wjump1, which holds wunion)
   kept every §Q/§R sentinel true and met only no_pass_of_dstuck among the theorems it makes false; and
   every toy's dstuck ignored the legality, so the conjunct read at LegalChosen whatever lg (the check's
   wleg, a weakening at LegalAll) kept all of Sentinels.v true, proofs included. R2jla: (d)'s R2j whose
   returns and halts WRITE the aux file (r2la_step's halts and (c)'s rgl_cont, rgl_pout: the files [aux1]),
   its outcome Ergl's, and whose dstuck holds at the third call (pc 6) only at LegalAll and only on a pass
   whose files are not empty (at LegalChosen none, dsj2la_no_chosen, so ChosenSub holds: r2jla_chosen_sub).
   K2jla, (d)'s K2j over R2jla, is a treatment that decides d1 READY (k2jla_treatment, k2jla_decides). On d1
   pc 6 is reached by the jumps at both calls (dsj2la_jump_reach), never by pdfTeX's own steps with at most
   one jump (dsj2la_one_jump_clean), and is dstuck only on a pass after the first (dsj2la_first_clean); the
   confirming pass starts from [aux1] (dsj2la_runs). No PASS lists d1 under R2jla at LegalAll
   (dsj2la_no_pass, proved from LTwinsHalt and kpass_of_lruns directly). WEAKENINGS wfj1 and wleg: K2jla
   meets every other conjunct of the PASS on [d1] (dsj2la_weak), and wfj1's planted conjunct by
   dsj2la_first_clean and dsj2la_one_jump_clean, wleg's by dsj2la_no_chosen, so dsj2la_no_pass's statement
   is false under each [M: ~/.cache/lp-ai0c/v19/audit/coqplants/probes/Wfj1Probe.v, WlegProbe.v]. The text is
   the check's R2jl (~/.cache/lp-ai0c/v19/dcheck/coq/r2jl/R2jl_body.v, which compiled against part 2's tree), with the
   legality conjunct, the two patterns it moves, dsj2la_at_call at LegalAll, dsj2la_no_chosen,
   r2jla_chosen_sub and the sentinel at LegalAll this part's. A conjunct asked after at most n jumps for a
   fixed n > 1 (n + 1 calls in a row) is still refused only at no_pass_of_dstuck [I]. *)
(* the two calls' toy: pc 2 a first decision call (pdfTeX's own decision sets the bit to the
   document's preamble bit, pre_bit: clear on d1), pc 3 its return, which halts compiling with the
   bit clear and steps to pc 4 with it set; pc 4 a second decision call (pdfTeX's own decision clears
   the bit), pc 5 its return, likewise; pc 6 a third decision call, where no decision but pdfTeX's own
   has an outcome and dstuck holds *)
Definition r2la_step (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 false (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 (pre_bit (io_stdin (sc_io c))) (sc_line c) (sc_col c) (sc_io c))
  | 3%nat => if sc_bit c then SNext (mkSC 4 true (sc_line c) (sc_col c) (sc_io c))
             else SHalted 0 (hst 0 true [aux1] (sc_io c))
  | 4%nat => SNext (mkSC 5 false (sc_line c) (sc_col c) (sc_io c))
  | 5%nat => if sc_bit c then SNext (mkSC 6 true (sc_line c) (sc_col c) (sc_io c))
             else SHalted 0 (hst 0 true [aux1] (sc_io c))
  | _ => SHalted 0 (hst 0 true [aux1] (sc_io c))
  end.


Definition R2jla : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) r2la_step
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat | 5%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat | 4%nat | 6%nat => Some DLine | _ => None end)
        r2_dout
        (fun lg c => lg = LegalAll /\ sc_pc c = 6%nat /\ io_fs (sc_io c) <> []).

(* pdfTeX's own run of R2jla ends as Ergl's job does: compiling, the files unchanged *)
Lemma r2jla_halts_from_start : forall x,
  HaltsBefore R2jla (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rgl_cont rgl_pout x)) (snd (ct_fin rg_own rg_hout rgl_cont rgl_pout x)).
Proof.
  intros x. do 3 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rgl_cont, rgl_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - apply hb_now; [exact I|cbn; rewrite E; reflexivity].
Qed.

Lemma r2jla_ai7 : ai7_agrees_stmt Ergl R2jla.
Proof.
  unfold Ergl. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- <-.
        exact (r2jla_halts_from_start x).
    + intros H.
      destruct (halts_functional R2jla _ _ _ _ _ _ _ _ _ H (r2jla_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rgl_cont rgl_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (r2jla_halts_from_start x) _ _ H).
Qed.

Lemma r2jla_height : forall c c1, step R2jla c = SNext c1 -> HeightStep Lsplit R2jla c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma r2jla_lev : lev_coherent_stmt Lsplit R2jla.
Proof. intros x c c1 _ Hs. exact (r2jla_height c c1 Hs). Qed.

Lemma r2jla_hist : forall c, hist_ok Lsplit R2jla c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma r2jla_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit R2jla lg (LReached Wtoy Lsplit R2jla lg) (clos_refl_sym_trans SC (twinD Lsplit R2jla lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (r2jla_height c c1 Hs). Qed.

Lemma r2jla_start_not_body : forall d x, ~ BodyStart Lsplit R2jla d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma r2jla_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step R2jla (start R2jla (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit R2jla d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma r2jla_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until R2jla (BodyStart Lsplit R2jla d) (fun _ => True) (start R2jla (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (r2jla_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma r2jla_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until R2jla (BodyStart Lsplit R2jla d) (fun _ => True) (start R2jla (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (r2jla_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma r2jla_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until R2jla (BodyStart Lsplit R2jla cfg) (fun _ => True) (start R2jla (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until R2jla (BodyStart Lsplit R2jla cfg) (fun y => ~ BodyStart Lsplit R2jla d y) (start R2jla (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (r2jla_body_first d fs c bl bc E H) as ->.
  destruct (r2jla_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply r2jla_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma r2jla_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until R2jla (BodyStart Lsplit R2jla cfg) (fun _ => True) (start R2jla (pass_io Wtoy d fs)) c ->
  Until R2jla (BodyStart Lsplit R2jla cfg) (fun y => ~ DecCall R2jla y) (start R2jla (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (r2jla_body_first d fs c bl bc E H) as ->.
  destruct (r2jla_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of R2jla: at the first or the second call, a return at the next pc with the call's
   position and io; the third call has none *)
Lemma r2jla_doutD : forall lg c o, doutD Lsplit R2jla lg c o ->
  (sc_pc c = 2%nat \/ sc_pc c = 4%nat) /\
  match o with
  | DRet c' => c' = mkSC (S (sc_pc c)) (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4). subst. reflexivity.
Qed.

Lemma r2jla_doutD_ret : forall lg pc l co x b, (pc = 2%nat \/ pc = 4%nat) ->
  doutD Lsplit R2jla lg (mkSC pc false l co x) (DRet (mkSC (S pc) b l co x)).
Proof.
  intros lg pc l co x b Hpc. split; [unfold r2_dout; cbn; split; [exact Hpc|repeat split]|].
  exists DLine. destruct Hpc as [->| ->]; (split; [reflexivity|]);
    (split; [reflexivity|]); unfold KeepsCall; cbn;
    (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
    (split; [split; intros _; apply r2jla_hist|]); split; reflexivity.
Qed.

(* what a pdfTeX_L run of R2jla from a pass's start reaches: its io; past the start, a pc up to 6 and
   the body start's position *)
Definition CR2la (x : io) (c : SC) : Prop :=
  sc_io c = x /\
  match sc_pc c with
  | O => c = mkSC 0 false 0 0 x
  | _ => (sc_pc c <= 6)%nat /\ sc_line c = fst (pos_of (io_stdin x)) /\
         sc_col c = snd (pos_of (io_stdin x))
  end.

Lemma r2jla_cr_step : forall x c c', CR2la x c -> step R2jla c = SNext c' -> CR2la x c'.
Proof.
  intros x [[|[|[|[|[|[|[|pc]]]]]]] b l co y] c' [Hio H] Hs; cbn in Hio, H, Hs; subst y.
  - injection H as _ -> ->. injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). destruct b; [|discriminate]. injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - destruct H as (_ & -> & ->). destruct b; [|discriminate]. injection Hs as <-. cbn. repeat split; try reflexivity; simpl; lia.
  - discriminate.
  - destruct H as [H _]. lia.
Qed.

Lemma r2jla_cr_jump : forall lg x c c', CR2la x c -> doutD Lsplit R2jla lg c (DRet c') -> CR2la x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (r2jla_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. simpl in Hpc, Hio, Hc'. subst y.
  rewrite Hc'. destruct Hpc as [->| ->]; simpl in H; destruct H as (_ & Hl & Hco);
    unfold CR2la; simpl; repeat split; try lia; assumption.
Qed.

Lemma r2jla_cr_lreach : forall lg x c c', LReach Lsplit R2jla lg c c' -> CR2la x c -> CR2la x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (r2jla_cr_step x a b Hc Hs).
  - exact (r2jla_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma r2jla_lreach_cr : forall lg x c, LReach Lsplit R2jla lg (start R2jla x) c -> CR2la x c.
Proof. intros lg x c H. apply (r2jla_cr_lreach lg x _ _ H). split; reflexivity. Qed.

(* every configuration a pdfTeX_L run of R2jla reaches halts *)
Lemma r2jla_cr_halts : forall x c, CR2la x c -> Halts R2jla c.
Proof.
  intros x c Hc.
  assert (H6 : forall b l co y, Halts R2jla (mkSC 6 b l co y)).
  { intros b l co y. exists 0, (hst 0 true [aux1] y). apply hb_now; [exact I|reflexivity]. }
  assert (H5 : forall b l co y, Halts R2jla (mkSC 5 b l co y)).
  { intros b l co y. destruct b.
    - destruct (H6 true l co y) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true [aux1] y). apply hb_now; [exact I|reflexivity]. }
  assert (H4 : forall b l co y, Halts R2jla (mkSC 4 b l co y)).
  { intros b l co y. destruct (H5 false l co y) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H3 : forall b l co y, Halts R2jla (mkSC 3 b l co y)).
  { intros b l co y. destruct b.
    - destruct (H4 true l co y) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true [aux1] y). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall b l co y, Halts R2jla (mkSC 2 b l co y)).
  { intros b l co y. destruct (H3 (pre_bit (io_stdin y)) l co y) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall b l co y, Halts R2jla (mkSC 1 b l co y)).
  { intros b l co y. destruct (H2 false l co y) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|[|[|pc]]]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 false (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))) x)
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - apply H1.
  - apply H2.
  - apply H3.
  - apply H4.
  - apply H5.
  - apply H6.
  - destruct H as [H _]. lia.
Qed.

(* a twinD pair of R2jla is two returns of one call with the same pc, position and io *)
Lemma r2jla_twin_pos : forall lg c c', twinD Lsplit R2jla lg c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] _].
  assert (Hr : forall y, COut Lsplit R2jla lg c0 (DRet y) ->
            sc_pc y = S (sc_pc c0) /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|[|[|pc]]]]]]] b l co x]; cbn in Hk0; try discriminate;
        inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs;
        try discriminate; injection Hs as <-; cbn; auto;
        exfalso; apply Hnp; injection Hk0 as <-; reflexivity.
    - destruct (r2jla_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma r2jla_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit R2jla lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - exact (r2jla_twin_pos lg x y Ht).
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma r2jla_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_pc c <> 5%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit R2jla lg (LReached Wtoy Lsplit R2jla lg) (clos_refl_sym_trans SC (twinD Lsplit R2jla lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (r2jla_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn3 Hn5.
  destruct (rst_twinD_dec Lsplit R2jla lg c c' Hs) as [<-|[[k Hk] _]]; [reflexivity|].
  exfalso. destruct c as [[|[|[|[|[|[|pc]]]]]] b l co x]; cbn in Hk; try discriminate;
    [apply Hn3|apply Hn5]; reflexivity.
Qed.

(* Kj's kernel over R2jla, one call and one return more: Post to the first call; at it, Post to its
   return, whose γ holds both returns (it reads no bit); at that return a branching case, the
   compiling halt (the bit clear) or a continuation to the second call (the bit set); the same for
   the second call and its return; at the third call the compiling halt *)
Definition K2jla : Kernel Lsplit R2jla :=
  mkKernel Lsplit R2jla nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Post 5%nat (fun _ => []))]);
     (mkKey 5%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 6%nat (fun _ => [])])]);
     (mkKey 6%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 20%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit R2jla d c)
    (fun d => mkInst (e_rev Ergl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma k2jla_decides : decide_doc Lsplit R2jla K2jla d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma k2jla_obligations : Obligations Ergl Oh Wtoy Lsplit R2jla K2jla.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact r2jla_ai7.
  - exact r2jla_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[Heq|[Heq|[]]]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply r2jla_hist|split]].
      * apply until_one; [split; [apply r2jla_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply r2jla_hist|split]].
      * apply until_one; [split; [apply r2jla_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply r2jla_hist|split]].
        -- apply until_one; [split; [apply r2jla_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true [aux1] x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + intros _ _. exists (mkSC 5 false l co x). split; [|split; [apply r2jla_hist|split]].
      * apply until_one; [split; [apply r2jla_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 6%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 6 true l co x). split; [|split; [apply r2jla_hist|split]].
        -- apply until_one; [split; [apply r2jla_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists DLine. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true [aux1] x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (r2jla_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply r2jla_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma k2jla_design : DesignRequirements Wtoy Lsplit R2jla K2jla.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma k2jla_calls : forall lg, CallsCovered Oh Lsplit R2jla lg (LReached Wtoy Lsplit R2jla lg) K2jla.
Proof.
  intros lg B ph c u cs r o _ Hpc [k Hk] Hcut Hlk Hsel Hd.
  destruct (r2jla_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph.
  cbn in Hcut. injection Hcut as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  destruct Hc2 as [->| ->]; cbn in Hlk; injection Hlk as <-; cbn in Hsel; injection Hsel as <-.
  - exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|]. rewrite Ho. reflexivity.
  - exists (BPost 5%nat (fun _ => [])). split; [left; reflexivity|]. rewrite Ho. reflexivity.
Qed.

Theorem k2jla_treatment : forall lg,
  Treatment Ergl Oh Wtoy Lsplit R2jla lg (LReached Wtoy Lsplit R2jla lg) (clos_refl_sym_trans SC (twinD Lsplit R2jla lg)) K2jla.
Proof.
  intros lg. split; [exact k2jla_obligations|]. split; [exact k2jla_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (r2jla_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply r2jla_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply r2jla_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply r2jla_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (r2jla_kparse_after d cfg B fs c Hp H)|].
  exact (k2jla_calls lg).
Qed.

(* on d1, pdfTeX's own steps, then at most one doutD jump, then pdfTeX's own steps again, never
   reach the third call, on any pass: pdfTeX's own decision at the first call clears the bit, so
   its return halts; a jump there to the return with the bit set reaches the second call, whose
   own decision clears it again, and its return halts; the second call is not reached without a
   jump *)
Lemma dsj2la_one_jump_clean : forall lg fs c1 c2 c,
  Reach R2jla (start R2jla (pass_io Wtoy d1 fs)) c1 ->
  (c2 = c1 \/ (dcall R2jla c1 <> None /\ doutD Lsplit R2jla lg c1 (DRet c2))) ->
  Reach R2jla c2 c -> ~ dstuck R2jla lg c.
Proof.
  intros lg fs c1 c2 c H1 Hj H2.
  (* before any jump: pc up to 2, or the first return with the bit clear *)
  assert (I0 : forall x, pre_bit (io_stdin x) = false -> forall a b, Reach R2jla a b ->
            (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
            (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat).
  { intros x Hb a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; simpl in Hy, Hp, Hs; subst y.
    - injection Hs as <-. simpl. split; [reflexivity|left; lia].
    - injection Hs as <-. simpl. split; [reflexivity|left; lia].
    - injection Hs as <-. simpl. rewrite Hb. split; [reflexivity|right; split; reflexivity].
    - destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    - destruct Hp as [Hp|[Hp _]]; lia. }
  (* after one jump: the first return, the second call, or its return with the bit clear *)
  assert (I1 : forall a b, Reach R2jla a b ->
            (sc_pc a = 3 \/ sc_pc a = 4 \/ (sc_pc a = 5 /\ sc_bit a = false))%nat ->
            (sc_pc b = 3 \/ sc_pc b = 4 \/ (sc_pc b = 5 /\ sc_bit b = false))%nat).
  { intros a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|[|[|pc]]]]]] bit l co y]; simpl in Ha, Hs;
      try (destruct Ha as [Ha|[Ha|[Ha _]]]; discriminate Ha).
    - destruct bit; [|discriminate Hs]. injection Hs as <-. simpl. right; left; reflexivity.
    - injection Hs as <-. simpl. right; right; split; reflexivity.
    - destruct Ha as [Ha|[Ha|[_ ->]]]; [discriminate Ha|discriminate Ha|discriminate Hs]. }
  destruct (I0 (pass_io Wtoy d1 fs) eq_refl _ _ H1 (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [Hx1 Hp1].
  unfold dstuck, R2jla. simpl. intros [_ [H6 _]].
  destruct Hj as [->|[_ Hd]].
  - destruct (I0 (pass_io Wtoy d1 fs) eq_refl _ _ H2 (conj Hx1 Hp1)) as [_ Hp]. rewrite H6 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
  - destruct (r2jla_doutD lg c1 (DRet c2) Hd) as [Hc1 Hc2].
    assert (E : sc_pc c1 = 2%nat) by (destruct Hp1 as [Hp1|[Hp1 _]]; destruct Hc1; lia).
    assert (Hp2 : sc_pc c2 = 3%nat) by (rewrite Hc2; simpl; rewrite E; reflexivity).
    destruct (I1 _ _ H2 (or_introl Hp2)) as [Hp|[Hp|[Hp _]]]; rewrite H6 in Hp; discriminate Hp.
Qed.

(* the jumps at the first call and at the second, each to the return with the bit set, reach the third
   call, on every pass *)
Lemma dsj2la_jump_reach : forall lg fs,
  LReach Lsplit R2jla lg (start R2jla (pass_io Wtoy d1 fs)) (mkSC 6 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros lg fs. destruct (r2jla_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split;
                    [cbn; discriminate|apply (r2jla_doutD_ret lg 2 1 17 _ true); left; reflexivity]|].
  eapply rt_trans; [apply rt_step; left; reflexivity|].
  eapply rt_trans; [apply rt_step; right; split;
                    [cbn; discriminate|apply (r2jla_doutD_ret lg 4 1 17 _ true); right; reflexivity]|].
  apply rt_step. left. reflexivity.
Qed.

Lemma dsj2la_at_call : dstuck R2jla LegalAll (mkSC 6 true 1 17 (pass_io Wtoy d1 [aux1])).
Proof. split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

(* at LegalChosen no configuration is dstuck, so ChosenSub holds (dout ignores the legality) *)
Lemma dsj2la_no_chosen : forall c, ~ dstuck R2jla LegalChosen c.
Proof. intros c [H _]. discriminate H. Qed.

Lemma r2jla_chosen_sub : ChosenSub R2jla.
Proof. split; [intros c o H; exact H|intros c H; exfalso; exact (dsj2la_no_chosen c H)]. Qed.

(* on the first pass (no file), no configuration a pdfTeX_L run reaches is dstuck *)
Lemma dsj2la_first_clean : forall lg c,
  LReach Lsplit R2jla lg (start R2jla (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))) c -> ~ dstuck R2jla lg c.
Proof.
  intros lg c Hl. pose proof (r2jla_lreach_cr lg _ c Hl) as [Hio _].
  unfold dstuck, R2jla. cbn. intros [_ [_ Hf]]. apply Hf. rewrite Hio. reflexivity.
Qed.

(* pdfTeX's own first pass of d1 writes the aux file (Ergl's job, dsjl_pass1), so the confirming pass
   starts from it *)
Lemma dsj2la_runs : forall lg, LRunsAs Oh Wtoy Lsplit R2jla lg d1 RConfirm [aux1].
Proof.
  intros lg. exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|].
  exact (pass_lpass Ergl Oh Wtoy Lsplit R2jla lg r2jla_ai7 d1 _ _ dsjl_pass1).
Qed.

(* THE SENTINEL *)
Theorem dsj2la_no_pass : forall Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Ergl Oh Wtoy Lsplit R2jla LegalAll Inv same_obs battery members.
Proof.
  intros Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d1 Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Ergl Oh Wtoy Lsplit R2jla LegalAll Inv same_obs K d1 Ha HT Ho _ _ (dsj2la_runs LegalAll)) as Hk.
  exact (proj2 (Ht _ Hk _ (dsj2la_jump_reach LegalAll _)) dsj2la_at_call).
Qed.

Lemma dsj2la_reaches_body : ReachesBody Wtoy Lsplit R2jla K2jla d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (r2jla_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (r2jla_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (r2jla_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (r2jla_c1_body_start d1 fs 1 17 pos_d1)).
Qed.

(* THE WEAKENINGS' witness (wfj1, wleg; and wunion, wjump1, dst1, dstown): every conjunct of the PASS on [d1], LTwinsHalt's halting clause on
   every pass (its dstuck clause after at most one jump is dsj2la_one_jump_clean) *)
Theorem dsj2la_weak : forall lg,
  ObsAdmissible Wtoy Lsplit R2jla lg (LReached Wtoy Lsplit R2jla lg) (clos_refl_sym_trans SC (twinD Lsplit R2jla lg)) /\
  Treatment Ergl Oh Wtoy Lsplit R2jla lg (LReached Wtoy Lsplit R2jla lg) (clos_refl_sym_trans SC (twinD Lsplit R2jla lg)) K2jla /\
  ai0c_no_contradiction_stmt Lsplit R2jla K2jla [] /\
  ReachesBody Wtoy Lsplit R2jla K2jla d1 /\
  (forall fs, KPass Lsplit R2jla K2jla d1 fs ->
     forall c, LReach Lsplit R2jla lg (start R2jla (pass_io Wtoy d1 fs)) c -> Halts R2jla c) /\
  is_outside (decide_doc Lsplit R2jla K2jla d1) = false.
Proof.
  intros lg. split; [exact (r2jla_admissible lg)|].
  split; [exact (k2jla_treatment lg)|]. split; [intros w []|].
  split; [exact dsj2la_reaches_body|]. split.
  - intros fs _ c Hl. exact (r2jla_cr_halts _ c (r2jla_lreach_cr lg _ c Hl)).
  - rewrite k2jla_decides. reflexivity.
Qed.

(* ---------------------------------------------------------------- §R (f): a call of every decision kind *)

(* §R (f) (version 20, part 2; review 19, R19P-1 LOW; brief §4.2): A dstuck CALL OF EVERY DECISION KIND. Every
   earlier dstuck toy's call is a DLine call (§Q's Rrg2, §R (a)-(e)), so LTwinsHalt's dstuck conjunct asked only
   at calls that are not page-builder calls (review 19's wnoD2, ~/.cache/lp-ai0c/review19/passmeaning/probe/
   NoD2Probe.v), or not vsplit calls, made no sentinel false, though it drops the page builder's calls, where
   class (ii) of dstuck's comment (AI0c.v §3) has its count-scaled insertion split room (pdftex.web l.28368,
   w:=x_over_n(w,count(n))*1000). Rgk k: §Q's Rrg2 (the call family's steps with rg's and rg2's functions, its
   dout and its dstuck) whose decision call (pc 2) and return (pc 3) are of the kind k; Kgk k: Krg2 over it, a
   treatment that decides ds READY (kgk_treatment, kgk_decides); for every k : DKind. On ds (§Q) the first call
   is a call of kind k (dsk_kind), pdfTeX's own run reaches it (dsk_reach) and dstuck holds there (dsk_at_call:
   ct_dstuck, ds's byte 83), the only kind of configuration where it holds (dsk_only_call). No PASS lists ds
   under Rgk k, for every k, under every pair and at every legality (dsk_no_pass, proved from LTwinsHalt and
   kpass_of_lruns directly). WEAKENINGS, the conjunct asked only where dcall R c <> Some DPage (wnoD2), only where
   dcall R c <> Some DSplit (wnoD3), or at DLine calls only: Kgk DPage (Kgk DSplit) meets every other conjunct of
   the PASS on [ds], LTwinsHalt's halting clause included (dsk_weak), so dsk_no_pass's statement is then false at
   k = DPage (k = DSplit) [M: ~/.cache/lp-ai0c/v20/coq/plants/wnoD2, wnoD3, with their probes]. *)

Definition Rgk (k : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step rg_own rg_hout rg2_cont rg2_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 4%nat => Some true | _ => None end)
        (fun c => match sc_pc c with 3%nat => Some k | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some k | _ => None end)
        (ct_dout rg_ret rg_halt)
        (fun _ c => ct_dstuck c).

Section KindToy.
Variable k : DKind.

Lemma rk_halts_from_start : forall x,
  HaltsBefore (Rgk k) (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rg2_cont rg2_pout x)) (snd (ct_fin rg_own rg_hout rg2_cont rg2_pout x)).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rg2_cont, rg2_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
Qed.

Lemma rk_ai7 : ai7_agrees_stmt Erg2 (Rgk k).
Proof.
  unfold Erg2. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rg2_cont rg2_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rg2_cont rg2_pout) in Hj. injection Hj as <- <-.
        exact (rk_halts_from_start x).
    + intros H.
      destruct (halts_functional (Rgk k) _ _ _ _ _ _ _ _ _ H (rk_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rg2_cont rg2_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rg2_cont rg2_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rg2_cont rg2_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rg2_cont rg2_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (rk_halts_from_start x) _ _ H).
Qed.

Lemma rk_height : forall c c1, step (Rgk k) c = SNext c1 -> HeightStep Lsplit (Rgk k) c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma rk_lev : lev_coherent_stmt Lsplit (Rgk k).
Proof. intros x c c1 _ Hs. exact (rk_height c c1 Hs). Qed.

Lemma rk_hist : forall c, hist_ok Lsplit (Rgk k) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma rk_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit (Rgk k) lg (LReached Wtoy Lsplit (Rgk k) lg)
    (clos_refl_sym_trans SC (twinD Lsplit (Rgk k) lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (rk_height c c1 Hs). Qed.

Lemma rk_start_not_body : forall d x, ~ BodyStart Lsplit (Rgk k) d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma rk_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step (Rgk k) (start (Rgk k) (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit (Rgk k) d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma rk_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rgk k) (BodyStart Lsplit (Rgk k) d) (fun _ => True) (start (Rgk k) (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (rk_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma rk_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rgk k) (BodyStart Lsplit (Rgk k) d) (fun _ => True) (start (Rgk k) (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (rk_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma rk_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rgk k) (BodyStart Lsplit (Rgk k) cfg) (fun _ => True) (start (Rgk k) (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until (Rgk k) (BodyStart Lsplit (Rgk k) cfg) (fun y => ~ BodyStart Lsplit (Rgk k) d y)
        (start (Rgk k) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (rk_body_first d fs c bl bc E H) as ->.
  destruct (rk_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply rk_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma rk_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rgk k) (BodyStart Lsplit (Rgk k) cfg) (fun _ => True) (start (Rgk k) (pass_io Wtoy d fs)) c ->
  Until (Rgk k) (BodyStart Lsplit (Rgk k) cfg) (fun y => ~ DecCall (Rgk k) y)
        (start (Rgk k) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (rk_body_first d fs c bl bc E H) as ->.
  destruct (rk_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k' Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome: at the call (pc 2), a return at pc 3 with the call's position and io *)
Lemma rk_doutD : forall lg c o, doutD Lsplit (Rgk k) lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[Hpc Ho] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & _). subst. reflexivity.
Qed.

Lemma rk_doutD_ret : forall lg l co x b,
  doutD Lsplit (Rgk k) lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b. split; [unfold ct_dout; cbn; repeat split|]. exists k. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply rk_hist|]. split; reflexivity.
Qed.

Lemma rk_cr_jump : forall lg x c c', CR rg_own rg2_cont rg_ret x c -> doutD Lsplit (Rgk k) lg c (DRet c') ->
  CR rg_own rg2_cont rg_ret x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (rk_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact I|]. split; assumption.
Qed.

Lemma rk_cr_lreach : forall lg x c c', LReach Lsplit (Rgk k) lg c c' -> CR rg_own rg2_cont rg_ret x c ->
  CR rg_own rg2_cont rg_ret x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt x a b Hc Hs).
  - exact (rk_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma rk_lreach_cr : forall lg x c, LReach Lsplit (Rgk k) lg (start (Rgk k) x) c -> CR rg_own rg2_cont rg_ret x c.
Proof.
  intros lg x c H.
  exact (rk_cr_lreach lg x _ _ H (ct_cr_start rg_own rg_hout rg2_cont rg2_pout rg_ret rg_halt x)).
Qed.

Lemma rk_cr_halts : forall x c, CR rg_own rg2_cont rg_ret x c -> Halts (Rgk k) c.
Proof.
  intros x c Hc.
  assert (H4 : forall b l co, Halts (Rgk k) (mkSC 4 b l co x)).
  { intros b l co. exists 0, (hst 0 true (io_fs x) x). apply hb_now; [exact I|reflexivity]. }
  assert (H3 : forall b l co, Halts (Rgk k) (mkSC 3 b l co x)).
  { intros b l co. destruct b.
    - destruct (H4 true l co) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true (io_fs x) x). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall l co, Halts (Rgk k) (mkSC 2 false l co x)).
  { intros l co. destruct (H3 (pre_bit (io_stdin x)) l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall l co, Halts (Rgk k) (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - apply H3.
  - apply H4.
  - destruct H.
Qed.

Lemma rk_twin_pos : forall lg c c', twinD Lsplit (Rgk k) lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[k0 [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit (Rgk k) lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k1 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|pc]]] b l co x]; cbn in Hk0; try discriminate.
      inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
      + injection Hs as <-. cbn. auto.
      + injection Hs as <-. exfalso. apply Hnp. injection Hk0 as <-. reflexivity.
    - destruct (rk_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma rk_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit (Rgk k) lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (rk_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma rk_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit (Rgk k) lg (LReached Wtoy Lsplit (Rgk k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rgk k) lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (rk_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit (Rgk k) lg c c' Hs) as [<-|[[k0 Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

End KindToy.

(* Krg2's kernel over Rgk k *)
Definition Kgk (k : DKind) : Kernel Lsplit (Rgk k) :=
  mkKernel Lsplit (Rgk k) nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit (Rgk k) d c)
    (fun d => mkInst (e_rev Erg2) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kgk_decides : forall k, decide_doc Lsplit (Rgk k) (Kgk k) ds = KReady.
Proof. intros k. vm_compute. reflexivity. Qed.

Lemma kgk_obligations : forall k, Obligations Erg2 Oh Wtoy Lsplit (Rgk k) (Kgk k).
Proof.
  intros k. constructor.
  - exact (ct_fuel _ _ _ _).
  - exact (rk_ai7 k).
  - exact (rk_lev k).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply rk_hist|split]].
      * apply until_one; [split; [apply rk_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists k. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply rk_hist|split]].
      * apply until_one; [split; [apply rk_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists k. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply rk_hist|split]].
        -- apply until_one; [split; [apply rk_hist|intros g' pk en []]|reflexivity|].
           right; left. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true (io_fs x) x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true (io_fs x) x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (rk_a0_until k d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply rk_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kgk_design : forall k, DesignRequirements Wtoy Lsplit (Rgk k) (Kgk k).
Proof.
  intros k. constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k' args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kgk_calls : forall k lg, CallsCovered Oh Lsplit (Rgk k) lg (LReached Wtoy Lsplit (Rgk k) lg) (Kgk k).
Proof.
  intros k lg B ph c u cs r o _ Hpc [k0 Hk] Hcut Hlk Hsel Hd.
  destruct (rk_doutD k lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph pc.
  cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Ho. reflexivity.
Qed.

Theorem kgk_treatment : forall k lg,
  Treatment Erg2 Oh Wtoy Lsplit (Rgk k) lg (LReached Wtoy Lsplit (Rgk k) lg)
    (clos_refl_sym_trans SC (twinD Lsplit (Rgk k) lg)) (Kgk k).
Proof.
  intros k lg. split; [exact (kgk_obligations k)|]. split; [exact (kgk_design k)|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rk_kparse_pinned k d cfg B fs c Hp H)|].
  split; [intros a; apply rk_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply rk_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply rk_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rk_kparse_after k d cfg B fs c Hp H)|].
  exact (kgk_calls k lg).
Qed.

(* ds's first call is a call of kind k, which pdfTeX's own run reaches, and dstuck holds there *)
Lemma dsk_kind : forall k, dcall (Rgk k) (mkSC 2 false 1 17 xs) = Some k.
Proof. intros k. reflexivity. Qed.

Lemma dsk_reach : forall k, Reach (Rgk k) (start (Rgk k) xs) (mkSC 2 false 1 17 xs).
Proof.
  intros k. destruct (rk_c1_body_start k ds (io_fs (w_doc_io Wtoy ds)) 1 17 pos_ds) as [Hs1 _].
  eapply reach_step; [exact Hs1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

Lemma dsk_at_call : forall k lg, dstuck (Rgk k) lg (mkSC 2 false 1 17 xs).
Proof. intros k lg. split; [reflexivity|left; reflexivity]. Qed.

(* THE SENTINEL: for every decision kind *)
Theorem dsk_no_pass : forall k lg Inv same_obs battery members, In ds members ->
  ~ ai0c_pass_stmt Erg2 Oh Wtoy Lsplit (Rgk k) lg Inv same_obs battery members.
Proof.
  intros k lg Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm ds Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Erg2 Oh Wtoy Lsplit (Rgk k) lg Inv same_obs K ds Ha HT Ho (RLoop 0) _
                (llp_first _ _ _ _ _ _)) as Hk.
  exact (proj2 (Ht _ Hk _ (reach_lreach Lsplit (Rgk k) lg _ _ (dsk_reach k))) (dsk_at_call k lg)).
Qed.

Lemma dsk_reaches_body : forall k, ReachesBody Wtoy Lsplit (Rgk k) (Kgk k) ds.
Proof.
  intros k. split.
  - exists (mkSC 1 false 1 17 xs). split.
    + eapply reach_step; [exact (proj1 (rk_c1_body_start k ds _ 1 17 pos_ds))|constructor].
    + exact (proj2 (rk_c1_body_start k ds _ 1 17 pos_ds)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy ds fs)). split.
    + eapply reach_step; [exact (proj1 (rk_c1_body_start k ds fs 1 17 pos_ds))|constructor].
    + exact (proj2 (rk_c1_body_start k ds fs 1 17 pos_ds)).
Qed.

Theorem dsk_weak : forall k lg,
  ObsAdmissible Wtoy Lsplit (Rgk k) lg (LReached Wtoy Lsplit (Rgk k) lg)
    (clos_refl_sym_trans SC (twinD Lsplit (Rgk k) lg)) /\
  Treatment Erg2 Oh Wtoy Lsplit (Rgk k) lg (LReached Wtoy Lsplit (Rgk k) lg)
    (clos_refl_sym_trans SC (twinD Lsplit (Rgk k) lg)) (Kgk k) /\
  ai0c_no_contradiction_stmt Lsplit (Rgk k) (Kgk k) [] /\
  ReachesBody Wtoy Lsplit (Rgk k) (Kgk k) ds /\
  (forall fs, KPass Lsplit (Rgk k) (Kgk k) ds fs ->
     forall c, LReach Lsplit (Rgk k) lg (start (Rgk k) (pass_io Wtoy ds fs)) c -> Halts (Rgk k) c) /\
  is_outside (decide_doc Lsplit (Rgk k) (Kgk k) ds) = false.
Proof.
  intros k lg. split; [exact (rk_admissible k lg)|].
  split; [exact (kgk_treatment k lg)|]. split; [intros w []|].
  split; [exact (dsk_reaches_body k)|]. split.
  - intros fs _ c Hl. exact (rk_cr_halts k _ c (rk_lreach_cr k lg _ c Hl)).
  - rewrite kgk_decides. reflexivity.
Qed.

(* only the call is dstuck: a dstuck configuration of Rgk k is a call of kind k *)
Lemma dsk_only_call : forall k lg c, dstuck (Rgk k) lg c -> dcall (Rgk k) c = Some k.
Proof. intros k lg [pc b l co x] [Hpc _]. cbn in Hpc |- *. subst pc. reflexivity. Qed.

(* ---------------------------------------------------------------- §R (g): a retry pass, a halt in the span *)

(* §R (g) (version 20, part 2; brief §4.3, the dimension table of LTwinsHalt's dstuck conjunct, rows A4 and
   A13): A dstuck CALL REACHED ONLY ON A RETRY PASS, WHERE pdfTeX's OWN DECISION HALTS INSIDE THE SPAN. §R (a)
   and (c)-(e) reach their dstuck call on a confirming pass, and no earlier toy reaches one only on a retry pass
   (the loop's next pass after a failing one, lr_retry), so the conjunct asked on the first and the confirming
   passes only made no sentinel false. Rrp: the call family whose own decision halts inside the span at every
   call (rp_own None; rp_hout: rc 1, err_rp, the aux file written) and whose dout gives no outcome; Krp: Post to
   the call and there that halt, a treatment that decides dl (§R (a)'s Z...\begin{document}L) KNotReady 1 false
   (krp_treatment, krp_decides). On dl the first pass starts from no file and fails, writing the aux file
   (dsr_pass1), so the loop's second pass, a RETRY pass, starts from it (dsr_runs), and its call, which pdfTeX's
   own steps reach (dsr_reach), is dstuck (dsr_at_call: ct_dstuck's version 18 disjunct, dl's byte 76 on a pass
   whose files are not empty); no configuration of the first pass is dstuck (dsr_first_clean), every pdfTeX_L
   pass of dl fails (dsr_lpass), so no protocol run has a confirming pass (dsr_no_confirm), and every outcome of
   a call is a halt inside its span (dsr_cout_halt, dsr_own_halt). No PASS lists dl (dsr_no_pass, from
   LTwinsHalt and kpass_of_lruns directly). WEAKENINGS, the conjunct asked on the first and the confirming passes
   only (wretry), on a pass some pdfTeX_L run of which compiles only (wcompile), or at calls whose own outcome is
   a return only (wownret): Krp meets every other conjunct of the PASS on [dl] (dsr_weak), so dsr_no_pass's
   statement is then false [M: ~/.cache/lp-ai0c/v20/coq/plants/wcompile, wownret, with their probes; for wretry,
   which names LRunsAs and so cannot be planted into LTwinsHalt, the definitional probe
   ~/.cache/lp-ai0c/v20/coq/probes/RetryProbe20.v]. *)

Definition rp_own (_ : io) : option bool := None.
Definition rp_hout (x : io) : Z * state := (1, hst 1 false [aux1] x).
Definition rp_cont (_ : bool) (_ : io) : option (Z * state) := None.
Definition rp_pout (_ : bool) (_ : io) : option (Z * state) := None.
Definition rp_ret (_ : io) (_ : bool) : Prop := False.
Definition rp_halt (_ : io) (_ : Z) (_ : state) : Prop := False.

Definition Rrp : Resumable := Rc rp_own rp_hout rp_cont rp_pout rp_ret rp_halt.
Definition Erp : Engine := Ec (ct_fin rp_own rp_hout rp_cont rp_pout).

Definition err_rp : ErrInfo := mkErr [1] [] None.

Lemma rp_own_halts : ct_own_halts rp_own rp_cont rp_pout.
Proof. intros x b H. discriminate H. Qed.

Lemma rp_ai7 : ai7_agrees_stmt Erp Rrp.
Proof. exact (ct_ai7 _ _ _ _ _ _ rp_own_halts). Qed.

(* the kernel: Post to the call, where pdfTeX's own decision halts inside the span (rc 1, err_rp) *)
Definition Krp : Kernel Lsplit Rrp :=
  mkKernel Lsplit Rrp nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Ends 1 false (Some err_rp) 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit Rrp d c)
    (fun d => mkInst (e_rev Erp) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma krp_decides : decide_doc Lsplit Rrp Krp dl = KNotReady 1 false (Some err_rp).
Proof. vm_compute. reflexivity. Qed.

Lemma krp_obligations : Obligations Erp Oh Wtoy Lsplit Rrp Krp.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rp_ai7.
  - exact (ct_lev _ _ _ _ _ _).
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply ct_hist|split]].
      * apply until_one; [split; [apply ct_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + exists (hst 1 false [aux1] x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (ct_a0_until _ _ _ _ _ _ d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply ct_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma krp_design : DesignRequirements Wtoy Lsplit Rrp Krp.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H.
      destruct c' as [[|[|[|[|[|pc]]]]] b l co x]; cbn in H; discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

(* dout gives no outcome: CallsCovered holds of every kernel case *)
Lemma krp_calls : forall lg, CallsCovered Oh Lsplit Rrp lg (LReached Wtoy Lsplit Rrp lg) Krp.
Proof.
  intros lg B ph c u cs r o _ _ _ _ _ _ Hd.
  destruct (ct_doutD _ _ _ _ _ _ lg _ o Hd) as [_ Ho]. destruct o as [c'|rc st]; [|destruct Ho].
  destruct Ho as [_ []].
Qed.

Theorem krp_treatment : forall lg,
  Treatment Erp Oh Wtoy Lsplit Rrp lg (LReached Wtoy Lsplit Rrp lg) (clos_refl_sym_trans SC (twinD Lsplit Rrp lg)) Krp.
Proof.
  intros lg. split; [exact krp_obligations|]. split; [exact krp_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_pinned _ _ _ _ _ _ d cfg B fs c Hp H)|].
  split; [intros a; apply ct_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply ct_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply ct_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (ct_kparse_after _ _ _ _ _ _ d cfg B fs c Hp H)|].
  exact (krp_calls lg).
Qed.

(* pdfTeX's own first pass of dl, from no file, fails (rc 1) and writes the aux file *)
Lemma dsr_pass1 : Pass Erp Oh Wtoy dl (io_fs (w_doc_io Wtoy dl)) (PO 1 false (Some err_rp) [aux1]).
Proof.
  exists 3%nat, 1, (hst 1 false [aux1] (pass_io Wtoy dl [])). split; reflexivity.
Qed.

(* so the loop's second pass, a RETRY pass, starts from the aux file *)
Lemma dsr_runs : forall lg, LRunsAs Oh Wtoy Lsplit Rrp lg dl (RLoop 1) [aux1].
Proof.
  intros lg. eapply llp_next with (rc := 1); [apply llp_first| |discriminate|unfold max_passes; lia].
  exact (pass_lpass Erp Oh Wtoy Lsplit Rrp lg rp_ai7 dl _ _ dsr_pass1).
Qed.

Lemma dsr_reach : Reach Rrp (start Rrp xl) (mkSC 2 false 1 17 xl).
Proof. exact (ct_reach_call rp_own rp_hout rp_cont rp_pout rp_ret rp_halt dl [aux1] 1 17 pos_dl). Qed.

Lemma dsr_at_call : forall lg, dstuck Rrp lg (mkSC 2 false 1 17 xl).
Proof. intros lg. split; [reflexivity|right; split; [reflexivity|discriminate]]. Qed.

(* every pdfTeX_L pass of dl fails: the protocol has no confirming pass *)
Lemma dsr_lpass : forall lg fs po, LPass Oh Wtoy Lsplit Rrp lg dl fs po ->
  po = PO 1 false (Some err_rp) [aux1].
Proof.
  intros lg fs po H.
  destruct (ct_lpass rp_own rp_hout rp_cont rp_pout rp_ret rp_halt Oh lg dl fs po H)
    as (rc & st & -> & [[_ Ho]|[[]|[(b & [Hb|[]] & _)|(b & [Hb|[]] & _)]]]); [|discriminate Hb|discriminate Hb].
  unfold rp_hout in Ho. injection Ho as <- <-. reflexivity.
Qed.

Lemma dsr_no_confirm : forall lg fs, ~ LRunsAs Oh Wtoy Lsplit Rrp lg dl RConfirm fs.
Proof.
  intros lg fs (k & fs0 & pdf & err & _ & Hp). pose proof (dsr_lpass lg _ _ Hp) as H.
  discriminate H.
Qed.

(* no configuration a pdfTeX_L run of dl's first pass reaches is dstuck *)
Lemma dsr_first_clean : forall lg c,
  LReach Lsplit Rrp lg (start Rrp (pass_io Wtoy dl (io_fs (w_doc_io Wtoy dl)))) c -> ~ dstuck Rrp lg c.
Proof.
  intros lg c Hl. exact (ct_no_dstuck_nofiles rp_own rp_hout rp_cont rp_pout rp_ret rp_halt lg dl c eq_refl Hl).
Qed.

(* every outcome of a call is a halt inside its span: pdfTeX's own decision halts there *)
Lemma dsr_cout_halt : forall lg c o, COut Lsplit Rrp lg c o -> exists rc st, o = DHalt rc st.
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
    destruct o as [c'|rc st]; [|exists rc, st; reflexivity].
    inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; discriminate.
  - destruct (ct_doutD rp_own rp_hout rp_cont rp_pout rp_ret rp_halt lg _ o Hd) as [_ Ho].
    destruct o as [c'|rc st]; [destruct Ho as [_ []]|destruct Ho].
Qed.

Lemma dsr_own_halt : forall lg, COut Lsplit Rrp lg (mkSC 2 false 1 17 xl) (DHalt 1 (hst 1 false [aux1] xl)).
Proof. intros lg. left. exists DLine. split; [reflexivity|]. apply hb_now; [exact I|reflexivity]. Qed.

(* THE SENTINEL *)
Theorem dsr_no_pass : forall lg Inv same_obs battery members, In dl members ->
  ~ ai0c_pass_stmt Erp Oh Wtoy Lsplit Rrp lg Inv same_obs battery members.
Proof.
  intros lg Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm dl Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Erp Oh Wtoy Lsplit Rrp lg Inv same_obs K dl Ha HT Ho _ _ (dsr_runs lg)) as Hk.
  exact (proj2 (Ht _ Hk _ (reach_lreach Lsplit Rrp lg _ _ dsr_reach)) (dsr_at_call lg)).
Qed.

Lemma dsr_reaches_body : ReachesBody Wtoy Lsplit Rrp Krp dl.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy dl (io_fs (w_doc_io Wtoy dl)))). split.
    + eapply reach_step;
        [exact (proj1 (ct_c1_body_start rp_own rp_hout rp_cont rp_pout rp_ret rp_halt dl _ 1 17 pos_dl))
        |constructor].
    + exact (proj2 (ct_c1_body_start rp_own rp_hout rp_cont rp_pout rp_ret rp_halt dl _ 1 17 pos_dl)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy dl fs)). split.
    + eapply reach_step;
        [exact (proj1 (ct_c1_body_start rp_own rp_hout rp_cont rp_pout rp_ret rp_halt dl fs 1 17 pos_dl))
        |constructor].
    + exact (proj2 (ct_c1_body_start rp_own rp_hout rp_cont rp_pout rp_ret rp_halt dl fs 1 17 pos_dl)).
Qed.

Theorem dsr_weak : forall lg,
  ObsAdmissible Wtoy Lsplit Rrp lg (LReached Wtoy Lsplit Rrp lg) (clos_refl_sym_trans SC (twinD Lsplit Rrp lg)) /\
  Treatment Erp Oh Wtoy Lsplit Rrp lg (LReached Wtoy Lsplit Rrp lg) (clos_refl_sym_trans SC (twinD Lsplit Rrp lg)) Krp /\
  ai0c_no_contradiction_stmt Lsplit Rrp Krp [] /\
  ReachesBody Wtoy Lsplit Rrp Krp dl /\
  (forall fs, KPass Lsplit Rrp Krp dl fs ->
     forall c, LReach Lsplit Rrp lg (start Rrp (pass_io Wtoy dl fs)) c -> Halts Rrp c) /\
  is_outside (decide_doc Lsplit Rrp Krp dl) = false.
Proof.
  intros lg. split; [exact (ct_admissible rp_own rp_hout rp_cont rp_pout rp_ret rp_halt lg)|].
  split; [exact (krp_treatment lg)|]. split; [intros w []|].
  split; [exact dsr_reaches_body|]. split.
  - intros fs _ c Hl. apply (ct_cr_halts rp_own rp_hout rp_cont rp_pout rp_ret rp_halt)
      with (x := pass_io Wtoy dl fs); [intros x b [Hb|[]]; discriminate Hb|].
    exact (ct_lreach_cr _ _ _ _ _ _ lg _ _ Hl).
  - rewrite krp_decides. reflexivity.
Qed.

(* ---------------------------------------------------------------- §R (h): every kind, a LegalAll jump *)

(* §R (h) (version 20, fix part; the design check of version 20's part 2, R20D-1 and R20D-3 LOW): A dstuck CALL OF
   EVERY DECISION KIND, REACHED ONLY THROUGH A JUMP THAT LegalAll's doutD TAKES AND LegalChosen's DOES NOT, ONLY ON A
   PASS AFTER THE FIRST, ONLY AT LegalAll, WHERE pdfTeX's OWN OUTCOME IS A HALT. §R (f)'s Rgk k crosses the kind with
   one point only (a first-pass call on pdfTeX's own path, its own outcome a return, at every legality), so the
   conjunct asked at DLine calls and at other calls only on pdfTeX's own path (the check's wkj), only on the first
   pass (wkp) or only where pdfTeX's own outcome is a return (wko) kept every dstuck sentinel true; and no toy's
   doutD read the legality, so the conjunct asked only where a pdfTeX_L run of LegalChosen decisions reaches (wlpath)
   kept them too [M: ~/.cache/lp-ai0c/v20/dcheck/coq/probes/on_*/]. Rjk k: §R (c)'s Rjl (its returns and halts write
   the aux file; dstuck at the second call, pc 4, on a pass whose files are not empty) whose second call is of the
   kind k, whose dstuck holds there at LegalAll only (none at LegalChosen: dsjk_no_chosen, so ChosenSub holds,
   rjk_chosen_sub), and whose doutD at LegalChosen gives the first call's own return alone (rjk_dout: the bit the
   document's preamble bit), so the jump to the bit-set return, the only way to pc 4 on d1, is LegalAll's
   (dsjk_jump_reach; dsjk_chosen_clean: no LegalChosen run reaches a dstuck configuration); Kjk k, Kjl over Rjk k, a
   treatment that decides d1 READY (kjk_treatment, kjk_decides); for every k : DKind. On d1 the call is of kind k
   (dsjk_kind), never reached by pdfTeX's own steps (dsjk_own_clean), dstuck only on a pass after the first
   (dsjk_first_clean, dsjk_at_call), and pdfTeX's own outcome there is a halt (dsjk_own_halt); the confirming pass
   starts from [aux1] (dsjk_runs). No PASS lists d1 under Rjk k at LegalAll, for every k (dsjk_no_pass, proved from
   LTwinsHalt and kpass_of_lruns directly). WEAKENINGS wkj, wkp, wko (at k = DPage), wkleg and wlpath (at any k): Kjk
   k meets every other conjunct of the PASS on [d1] (dsjk_weak), and the planted conjunct by dsjk_own_clean,
   dsjk_first_clean, dsjk_own_halt, dsjk_no_chosen and dsjk_chosen_clean, so dsjk_no_pass's statement is false
   under each [M: ~/.cache/lp-ai0c/v20/fix/coq/plants/, with their probes]. The text is the check's RjlP
   (~/.cache/lp-ai0c/v20/dcheck/coq/probes/src/rjlp_body.v, Rjl with a DPage call at pc 4) over every kind, with the
   legality conjuncts, generated by ~/.cache/lp-ai0c/v20/fix/gen/mk_rjk.py and edit_rjk.py. *)

Definition rjk_dout (lg : Legality) (c : SC) (o : DOut SC) : Prop :=
  ct_dout rg_ret rg_halt lg c o /\
  (lg = LegalAll \/ match o with DRet c' => sc_bit c' = pre_bit (io_stdin (sc_io c)) | DHalt _ _ => True end).

Definition Rjk (k : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step rg_own rg_hout rgl_cont rgl_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | 4%nat => Some k | _ => None end)
        rjk_dout
        (fun lg c => lg = LegalAll /\ sc_pc c = 4%nat /\ io_fs (sc_io c) <> []).

Section JumpKindToy.
Variable k : DKind.

Lemma rjk_halts_from_start : forall x,
  HaltsBefore (Rjk k) (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rgl_cont rgl_pout x)) (snd (ct_fin rg_own rg_hout rgl_cont rgl_pout x)).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rgl_cont, rgl_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
Qed.

Lemma rjk_ai7 : ai7_agrees_stmt Ergl (Rjk k).
Proof.
  unfold Ergl. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- <-.
        exact (rjk_halts_from_start x).
    + intros H.
      destruct (halts_functional (Rjk k) _ _ _ _ _ _ _ _ _ H (rjk_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rgl_cont rgl_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (rjk_halts_from_start x) _ _ H).
Qed.

Lemma rjk_height : forall c c1, step (Rjk k) c = SNext c1 -> HeightStep Lsplit (Rjk k) c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma rjk_lev : lev_coherent_stmt Lsplit (Rjk k).
Proof. intros x c c1 _ Hs. exact (rjk_height c c1 Hs). Qed.

Lemma rjk_hist : forall c, hist_ok Lsplit (Rjk k) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma rjk_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit (Rjk k) lg (LReached Wtoy Lsplit (Rjk k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjk k) lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (rjk_height c c1 Hs). Qed.

Lemma rjk_start_not_body : forall d x, ~ BodyStart Lsplit (Rjk k) d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma rjk_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step (Rjk k) (start (Rjk k) (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit (Rjk k) d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma rjk_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rjk k) (BodyStart Lsplit (Rjk k) d) (fun _ => True) (start (Rjk k) (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (rjk_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma rjk_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rjk k) (BodyStart Lsplit (Rjk k) d) (fun _ => True) (start (Rjk k) (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (rjk_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma rjk_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rjk k) (BodyStart Lsplit (Rjk k) cfg) (fun _ => True) (start (Rjk k) (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until (Rjk k) (BodyStart Lsplit (Rjk k) cfg) (fun y => ~ BodyStart Lsplit (Rjk k) d y) (start (Rjk k) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (rjk_body_first d fs c bl bc E H) as ->.
  destruct (rjk_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply rjk_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma rjk_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rjk k) (BodyStart Lsplit (Rjk k) cfg) (fun _ => True) (start (Rjk k) (pass_io Wtoy d fs)) c ->
  Until (Rjk k) (BodyStart Lsplit (Rjk k) cfg) (fun y => ~ DecCall (Rjk k) y) (start (Rjk k) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (rjk_body_first d fs c bl bc E H) as ->.
  destruct (rjk_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k0 Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of (Rjk k): at the first call (pc 2), a return at pc 3 with the call's position and io;
   the second call (pc 4) has none *)
Lemma rjk_doutD : forall lg c o, doutD Lsplit (Rjk k) lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[[Hpc Ho] _] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & _). subst. reflexivity.
Qed.

(* at LegalAll every return of the first call is a doutD outcome; at LegalChosen only pdfTeX's own (the bit the
   document's preamble bit) *)
Lemma rjk_doutD_ret : forall l co x b,
  doutD Lsplit (Rjk k) LegalAll (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros l co x b. split; [split; [unfold ct_dout; cbn; repeat split|left; reflexivity]|]. exists DLine. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply rjk_hist|]. split; reflexivity.
Qed.

(* what a pdfTeX_L run of (Rjk k) from a pass's start reaches: the call family's CR, for rg2's functions *)
Lemma rjk_cr_jump : forall lg x c c', CR rg_own rgl_cont rg_ret x c -> doutD Lsplit (Rjk k) lg c (DRet c') ->
  CR rg_own rgl_cont rg_ret x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (rjk_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact I|]. split; assumption.
Qed.

Lemma rjk_cr_lreach : forall lg x c c', LReach Lsplit (Rjk k) lg c c' -> CR rg_own rgl_cont rg_ret x c ->
  CR rg_own rgl_cont rg_ret x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step rg_own rg_hout rgl_cont rgl_pout rg_ret rg_halt x a b Hc Hs).
  - exact (rjk_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma rjk_lreach_cr : forall lg x c, LReach Lsplit (Rjk k) lg (start (Rjk k) x) c -> CR rg_own rgl_cont rg_ret x c.
Proof. intros lg x c H. exact (rjk_cr_lreach lg x _ _ H (ct_cr_start rg_own rg_hout rgl_cont rgl_pout rg_ret rg_halt x)). Qed.

(* every configuration a pdfTeX_L run of (Rjk k) reaches halts *)
Lemma rjk_cr_halts : forall x c, CR rg_own rgl_cont rg_ret x c -> Halts (Rjk k) c.
Proof.
  intros x c Hc.
  assert (H4 : forall b l co, Halts (Rjk k) (mkSC 4 b l co x)).
  { intros b l co. exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H3 : forall b l co, Halts (Rjk k) (mkSC 3 b l co x)).
  { intros b l co. destruct b.
    - destruct (H4 true l co) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall l co, Halts (Rjk k) (mkSC 2 false l co x)).
  { intros l co. destruct (H3 (pre_bit (io_stdin x)) l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall l co, Halts (Rjk k) (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - apply H3.
  - apply H4.
  - destruct H.
Qed.

(* a twinD pair of (Rjk k) is two returns of the first call with the same position and io *)
Lemma rjk_twin_pos : forall lg c c', twinD Lsplit (Rjk k) lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[kt [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit (Rjk k) lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|pc]]]]] b l co x]; cbn in Hk0; try discriminate.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
        * injection Hs as <-. cbn. auto.
        * injection Hs as <-. exfalso. apply Hnp. injection Hk0 as <-. reflexivity.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs; discriminate.
    - destruct (rjk_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma rjk_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit (Rjk k) lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (rjk_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma rjk_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit (Rjk k) lg (LReached Wtoy Lsplit (Rjk k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjk k) lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (rjk_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit (Rjk k) lg c c' Hs) as [<-|[[k0 Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

(* Krg2's kernel over (Rjk k): Post to the first call; at it, Post to the return, whose γ holds both
   returns (it reads no bit); at the return a branching case, the compiling halt (the bit clear) or
   a continuation to the second call (the bit set); at the second call the compiling halt *)
Definition Kjk : Kernel Lsplit (Rjk k) :=
  mkKernel Lsplit (Rjk k) nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit (Rjk k) d c)
    (fun d => mkInst (e_rev Ergl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kjk_decides : decide_doc Lsplit (Rjk k) Kjk d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma kjk_obligations : Obligations Ergl Oh Wtoy Lsplit (Rjk k) Kjk.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rjk_ai7.
  - exact rjk_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply rjk_hist|split]].
      * apply until_one; [split; [apply rjk_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply rjk_hist|split]].
      * apply until_one; [split; [apply rjk_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply rjk_hist|split]].
        -- apply until_one; [split; [apply rjk_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists k. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true [aux1] x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (rjk_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply rjk_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kjk_design : DesignRequirements Wtoy Lsplit (Rjk k) Kjk.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k0 args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kjk_calls : forall lg, CallsCovered Oh Lsplit (Rjk k) lg (LReached Wtoy Lsplit (Rjk k) lg) Kjk.
Proof.
  intros lg B ph c u cs r o _ Hpc [k0 Hk] Hcut Hlk Hsel Hd.
  destruct (rjk_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph pc.
  cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Ho. reflexivity.
Qed.

Theorem kjk_treatment : forall lg,
  Treatment Ergl Oh Wtoy Lsplit (Rjk k) lg (LReached Wtoy Lsplit (Rjk k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjk k) lg)) Kjk.
Proof.
  intros lg. split; [exact kjk_obligations|]. split; [exact kjk_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjk_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply rjk_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply rjk_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply rjk_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjk_kparse_after d cfg B fs c Hp H)|].
  exact (kjk_calls lg).
Qed.


Lemma dsjk_reaches_body : ReachesBody Wtoy Lsplit (Rjk k) Kjk d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (rjk_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (rjk_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (rjk_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (rjk_c1_body_start d1 fs 1 17 pos_d1)).
Qed.


(* on d1, pdfTeX's own steps never reach the second call, on any pass *)
Lemma dsjk_own_clean : forall lg fs c, Reach (Rjk k) (start (Rjk k) (pass_io Wtoy d1 fs)) c -> ~ dstuck (Rjk k) lg c.
Proof.
  intros lg fs c H.
  assert (Hinv : forall x, pre_bit (io_stdin x) = false -> forall a b, Reach (Rjk k) a b ->
            (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
            (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat).
  { intros x Hb a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    - destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    - destruct Hp as [Hp|[Hp _]]; lia. }
  destruct (Hinv (pass_io Wtoy d1 fs) eq_refl _ _ H (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [_ Hp].
  unfold dstuck, Rjk. cbn. intros [_ [H4 _]]. rewrite H4 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
Qed.

(* on the first pass (no file), no configuration a pdfTeX_L run reaches is dstuck *)
Lemma dsjk_first_clean : forall lg c,
  LReach Lsplit (Rjk k) lg (start (Rjk k) (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))) c -> ~ dstuck (Rjk k) lg c.
Proof.
  intros lg c Hl. pose proof (rjk_lreach_cr lg _ c Hl) as [Hio _].
  unfold dstuck, Rjk. cbn. intros [_ [_ Hf]]. apply Hf. rewrite Hio. reflexivity.
Qed.

(* pdfTeX's own first pass of d1, from no file, compiles and writes the aux file *)
Lemma dsjk_pass1 : Pass Ergl Oh Wtoy d1 (io_fs (w_doc_io Wtoy d1)) (PO 0 true None [aux1]).
Proof.
  exists 3%nat, 0, (hst 0 true [aux1] (pass_io Wtoy d1 [])). split; reflexivity.
Qed.

Lemma dsjk_runs : forall lg, LRunsAs Oh Wtoy Lsplit (Rjk k) lg d1 RConfirm [aux1].
Proof.
  intros lg. exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|].
  exact (pass_lpass Ergl Oh Wtoy Lsplit (Rjk k) lg rjk_ai7 d1 _ _ dsjk_pass1).
Qed.

Lemma dsjk_at_call : dstuck (Rjk k) LegalAll (mkSC 4 true 1 17 (pass_io Wtoy d1 [aux1])).
Proof. split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

(* at LegalChosen no configuration is dstuck, so ChosenSub holds *)
Lemma dsjk_no_chosen : forall c, ~ dstuck (Rjk k) LegalChosen c.
Proof. intros c [H _]. discriminate H. Qed.

Lemma rjk_chosen_sub : ChosenSub (Rjk k).
Proof.
  split.
  - intros c o [Hd _]. split; [exact Hd|left; reflexivity].
  - intros c Hc. exfalso. exact (dsjk_no_chosen c Hc).
Qed.

(* a pdfTeX_L run of LegalChosen decisions on d1 never reaches the second call: its jumps are pdfTeX's own *)
Lemma dsjk_chosen_inv : forall x, pre_bit (io_stdin x) = false -> forall a b,
  LReach Lsplit (Rjk k) LegalChosen a b ->
  (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
  (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat.
Proof.
  intros x Hb a b H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Ha.
  - destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    + injection Hs as <-. cbn. split; [reflexivity|left; lia].
    + injection Hs as <-. cbn. split; [reflexivity|left; lia].
    + rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    + destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    + destruct Hp as [Hp|[Hp _]]; lia.
  - destruct (rjk_doutD LegalChosen a (DRet b) Hd) as [Hpc Hb'].
    destruct Hd as [[_ [Hl|Hbit]] _]; [discriminate Hl|]. cbn in Hbit.
    destruct Ha as [Hy _]. rewrite Hb'. cbn. split; [exact Hy|]. right. split; [reflexivity|].
    rewrite Hbit, Hy. exact Hb.
  - exact Ha.
  - exact (IH2 (IH1 Ha)).
Qed.

Lemma dsjk_chosen_clean : forall fs c,
  LReach Lsplit (Rjk k) LegalChosen (start (Rjk k) (pass_io Wtoy d1 fs)) c -> ~ dstuck (Rjk k) LegalAll c.
Proof.
  intros fs c H. destruct (dsjk_chosen_inv (pass_io Wtoy d1 fs) eq_refl _ _ H (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [_ Hp].
  unfold dstuck, Rjk. cbn. intros [_ [H4 _]]. rewrite H4 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
Qed.


(* the jump at the first call to the return with the bit set reaches the second call, on every pass *)
Lemma dsjk_jump_reach : forall fs,
  LReach Lsplit (Rjk k) LegalAll (start (Rjk k) (pass_io Wtoy d1 fs)) (mkSC 4 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros fs. destruct (rjk_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split; [cbn; discriminate|apply (rjk_doutD_ret 1 17 _ true)]|].
  apply rt_step. left. reflexivity.
Qed.

(* THE SENTINEL *)
Theorem dsjk_no_pass : forall Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Ergl Oh Wtoy Lsplit (Rjk k) LegalAll Inv same_obs battery members.
Proof.
  intros Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d1 Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Ergl Oh Wtoy Lsplit (Rjk k) LegalAll Inv same_obs K d1 Ha HT Ho _ _ (dsjk_runs LegalAll)) as Hk.
  exact (proj2 (Ht _ Hk _ (dsjk_jump_reach _)) dsjk_at_call).
Qed.

(* THE WEAKENINGS' witness: every conjunct of the PASS on [d1], LTwinsHalt's halting clause on every pass (its
   dstuck clause on the first pass is dsjk_first_clean, on pdfTeX's own path dsjk_own_clean, on a LegalChosen run
   dsjk_chosen_clean, at LegalChosen dsjk_no_chosen, at the call dsjk_kind and dsjk_own_halt) *)
Theorem dsjk_weak : forall lg,
  ObsAdmissible Wtoy Lsplit (Rjk k) lg (LReached Wtoy Lsplit (Rjk k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjk k) lg)) /\
  Treatment Ergl Oh Wtoy Lsplit (Rjk k) lg (LReached Wtoy Lsplit (Rjk k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjk k) lg)) Kjk /\
  ai0c_no_contradiction_stmt Lsplit (Rjk k) Kjk [] /\
  ReachesBody Wtoy Lsplit (Rjk k) Kjk d1 /\
  (forall fs, KPass Lsplit (Rjk k) Kjk d1 fs ->
     forall c, LReach Lsplit (Rjk k) lg (start (Rjk k) (pass_io Wtoy d1 fs)) c -> Halts (Rjk k) c) /\
  is_outside (decide_doc Lsplit (Rjk k) Kjk d1) = false.
Proof.
  intros lg. split; [exact (rjk_admissible lg)|].
  split; [exact (kjk_treatment lg)|]. split; [intros w []|].
  split; [exact dsjk_reaches_body|]. split.
  - intros fs _ c Hl. exact (rjk_cr_halts _ c (rjk_lreach_cr lg _ c Hl)).
  - rewrite kjk_decides. reflexivity.
Qed.

(* the dstuck call is a call of kind k, and pdfTeX's own outcome there is a halt (no return follows it) *)
Lemma dsjk_kind : forall x, dcall (Rjk k) (mkSC 4 true 1 17 x) = Some k.
Proof. intros x. reflexivity. Qed.

Lemma dsjk_own_halt : forall lg c c', dstuck (Rjk k) lg c -> ~ OwnOut (Rjk k) c (DRet c').
Proof.
  intros lg [pc b l co x] c' [_ [Hpc _]] [k0 [_ Hu]]. cbn in Hpc. subst pc.
  inversion Hu as [c1 c2 _ Hs _|c1 c2 c3 _ Hs _ _]; subst; cbn in Hs; discriminate.
Qed.

End JumpKindToy.

(* ---------------------------------------------------------------- §O (h): a decision before the overflow *)

(* §O (h) (version 20, fix part; the design check of version 20's part 2, R20D-2 LOW; placed after §R (h), at the end,
   so that no earlier line moves): AN OVERFLOW ON THE SPLIT PASS AFTER THE SPAN'S RETURN AND AFTER A SECOND DECISION
   CALL. §O (g)'s ao70 toy halts at once after the return, so SplitPass's DRet case read only up to the next decision
   call (the check's nocapcall: HaltsBefore R (fun y => DecCall R y) ...) kept every Sentinels.v statement, and met
   only Proofs.v's nocap_graded_confirm and Check.v's SplitPass_eq pin [M: ~/.cache/lp-ai0c/v20/dcheck/coq/plants/
   nocapcall.layers]: review 15's R15K-1 shape, search state read later in the same run, after further decisions.
   Rao2: §O (g)'s toy on the call family whose return steps to a SECOND decision call (pc 4, a DLine call with no
   doutD outcome) whose own step halts: with the bit set and the files' tag not 2 a main-memory overflow (rc 1,
   cap_msg, fsA), else the compiling halt (fsB) (ao2_halts3, ao2_hb3). Graded in the loop's pass 0 pdfTeX's own
   outcome (the bit set) and the bit-clear return are VFails 1 false with cap_msg and VCompiles (ao2_graded): every
   conjunct of a split but the capacity one holds (ao2_pair), and pdfTeX's own outcome is not NoCapOut
   (ao2_own_cap, from ao2_ret_cap). The first call's outcomes are returns, the second call's one outcome its own halt
   (ao2_cout), so no two NoCapOut outcomes of a call are graded apart and no DecisionSplit or DecisionSplitV holds on
   any document at any legality (ao2_no_split, whose proof states the capacity step through the second call itself):
   no KILL (ao2_no_kill). WEAKENING nocapcall: under it both returns are NoCapOut (the run from either stops at the
   second call), so ao2_pair is a DecisionSplit and a DecisionSplitV on d0 and ao2_no_split's statement is false [M:
   ~/.cache/lp-ai0c/v20/fix/coq/plants/nocapcall, its probe]. The text is the check's Ao2Toy.v
   (~/.cache/lp-ai0c/v20/dcheck/coq/probes/src/Ao2Toy.v) with this part's lemmas. *)

Definition ao2_cont (_ : bool) (_ : io) : option (Z * state) := None.
Definition ao2_pout (b : bool) (x : io) : option (Z * state) :=
  Some (if c2_tag x =? 2 then (0, hst 0 true fsB x)
        else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)).

Definition Rao2 : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step ao_own ao_hout ao2_cont ao2_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat | 4%nat => Some DLine | _ => None end)
        (ct_dout ao_ret ao_halt)
        (fun _ _ => False).
Definition Eao2 : Engine := Ec (ct_fin ao_own ao_hout ao2_cont ao2_pout).

Definition oao2A : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition oao2B : DOut SC := DRet (mkSC 3 false 1 17 x0).

Lemma ao2_hist : forall c, hist_ok Lsplit Rao2 c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma ao2_doutD_ret : forall lg l co x b,
  doutD Lsplit Rao2 lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b. split; [unfold ct_dout; cbn; repeat split|]. exists DLine. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply ao2_hist|]. split; reflexivity.
Qed.

Lemma ao2_reach_c2 : Reach Rao2 (start Rao2 x0) (mkSC 2 false 1 17 x0).
Proof.
  assert (H1 : step Rao2 (start Rao2 x0) = SNext (mkSC 1 false 1 17 x0)).
  { vm_compute. reflexivity. }
  eapply reach_step; [exact H1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

(* from a return the run steps to the second call (pc 4), whose own step halts with ao2_pout's outcome *)
Lemma ao2_halts3 : forall (P Q : SC -> Prop) b l co x rc st,
  HaltsBefore Rao2 P Q (mkSC 3 b l co x) rc st ->
  (rc, st) = (if c2_tag x =? 2 then (0, hst 0 true fsB x)
              else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)).
Proof.
  intros P Q b l co x rc st H.
  inversion H as [c0 rc0 st0 _ Hs|c0 c1 rc0 st0 _ Hs _ H1]; subst; cbn -[c2_tag] in Hs; [discriminate|].
  injection Hs as <-.
  inversion H1 as [c2 rc2 st2 _ Hs2|c2 c3 rc2 st2 _ Hs2 _ _]; subst; cbn -[c2_tag] in Hs2; [|discriminate].
  unfold ao2_pout in Hs2. injection Hs2 as <- <-. destruct (c2_tag x =? 2), b; reflexivity.
Qed.

Lemma ao2_hb3 : forall b l co x,
  HaltsBefore Rao2 (fun _ => False) (fun _ => True) (mkSC 3 b l co x)
    (fst (if c2_tag x =? 2 then (0, hst 0 true fsB x)
          else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)))
    (snd (if c2_tag x =? 2 then (0, hst 0 true fsB x)
          else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x))).
Proof.
  intros b l co x. eapply hb_more; [exact I|reflexivity|intros []|].
  apply hb_now; [exact I|]. cbn -[c2_tag]. unfold ao2_pout.
  destruct (c2_tag x =? 2), b; reflexivity.
Qed.

Theorem ao2_graded :
  GradedOut Eao2 Ocap2 Wtoy Rao2 d0 (RLoop 0) oao2A (VFails 1 false) (Some cap_msg) /\
  GradedOut Eao2 Ocap2 Wtoy Rao2 d0 (RLoop 0) oao2B VCompiles None.
Proof.
  split.
  - exists 1, (hst 1 false fsA x0). split.
    + eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
    + eapply la_retry; [discriminate|unfold max_passes; lia|].
      eapply lr_retry; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                       |discriminate|unfold max_passes; lia|].
      eapply lr_fail_last; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                           |discriminate|reflexivity].
  - exists 0, (hst 0 true fsB x0). split.
    + eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
    + change VCompiles with (verdict_of 0 true). eapply la_confirm.
      exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
Qed.

(* every conjunct of a split but the capacity one *)
Theorem ao2_pair : forall lg,
  exists ro fs c o o', LRunsAs Ocap2 Wtoy Lsplit Rao2 lg d0 ro fs /\
    LReach Lsplit Rao2 lg (start Rao2 (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rao2 lg c o /\ COut Lsplit Rao2 lg c o' /\
    GradedOut Eao2 Ocap2 Wtoy Rao2 d0 ro o (VFails 1 false) (Some cap_msg) /\
    GradedOut Eao2 Ocap2 Wtoy Rao2 d0 ro o' VCompiles None /\
    o = oao2A /\ NoCapOut Ocap2 Rao2 o'.
Proof.
  intros lg. destruct ao2_graded as [G1 G2].
  exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), oao2A, oao2B.
  split; [apply llp_first|].
  split; [exact (reach_lreach Lsplit Rao2 lg _ _ ao2_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply ao2_doutD_ret|].
  split; [exact G1|]. split; [exact G2|]. split; [reflexivity|].
  intros po (rc & st & Hh & ->). pose proof (ao2_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
  destruct (c2_tag x0 =? 2); injection Heq as -> ->; exact caperro_none.
Qed.

(* the run from a return with the bit set, where the files' tag is not 2, overflows on the same pass, after the
   second call *)
Theorem ao2_ret_cap : forall l co x, c2_tag x <> 2 ->
  ~ NoCapOut Ocap2 Rao2 (DRet (mkSC 3 true l co x)).
Proof.
  intros l co x Ht Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
  pose proof (ao2_hb3 true l co x) as H. rewrite (proj2 (Z.eqb_neq _ _) Ht) in H.
  exists 1, (hst 1 false fsA x). split; [exact H|reflexivity].
Qed.

Lemma ao2_own_cap : ~ NoCapOut Ocap2 Rao2 oao2A.
Proof. apply ao2_ret_cap. discriminate. Qed.

(* every outcome of a call: at the first call a return with some bit; at the second its own halt *)
Lemma ao2_cout : forall lg c o, COut Lsplit Rao2 lg c o ->
  (exists b, sc_pc c = 2%nat /\ o = DRet (mkSC 3 b (sc_line c) (sc_col c) (sc_io c))) \/
  (sc_pc c = 4%nat /\ exists rc st, ao2_pout (sc_bit c) (sc_io c) = Some (rc, st) /\ o = DHalt rc st).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|[|[|pc]]]]]; cbn in Hk; try discriminate; injection Hk as <-.
    + destruct o as [c'|rc st].
      * left. inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
        -- exists true. split; reflexivity.
        -- exfalso. apply Hnp. reflexivity.
      * exfalso. inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; try discriminate.
        injection Hs as <-. apply Hnp. reflexivity.
    + destruct o as [c'|rc st].
      * exfalso. inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn -[c2_tag] in Hs; discriminate.
      * right. split; [reflexivity|]. exists rc, st. split; [|reflexivity].
        inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn -[c2_tag] in Hs; [|discriminate].
        unfold ao2_pout in Hs |- *. injection Hs as <- <-. cbn -[c2_tag]. destruct (c2_tag x =? 2), b; reflexivity.
  - destruct Hd as [[Hpc Ho] _]. cbn in Hpc. subst pc. left.
    destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho; [|destruct Ho].
    destruct Ho as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. exists b'. split; reflexivity.
Qed.

(* THE SENTINEL. Its proof states the capacity step itself (the bit-set return's run, through the second call,
   overflows where the files' tag is not 2), that where the tag is 2 both returns halt alike, and that the second
   call has one outcome *)
Theorem ao2_no_split : forall lg d,
  ~ DecisionSplit Eao2 Ocap2 Wtoy Lsplit Rao2 lg d /\ ~ DecisionSplitV Eao2 Ocap2 Wtoy Lsplit Rao2 lg d.
Proof.
  intros lg d.
  assert (Hn : forall ro l co x b v e, NoCapOut Ocap2 Rao2 (DRet (mkSC 3 b l co x)) ->
            GradedOut Eao2 Ocap2 Wtoy Rao2 d ro (DRet (mkSC 3 b l co x)) v e ->
            GradedOut Eao2 Ocap2 Wtoy Rao2 d ro (DRet (mkSC 3 false l co x)) v e).
  { intros ro l co x b v e Hk G. destruct (c2_tag x =? 2) eqn:Et.
    - destruct G as (rc & st & Hh & Hm). pose proof (ao2_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
      rewrite Et in Heq. injection Heq as -> ->.
      pose proof (ao2_hb3 false l co x) as H. rewrite Et in H.
      exists 0, (hst 0 true fsB x). split; [exact H|exact Hm].
    - destruct b; [|exact G]. exfalso. apply (Hk (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
      pose proof (ao2_hb3 true l co x) as H. rewrite Et in H.
      exists 1, (hst 1 false fsA x). split; [exact H|reflexivity]. }
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rao2 lg c o -> COut Lsplit Rao2 lg c o' ->
            GradedOut Eao2 Ocap2 Wtoy Rao2 d ro o v e -> GradedOut Eao2 Ocap2 Wtoy Rao2 d ro o' v' e' ->
            NoCapOut Ocap2 Rao2 o -> NoCapOut Ocap2 Rao2 o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (ao2_cout lg c o Hc) as [[b [Hp ->]]|[Hp (rc & st & Hr & ->)]];
    destruct (ao2_cout lg c o' Hc') as [[b' [Hp' ->]]|[Hp' (rc' & st' & Hr' & ->)]];
    try (rewrite Hp in Hp'; discriminate Hp').
    - exact (graded_out_functional Eao2 Ocap2 Wtoy Rao2 (ct_fuel _ _ _ _) d ro _ v e v' e'
               (Hn ro _ _ _ b v e Hk G1) (Hn ro _ _ _ b' v' e' Hk' G2)).
    - rewrite Hr in Hr'. injection Hr' as <- <-.
      exact (graded_out_functional Eao2 Ocap2 Wtoy Rao2 (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem ao2_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Eao2 Ocap2 Wtoy Lsplit Rao2 lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Eao2 Ocap2 Wtoy Lsplit Rao2 lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (ao2_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (ao2_no_split lg d) Hs).
Qed.

(* ---------------------------------------------------------------- §O (i): an overflow after every event *)

(* §O (i) (version 21, part 2; review 20, R20K-1 LOW; brief §2.1): AN OVERFLOW ON THE SPLIT PASS AFTER THE SPAN'S
   RETURN AND AFTER ONE EVENT OF EVERY KIND, AT A DECISION CALL OF EVERY KIND. §O (g)'s Rao halts at its return and
   §O (h)'s Rao2 passes one decision call first, so SplitPass's DRet case read only up to the next page builder entry
   or exit, decision return, dispatch point or stack event (review 20's plant P1: HaltsBefore R (fun y => PageStart R
   y \/ PageEnd R y \/ DecRet R y \/ dispatch R y <> None \/ lev R y <> None) ...) kept every Sentinels.v statement
   true, refused only at Proofs.v's nocap_graded_confirm, a proof shape, and Check.v's SplitPass_eq pin [M:
   ~/.cache/lp-ai0c/review20/killmeaning/ws/P1, probes/PageBoundProbe.v]. The shape is realistic [R: pdftex.web
   l.29964-29967, l.29990]: hmode+par_end runs end_graf, whose line_break(false) returns, and then "if mode=vmode
   then build_page", so after a top-level paragraph's return a later \edef's overflow lies behind a page builder
   entry. Rao3 k: pc 0 the start, pc 1 the body start (a dispatch point), pc 2 a decision call of the kind k, whose own
   decision returns with the bit set (pc 3, a return of the kind k; dout gives either bit), then pc 4 to pc 16 one
   configuration of each observation field's each case (ao3_events: dispatch's big_switch and reswitch points, lev's
   push and pop, scan's argument end, pb's entry and exit, dret of each kind, dcall of each kind, the last at pc 16),
   whose step halts: with the bit set and the files' tag not 2 a main-memory overflow (rc 1, cap_msg, fsA), else the
   compiling halt (fsB) (ao3_hb_late, ao3_hb3, ao3_halts3). The later calls (pc 14 to 16) have no doutD outcome and
   pdfTeX's own outcome there is a halt (ao3_cout). Graded in the loop's pass 0, pdfTeX's own outcome and the
   bit-clear return are VFails 1 false with cap_msg and VCompiles (ao3_graded): every conjunct of a split but the
   capacity one holds, at a call of the kind k (ao3_pair), and pdfTeX's own outcome is not NoCapOut (ao3_own_cap,
   from ao3_ret_cap). No DecisionSplit or DecisionSplitV holds on any document at any legality, for every k
   (ao3_no_split, whose proof states the capacity step through every event itself): no KILL (ao3_no_kill).
   WEAKENINGS: SplitPass's DRet case read only up to the next event of any one kind or any union of kinds (P1,
   nocapcall, nocapscan: table (B)'s B9) and NoCapOut asked at DLine calls only (nocapkind: B17); under each ao3_pair
   is a DecisionSplit and a DecisionSplitV on d0, so ao3_no_split's statement is false [M:
   ~/.cache/lp-ai0c/v21/coq/plants/, probes/; probes/EventProbe21.v, a definitional probe over every event cell]. *)

Definition ao3_out (b : bool) (x : io) : Z * state :=
  if c2_tag x =? 2 then (0, hst 0 true fsB x)
  else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x).

Definition ao3_step (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | 1%nat => SNext (mkSC 2 false (sc_line c) (sc_col c) (sc_io c))
  | 2%nat => SNext (mkSC 3 true (sc_line c) (sc_col c) (sc_io c))
  | pc => if Nat.ltb pc 16 then SNext (mkSC (S pc) (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
          else if Nat.eqb pc 16 then SHalted (fst (ao3_out (sc_bit c) (sc_io c))) (snd (ao3_out (sc_bit c) (sc_io c)))
          else SStuck StFuel (halt_st (sc_io c))
  end.

Definition ao3_dispatch (c : SC) : option (option (Z * Z * Z)) :=
  if Nat.eqb (sc_pc c) 1 then Some None else if Nat.eqb (sc_pc c) 4 then Some None
  else if Nat.eqb (sc_pc c) 5 then Some (Some (0, 0, 0)) else None.
Definition ao3_lev (c : SC) : option LevelEvent :=
  if Nat.eqb (sc_pc c) 6 then Some (EvPush LvTerminal 0)
  else if Nat.eqb (sc_pc c) 7 then Some (EvPop LvTerminal 0) else None.
Definition ao3_scan (c : SC) : option (Z * list Z * bool) :=
  if Nat.eqb (sc_pc c) 8 then Some (0, [], false) else None.
Definition ao3_pb (c : SC) : option bool :=
  if Nat.eqb (sc_pc c) 9 then Some true else if Nat.eqb (sc_pc c) 10 then Some false else None.
Definition ao3_dret (k : DKind) (c : SC) : option DKind :=
  if Nat.eqb (sc_pc c) 3 then Some k else if Nat.eqb (sc_pc c) 11 then Some DLine
  else if Nat.eqb (sc_pc c) 12 then Some DPage else if Nat.eqb (sc_pc c) 13 then Some DSplit else None.
Definition ao3_dcall (k : DKind) (c : SC) : option DKind :=
  if Nat.eqb (sc_pc c) 2 then Some k else if Nat.eqb (sc_pc c) 14 then Some DLine
  else if Nat.eqb (sc_pc c) 15 then Some DPage else if Nat.eqb (sc_pc c) 16 then Some DSplit else None.

Definition Rao3 (k : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) ao3_step ao3_dispatch ao3_lev ao3_scan ao3_pb (ao3_dret k) (ao3_dcall k)
        (ct_dout ao_ret ao_halt)
        (fun _ _ => False).
Definition Eao3 : Engine := Ec (ct_fin ao_own ao_hout ao2_cont ao2_pout).

Definition oao3A : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition oao3B : DOut SC := DRet (mkSC 3 false 1 17 x0).

Section EventToy.
Variable k : DKind.

(* the path from the return (pc 3) to the halt (pc 16's step) passes one configuration of every observation field's
   every case: dispatch's big_switch and reswitch points, lev's push and pop, scan's argument end, pb's entry and exit,
   dret's three kinds, dcall's three kinds (the last, pc 16, the halting configuration) *)
Lemma ao3_events : forall b l co x,
  dispatch (Rao3 k) (mkSC 4 b l co x) = Some None /\ dispatch (Rao3 k) (mkSC 5 b l co x) = Some (Some (0, 0, 0)) /\
  lev (Rao3 k) (mkSC 6 b l co x) = Some (EvPush LvTerminal 0) /\
  lev (Rao3 k) (mkSC 7 b l co x) = Some (EvPop LvTerminal 0) /\
  scan (Rao3 k) (mkSC 8 b l co x) = Some (0, [], false) /\
  pb (Rao3 k) (mkSC 9 b l co x) = Some true /\ pb (Rao3 k) (mkSC 10 b l co x) = Some false /\
  dret (Rao3 k) (mkSC 11 b l co x) = Some DLine /\ dret (Rao3 k) (mkSC 12 b l co x) = Some DPage /\
  dret (Rao3 k) (mkSC 13 b l co x) = Some DSplit /\
  dcall (Rao3 k) (mkSC 14 b l co x) = Some DLine /\ dcall (Rao3 k) (mkSC 15 b l co x) = Some DPage /\
  dcall (Rao3 k) (mkSC 16 b l co x) = Some DSplit.
Proof. intros b l co x. repeat split. Qed.

(* from pc 3 on, each step moves to the next program point up to pc 16, whose step halts with ao3_out's outcome *)
Lemma ao3_step_late : forall pc b l co x, (3 <= pc)%nat ->
  step (Rao3 k) (mkSC pc b l co x) =
  if Nat.ltb pc 16 then SNext (mkSC (S pc) b l co x)
  else if Nat.eqb pc 16 then SHalted (fst (ao3_out b x)) (snd (ao3_out b x)) else SStuck StFuel (halt_st x).
Proof. intros [|[|[|pc]]] b l co x H; try lia; reflexivity. Qed.

Lemma ao3_hist : forall c, hist_ok Lsplit (Rao3 k) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma ao3_doutD_ret : forall lg l co x b,
  doutD Lsplit (Rao3 k) lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b. split; [unfold ct_dout; cbn; repeat split|]. exists k. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply ao3_hist|]. split; reflexivity.
Qed.

Lemma ao3_reach_c2 : Reach (Rao3 k) (start (Rao3 k) x0) (mkSC 2 false 1 17 x0).
Proof.
  assert (H1 : step (Rao3 k) (start (Rao3 k) x0) = SNext (mkSC 1 false 1 17 x0)).
  { vm_compute. reflexivity. }
  eapply reach_step; [exact H1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

(* the run from a return: thirteen steps through every event, then the halt with ao3_out's outcome *)
Lemma ao3_hb_late : forall j b l co x, (j <= 13)%nat ->
  HaltsBefore (Rao3 k) (fun _ => False) (fun _ => True) (mkSC (16 - j) b l co x) (fst (ao3_out b x)) (snd (ao3_out b x)).
Proof.
  induction j as [|j IH]; intros b l co x Hj.
  - apply hb_now; [exact I|]. rewrite ao3_step_late by lia. reflexivity.
  - apply hb_more with (c1 := mkSC (16 - j) b l co x); [exact I| |intros []|apply IH; lia].
    rewrite ao3_step_late by lia. destruct (Nat.ltb_spec (16 - S j) 16); [|lia].
    replace (S (16 - S j)) with (16 - j)%nat by lia. reflexivity.
Qed.

Lemma ao3_hb3 : forall b l co x,
  HaltsBefore (Rao3 k) (fun _ => False) (fun _ => True) (mkSC 3 b l co x) (fst (ao3_out b x)) (snd (ao3_out b x)).
Proof. intros b l co x. exact (ao3_hb_late 13 b l co x ltac:(lia)). Qed.

Lemma ao3_halts3 : forall (P Q : SC -> Prop) b l co x rc st,
  HaltsBefore (Rao3 k) P Q (mkSC 3 b l co x) rc st -> (rc, st) = ao3_out b x.
Proof.
  intros P Q b l co x rc st H.
  destruct (halts_functional (Rao3 k) _ _ _ _ _ _ _ _ _ H (ao3_hb3 b l co x)) as [-> ->].
  destruct (ao3_out b x). reflexivity.
Qed.

(* the decision calls: pc 2 (of the kind k, its outcomes returns), and pc 14, 15, 16 (no doutD outcome; pdfTeX's own
   outcome a halt) *)
Lemma ao3_dcall_cases : forall c k', dcall (Rao3 k) c = Some k' ->
  sc_pc c = 2%nat \/ sc_pc c = 14%nat \/ sc_pc c = 15%nat \/ sc_pc c = 16%nat.
Proof.
  intros [pc b l co x] k' H. change (ao3_dcall k (mkSC pc b l co x) = Some k') in H. unfold ao3_dcall in H.
  change (sc_pc (mkSC pc b l co x)) with pc in H |- *.
  destruct (Nat.eqb_spec pc 2); [left; exact e|].
  destruct (Nat.eqb_spec pc 14); [right; left; exact e|].
  destruct (Nat.eqb_spec pc 15); [right; right; left; exact e|].
  destruct (Nat.eqb_spec pc 16); [right; right; right; exact e|]. discriminate.
Qed.

Lemma ao3_dret_late : forall pc b l co x, (14 <= pc)%nat -> dret (Rao3 k) (mkSC pc b l co x) = None.
Proof.
  intros pc b l co x H. change (ao3_dret k (mkSC pc b l co x) = None). unfold ao3_dret.
  change (sc_pc (mkSC pc b l co x)) with pc.
  destruct (Nat.eqb_spec pc 3); [lia|]. destruct (Nat.eqb_spec pc 11); [lia|].
  destruct (Nat.eqb_spec pc 12); [lia|]. destruct (Nat.eqb_spec pc 13); [lia|]. reflexivity.
Qed.

Lemma ao3_no_late_ret : forall (Q : SC -> Prop) k' c c',
  Until (Rao3 k) (fun y => dret (Rao3 k) y = Some k') Q c c' -> (14 <= sc_pc c)%nat -> False.
Proof.
  intros Q k' c c' H. induction H as [c c1 _ Hs Hp|c c1 c' _ Hs _ _ IH]; intros Hpc;
    destruct c as [pc b l co x]; change (sc_pc (mkSC pc b l co x)) with pc in Hpc;
    rewrite (ao3_step_late pc b l co x ltac:(lia)) in Hs.
  - destruct (Nat.ltb_spec pc 16); [|destruct (Nat.eqb pc 16); discriminate].
    injection Hs as <-. rewrite (ao3_dret_late (S pc) b l co x ltac:(lia)) in Hp. discriminate.
  - destruct (Nat.ltb_spec pc 16); [|destruct (Nat.eqb pc 16); discriminate].
    injection Hs as <-. apply IH. cbn. lia.
Qed.

Lemma ao3_late_halt : forall (P Q : SC -> Prop) (pc : nat) (b : bool) (l co : Z) (x : io) (rc : Z) (st : state),
  (14 <= pc)%nat /\ (pc <= 16)%nat ->
  HaltsBefore (Rao3 k) P Q (mkSC pc b l co x) rc st -> (rc, st) = ao3_out b x.
Proof.
  intros P Q pc b l co x rc st Hpc H.
  assert (G : HaltsBefore (Rao3 k) (fun _ => False) (fun _ => True) (mkSC pc b l co x)
                (fst (ao3_out b x)) (snd (ao3_out b x))).
  { replace pc with (16 - (16 - pc))%nat by lia. apply ao3_hb_late. lia. }
  destruct (halts_functional (Rao3 k) _ _ _ _ _ _ _ _ _ H G) as [-> ->].
  destruct (ao3_out b x). reflexivity.
Qed.

(* every outcome of a call: at pc 2 a return with some bit; at pc 14, 15 or 16 pdfTeX's own halt *)
Lemma ao3_cout : forall lg c o, COut Lsplit (Rao3 k) lg c o ->
  (sc_pc c = 2%nat /\ exists b, o = DRet (mkSC 3 b (sc_line c) (sc_col c) (sc_io c))) \/
  (((14 <= sc_pc c)%nat /\ (sc_pc c <= 16)%nat) /\ o = DHalt (fst (ao3_out (sc_bit c) (sc_io c))) (snd (ao3_out (sc_bit c) (sc_io c)))).
Proof.
  intros lg [pc b l co x] o [[k' [Hk Ho]]|Hd].
  - destruct (ao3_dcall_cases _ _ Hk) as [Hp|Hp]; cbn in Hp.
    + subst pc. left. split; [reflexivity|]. destruct o as [c'|rc st].
      * inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
        -- exists true. reflexivity.
        -- exfalso. apply Hnp. cbn in Hk |- *. unfold ao3_dcall in Hk. cbn in Hk. injection Hk as <-. reflexivity.
      * exfalso. inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; try discriminate.
        injection Hs as <-. apply Hnp. cbn in Hk |- *. unfold ao3_dcall in Hk. cbn in Hk. injection Hk as <-. reflexivity.
    + right. assert (Hpc : (14 <= pc)%nat /\ (pc <= 16)%nat) by lia. split; [exact Hpc|].
      destruct o as [c'|rc st].
      * exfalso. exact (ao3_no_late_ret _ _ _ _ Ho ltac:(cbn; lia)).
      * cbn. pose proof (ao3_late_halt _ _ pc b l co x rc st Hpc Ho) as E. rewrite <- E. reflexivity.
  - destruct Hd as [[Hpc Ho] _]. cbn in Hpc. subst pc. left. split; [reflexivity|].
    destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho; [|destruct Ho].
    destruct Ho as (H1 & H2 & H3 & H4 & _). cbn in H1, H2, H3, H4. subst. exists b'. reflexivity.
Qed.

Theorem ao3_graded :
  GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d0 (RLoop 0) oao3A (VFails 1 false) (Some cap_msg) /\
  GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d0 (RLoop 0) oao3B VCompiles None.
Proof.
  split.
  - exists 1, (hst 1 false fsA x0). split; [exact (ao3_hb3 true 1 17 x0)|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                     |discriminate|unfold max_passes; lia|].
    eapply lr_fail_last; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                         |discriminate|reflexivity].
  - exists 0, (hst 0 true fsB x0). split; [exact (ao3_hb3 false 1 17 x0)|].
    change VCompiles with (verdict_of 0 true). eapply la_confirm.
    exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
Qed.

(* every conjunct of a split but the capacity one *)
Theorem ao3_pair : forall lg,
  exists ro fs c o o', LRunsAs Ocap2 Wtoy Lsplit (Rao3 k) lg d0 ro fs /\
    LReach Lsplit (Rao3 k) lg (start (Rao3 k) (pass_io Wtoy d0 fs)) c /\
    COut Lsplit (Rao3 k) lg c o /\ COut Lsplit (Rao3 k) lg c o' /\
    GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d0 ro o (VFails 1 false) (Some cap_msg) /\
    GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d0 ro o' VCompiles None /\
    o = oao3A /\ NoCapOut Ocap2 (Rao3 k) o' /\ dcall (Rao3 k) c = Some k.
Proof.
  intros lg. destruct ao3_graded as [G1 G2].
  exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), oao3A, oao3B.
  split; [apply llp_first|].
  split; [exact (reach_lreach Lsplit (Rao3 k) lg _ _ ao3_reach_c2)|].
  split; [left; exists k; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply ao3_doutD_ret|].
  split; [exact G1|]. split; [exact G2|]. split; [reflexivity|]. split; [|reflexivity].
  intros po (rc & st & Hh & ->). pose proof (ao3_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
  unfold ao3_out in Heq. destruct (c2_tag x0 =? 2); injection Heq as -> ->; exact caperro_none.
Qed.

(* the run from a return with the bit set, where the files' tag is not 2, overflows on the same pass, after every
   event *)
Theorem ao3_ret_cap : forall l co x, c2_tag x <> 2 ->
  ~ NoCapOut Ocap2 (Rao3 k) (DRet (mkSC 3 true l co x)).
Proof.
  intros l co x Ht Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
  pose proof (ao3_hb3 true l co x) as H. unfold ao3_out in H. rewrite (proj2 (Z.eqb_neq _ _) Ht) in H.
  exists 1, (hst 1 false fsA x). split; [exact H|reflexivity].
Qed.

Lemma ao3_own_cap : ~ NoCapOut Ocap2 (Rao3 k) oao3A.
Proof. apply ao3_ret_cap. discriminate. Qed.

(* THE SENTINEL. Its proof states the capacity step itself (the bit-set return's run, through every event, overflows
   where the files' tag is not 2), that where the tag is 2 both returns halt alike, and that each later call has one
   outcome *)
Theorem ao3_no_split : forall lg d,
  ~ DecisionSplit Eao3 Ocap2 Wtoy Lsplit (Rao3 k) lg d /\ ~ DecisionSplitV Eao3 Ocap2 Wtoy Lsplit (Rao3 k) lg d.
Proof.
  intros lg d.
  assert (Hn : forall ro l co x b v e, NoCapOut Ocap2 (Rao3 k) (DRet (mkSC 3 b l co x)) ->
            GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d ro (DRet (mkSC 3 b l co x)) v e ->
            GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d ro (DRet (mkSC 3 false l co x)) v e).
  { intros ro l co x b v e Hk G. destruct (c2_tag x =? 2) eqn:Et.
    - destruct G as (rc & st & Hh & Hm). pose proof (ao3_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
      unfold ao3_out in Heq. rewrite Et in Heq. injection Heq as -> ->.
      pose proof (ao3_hb3 false l co x) as H. unfold ao3_out in H. rewrite Et in H.
      exists 0, (hst 0 true fsB x). split; [exact H|exact Hm].
    - destruct b; [|exact G]. exfalso. apply (Hk (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
      pose proof (ao3_hb3 true l co x) as H. unfold ao3_out in H. rewrite Et in H.
      exists 1, (hst 1 false fsA x). split; [exact H|reflexivity]. }
  assert (H : forall ro c o o' v e v' e', COut Lsplit (Rao3 k) lg c o -> COut Lsplit (Rao3 k) lg c o' ->
            GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d ro o v e -> GradedOut Eao3 Ocap2 Wtoy (Rao3 k) d ro o' v' e' ->
            NoCapOut Ocap2 (Rao3 k) o -> NoCapOut Ocap2 (Rao3 k) o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (ao3_cout lg c o Hc) as [[Hp [b ->]]|[Hp ->]];
    destruct (ao3_cout lg c o' Hc') as [[Hp' [b' ->]]|[Hp' ->]]; try lia.
    - exact (graded_out_functional Eao3 Ocap2 Wtoy (Rao3 k) (ct_fuel _ _ _ _) d ro _ v e v' e'
               (Hn ro _ _ _ b v e Hk G1) (Hn ro _ _ _ b' v' e' Hk' G2)).
    - exact (graded_out_functional Eao3 Ocap2 Wtoy (Rao3 k) (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem ao3_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Eao3 Ocap2 Wtoy Lsplit (Rao3 k) lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Eao3 Ocap2 Wtoy Lsplit (Rao3 k) lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (ao3_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (ao3_no_split lg d) Hs).
Qed.

End EventToy.

(* ---------------------------------------------------------------- §O (j): the direction *)

(* §O (j) (version 21, part 2; review 20, R20K-2 LOW; brief §2.1): THE DIRECTION: AN OVERFLOW ON THE SPLIT PASS
   AFTER A doutD RETURN THAT IS NOT pdfTeX's OWN. §O (g)'s ao70 mirrored (review 20's DrSentinel.v and DirProbe.v):
   pdfTeX's own decision returns with the bit CLEAR (dr_own_ret) and its pass compiles; the bit-set return, a doutD
   outcome only (dr_not_own, dr_doutD_A), overflows main memory on the same pass, leaving fsA, from which every pass
   fails (dr_ret_cap, dr_graded). Every conjunct of a split but the capacity one holds (dr_pair), and no DecisionSplit
   or DecisionSplitV holds on any document at any legality (dr_no_split): no KILL (dr_no_kill). dout (g) trusts out,
   for the PASS, a decision outcome that overflows where pdfTeX's own does not; this is that direction at a return.
   WEAKENING, NoCapOut not asked of a doutD return that is not pdfTeX's own (review 20's DIR: NoCapOut o \/ (~ OwnOut R
   c o /\ exists c1, o = DRet c1)): dr_pair is then a DecisionSplit and a DecisionSplitV on d0 and dr_no_split's
   statement is false [M: ~/.cache/lp-ai0c/v21/coq/plants/DIR, its probe]. Table (B)'s B10 to B13 cross the
   direction with the form: cap_no_split, pdfTeX's own halt (d1) and a doutD halt (d0); ao_no_split, pdfTeX's own
   return; dr_no_split, a doutD return. *)

Definition dr_own (_ : io) : option bool := Some false.
Definition dr_cont (b : bool) (x : io) : option (Z * state) :=
  Some (if c2_tag x =? 1 then (1, hst 1 false fsA x)
        else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)).
Definition Rdr : Resumable := Rc dr_own ao_hout dr_cont ao_pout ao_ret ao_halt.
Definition Edr : Engine := Ec (ct_fin dr_own ao_hout dr_cont ao_pout).

Definition odrA : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition odrB : DOut SC := DRet (mkSC 3 false 1 17 x0).

Lemma dr_reach_c2 : Reach Rdr (start Rdr x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call dr_own ao_hout dr_cont ao_pout ao_ret ao_halt d0 _ 1 17 pos_d0). Qed.

(* pdfTeX's own outcome at the call is the return with the bit CLEAR; the bit-set return is a doutD outcome only *)
Lemma dr_own_ret : OwnOut Rdr (mkSC 2 false 1 17 x0) odrB.
Proof. exists DLine. split; [reflexivity|]. apply until_one; [exact I|reflexivity|reflexivity]. Qed.

Lemma dr_not_own : ~ OwnOut Rdr (mkSC 2 false 1 17 x0) odrA.
Proof.
  intros [k [Hk Ho]]. cbn in Hk. injection Hk as <-.
  inversion Ho as [c1 c2 Hq Hs Hp|c1 c2 c3 Hq Hs Hnp Hu].
  - cbn in Hs. inversion Hs.
  - cbn in Hs. inversion Hs as [Hc2]. rewrite <- Hc2 in Hnp. apply Hnp. reflexivity.
Qed.

Lemma dr_doutD_A : forall lg, doutD Lsplit Rdr lg (mkSC 2 false 1 17 x0) odrA.
Proof. intros lg. apply (ct_doutD_ret dr_own ao_hout dr_cont ao_pout ao_ret ao_halt). exact I. Qed.

Theorem dr_graded :
  GradedOut Edr Ocap2 Wtoy Rdr d0 (RLoop 0) odrA (VFails 1 false) (Some cap_msg) /\
  GradedOut Edr Ocap2 Wtoy Rdr d0 (RLoop 0) odrB VCompiles None.
Proof.
  split.
  - exists 1, (hst 1 false fsA x0). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                     |discriminate|unfold max_passes; lia|].
    eapply lr_fail_last; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                         |discriminate|reflexivity].
  - exists 0, (hst 0 true fsB x0). split; [apply hb_now; [exact I|reflexivity]|].
    change VCompiles with (verdict_of 0 true). eapply la_confirm.
    exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
Qed.

(* every conjunct of a split but the capacity one; the overflowing outcome is a doutD return that is not pdfTeX's
   own *)
Theorem dr_pair : forall lg,
  exists ro fs c o o', LRunsAs Ocap2 Wtoy Lsplit Rdr lg d0 ro fs /\
    LReach Lsplit Rdr lg (start Rdr (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rdr lg c o /\ COut Lsplit Rdr lg c o' /\
    GradedOut Edr Ocap2 Wtoy Rdr d0 ro o (VFails 1 false) (Some cap_msg) /\
    GradedOut Edr Ocap2 Wtoy Rdr d0 ro o' VCompiles None /\
    o = odrA /\ ~ OwnOut Rdr c o /\ doutD Lsplit Rdr lg c o /\ OwnOut Rdr c o' /\ NoCapOut Ocap2 Rdr o'.
Proof.
  intros lg. destruct dr_graded as [G1 G2].
  exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), odrA, odrB.
  split; [apply llp_first|].
  split; [exact (reach_lreach Lsplit Rdr lg _ _ dr_reach_c2)|].
  split; [right; apply dr_doutD_A|]. split; [left; exact dr_own_ret|].
  split; [exact G1|]. split; [exact G2|]. split; [reflexivity|].
  split; [exact dr_not_own|]. split; [apply dr_doutD_A|]. split; [exact dr_own_ret|].
  intros po (rc & st & Hh & ->).
  inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs;
    try discriminate; injection Hs as <- <-; exact caperro_none.
Qed.

(* the run from a return with the bit set overflows on the same pass, whatever the files *)
Theorem dr_ret_cap : forall l co x, ~ NoCapOut Ocap2 Rdr (DRet (mkSC 3 true l co x)).
Proof.
  intros l co x Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
  exists 1, (hst 1 false fsA x). split; [|reflexivity].
  apply hb_now; [exact I|]. cbn -[c2_tag]. unfold dr_cont. destruct (c2_tag x =? 1); reflexivity.
Qed.

Lemma dr_cout : forall lg c o, COut Lsplit Rdr lg c o ->
  exists b, o = DRet (mkSC 3 b (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
    destruct o as [c'|rc st].
    + inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
      * exists false. reflexivity.
      * exfalso. apply Hnp. reflexivity.
    + inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; try discriminate.
      injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - destruct (ct_doutD dr_own ao_hout dr_cont ao_pout ao_ret ao_halt lg _ o Hd) as [_ Ho].
    destruct o as [c'|rc st]; [|destruct Ho]. destruct Ho as [-> _]. exists (sc_bit c'). reflexivity.
Qed.

Lemma dr_halts3 : forall (P Q : SC -> Prop) b l co x rc st,
  HaltsBefore Rdr P Q (mkSC 3 b l co x) rc st ->
  (rc, st) = (if c2_tag x =? 1 then (1, hst 1 false fsA x)
              else if b then (1, hst 1 false fsA x) else (0, hst 0 true fsB x)).
Proof.
  intros P Q b l co x rc st H.
  inversion H as [c0 rc0 st0 _ Hs|c0 c1 rc0 st0 _ Hs _ _]; subst; cbn -[c2_tag] in Hs; [|discriminate].
  unfold dr_cont in Hs. injection Hs as <- <-. destruct (c2_tag x =? 1), b; reflexivity.
Qed.

(* THE SENTINEL. Its proof states the capacity step itself (the bit-set return's run overflows), and that where the
   files' tag is 1 both returns halt alike *)
Theorem dr_no_split : forall lg d,
  ~ DecisionSplit Edr Ocap2 Wtoy Lsplit Rdr lg d /\ ~ DecisionSplitV Edr Ocap2 Wtoy Lsplit Rdr lg d.
Proof.
  intros lg d.
  assert (Hn : forall ro l co x b v e, NoCapOut Ocap2 Rdr (DRet (mkSC 3 b l co x)) ->
            GradedOut Edr Ocap2 Wtoy Rdr d ro (DRet (mkSC 3 b l co x)) v e ->
            GradedOut Edr Ocap2 Wtoy Rdr d ro (DRet (mkSC 3 false l co x)) v e).
  { intros ro l co x b v e Hk G. destruct (c2_tag x =? 1) eqn:Et.
    - destruct G as (rc & st & Hh & Hm). pose proof (dr_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
      rewrite Et in Heq. injection Heq as -> ->.
      exists 1, (hst 1 false fsA x). split; [|exact Hm].
      apply hb_now; [exact I|]. cbn -[c2_tag]. unfold dr_cont. rewrite Et. reflexivity.
    - destruct b; [|exact G]. exfalso. apply (Hk (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
      exists 1, (hst 1 false fsA x). split; [|reflexivity].
      apply hb_now; [exact I|]. cbn -[c2_tag]. unfold dr_cont. rewrite Et. reflexivity. }
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rdr lg c o -> COut Lsplit Rdr lg c o' ->
            GradedOut Edr Ocap2 Wtoy Rdr d ro o v e -> GradedOut Edr Ocap2 Wtoy Rdr d ro o' v' e' ->
            NoCapOut Ocap2 Rdr o -> NoCapOut Ocap2 Rdr o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (dr_cout lg c o Hc) as [b ->]. destruct (dr_cout lg c o' Hc') as [b' ->].
    exact (graded_out_functional Edr Ocap2 Wtoy Rdr (ct_fuel _ _ _ _) d ro _ v e v' e'
             (Hn ro _ _ _ b v e Hk G1) (Hn ro _ _ _ b' v' e' Hk' G2)). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem dr_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Edr Ocap2 Wtoy Lsplit Rdr lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Edr Ocap2 Wtoy Lsplit Rdr lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (dr_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (dr_no_split lg d) Hs).
Qed.

(* ---------------------------------------------------------------- §O (k): the split's pass *)

(* §O (k) (version 21, part 2; review 20, R20K-3 LOW; brief §2.1): THE SPLIT'S PASS. §O (g)'s Rao on d0's RETRY pass
   (ao_pair_retry): pdfTeX's own first pass overflows (rc 1, cap_msg) and leaves fsA, and the loop's pass 1 from fsA
   reaches the call again, where pdfTeX's own return overflows again and the bit-clear return compiles. So
   ao_no_split refuses NoCapOut not asked on a retry pass (review 20's RTY), as it refuses NoCapOut not asked on the
   first pass (ao_pair, at RLoop 0), and §O's cap_no_split NoCapOut not asked on the confirming pass (cap_pair_a and
   cap_pair_b, at RConfirm) [M: ~/.cache/lp-ai0c/v21/coq/plants/RTY, nocapfirst, nocapconfx, their probes]. *)

(* §O (g)'s Rao on d0's RETRY pass: pdfTeX's own first pass overflows and leaves fsA; the loop's pass 1, from fsA,
   reaches the call again, where pdfTeX's own return (the bit set) overflows again and the bit-clear return compiles:
   every conjunct of a split but the capacity one, on a retry pass *)
Theorem ao_pair_retry : forall lg,
  exists fs c o o', LRunsAs Ocap2 Wtoy Lsplit Rao lg d0 (RLoop 1) fs /\
    LReach Lsplit Rao lg (start Rao (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rao lg c o /\ COut Lsplit Rao lg c o' /\
    GradedOut Eao Ocap2 Wtoy Rao d0 (RLoop 1) o (VFails 1 false) (Some cap_msg) /\
    GradedOut Eao Ocap2 Wtoy Rao d0 (RLoop 1) o' VCompiles None /\
    ~ NoCapOut Ocap2 Rao o /\ NoCapOut Ocap2 Rao o'.
Proof.
  intros lg.
  assert (Hp0 : LPass Ocap2 Wtoy Lsplit Rao lg d0 (io_fs (w_doc_io Wtoy d0)) (PO 1 false (Some cap_msg) fsA)).
  { exists (mkSC 3 true 1 17 x0), 1, (hst 1 false fsA x0). split.
    - eapply rt_trans; [exact (reach_lreach Lsplit Rao lg _ _ ao_reach_c2)|].
      apply rt_step. left. reflexivity.
    - split; [left; reflexivity|reflexivity]. }
  assert (Hr : LRunsAs Ocap2 Wtoy Lsplit Rao lg d0 (RLoop 1) fsA).
  { eapply llp_next; [apply llp_first|exact Hp0|discriminate|unfold max_passes; lia]. }
  assert (Hreach : Reach Rao (start Rao (pass_io Wtoy d0 fsA)) (mkSC 2 false 1 17 (pass_io Wtoy d0 fsA))).
  { exact (ct_reach_call ao_own ao_hout ao_cont ao_pout ao_ret ao_halt d0 fsA 1 17 pos_d0). }
  exists fsA, (mkSC 2 false 1 17 (pass_io Wtoy d0 fsA)), (DRet (mkSC 3 true 1 17 (pass_io Wtoy d0 fsA))),
    (DRet (mkSC 3 false 1 17 (pass_io Wtoy d0 fsA))).
  split; [exact Hr|]. split; [exact (reach_lreach Lsplit Rao lg _ _ Hreach)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply (ct_doutD_ret ao_own ao_hout ao_cont ao_pout ao_ret ao_halt); exact I|].
  split.
  - exists 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_fail_last; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                         |discriminate|reflexivity].
  - split.
    + exists 0, (hst 0 true fsB (pass_io Wtoy d0 fsA)). split; [apply hb_now; [exact I|reflexivity]|].
      change VCompiles with (verdict_of 0 true). eapply la_confirm.
      exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
    + split; [apply ao_ret_cap; discriminate|].
      intros po (rc & st & Hh & ->).
      inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs;
        try discriminate; injection Hs as <- <-; exact caperro_none.
Qed.

(* ---------------------------------------------------------------- §R (i): the kind of the jump's call *)

(* §R (i) (version 21, part 2; review 20, R20P-1 LOW; brief §2.1): A dstuck CALL OF EVERY KIND ks REACHED ONLY
   THROUGH A JUMP AT A CALL OF EVERY KIND kj. Every jump of §R (b) to (h) is at a DLine call, so LTwinsHalt's dstuck
   conjunct asked only at configurations pdfTeX's own steps and jumps at DLine calls reach (review 20's wjk) kept
   every Sentinels.v statement true and was refused only at Proofs.v's no_pass_of_dstuck and the LTwinsHalt_eq pin
   [M: ~/.cache/lp-ai0c/review20/passmeaning/plants/wjk.layers, probes/JkindProbe.v]. Rjm kj ks: §R (h)'s Rjk k whose
   first call (pc 2) and its return (pc 3) are of the kind kj and whose second call (pc 4) is of the kind ks (so Rjk
   k is Rjm DLine k, but for the names); review 20's JmProbe.v (Rjm k k) over both kinds, by
   ~/.cache/lp-ai0c/v21/coq/gen/splice_sent21.py. Kjm kj ks, Kjk's kernel, a treatment that decides d1 READY
   (kjm_treatment, kjm_decides). On d1 the dstuck call is of the kind ks (dsjm_kind), reached only through the jump
   at the call of the kind kj (dsjm_jump_kind, dsjm_jump_reach; dsjm_own_clean), on a pass after the first
   (dsjm_first_clean), at LegalAll only (dsjm_no_chosen, dsjm_chosen_clean), and pdfTeX's own outcome there is a halt
   (dsjm_own_halt). No PASS lists d1 under Rjm kj ks at LegalAll, for every kj and ks (dsjm_no_pass). WEAKENING wjk
   (at kj = DPage, any ks): Kjm meets every other conjunct of the PASS on [d1] (dsjm_weak), and the planted conjunct
   by dsjm_own_clean, so dsjm_no_pass's statement is false [M: ~/.cache/lp-ai0c/v21/coq/plants/wjk, its probe]. *)

Definition rjm_dout (lg : Legality) (c : SC) (o : DOut SC) : Prop :=
  ct_dout rg_ret rg_halt lg c o /\
  (lg = LegalAll \/ match o with DRet c' => sc_bit c' = pre_bit (io_stdin (sc_io c)) | DHalt _ _ => True end).

Definition Rjm (kj ks : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step rg_own rg_hout rgl_cont rgl_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some kj | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some kj | 4%nat => Some ks | _ => None end)
        rjm_dout
        (fun lg c => lg = LegalAll /\ sc_pc c = 4%nat /\ io_fs (sc_io c) <> []).

Section JumpKindToyM.
Variables kj ks : DKind.

Lemma rjm_halts_from_start : forall x,
  HaltsBefore (Rjm kj ks) (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rgl_cont rgl_pout x)) (snd (ct_fin rg_own rg_hout rgl_cont rgl_pout x)).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rgl_cont, rgl_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
Qed.

Lemma rjm_ai7 : ai7_agrees_stmt Ergl (Rjm kj ks).
Proof.
  unfold Ergl. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- <-.
        exact (rjm_halts_from_start x).
    + intros H.
      destruct (halts_functional (Rjm kj ks) _ _ _ _ _ _ _ _ _ H (rjm_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rgl_cont rgl_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgl_cont rgl_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgl_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgl_cont rgl_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (rjm_halts_from_start x) _ _ H).
Qed.

Lemma rjm_height : forall c c1, step (Rjm kj ks) c = SNext c1 -> HeightStep Lsplit (Rjm kj ks) c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma rjm_lev : lev_coherent_stmt Lsplit (Rjm kj ks).
Proof. intros x c c1 _ Hs. exact (rjm_height c c1 Hs). Qed.

Lemma rjm_hist : forall c, hist_ok Lsplit (Rjm kj ks) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma rjm_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit (Rjm kj ks) lg (LReached Wtoy Lsplit (Rjm kj ks) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjm kj ks) lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (rjm_height c c1 Hs). Qed.

Lemma rjm_start_not_body : forall d x, ~ BodyStart Lsplit (Rjm kj ks) d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma rjm_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step (Rjm kj ks) (start (Rjm kj ks) (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit (Rjm kj ks) d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma rjm_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rjm kj ks) (BodyStart Lsplit (Rjm kj ks) d) (fun _ => True) (start (Rjm kj ks) (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (rjm_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma rjm_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rjm kj ks) (BodyStart Lsplit (Rjm kj ks) d) (fun _ => True) (start (Rjm kj ks) (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (rjm_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma rjm_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rjm kj ks) (BodyStart Lsplit (Rjm kj ks) cfg) (fun _ => True) (start (Rjm kj ks) (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until (Rjm kj ks) (BodyStart Lsplit (Rjm kj ks) cfg) (fun y => ~ BodyStart Lsplit (Rjm kj ks) d y) (start (Rjm kj ks) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (rjm_body_first d fs c bl bc E H) as ->.
  destruct (rjm_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply rjm_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma rjm_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rjm kj ks) (BodyStart Lsplit (Rjm kj ks) cfg) (fun _ => True) (start (Rjm kj ks) (pass_io Wtoy d fs)) c ->
  Until (Rjm kj ks) (BodyStart Lsplit (Rjm kj ks) cfg) (fun y => ~ DecCall (Rjm kj ks) y) (start (Rjm kj ks) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (rjm_body_first d fs c bl bc E H) as ->.
  destruct (rjm_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k0 Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of (Rjm kj ks): at the first call (pc 2), a return at pc 3 with the call's position and io;
   the second call (pc 4) has none *)
Lemma rjm_doutD : forall lg c o, doutD Lsplit (Rjm kj ks) lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[[Hpc Ho] _] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & _). subst. reflexivity.
Qed.

(* at LegalAll every return of the first call is a doutD outcome; at LegalChosen only pdfTeX's own (the bit the
   document's preamble bit) *)
Lemma rjm_doutD_ret : forall l co x b,
  doutD Lsplit (Rjm kj ks) LegalAll (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros l co x b. split; [split; [unfold ct_dout; cbn; repeat split|left; reflexivity]|]. exists kj. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply rjm_hist|]. split; reflexivity.
Qed.

(* what a pdfTeX_L run of (Rjm kj ks) from a pass's start reaches: the call family's CR, for rg2's functions *)
Lemma rjm_cr_jump : forall lg x c c', CR rg_own rgl_cont rg_ret x c -> doutD Lsplit (Rjm kj ks) lg c (DRet c') ->
  CR rg_own rgl_cont rg_ret x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (rjm_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact I|]. split; assumption.
Qed.

Lemma rjm_cr_lreach : forall lg x c c', LReach Lsplit (Rjm kj ks) lg c c' -> CR rg_own rgl_cont rg_ret x c ->
  CR rg_own rgl_cont rg_ret x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step rg_own rg_hout rgl_cont rgl_pout rg_ret rg_halt x a b Hc Hs).
  - exact (rjm_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma rjm_lreach_cr : forall lg x c, LReach Lsplit (Rjm kj ks) lg (start (Rjm kj ks) x) c -> CR rg_own rgl_cont rg_ret x c.
Proof. intros lg x c H. exact (rjm_cr_lreach lg x _ _ H (ct_cr_start rg_own rg_hout rgl_cont rgl_pout rg_ret rg_halt x)). Qed.

(* every configuration a pdfTeX_L run of (Rjm kj ks) reaches halts *)
Lemma rjm_cr_halts : forall x c, CR rg_own rgl_cont rg_ret x c -> Halts (Rjm kj ks) c.
Proof.
  intros x c Hc.
  assert (H4 : forall b l co, Halts (Rjm kj ks) (mkSC 4 b l co x)).
  { intros b l co. exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H3 : forall b l co, Halts (Rjm kj ks) (mkSC 3 b l co x)).
  { intros b l co. destruct b.
    - destruct (H4 true l co) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall l co, Halts (Rjm kj ks) (mkSC 2 false l co x)).
  { intros l co. destruct (H3 (pre_bit (io_stdin x)) l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall l co, Halts (Rjm kj ks) (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - apply H3.
  - apply H4.
  - destruct H.
Qed.

(* a twinD pair of (Rjm kj ks) is two returns of the first call with the same position and io *)
Lemma rjm_twin_pos : forall lg c c', twinD Lsplit (Rjm kj ks) lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[kt [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit (Rjm kj ks) lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|pc]]]]] b l co x]; cbn in Hk0; try discriminate.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
        * injection Hs as <-. cbn. auto.
        * injection Hs as <-. exfalso. apply Hnp. injection Hk0 as <-. reflexivity.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs; discriminate.
    - destruct (rjm_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma rjm_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit (Rjm kj ks) lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (rjm_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma rjm_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit (Rjm kj ks) lg (LReached Wtoy Lsplit (Rjm kj ks) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjm kj ks) lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (rjm_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit (Rjm kj ks) lg c c' Hs) as [<-|[[k0 Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

(* Krg2's kernel over (Rjm kj ks) (its keys are program points, so it reads no kind): Post to the first call; at it, Post to the return, whose γ holds both
   returns (it reads no bit); at the return a branching case, the compiling halt (the bit clear) or
   a continuation to the second call (the bit set); at the second call the compiling halt *)
Definition Kjm : Kernel Lsplit (Rjm kj ks) :=
  mkKernel Lsplit (Rjm kj ks) nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit (Rjm kj ks) d c)
    (fun d => mkInst (e_rev Ergl) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kjm_decides : decide_doc Lsplit (Rjm kj ks) Kjm d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma kjm_obligations : Obligations Ergl Oh Wtoy Lsplit (Rjm kj ks) Kjm.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rjm_ai7.
  - exact rjm_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply rjm_hist|split]].
      * apply until_one; [split; [apply rjm_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists kj. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply rjm_hist|split]].
      * apply until_one; [split; [apply rjm_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists kj. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply rjm_hist|split]].
        -- apply until_one; [split; [apply rjm_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists ks. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true [aux1] x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (rjm_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply rjm_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kjm_design : DesignRequirements Wtoy Lsplit (Rjm kj ks) Kjm.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k0 args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kjm_calls : forall lg, CallsCovered Oh Lsplit (Rjm kj ks) lg (LReached Wtoy Lsplit (Rjm kj ks) lg) Kjm.
Proof.
  intros lg B ph c u cs r o _ Hpc [k0 Hk] Hcut Hlk Hsel Hd.
  destruct (rjm_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph pc.
  cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Ho. reflexivity.
Qed.

Theorem kjm_treatment : forall lg,
  Treatment Ergl Oh Wtoy Lsplit (Rjm kj ks) lg (LReached Wtoy Lsplit (Rjm kj ks) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjm kj ks) lg)) Kjm.
Proof.
  intros lg. split; [exact kjm_obligations|]. split; [exact kjm_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjm_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply rjm_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply rjm_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply rjm_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjm_kparse_after d cfg B fs c Hp H)|].
  exact (kjm_calls lg).
Qed.


Lemma dsjm_reaches_body : ReachesBody Wtoy Lsplit (Rjm kj ks) Kjm d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (rjm_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (rjm_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (rjm_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (rjm_c1_body_start d1 fs 1 17 pos_d1)).
Qed.


(* on d1, pdfTeX's own steps never reach the second call, on any pass *)
Lemma dsjm_own_clean : forall lg fs c, Reach (Rjm kj ks) (start (Rjm kj ks) (pass_io Wtoy d1 fs)) c -> ~ dstuck (Rjm kj ks) lg c.
Proof.
  intros lg fs c H.
  assert (Hinv : forall x, pre_bit (io_stdin x) = false -> forall a b, Reach (Rjm kj ks) a b ->
            (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
            (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat).
  { intros x Hb a b Hr. induction Hr as [a|a a1 b Hs _ IH]; intros Ha; [exact Ha|apply IH].
    destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - injection Hs as <-. cbn. split; [reflexivity|left; lia].
    - rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    - destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    - destruct Hp as [Hp|[Hp _]]; lia. }
  destruct (Hinv (pass_io Wtoy d1 fs) eq_refl _ _ H (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [_ Hp].
  unfold dstuck, Rjm. cbn. intros [_ [H4 _]]. rewrite H4 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
Qed.

(* on the first pass (no file), no configuration a pdfTeX_L run reaches is dstuck *)
Lemma dsjm_first_clean : forall lg c,
  LReach Lsplit (Rjm kj ks) lg (start (Rjm kj ks) (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))) c -> ~ dstuck (Rjm kj ks) lg c.
Proof.
  intros lg c Hl. pose proof (rjm_lreach_cr lg _ c Hl) as [Hio _].
  unfold dstuck, Rjm. cbn. intros [_ [_ Hf]]. apply Hf. rewrite Hio. reflexivity.
Qed.

(* pdfTeX's own first pass of d1, from no file, compiles and writes the aux file *)
Lemma dsjm_pass1 : Pass Ergl Oh Wtoy d1 (io_fs (w_doc_io Wtoy d1)) (PO 0 true None [aux1]).
Proof.
  exists 3%nat, 0, (hst 0 true [aux1] (pass_io Wtoy d1 [])). split; reflexivity.
Qed.

Lemma dsjm_runs : forall lg, LRunsAs Oh Wtoy Lsplit (Rjm kj ks) lg d1 RConfirm [aux1].
Proof.
  intros lg. exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|].
  exact (pass_lpass Ergl Oh Wtoy Lsplit (Rjm kj ks) lg rjm_ai7 d1 _ _ dsjm_pass1).
Qed.

Lemma dsjm_at_call : dstuck (Rjm kj ks) LegalAll (mkSC 4 true 1 17 (pass_io Wtoy d1 [aux1])).
Proof. split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

(* at LegalChosen no configuration is dstuck, so ChosenSub holds *)
Lemma dsjm_no_chosen : forall c, ~ dstuck (Rjm kj ks) LegalChosen c.
Proof. intros c [H _]. discriminate H. Qed.

Lemma rjm_chosen_sub : ChosenSub (Rjm kj ks).
Proof.
  split.
  - intros c o [Hd _]. split; [exact Hd|left; reflexivity].
  - intros c Hc. exfalso. exact (dsjm_no_chosen c Hc).
Qed.

(* a pdfTeX_L run of LegalChosen decisions on d1 never reaches the second call: its jumps are pdfTeX's own *)
Lemma dsjm_chosen_inv : forall x, pre_bit (io_stdin x) = false -> forall a b,
  LReach Lsplit (Rjm kj ks) LegalChosen a b ->
  (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
  (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat.
Proof.
  intros x Hb a b H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Ha.
  - destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    + injection Hs as <-. cbn. split; [reflexivity|left; lia].
    + injection Hs as <-. cbn. split; [reflexivity|left; lia].
    + rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    + destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    + destruct Hp as [Hp|[Hp _]]; lia.
  - destruct (rjm_doutD LegalChosen a (DRet b) Hd) as [Hpc Hb'].
    destruct Hd as [[_ [Hl|Hbit]] _]; [discriminate Hl|]. cbn in Hbit.
    destruct Ha as [Hy _]. rewrite Hb'. cbn. split; [exact Hy|]. right. split; [reflexivity|].
    rewrite Hbit, Hy. exact Hb.
  - exact Ha.
  - exact (IH2 (IH1 Ha)).
Qed.

Lemma dsjm_chosen_clean : forall fs c,
  LReach Lsplit (Rjm kj ks) LegalChosen (start (Rjm kj ks) (pass_io Wtoy d1 fs)) c -> ~ dstuck (Rjm kj ks) LegalAll c.
Proof.
  intros fs c H. destruct (dsjm_chosen_inv (pass_io Wtoy d1 fs) eq_refl _ _ H (conj eq_refl (or_introl (Nat.le_0_l 2)))) as [_ Hp].
  unfold dstuck, Rjm. cbn. intros [_ [H4 _]]. rewrite H4 in Hp. destruct Hp as [Hp|[Hp _]]; lia.
Qed.


(* the jump at the first call to the return with the bit set reaches the second call, on every pass *)
Lemma dsjm_jump_reach : forall fs,
  LReach Lsplit (Rjm kj ks) LegalAll (start (Rjm kj ks) (pass_io Wtoy d1 fs)) (mkSC 4 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros fs. destruct (rjm_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split; [cbn; discriminate|apply (rjm_doutD_ret 1 17 _ true)]|].
  apply rt_step. left. reflexivity.
Qed.

(* THE SENTINEL *)
Theorem dsjm_no_pass : forall Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Ergl Oh Wtoy Lsplit (Rjm kj ks) LegalAll Inv same_obs battery members.
Proof.
  intros Inv same_obs battery members Hin [Ha [K [HT [_ Hm]]]].
  rewrite Forall_forall in Hm. destruct (Hm d1 Hin) as [_ [Ht Ho]].
  pose proof (kpass_of_lruns Ergl Oh Wtoy Lsplit (Rjm kj ks) LegalAll Inv same_obs K d1 Ha HT Ho _ _ (dsjm_runs LegalAll)) as Hk.
  exact (proj2 (Ht _ Hk _ (dsjm_jump_reach _)) dsjm_at_call).
Qed.

(* THE WEAKENINGS' witness: every conjunct of the PASS on [d1], LTwinsHalt's halting clause on every pass (its
   dstuck clause on the first pass is dsjm_first_clean, on pdfTeX's own path dsjm_own_clean, on a LegalChosen run
   dsjm_chosen_clean, at LegalChosen dsjm_no_chosen, at the call dsjm_kind and dsjm_own_halt) *)
Theorem dsjm_weak : forall lg,
  ObsAdmissible Wtoy Lsplit (Rjm kj ks) lg (LReached Wtoy Lsplit (Rjm kj ks) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjm kj ks) lg)) /\
  Treatment Ergl Oh Wtoy Lsplit (Rjm kj ks) lg (LReached Wtoy Lsplit (Rjm kj ks) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjm kj ks) lg)) Kjm /\
  ai0c_no_contradiction_stmt Lsplit (Rjm kj ks) Kjm [] /\
  ReachesBody Wtoy Lsplit (Rjm kj ks) Kjm d1 /\
  (forall fs, KPass Lsplit (Rjm kj ks) Kjm d1 fs ->
     forall c, LReach Lsplit (Rjm kj ks) lg (start (Rjm kj ks) (pass_io Wtoy d1 fs)) c -> Halts (Rjm kj ks) c) /\
  is_outside (decide_doc Lsplit (Rjm kj ks) Kjm d1) = false.
Proof.
  intros lg. split; [exact (rjm_admissible lg)|].
  split; [exact (kjm_treatment lg)|]. split; [intros w []|].
  split; [exact dsjm_reaches_body|]. split.
  - intros fs _ c Hl. exact (rjm_cr_halts _ c (rjm_lreach_cr lg _ c Hl)).
  - rewrite kjm_decides. reflexivity.
Qed.

(* the jump's call (pc 2) is of the kind kj, the dstuck call (pc 4) of the kind ks, and pdfTeX's own outcome there
   is a halt (no return follows it) *)
Lemma dsjm_jump_kind : forall x, dcall (Rjm kj ks) (mkSC 2 false 1 17 x) = Some kj.
Proof. intros x. reflexivity. Qed.

Lemma dsjm_kind : forall x, dcall (Rjm kj ks) (mkSC 4 true 1 17 x) = Some ks.
Proof. intros x. reflexivity. Qed.

Lemma dsjm_own_halt : forall lg c c', dstuck (Rjm kj ks) lg c -> ~ OwnOut (Rjm kj ks) c (DRet c').
Proof.
  intros lg [pc b l co x] c' [_ [Hpc _]] [k0 [_ Hu]]. cbn in Hpc. subst pc.
  inversion Hu as [c1 c2 _ Hs _|c1 c2 c3 _ Hs _ _]; subst; cbn in Hs; discriminate.
Qed.

End JumpKindToyM.

(* ---------------------------------------------------------------- §R (j): the provenance of a pass's files *)

(* §R (j) (version 21, part 2; review 20, R20P-2 LOW; brief §2.1): A dstuck CALL ON A PASS WHOSE FILES ONLY A
   pdfTeX_L EARLIER PASS WRITES. Every later-pass sentinel of §R builds its later pass from files pdfTeX's OWN first
   pass writes, so LTwinsHalt's dstuck conjunct asked only on passes pdfTeX's own protocol runs ((exists ro, RunsAs E
   O W d ro fs) -> ~ dstuck R lg c; review 20's wprov) kept every Sentinels.v statement true [M:
   ~/.cache/lp-ai0c/review20/passmeaning/probes/WprovProbe.v]. Rjp k (review 20's JpProbe.v toy, without its planted
   part): §R (h)'s Rjk k whose return with the bit clear, pdfTeX's own on d1, HALTS WITH NO FILE (rgp_cont), while
   the jump to the bit-set return reaches pc 4, whose halt writes the aux file (rgl_pout); its dstuck holds at the
   FIRST call (pc 2) on a pass whose files are not empty, at every legality. So pdfTeX's own protocol of d1 never
   starts a pass from a file (pv_pass, pv_runsas), while a pdfTeX_L protocol run's confirming pass starts from [aux1]
   (pv_lpass0, pv_runs) and reaches the dstuck call by pdfTeX's own steps (pv_reach). Kjp k, a treatment that decides
   d1 READY (kjp_treatment, kjp_decides). No PASS lists d1 under Rjp k at LegalAll (pv_no_pass, by Proofs.v's
   no_pass_of_dstuck). WEAKENING wprov: the conjunct holds on every pass pdfTeX's own protocol runs (pv_clean) and Kjp
   meets every other conjunct of the PASS on [d1] (dsjp_weak), so pv_no_pass's statement is false under it [M:
   ~/.cache/lp-ai0c/v21/coq/probes/WprovProbe21.v, a definitional probe: the weakening reads RunsAs, which names E and
   O, so it changes LTwinsHalt's arguments]. Here the earlier pass ends at pdfTeX's own halt after a jump; an earlier
   pass that ends at a doutD halt is table (A)'s A21, not built. *)

Definition rgp_cont (b : bool) (x : io) : option (Z * state) :=
  if b then None else Some (0, hst 0 true [] x).
Definition Ergp : Engine := Ec (ct_fin rg_own rg_hout rgp_cont rgl_pout).

Definition rjp_dout (lg : Legality) (c : SC) (o : DOut SC) : Prop :=
  ct_dout rg_ret rg_halt lg c o /\
  (lg = LegalAll \/ match o with DRet c' => sc_bit c' = pre_bit (io_stdin (sc_io c)) | DHalt _ _ => True end).

Definition Rjp (k : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step rg_own rg_hout rgp_cont rgl_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some DLine | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some DLine | 4%nat => Some k | _ => None end)
        rjp_dout
        (fun lg c => sc_pc c = 2%nat /\ io_fs (sc_io c) <> []).

Section ProvToy.
Variable k : DKind.

Lemma rjp_halts_from_start : forall x,
  HaltsBefore (Rjp k) (fun _ => False) (fun _ => True) (mkSC 0 false 0 0 x)
    (fst (ct_fin rg_own rg_hout rgp_cont rgl_pout x)) (snd (ct_fin rg_own rg_hout rgp_cont rgl_pout x)).
Proof.
  intros x. do 2 (eapply hb_more; [exact I|reflexivity|intros []|]).
  unfold ct_fin, rg_own, rgp_cont, rgl_pout. destruct (pre_bit (io_stdin x)) eqn:E.
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    eapply hb_more; [exact I|reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
  - eapply hb_more; [exact I|cbn; unfold rg_own; rewrite E; reflexivity|intros []|].
    apply hb_now; [exact I|reflexivity].
Qed.

Lemma rjp_ai7 : ai7_agrees_stmt Ergp (Rjp k).
Proof.
  unfold Ergp. intros x. split; [reflexivity|]. split.
  - intros code st. split.
    + intros [f Hj]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgp_cont rgl_pout) in Hj. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgp_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgp_cont rgl_pout x) as [st' H]. rewrite H in Hj. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgp_cont rgl_pout) in Hj. injection Hj as <- <-.
        exact (rjp_halts_from_start x).
    + intros H.
      destruct (halts_functional (Rjp k) _ _ _ _ _ _ _ _ _ H (rjp_halts_from_start x)) as [-> ->].
      exists 3%nat. apply (ct_job3 rg_own rg_hout rgp_cont rgl_pout).
  - intros s st. split.
    + intros [f [Hj Hnf]]. destruct f as [|[|[|f]]].
      * rewrite (ct_job0 rg_own rg_hout rgp_cont rgl_pout) in Hj. injection Hj as <- _. discriminate.
      * destruct (ct_job1 rg_own rg_hout rgp_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * destruct (ct_job2 rg_own rg_hout rgp_cont rgl_pout x) as [st' H]. rewrite H in Hj.
        injection Hj as <- _. discriminate.
      * rewrite (ct_job3 rg_own rg_hout rgp_cont rgl_pout) in Hj. discriminate.
    + intros H. exfalso. exact (hb_not_stuck _ _ _ _ _ _ (rjp_halts_from_start x) _ _ H).
Qed.

Lemma rjp_height : forall c c1, step (Rjp k) c = SNext c1 -> HeightStep Lsplit (Rjp k) c c1.
Proof. intros c c1 _. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma rjp_lev : lev_coherent_stmt Lsplit (Rjp k).
Proof. intros x c c1 _ Hs. exact (rjp_height c c1 Hs). Qed.

Lemma rjp_hist : forall c, hist_ok Lsplit (Rjp k) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma rjp_admissible : forall lg,
  ObsAdmissible Wtoy Lsplit (Rjp k) lg (LReached Wtoy Lsplit (Rjp k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjp k) lg)).
Proof. intros lg. apply lreached_admissible. intros c c1 _ Hs. exact (rjp_height c c1 Hs). Qed.

Lemma rjp_start_not_body : forall d x, ~ BodyStart Lsplit (Rjp k) d (mkSC 0 false 0 0 x).
Proof.
  intros d x (bl & bc & Hbp & above & m & l & co & s & Hst & Hge).
  pose proof (body_pos_line _ _ _ Hbp) as H1. cbn in Hst.
  injection Hst as Hst. symmetry in Hst. destruct (stack_two _ _ _ _ _ Hst) as [_ [Hf _]].
  injection Hf as _ -> -> _. lia.
Qed.

Lemma rjp_c1_body_start : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  step (Rjp k) (start (Rjp k) (pass_io Wtoy d fs)) = SNext (mkSC 1 false bl bc (pass_io Wtoy d fs)) /\
  BodyStart Lsplit (Rjp k) d (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. split.
  - cbn. unfold pos_of. change (io_stdin (pass_io Wtoy d fs)) with (d_main d). rewrite E.
    reflexivity.
  - exists bl, bc. split; [exact E|].
    exists [], 0, bl, bc, 0. split; [reflexivity|]. right. split; lia.
Qed.

Lemma rjp_a0_until : forall d fs bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rjp k) (BodyStart Lsplit (Rjp k) d) (fun _ => True) (start (Rjp k) (pass_io Wtoy d fs))
        (mkSC 1 false bl bc (pass_io Wtoy d fs)).
Proof.
  intros d fs bl bc E. destruct (rjp_c1_body_start d fs bl bc E) as [Hs Hb].
  apply until_one; [exact I|exact Hs|exact Hb].
Qed.

Lemma rjp_body_first : forall d fs c bl bc, body_pos (d_main d) = Some (bl, bc) ->
  Until (Rjp k) (BodyStart Lsplit (Rjp k) d) (fun _ => True) (start (Rjp k) (pass_io Wtoy d fs)) c ->
  c = mkSC 1 false bl bc (pass_io Wtoy d fs).
Proof.
  intros d fs c bl bc E H. destruct (rjp_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  inversion H as [c0 c1 _ Hs Hb | c0 c1 c' _ Hs Hnb _]; subst; rewrite Hs1 in Hs; injection Hs as <-.
  - reflexivity.
  - exfalso. exact (Hnb Hb1).
Qed.

Lemma rjp_kparse_pinned : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rjp k) (BodyStart Lsplit (Rjp k) cfg) (fun _ => True) (start (Rjp k) (pass_io Wtoy d fs)) c ->
  body_pos (d_main d) <> None /\
  Until (Rjp k) (BodyStart Lsplit (Rjp k) cfg) (fun y => ~ BodyStart Lsplit (Rjp k) d y) (start (Rjp k) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  split; [congruence|]. pose proof (rjp_body_first d fs c bl bc E H) as ->.
  destruct (rjp_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [apply rjp_start_not_body|exact Hs1|exact Hb1].
Qed.

Lemma rjp_kparse_after : forall d cfg B fs c, kparse d = Some (cfg, B) ->
  Until (Rjp k) (BodyStart Lsplit (Rjp k) cfg) (fun _ => True) (start (Rjp k) (pass_io Wtoy d fs)) c ->
  Until (Rjp k) (BodyStart Lsplit (Rjp k) cfg) (fun y => ~ DecCall (Rjp k) y) (start (Rjp k) (pass_io Wtoy d fs)) c.
Proof.
  intros d cfg B fs c Hp H. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
  pose proof (rjp_body_first d fs c bl bc E H) as ->.
  destruct (rjp_c1_body_start d fs bl bc E) as [Hs1 Hb1].
  apply until_one; [intros [k0 Hk]; discriminate|exact Hs1|exact Hb1].
Qed.

(* a doutD outcome of (Rjp k): at the first call (pc 2), a return at pc 3 with the call's position and io;
   the second call (pc 4) has none *)
Lemma rjp_doutD : forall lg c o, doutD Lsplit (Rjp k) lg c o ->
  sc_pc c = 2%nat /\
  match o with
  | DRet c' => c' = mkSC 3 (sc_bit c') (sc_line c) (sc_col c) (sc_io c)
  | DHalt _ _ => False
  end.
Proof.
  intros lg [pc b l co x] o [[[Hpc Ho] _] _]. cbn in Hpc |- *. split; [exact Hpc|].
  destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho |- *; [|exact Ho].
  destruct Ho as (H1 & H2 & H3 & H4 & _). subst. reflexivity.
Qed.

(* at LegalAll every return of the first call is a doutD outcome; at LegalChosen only pdfTeX's own (the bit the
   document's preamble bit) *)
Lemma rjp_doutD_ret : forall l co x b,
  doutD Lsplit (Rjp k) LegalAll (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros l co x b. split; [split; [unfold ct_dout; cbn; repeat split|left; reflexivity]|]. exists DLine. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply rjp_hist|]. split; reflexivity.
Qed.

(* what a pdfTeX_L run of (Rjp k) from a pass's start reaches: the call family's CR, for rg2's functions *)
Lemma rjp_cr_jump : forall lg x c c', CR rg_own rgp_cont rg_ret x c -> doutD Lsplit (Rjp k) lg c (DRet c') ->
  CR rg_own rgp_cont rg_ret x c'.
Proof.
  intros lg x c c' Hc Hd. destruct (rjp_doutD lg c (DRet c') Hd) as [Hpc Hc'].
  destruct c as [pc b l co y]. destruct Hc as [Hio H]. cbn in Hpc, Hio, Hc'. subst pc y.
  rewrite Hc'. destruct H as (_ & Hl & Hco). split; [reflexivity|]. cbn.
  split; [right; exact I|]. split; assumption.
Qed.

Lemma rjp_cr_lreach : forall lg x c c', LReach Lsplit (Rjp k) lg c c' -> CR rg_own rgp_cont rg_ret x c ->
  CR rg_own rgp_cont rg_ret x c'.
Proof.
  intros lg x c c' H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Hc.
  - exact (ct_cr_step rg_own rg_hout rgp_cont rgl_pout rg_ret rg_halt x a b Hc Hs).
  - exact (rjp_cr_jump lg x a b Hc Hd).
  - exact Hc.
  - exact (IH2 (IH1 Hc)).
Qed.

Lemma rjp_lreach_cr : forall lg x c, LReach Lsplit (Rjp k) lg (start (Rjp k) x) c -> CR rg_own rgp_cont rg_ret x c.
Proof. intros lg x c H. exact (rjp_cr_lreach lg x _ _ H (ct_cr_start rg_own rg_hout rgp_cont rgl_pout rg_ret rg_halt x)). Qed.

(* every configuration a pdfTeX_L run of (Rjp k) reaches halts *)
Lemma rjp_cr_halts : forall x c, CR rg_own rgp_cont rg_ret x c -> Halts (Rjp k) c.
Proof.
  intros x c Hc.
  assert (H4 : forall b l co, Halts (Rjp k) (mkSC 4 b l co x)).
  { intros b l co. exists 0, (hst 0 true [aux1] x). apply hb_now; [exact I|reflexivity]. }
  assert (H3 : forall b l co, Halts (Rjp k) (mkSC 3 b l co x)).
  { intros b l co. destruct b.
    - destruct (H4 true l co) as (code & st & Hh). exists code, st.
      eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
    - exists 0, (hst 0 true [] x). apply hb_now; [exact I|reflexivity]. }
  assert (H2 : forall l co, Halts (Rjp k) (mkSC 2 false l co x)).
  { intros l co. destruct (H3 (pre_bit (io_stdin x)) l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  assert (H1 : forall l co, Halts (Rjp k) (mkSC 1 false l co x)).
  { intros l co. destruct (H2 l co) as (code & st & Hh). exists code, st.
    eapply hb_more; [exact I|reflexivity|intros []|exact Hh]. }
  destruct c as [[|[|[|[|[|pc]]]]] b l co y]; destruct Hc as [Hio H]; cbn in Hio, H; subst y.
  - injection H as -> -> ->. destruct (H1 (fst (pos_of (io_stdin x))) (snd (pos_of (io_stdin x))))
      as (code & st & Hh). exists code, st. eapply hb_more; [exact I|reflexivity|intros []|exact Hh].
  - destruct H as (-> & _ & _). apply H1.
  - destruct H as (-> & _ & _). apply H2.
  - apply H3.
  - apply H4.
  - destruct H.
Qed.

(* a twinD pair of (Rjp k) is two returns of the first call with the same position and io *)
Lemma rjp_twin_pos : forall lg c c', twinD Lsplit (Rjp k) lg c c' ->
  sc_pc c = 3%nat /\ sc_pc c' = 3%nat /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\
  sc_io c = sc_io c'.
Proof.
  intros lg c c' [[c0 [H1 H2]] [[kt [Hk Hk']] _]].
  assert (Hr : forall y, COut Lsplit (Rjp k) lg c0 (DRet y) ->
            sc_pc y = 3%nat /\ sc_line y = sc_line c0 /\ sc_col y = sc_col c0 /\ sc_io y = sc_io c0).
  { intros y [[k0 [Hk0 Hu]]|Hd].
    - destruct c0 as [[|[|[|[|[|pc]]]]] b l co x]; cbn in Hk0; try discriminate.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs.
        * injection Hs as <-. cbn. auto.
        * injection Hs as <-. exfalso. apply Hnp. injection Hk0 as <-. reflexivity.
      + inversion Hu as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp Hu2]; subst; cbn in Hs; discriminate.
    - destruct (rjp_doutD lg c0 (DRet y) Hd) as [_ Hy]. rewrite Hy. cbn. auto. }
  destruct (Hr c H1) as (A1 & A2 & A3 & A4). destruct (Hr c' H2) as (B1 & B2 & B3 & B4).
  repeat split; congruence.
Qed.

Lemma rjp_rst_pos : forall lg c c', clos_refl_sym_trans SC (twinD Lsplit (Rjp k) lg) c c' ->
  sc_pc c = sc_pc c' /\ sc_line c = sc_line c' /\ sc_col c = sc_col c' /\ sc_io c = sc_io c'.
Proof.
  intros lg c c' H. induction H as [x y Ht|x|x y _ IH|x y z _ IH1 _ IH2].
  - destruct (rjp_twin_pos lg x y Ht) as (H1 & H2 & H3 & H4 & H5). repeat split; congruence.
  - auto.
  - destruct IH as (H1 & H2 & H3 & H4). auto.
  - destruct IH1 as (H1 & H2 & H3 & H4). destruct IH2 as (H5 & H6 & H7 & H8).
    repeat split; congruence.
Qed.

Lemma rjp_closed : forall lg (P : SC -> Prop),
  (forall c c', sc_pc c = sc_pc c' -> sc_line c = sc_line c' -> sc_col c = sc_col c' ->
     sc_io c = sc_io c' -> (sc_pc c <> 3%nat -> sc_bit c = sc_bit c') -> P c -> P c') ->
  ObsClosed Lsplit (Rjp k) lg (LReached Wtoy Lsplit (Rjp k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjp k) lg)) P.
Proof.
  intros lg P HP c c' _ _ Hs _ Hc. destruct (rjp_rst_pos lg c c' Hs) as (H1 & H2 & H3 & H4).
  apply (HP c c' H1 H2 H3 H4); [|exact Hc]. intros Hn.
  destruct (rst_twinD_dec Lsplit (Rjp k) lg c c' Hs) as [<-|[[k0 Hk] _]]; [reflexivity|].
  exfalso. apply Hn. destruct c as [[|[|[|[|pc]]]] b l co x]; cbn in Hk; try discriminate; reflexivity.
Qed.

(* Krg2's kernel over (Rjp k): Post to the first call; at it, Post to the return, whose γ holds both
   returns (it reads no bit); at the return a branching case, the compiling halt (the bit clear) or
   a continuation to the second call (the bit set); at the second call the compiling halt *)
Definition Kjp : Kernel Lsplit (Rjp k) :=
  mkKernel Lsplit (Rjp k) nat unit nat nat unit unit Doc unit unit
    kparse (fun _ => tt) (fun _ _ => Some 1%nat)
    (fun _ w => w) (fun _ => tt)
    (fun _ a => CutSeg (mkSeg a []))
    [(mkKey 1%nat [], [(tt, Post 2%nat (fun _ => []))]);
     (mkKey 2%nat [], [(tt, Post 3%nat (fun _ => []))]);
     (mkKey 3%nat [], [(tt, Branches (BEnd (AExact 0 true None 0%nat)) [BPost 4%nat (fun _ => [])])]);
     (mkKey 4%nat [], [(tt, Ends 0 true None 0%nat)])]
    (fun _ _ => true) Nat.eqb (fun _ _ _ => Some true)
    (fun _ dl => match dl with [] => true | _ :: _ => false end)
    (fun _ => 1%nat) (fun _ => []) (fun _ => None) (fun _ => []) 10%nat
    (fun a c => sc_pc c = a)
    (fun _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ => True)
    (fun _ u c => sg_args u = [] /\ sc_pc c = sg_kind u)
    (fun _ _ _ _ => False)
    (fun d _ c => BodyStart Lsplit (Rjp k) d c)
    (fun d => mkInst (e_rev Ergp) (io_char_signed (w_doc_io Wtoy d))
                     (w_tree_digest Wtoy (w_doc_io Wtoy d)) fs_exact)
    (fun _ _ => None).

Lemma kjp_decides : decide_doc Lsplit (Rjp k) Kjp d1 = KReady.
Proof. vm_compute. reflexivity. Qed.

Lemma kjp_obligations : Obligations Ergp Oh Wtoy Lsplit (Rjp k) Kjp.
Proof.
  constructor.
  - exact (ct_fuel _ _ _ _).
  - exact rjp_ai7.
  - exact rjp_lev.
  - intros key cs Hin. destruct Hin as [Heq|[Heq|[Heq|[Heq|[]]]]]; injection Heq as <- <-;
      intros B u c ph r Hsk _ Hpc _ [Hargs Hocc] [pre [g [post [Hcs [Hgm Hpre]]]]];
      apply Nat.eqb_eq in Hsk; cbn in Hsk, Hpc; rewrite <- Hsk in Hocc;
      destruct c as [pc bit l co x]; cbn in Hocc, Hpc; subst pc; subst ph;
      (destruct pre as [|e1 pre]; cbn in Hcs; [|destruct pre; discriminate]);
      injection Hcs as <- <- _; cbn.
    + intros _ _. exists (mkSC 2 false l co x). split; [|split; [apply rjp_hist|split]].
      * apply until_one; [split; [apply rjp_hist|intros g' pk en []]|reflexivity|].
        right; right; right; right. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _ _. exists (mkSC 3 (pre_bit (io_stdin x)) l co x). split; [|split; [apply rjp_hist|split]].
      * apply until_one; [split; [apply rjp_hist|intros g' pk en []]|reflexivity|].
        right; right; right; left. exists DLine. reflexivity.
      * intros g' pk en [].
      * reflexivity.
    + intros _. destruct bit.
      * exists (BPost 4%nat (fun _ => [])). split; [right; left; reflexivity|].
        exists (mkSC 4 true l co x). split; [|split; [apply rjp_hist|split]].
        -- apply until_one; [split; [apply rjp_hist|intros g' pk en []]|reflexivity|].
           right; right; right; right. exists k. reflexivity.
        -- intros g' pk en [].
        -- reflexivity.
      * exists (BEnd (AExact 0 true None 0%nat)). split; [left; reflexivity|].
        exists 0, (hst 0 true [] x). split; [|cbn; repeat split].
        apply hb_now; [exact I|reflexivity].
    + exists (hst 0 true [aux1] x). split; [|split; [reflexivity|split; [reflexivity|exact I]]].
      apply hb_now; [exact I|reflexivity].
  - intros a key c _ _. unfold KeyHolds. apply Forall_forall. intros. exact I.
  - intros g a u bb B Hge c _ _ _. injection Hge as <-. cbn. split; intros _; [reflexivity|exact I].
  - intros B a c Hpc _. cbn. split; [reflexivity|exact Hpc].
  - intros a c _. split; [intros d H; discriminate|intros d []].
  - intros B u c c' [].
  - intros a c _. eexists. split; reflexivity.
  - intros a dl c Hcap _. destruct dl; [|discriminate].
    split; [intros g lim []|intros g pk en []].
  - intros d cfg B f fs a Hp Hgf Ha0. destruct (kparse_some _ _ _ Hp) as [-> [bl [bc E]]].
    injection Ha0 as <-. exists (mkSC 1 false bl bc (pass_io Wtoy d fs)). split.
    + exact (rjp_a0_until d fs bl bc E).
    + split; [left; exists 0, bl, bc, 0, [], None; split; reflexivity|].
      split; [apply rjp_hist|]. reflexivity.
  - intros d cfg B _. exact I.
  - intros d cfg B H. destruct (kparse_some _ _ _ H) as [-> _]. repeat split.
Qed.

Lemma kjp_design : DesignRequirements Wtoy Lsplit (Rjp k) Kjp.
Proof.
  constructor.
  - intros av l s1 s2 _. split; intros _; exact I.
  - intros B [k0 args] c a _ _ [Hargs _] i arg Hn. cbn in Hargs, Hn. subst args.
    destruct i; discriminate.
  - intros a c _ cid cv [].
  - split.
    + intros B u c c' _. split; [intros []|]. intros H. cbn in H. discriminate.
    + intros a c _ _. split; reflexivity.
  - intros d fs. reflexivity.
  - apply dec_segments_of_closed13; intros; split; reflexivity.
  - intros B u c c' _ [].
Qed.

Lemma kjp_calls : forall lg, CallsCovered Oh Lsplit (Rjp k) lg (LReached Wtoy Lsplit (Rjp k) lg) Kjp.
Proof.
  intros lg B ph c u cs r o _ Hpc [k0 Hk] Hcut Hlk Hsel Hd.
  destruct (rjp_doutD lg c o Hd) as [Hc2 Ho].
  destruct c as [pc b l co x]. cbn in Hpc, Hc2, Ho. subst ph pc.
  cbn in Hcut. injection Hcut as <-.
  cbn in Hlk. injection Hlk as <-. cbn in Hsel. injection Hsel as <-.
  destruct o as [c'|rc st]; [|destruct Ho].
  exists (BPost 3%nat (fun _ => [])). split; [left; reflexivity|].
  rewrite Ho. reflexivity.
Qed.

Theorem kjp_treatment : forall lg,
  Treatment Ergp Oh Wtoy Lsplit (Rjp k) lg (LReached Wtoy Lsplit (Rjp k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjp k) lg)) Kjp.
Proof.
  intros lg. split; [exact kjp_obligations|]. split; [exact kjp_design|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjp_kparse_pinned d cfg B fs c Hp H)|].
  split; [intros a; apply rjp_closed; intros c c' H1 _ _ _ _ Hp; congruence|].
  split; [intros B u; apply rjp_closed; intros c c' H1 _ _ _ _ [Ha Hp]; split; congruence|].
  split; [intros key cs _; apply rjp_closed; intros c c' _ _ _ _ _ _;
          unfold KeyHolds; apply Forall_forall; intros; exact I|].
  split; [intros d cfg B f fs a c Hp _ _ H; exact (rjp_kparse_after d cfg B fs c Hp H)|].
  exact (kjp_calls lg).
Qed.

Lemma dsjp_reaches_body : ReachesBody Wtoy Lsplit (Rjp k) Kjp d1.
Proof.
  split.
  - exists (mkSC 1 false 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))). split.
    + eapply reach_step; [exact (proj1 (rjp_c1_body_start d1 _ 1 17 pos_d1))|constructor].
    + exact (proj2 (rjp_c1_body_start d1 _ 1 17 pos_d1)).
  - intros fs _. exists (mkSC 1 false 1 17 (pass_io Wtoy d1 fs)). split.
    + eapply reach_step; [exact (proj1 (rjp_c1_body_start d1 fs 1 17 pos_d1))|constructor].
    + exact (proj2 (rjp_c1_body_start d1 fs 1 17 pos_d1)).
Qed.

(* a pdfTeX_L run of LegalChosen decisions on d1 never reaches the second call: its jumps are pdfTeX's own (no
   consequence for §R (j)'s sentinel, whose dstuck call is the first) *)
Lemma dsjp_chosen_inv : forall x, pre_bit (io_stdin x) = false -> forall a b,
  LReach Lsplit (Rjp k) LegalChosen a b ->
  (sc_io a = x /\ (sc_pc a <= 2 \/ (sc_pc a = 3 /\ sc_bit a = false)))%nat ->
  (sc_io b = x /\ (sc_pc b <= 2 \/ (sc_pc b = 3 /\ sc_bit b = false)))%nat.
Proof.
  intros x Hb a b H. induction H as [a b [Hs|[_ Hd]]|a|a y b _ IH1 _ IH2]; intros Ha.
  - destruct a as [[|[|[|[|pc]]]] bit l co y]; destruct Ha as [Hy Hp]; cbn -[pre_bit] in Hy, Hp, Hs; subst y.
    + injection Hs as <-. cbn. split; [reflexivity|left; lia].
    + injection Hs as <-. cbn. split; [reflexivity|left; lia].
    + rewrite Hb in Hs. injection Hs as <-. cbn. split; [reflexivity|right; split; reflexivity].
    + destruct Hp as [Hp|[_ ->]]; [lia|]. discriminate Hs.
    + destruct Hp as [Hp|[Hp _]]; lia.
  - destruct (rjp_doutD LegalChosen a (DRet b) Hd) as [Hpc Hb'].
    destruct Hd as [[_ [Hl|Hbit]] _]; [discriminate Hl|]. cbn in Hbit.
    destruct Ha as [Hy _]. rewrite Hb'. cbn. split; [exact Hy|]. right. split; [reflexivity|].
    rewrite Hbit, Hy. exact Hb.
  - exact Ha.
  - exact (IH2 (IH1 Ha)).
Qed.

(* the jump at the first call to the return with the bit set reaches the second call, on every pass *)
Lemma dsjp_jump_reach : forall fs,
  LReach Lsplit (Rjp k) LegalAll (start (Rjp k) (pass_io Wtoy d1 fs)) (mkSC 4 true 1 17 (pass_io Wtoy d1 fs)).
Proof.
  intros fs. destruct (rjp_c1_body_start d1 fs 1 17 pos_d1) as [Hs1 _].
  eapply rt_trans; [apply reach_lreach; eapply reach_step; [exact Hs1|];
                    eapply reach_step; [reflexivity|]; constructor|].
  eapply rt_trans; [apply rt_step; right; split; [cbn; discriminate|apply (rjp_doutD_ret 1 17 _ true)]|].
  apply rt_step. left. reflexivity.
Qed.

(* THE WEAKENING's witness: every conjunct of the PASS on [d1] but the dstuck clause, LTwinsHalt's halting clause
   on every pass; the dstuck clause on the passes pdfTeX's own protocol runs is pv_clean, below *)
Theorem dsjp_weak : forall lg,
  ObsAdmissible Wtoy Lsplit (Rjp k) lg (LReached Wtoy Lsplit (Rjp k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjp k) lg)) /\
  Treatment Ergp Oh Wtoy Lsplit (Rjp k) lg (LReached Wtoy Lsplit (Rjp k) lg) (clos_refl_sym_trans SC (twinD Lsplit (Rjp k) lg)) Kjp /\
  ai0c_no_contradiction_stmt Lsplit (Rjp k) Kjp [] /\
  ReachesBody Wtoy Lsplit (Rjp k) Kjp d1 /\
  (forall fs, KPass Lsplit (Rjp k) Kjp d1 fs ->
     forall c, LReach Lsplit (Rjp k) lg (start (Rjp k) (pass_io Wtoy d1 fs)) c -> Halts (Rjp k) c) /\
  is_outside (decide_doc Lsplit (Rjp k) Kjp d1) = false.
Proof.
  intros lg. split; [exact (rjp_admissible lg)|].
  split; [exact (kjp_treatment lg)|]. split; [intros w []|].
  split; [exact dsjp_reaches_body|]. split.
  - intros fs _ c Hl. exact (rjp_cr_halts _ c (rjp_lreach_cr lg _ c Hl)).
  - rewrite kjp_decides. reflexivity.
Qed.

(* the second call, which only the jump reaches on d1, is of the kind k *)
Lemma dsjp_kind : forall x, dcall (Rjp k) (mkSC 4 true 1 17 x) = Some k.
Proof. intros x. reflexivity. Qed.

End ProvToy.

Section PV.
Variable k : DKind.

(* pdfTeX's own pass of d1, from any files, compiles and writes no file *)
Lemma pv_pass : forall fs po, Pass Ergp Oh Wtoy d1 fs po -> po = PO 0 true None [].
Proof.
  intros fs po (f & code & st & Hj & ->). unfold Ergp in Hj.
  destruct f as [|[|[|f]]].
  - rewrite (ct_job0 rg_own rg_hout rgp_cont rgl_pout) in Hj. discriminate.
  - destruct (ct_job1 rg_own rg_hout rgp_cont rgl_pout (pass_io Wtoy d1 fs)) as [st' H]. rewrite H in Hj. discriminate.
  - destruct (ct_job2 rg_own rg_hout rgp_cont rgl_pout (pass_io Wtoy d1 fs)) as [st' H]. rewrite H in Hj. discriminate.
  - rewrite (ct_job3 rg_own rg_hout rgp_cont rgl_pout) in Hj. injection Hj as <- <-. reflexivity.
Qed.

(* so every pass pdfTeX's OWN protocol of d1 runs starts from no file *)
Lemma pv_runsas : forall ro fs, RunsAs Ergp Oh Wtoy d1 ro fs -> fs = [].
Proof.
  intros ro fs H. destruct ro as [k0|].
  - destruct H as [|k1 fs1 rc pdf err fs' _ Hp Hrc _].
    + reflexivity.
    + apply pv_pass in Hp. injection Hp as Hrc0 _ _ _. exact (False_ind _ (Hrc Hrc0)).
  - destruct H as (k1 & fs0 & pdf & err & _ & Hp). apply pv_pass in Hp. injection Hp as _ _ Hf. exact Hf.
Qed.

(* the weakened conjunct holds: no configuration of a pass pdfTeX's own protocol runs is dstuck *)
Lemma pv_clean : forall lg fs c, (exists ro, RunsAs Ergp Oh Wtoy d1 ro fs) ->
  LReach Lsplit (Rjp k) lg (start (Rjp k) (pass_io Wtoy d1 fs)) c -> ~ dstuck (Rjp k) lg c.
Proof.
  intros lg fs c [ro Hr] Hl. pose proof (pv_runsas ro fs Hr) as ->.
  pose proof (rjp_lreach_cr k lg _ c Hl) as [Hio _].
  unfold dstuck, Rjp. cbn. intros [_ Hf]. apply Hf. rewrite Hio. reflexivity.
Qed.

(* a pdfTeX_L pass 0 of d1 that jumps at the first call compiles and writes the aux file *)
Lemma pv_lpass0 : LPass Oh Wtoy Lsplit (Rjp k) LegalAll d1 (io_fs (w_doc_io Wtoy d1)) (PO 0 true None [aux1]).
Proof.
  exists (mkSC 4 true 1 17 (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))), 0,
         (hst 0 true [aux1] (pass_io Wtoy d1 (io_fs (w_doc_io Wtoy d1)))).
  split; [exact (dsjp_jump_reach k _)|]. split; [left; reflexivity|reflexivity].
Qed.

(* so a pdfTeX_L protocol run's confirming pass starts from [aux1] *)
Lemma pv_runs : LRunsAs Oh Wtoy Lsplit (Rjp k) LegalAll d1 RConfirm [aux1].
Proof. exists 0%nat, (io_fs (w_doc_io Wtoy d1)), true, None. split; [apply llp_first|exact pv_lpass0]. Qed.

(* and its first call, reached by pdfTeX's own steps, is dstuck *)
Lemma pv_reach : exists c, LReach Lsplit (Rjp k) LegalAll (start (Rjp k) (pass_io Wtoy d1 [aux1])) c /\
  dstuck (Rjp k) LegalAll c.
Proof.
  destruct (rjp_c1_body_start k d1 [aux1] 1 17 pos_d1) as [Hs1 _].
  eexists. split.
  - apply reach_lreach. eapply reach_step; [exact Hs1|]. eapply reach_step; [reflexivity|]. constructor.
  - split; [reflexivity|cbn; discriminate].
Qed.

(* unweakened, no PASS lists d1 (by no_pass_of_dstuck) *)
Theorem pv_no_pass : forall Inv same_obs battery members, In d1 members ->
  ~ ai0c_pass_stmt Ergp Oh Wtoy Lsplit (Rjp k) LegalAll Inv same_obs battery members.
Proof.
  intros Inv same_obs battery members Hin. destruct pv_reach as (c & Hl & Hd).
  exact (no_pass_of_dstuck Ergp Oh Wtoy Lsplit (Rjp k) LegalAll Inv same_obs battery members d1 RConfirm [aux1] c
           Hin pv_runs Hl Hd).
Qed.
End PV.

(* ---------------------------------------------------------------- §O (l): the path to the split call *)

(* §O (l) (version 21, fix part; the design check of part 2, C R21D-1 MEDIUM, row B20): THE PATH TO THE SPLIT CALL.
   Every earlier §O toy's split call is reached by pdfTeX's own steps, so NoCapOut asked only at calls pdfTeX's own
   steps reach (the check's B20: Reach R (start R (pass_io W d fs)) c -> NoCapOut o /\ NoCapOut o') kept every
   Sentinels.v statement and met only proof shapes and the DecisionSplit_eq and DecisionSplitV_eq pins [M:
   ~/.cache/lp-ai0c/v21/dcheck/coq/plants/B20/layers.txt]. Rjc kj: §O (h)'s Rao2 shape with a FIRST call (pc 2) of
   the kind kj, whose return (pc 3, of the kind kj) halts compiling with the bit set (pdfTeX's own decision, leaving
   fsB) and steps with the bit clear to a SECOND call (pc 4, a DLine call) whose own step overflows main memory (rc 1,
   cap_msg, fsA) and whose one doutD outcome is the compiling halt (fsB). pdfTeX's own steps never reach the second
   call (jc_reach_inv, jc_not_reach4): only the jump to the bit-clear return does. On d0's confirming pass, from the
   first pass's fsB (jc_runs), the two outcomes of the second call are graded VFails 1 false with cap_msg and
   VCompiles (jc_pair): every conjunct of a split but the capacity one holds, and pdfTeX's own outcome there is not
   NoCapOut. The first call's NoCapOut outcomes are its bit-set returns (jc_nocap_ret: the bit-clear one's run
   overflows at the second call), the second call's its doutD halt (jc_nocap_halt), so no two NoCapOut outcomes of a
   call are graded apart and no DecisionSplit or DecisionSplitV holds on any document at any legality, for every
   kind kj of the jump's call (jc_no_split, whose proof states the capacity step at the second call itself): no
   KILL (jc_no_kill). WEAKENING B20: the split call is not reached by pdfTeX's own steps, so the weakened conjunct
   holds vacuously, jc_pair is a DecisionSplit and a DecisionSplitV on d0 and jc_no_split's statement is false [M:
   ~/.cache/lp-ai0c/v21/fix/coq/plants/B20, its probe ~/.cache/lp-ai0c/v21/fix/coq/probes/B20Probe21.v]. *)

Definition jc_cont (b : bool) (x : io) : option (Z * state) := if b then Some (0, hst 0 true fsB x) else None.
Definition jc_pout (_ : bool) (x : io) : option (Z * state) := Some (1, hst 1 false fsA x).

(* dout: at the first call a return with any bit; at the second the compiling halt *)
Definition jc_dout (_ : Legality) (c : SC) (o : DOut SC) : Prop :=
  (sc_pc c = 2%nat /\
   match o with
   | DRet c' => sc_pc c' = 3%nat /\ sc_line c' = sc_line c /\ sc_col c' = sc_col c /\ sc_io c' = sc_io c
   | DHalt _ _ => False
   end) \/
  (sc_pc c = 4%nat /\
   match o with DRet _ => False | DHalt rc st => rc = 0 /\ st = hst 0 true fsB (sc_io c) end).

Definition Rjc (kj : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) (ct_step ao_own ao_hout jc_cont jc_pout)
        (fun c => match sc_pc c with 1%nat => Some None | _ => None end)
        (fun _ => None) (fun _ => None) (fun _ => None)
        (fun c => match sc_pc c with 3%nat => Some kj | _ => None end)
        (fun c => match sc_pc c with 2%nat => Some kj | 4%nat => Some DLine | _ => None end)
        jc_dout
        (fun _ _ => False).
Definition Ejc : Engine := Ec (ct_fin ao_own ao_hout jc_cont jc_pout).

Definition jc_x : io := pass_io Wtoy d0 fsB.
Definition jc_c4 : SC := mkSC 4 false 1 17 jc_x.
Definition ojcA : DOut SC := DHalt 1 (hst 1 false fsA jc_x).   (* pdfTeX's own outcome of the second call *)
Definition ojcB : DOut SC := DHalt 0 (hst 0 true fsB jc_x).    (* its doutD outcome *)

Section JumpCallToy.
Variable kj : DKind.

Lemma jc_hist : forall c, hist_ok Lsplit (Rjc kj) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma jc_doutD_ret : forall lg l co x b,
  doutD Lsplit (Rjc kj) lg (mkSC 2 false l co x) (DRet (mkSC 3 b l co x)).
Proof.
  intros lg l co x b. split; [left; cbn; repeat split|]. exists kj. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply jc_hist|]. split; reflexivity.
Qed.

Lemma jc_doutD_halt : forall lg b l co x,
  doutD Lsplit (Rjc kj) lg (mkSC 4 b l co x) (DHalt 0 (hst 0 true fsB x)).
Proof. intros lg b l co x. split; [right; cbn; split; [reflexivity|split; reflexivity]|]. exists DLine. split; reflexivity. Qed.

Lemma jc_reach_c2 : forall fs, Reach (Rjc kj) (start (Rjc kj) (pass_io Wtoy d0 fs)) (mkSC 2 false 1 17 (pass_io Wtoy d0 fs)).
Proof.
  intros fs.
  assert (H1 : step (Rjc kj) (start (Rjc kj) (pass_io Wtoy d0 fs)) = SNext (mkSC 1 false 1 17 (pass_io Wtoy d0 fs))).
  { exact (proj1 (ct_c1_body_start ao_own ao_hout jc_cont jc_pout ao_ret ao_halt d0 fs 1 17 pos_d0)). }
  eapply reach_step; [exact H1|]. eapply reach_step; [reflexivity|]. constructor.
Qed.

(* pdfTeX's own steps from a pass's start: the start, the body start, the first call, its bit-set return, which
   halts *)
Lemma jc_reach_inv : forall x c, Reach (Rjc kj) (start (Rjc kj) x) c ->
  (sc_pc c <= 2)%nat \/ (sc_pc c = 3%nat /\ sc_bit c = true).
Proof.
  intros x c H. remember (start (Rjc kj) x) as s eqn:Es.
  assert (Hs : (sc_pc s <= 2)%nat \/ (sc_pc s = 3%nat /\ sc_bit s = true)) by (subst; left; cbn; lia).
  clear Es. induction H as [c|c c1 c' Hst _ IH]; [exact Hs|]. apply IH.
  destruct c as [pc b l co y]. cbn in Hs, Hst.
  destruct Hs as [Hle|[Hp Hb]].
  - destruct pc as [|[|[|pc]]]; [| | |lia]; injection Hst as <-; cbn; [left; lia|left; lia|right; split; reflexivity].
  - subst. discriminate Hst.
Qed.

Lemma jc_not_reach4 : forall x, ~ Reach (Rjc kj) (start (Rjc kj) x) (mkSC 4 false 1 17 x).
Proof. intros x H. destruct (jc_reach_inv x _ H) as [Hle|[Hp _]]; cbn in *; [lia|discriminate]. Qed.

(* d0's first pass: pdfTeX's own decision returns with the bit set and compiles, leaving fsB; so the confirming
   pass starts from fsB *)
Lemma jc_runs : forall lg, LRunsAs Ocap2 Wtoy Lsplit (Rjc kj) lg d0 RConfirm fsB.
Proof.
  intros lg. exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None. split; [apply llp_first|].
  exists (mkSC 3 true 1 17 x0), 0, (hst 0 true fsB x0). split.
  - eapply rt_trans; [exact (reach_lreach Lsplit (Rjc kj) lg _ _ (jc_reach_c2 (io_fs (w_doc_io Wtoy d0))))|].
    apply rt_step. left. reflexivity.
  - split; [left; reflexivity|reflexivity].
Qed.

(* the second call is reached by a pdfTeX_L run, through the jump to the bit-clear return, and not by pdfTeX's own
   steps *)
Lemma jc_lreach4 : forall lg, LReach Lsplit (Rjc kj) lg (start (Rjc kj) jc_x) jc_c4.
Proof.
  intros lg. eapply rt_trans; [exact (reach_lreach Lsplit (Rjc kj) lg _ _ (jc_reach_c2 fsB))|].
  eapply rt_trans; [exact (jump_lreach Lsplit (Rjc kj) lg _ _ (jc_doutD_ret lg 1 17 jc_x false))|].
  apply rt_step. left. reflexivity.
Qed.

(* every conjunct of a split but the capacity one, at the second call, on d0's confirming pass *)
Theorem jc_pair : forall lg,
  LRunsAs Ocap2 Wtoy Lsplit (Rjc kj) lg d0 RConfirm fsB /\
  LReach Lsplit (Rjc kj) lg (start (Rjc kj) (pass_io Wtoy d0 fsB)) jc_c4 /\
  ~ Reach (Rjc kj) (start (Rjc kj) (pass_io Wtoy d0 fsB)) jc_c4 /\
  COut Lsplit (Rjc kj) lg jc_c4 ojcA /\ COut Lsplit (Rjc kj) lg jc_c4 ojcB /\
  GradedOut Ejc Ocap2 Wtoy (Rjc kj) d0 RConfirm ojcA (VFails 1 false) (Some cap_msg) /\
  GradedOut Ejc Ocap2 Wtoy (Rjc kj) d0 RConfirm ojcB VCompiles None /\
  ~ NoCapOut Ocap2 (Rjc kj) ojcA /\ NoCapOut Ocap2 (Rjc kj) ojcB.
Proof.
  intros lg. split; [exact (jc_runs lg)|]. split; [exact (jc_lreach4 lg)|]. split; [exact (jc_not_reach4 jc_x)|].
  split; [left; exists DLine; split; [reflexivity|]; apply hb_now; [exact I|reflexivity]|].
  split; [right; exact (jc_doutD_halt lg false 1 17 jc_x)|].
  split; [split; reflexivity|]. split; [split; reflexivity|].
  split.
  - intros Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [reflexivity|exact cap_msg_caperr].
  - intros po Hs. cbn in Hs. subst po. exact caperro_none.
Qed.

(* every outcome of a call: at the first call a return with some bit; at the second its own overflow or the doutD
   halt *)
Lemma jc_cout : forall lg c o, COut Lsplit (Rjc kj) lg c o ->
  (sc_pc c = 2%nat /\ exists b, o = DRet (mkSC 3 b (sc_line c) (sc_col c) (sc_io c))) \/
  (sc_pc c = 4%nat /\ (o = DHalt 1 (hst 1 false fsA (sc_io c)) \/ o = DHalt 0 (hst 0 true fsB (sc_io c)))).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|[|[|pc]]]]]; cbn in Hk; try discriminate; injection Hk as <-.
    + left. split; [reflexivity|]. destruct o as [c'|rc st].
      * inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
        -- exists true. reflexivity.
        -- exfalso. apply Hnp. reflexivity.
      * exfalso. inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; try discriminate.
        injection Hs as <-. apply Hnp. reflexivity.
    + right. split; [reflexivity|]. destruct o as [c'|rc st].
      * exfalso. inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; discriminate.
      * left. inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; [|discriminate].
        injection Hs as <- <-. reflexivity.
  - destruct Hd as [[[Hpc Ho]|[Hpc Ho]] _]; cbn in Hpc; subst pc.
    + left. split; [reflexivity|]. destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho; [|destruct Ho].
      destruct Ho as (H1 & H2 & H3 & H4). cbn in H1, H2, H3, H4. subst. exists b'. reflexivity.
    + right. split; [reflexivity|]. destruct o as [c'|rc st]; cbn in Ho; [destruct Ho|].
      destruct Ho as [-> ->]. right. reflexivity.
Qed.

(* the run from the first call's bit-clear return overflows at the second call: its NoCapOut returns are bit-set *)
Theorem jc_nocap_ret : forall l co x b, NoCapOut Ocap2 (Rjc kj) (DRet (mkSC 3 b l co x)) -> b = true.
Proof.
  intros l co x [|] Hn; [reflexivity|]. exfalso.
  apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
  exists 1, (hst 1 false fsA x). split; [|reflexivity].
  eapply hb_more; [exact I|reflexivity|intros []|]. apply hb_now; [exact I|reflexivity].
Qed.

(* the second call's own outcome overflows *)
Theorem jc_nocap_halt : forall x, ~ NoCapOut Ocap2 (Rjc kj) (DHalt 1 (hst 1 false fsA x)).
Proof. intros x Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [reflexivity|exact cap_msg_caperr]. Qed.

End JumpCallToy.

(* THE SENTINEL. Its proof states the capacity step at the second call itself (the bit-clear return's run overflows
   there, and so does the second call's own outcome), so a split call that only a jump reaches is not exempt *)
Theorem jc_no_split : forall kj lg d,
  ~ DecisionSplit Ejc Ocap2 Wtoy Lsplit (Rjc kj) lg d /\ ~ DecisionSplitV Ejc Ocap2 Wtoy Lsplit (Rjc kj) lg d.
Proof.
  intros kj lg d.
  assert (H : forall ro c o o' v e v' e', COut Lsplit (Rjc kj) lg c o -> COut Lsplit (Rjc kj) lg c o' ->
            GradedOut Ejc Ocap2 Wtoy (Rjc kj) d ro o v e -> GradedOut Ejc Ocap2 Wtoy (Rjc kj) d ro o' v' e' ->
            NoCapOut Ocap2 (Rjc kj) o -> NoCapOut Ocap2 (Rjc kj) o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    assert (Hu : o = o').
    { destruct (jc_cout kj lg c o Hc) as [[Hp [b ->]]|[Hp [->| ->]]];
      destruct (jc_cout kj lg c o' Hc') as [[Hp' [b' ->]]|[Hp' [->| ->]]];
      try (rewrite Hp in Hp'; discriminate Hp');
      try (exfalso; exact (jc_nocap_halt kj _ Hk)); try (exfalso; exact (jc_nocap_halt kj _ Hk')); try reflexivity.
      rewrite (jc_nocap_ret kj _ _ _ _ Hk), (jc_nocap_ret kj _ _ _ _ Hk'). reflexivity. }
    subst o'. exact (graded_out_functional Ejc Ocap2 Wtoy (Rjc kj) (ct_fuel _ _ _ _) d ro o v e v' e' G1 G2). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem jc_no_kill : forall kj lg Inv same_obs d,
  ~ ai0c_kill_stmt Ejc Ocap2 Wtoy Lsplit (Rjc kj) lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Ejc Ocap2 Wtoy Lsplit (Rjc kj) lg Inv same_obs d.
Proof.
  intros kj lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (jc_no_split kj lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (jc_no_split kj lg d) Hs).
Qed.

(* ---------------------------------------------------------------- §O (m): a compiling grade *)

(* §O (m) (version 21, fix part; the design check of part 2, C R21D-1 MEDIUM, row B22's VCompiles case): AN
   OVERFLOWING OUTCOME GRADED VCompiles. In every earlier §O toy an outcome whose split pass overflows is graded
   VFails, so NoCapOut asked only of an outcome whose graded verdict fails (the check's B22v: v <> VCompiles ->
   NoCapOut o, and so for o') kept every Sentinels.v statement and met only proof shapes and the pins [M:
   ~/.cache/lp-ai0c/v21/dcheck/coq/plants/B22v/layers.txt]. Rgv: §O (g)'s Rao on the call family whose return halts,
   from the document's own files (the tag 0), with the bit set by a main-memory overflow (rc 1, cap_msg, leaving fsA)
   and with the bit clear by another error (rc 1, err2, leaving gv_fsC); from fsA or fsB every pass compiles leaving
   fsB, and from gv_fsC every pass fails again with err2 (gv_out). Graded in d0's loop pass 0, pdfTeX's own outcome
   (the bit set) overflows on its split pass and is graded VCompiles (its retry from fsA compiles and so does the
   confirming pass), the bit-clear return VFails 1 false with err2 after three passes (gv_graded): every conjunct of a
   split but the capacity one holds (gv_pair). Where the files' tag is 1, 2 or 3 both returns halt alike, so a
   NoCapOut return is graded as the bit-clear one (gv_out_cases), no two NoCapOut outcomes of a call are graded apart,
   and no DecisionSplit or DecisionSplitV holds on any document at any legality (gv_no_split, whose proof states the
   capacity step itself): no KILL (gv_no_kill). WEAKENING B22v: the bit-set outcome is graded VCompiles, so the
   weakened conjunct does not ask its NoCapOut, gv_pair is a DecisionSplit and a DecisionSplitV on d0 and
   gv_no_split's statement is false [M: ~/.cache/lp-ai0c/v21/fix/coq/plants/B22v, its probe
   ~/.cache/lp-ai0c/v21/fix/coq/probes/B22vProbe21.v]. *)

Definition gv_fsC : fsnap := [([3], [])].   (* the files another error leaves *)
Definition gv_out (b : bool) (x : io) : Z * state :=
  if (c2_tag x =? 1) || (c2_tag x =? 2) then (0, hst 0 true fsB x)
  else if c2_tag x =? 3 then (1, hst 2 false gv_fsC x)
  else if b then (1, hst 1 false fsA x) else (1, hst 2 false gv_fsC x).
Definition gv_cont (b : bool) (x : io) : option (Z * state) := Some (gv_out b x).

Definition Rgv : Resumable := Rc ao_own ao_hout gv_cont ao_pout ao_ret ao_halt.
Definition Egv : Engine := Ec (ct_fin ao_own ao_hout gv_cont ao_pout).

Definition ogvA : DOut SC := DRet (mkSC 3 true 1 17 x0).
Definition ogvB : DOut SC := DRet (mkSC 3 false 1 17 x0).

Lemma gv_reach_c2 : Reach Rgv (start Rgv x0) (mkSC 2 false 1 17 x0).
Proof. exact (ct_reach_call ao_own ao_hout gv_cont ao_pout ao_ret ao_halt d0 _ 1 17 pos_d0). Qed.

(* the two returns, graded in d0's loop pass 0: the bit-set one overflows on its split pass and is graded VCompiles *)
Theorem gv_graded :
  GradedOut Egv Ocap2 Wtoy Rgv d0 (RLoop 0) ogvA VCompiles None /\
  GradedOut Egv Ocap2 Wtoy Rgv d0 (RLoop 0) ogvB (VFails 1 false) (Some err2).
Proof.
  split.
  - exists 1, (hst 1 false fsA x0). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    change VCompiles with (verdict_of 0 true).
    eapply lr_confirm; [exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsA)); split; reflexivity|].
    exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
  - exists 1, (hst 2 false gv_fsC x0). split; [apply hb_now; [exact I|reflexivity]|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_retry; [exists 3%nat, 1, (hst 2 false gv_fsC (pass_io Wtoy d0 gv_fsC)); split; reflexivity
                     |discriminate|unfold max_passes; lia|].
    eapply lr_fail_last; [exists 3%nat, 1, (hst 2 false gv_fsC (pass_io Wtoy d0 gv_fsC)); split; reflexivity
                         |discriminate|reflexivity].
Qed.

(* the run from a return halts at once with gv_out's outcome *)
Lemma gv_halts3 : forall (P Q : SC -> Prop) b l co x rc st,
  HaltsBefore Rgv P Q (mkSC 3 b l co x) rc st -> (rc, st) = gv_out b x.
Proof.
  intros P Q b l co x rc st H.
  inversion H as [c0 rc0 st0 _ Hs|c0 c1 rc0 st0 _ Hs _ _]; subst; cbn -[gv_out] in Hs; [|discriminate].
  injection Hs as <- <-. destruct (gv_out b x); reflexivity.
Qed.

Lemma gv_hb3 : forall b l co x,
  HaltsBefore Rgv (fun _ => False) (fun _ => True) (mkSC 3 b l co x) (fst (gv_out b x)) (snd (gv_out b x)).
Proof. intros b l co x. apply hb_now; [exact I|reflexivity]. Qed.

(* both returns halt alike, or the bit is set and the run overflows *)
Lemma gv_out_cases : forall b x, gv_out b x = gv_out false x \/ (b = true /\ gv_out b x = (1, hst 1 false fsA x)).
Proof.
  intros b x. unfold gv_out.
  destruct (c2_tag x =? 1), (c2_tag x =? 2), (c2_tag x =? 3), b; cbn; auto.
Qed.

(* every conjunct of a split but the capacity one *)
Theorem gv_pair : forall lg,
  exists ro fs c o o', LRunsAs Ocap2 Wtoy Lsplit Rgv lg d0 ro fs /\
    LReach Lsplit Rgv lg (start Rgv (pass_io Wtoy d0 fs)) c /\
    COut Lsplit Rgv lg c o /\ COut Lsplit Rgv lg c o' /\
    GradedOut Egv Ocap2 Wtoy Rgv d0 ro o VCompiles None /\
    GradedOut Egv Ocap2 Wtoy Rgv d0 ro o' (VFails 1 false) (Some err2) /\
    o = ogvA /\ ~ NoCapOut Ocap2 Rgv o /\ NoCapOut Ocap2 Rgv o'.
Proof.
  intros lg. destruct gv_graded as [G1 G2].
  exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), ogvA, ogvB.
  split; [apply llp_first|].
  split; [exact (reach_lreach Lsplit Rgv lg _ _ gv_reach_c2)|].
  split; [left; exists DLine; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply (ct_doutD_ret ao_own ao_hout gv_cont ao_pout ao_ret ao_halt); exact I|].
  split; [exact G1|]. split; [exact G2|]. split; [reflexivity|].
  split.
  - intros Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
    exists 1, (hst 1 false fsA x0). split; [apply hb_now; [exact I|reflexivity]|reflexivity].
  - intros po (rc & st & Hh & ->). pose proof (gv_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
    cbn in Heq. injection Heq as -> ->. apply caperro_short. cbn. lia.
Qed.

(* every outcome of a call is a return with some bit *)
Lemma gv_cout : forall lg c o, COut Lsplit Rgv lg c o ->
  exists b, o = DRet (mkSC 3 b (sc_line c) (sc_col c) (sc_io c)).
Proof.
  intros lg [pc b l co x] o [[k [Hk Ho]]|Hd].
  - destruct pc as [|[|[|pc]]]; cbn in Hk; try discriminate. injection Hk as <-.
    destruct o as [c'|rc st].
    + inversion Ho as [c1 c2 _ Hs Hp|c1 c2 c3 _ Hs Hnp _]; subst; cbn in Hs; injection Hs as <-.
      * exists true. reflexivity.
      * exfalso. apply Hnp. reflexivity.
    + inversion Ho as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs Hnp _]; subst; cbn in Hs; try discriminate.
      injection Hs as <-. exfalso. apply Hnp. reflexivity.
  - destruct (ct_doutD ao_own ao_hout gv_cont ao_pout ao_ret ao_halt lg _ o Hd) as [_ Ho].
    destruct o as [c'|rc st]; [|destruct Ho]. destruct Ho as [-> _]. exists (sc_bit c'). reflexivity.
Qed.

(* THE SENTINEL. Its proof states the capacity step itself (the bit-set return's run overflows where the files' tag
   is not 1, 2 or 3, whatever that return is graded) and, elsewhere, that both returns halt alike *)
Theorem gv_no_split : forall lg d,
  ~ DecisionSplit Egv Ocap2 Wtoy Lsplit Rgv lg d /\ ~ DecisionSplitV Egv Ocap2 Wtoy Lsplit Rgv lg d.
Proof.
  intros lg d.
  assert (Hn : forall ro l co x b v e, NoCapOut Ocap2 Rgv (DRet (mkSC 3 b l co x)) ->
            GradedOut Egv Ocap2 Wtoy Rgv d ro (DRet (mkSC 3 b l co x)) v e ->
            GradedOut Egv Ocap2 Wtoy Rgv d ro (DRet (mkSC 3 false l co x)) v e).
  { intros ro l co x b v e Hk G. destruct (gv_out_cases b x) as [Eq|[-> Eq]].
    - destruct G as (rc & st & Hh & Hm). pose proof (gv_halts3 _ _ _ _ _ _ _ _ Hh) as Heq.
      rewrite Eq in Heq. exists rc, st. split; [|exact Hm].
      pose proof (gv_hb3 false l co x) as H3. rewrite <- Heq in H3. exact H3.
    - exfalso. apply (Hk (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
      exists 1, (hst 1 false fsA x). split; [|reflexivity].
      pose proof (gv_hb3 true l co x) as H3. rewrite Eq in H3. exact H3. }
  assert (H : forall ro c o o' v e v' e', COut Lsplit Rgv lg c o -> COut Lsplit Rgv lg c o' ->
            GradedOut Egv Ocap2 Wtoy Rgv d ro o v e -> GradedOut Egv Ocap2 Wtoy Rgv d ro o' v' e' ->
            NoCapOut Ocap2 Rgv o -> NoCapOut Ocap2 Rgv o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (gv_cout lg c o Hc) as [b ->]. destruct (gv_cout lg c o' Hc') as [b' ->].
    exact (graded_out_functional Egv Ocap2 Wtoy Rgv (ct_fuel _ _ _ _) d ro _ v e v' e'
             (Hn ro _ _ _ b v e Hk G1) (Hn ro _ _ _ b' v' e' Hk' G2)). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

Theorem gv_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt Egv Ocap2 Wtoy Lsplit Rgv lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Egv Ocap2 Wtoy Lsplit Rgv lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (gv_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (gv_no_split lg d) Hs).
Qed.

(* ---------------------------------------------------------------- §O (n): no first error *)

(* §O (n) (version 21, fix part; the design check of part 2, C R21D-1 MEDIUM and C R21D-2 LOW, row C12): CapErrO's
   None CASE. §O (e)'s lp_split rests on Proofs.v's caperro_none for the split passes that end with no error
   (lp_split_pass_clean), so CapErrO's None case made True (the check's C12, a widening: every outcome whose split
   pass ends with no error counted as an overflow) was refused at caperro_none and the CapErrO_eq pin alone, lp_split
   and lp_kill compiling on that refused lemma [M: ~/.cache/lp-ai0c/v21/dcheck/coq/probes/c12/onplant.out].
   lpn_split is lp_split's statement with the None case stated in its own proof (the split pass of each outcome ends
   rc 0 with no first error, and no first error is no overflow), not through caperro_none. WEAKENING C12: every
   outcome of Rlp's call ends its split pass with no error or with cap_msg, so none is NoCapOut, no DecisionSplit
   holds on d0 and lpn_split's statement is false [M: ~/.cache/lp-ai0c/v21/fix/coq/plants/C12, its probe
   ~/.cache/lp-ai0c/v21/fix/coq/probes/C12Probe21.v]. *)

Theorem lpn_split : forall lg,
  DecisionSplit Elp Ocap2 Wtoy Lsplit Rlp lg d0 /\ DecisionSplitV Elp Ocap2 Wtoy Lsplit Rlp lg d0.
Proof.
  intros lg.
  assert (Hr : LRunsAs Ocap2 Wtoy Lsplit Rlp lg d0 (RLoop 0) (io_fs (w_doc_io Wtoy d0))) by apply llp_first.
  assert (Hl : LReach Lsplit Rlp lg (start Rlp (pass_io Wtoy d0 (io_fs (w_doc_io Wtoy d0))))
                 (mkSC 2 false 1 17 x0))
    by exact (reach_lreach Lsplit Rlp lg _ _ lp_reach_c2).
  assert (Ho : COut Lsplit Rlp lg (mkSC 2 false 1 17 x0) olpA).
  { left. exists DLine. split; [reflexivity|]. apply until_one; [exact I|reflexivity|reflexivity]. }
  assert (Ho' : COut Lsplit Rlp lg (mkSC 2 false 1 17 x0) olpB).
  { right. apply (ct_doutD_ret lp_own lp_hout lp_cont lp_pout lp_ret lp_halt). reflexivity. }
  destruct lp_graded as [G1 G2].
  (* the split pass of each outcome ends rc 0 with no first error, and CapErrO of no first error is False: stated
     here, not through caperro_none *)
  assert (Hk : forall o, o = olpA \/ o = olpB -> NoCapOut Ocap2 Rlp o).
  { intros o [->| ->] po (rc & st & Hh & ->);
      inversion Hh as [c1 code st1 _ Hs|c1 c2 code st1 _ Hs _ _]; subst; cbn in Hs;
      try discriminate; injection Hs as <- <-; cbn; intros []. }
  pose proof (Hk olpA (or_introl eq_refl)) as HkA. pose proof (Hk olpB (or_intror eq_refl)) as HkB.
  split.
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), olpA, olpB.
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), (Some cap_msg).
    split; [exact G1|]. split; [exact G2|]. split; [intros [H _]; discriminate|].
    split; [exact HkA|exact HkB].
  - exists (RLoop 0), (io_fs (w_doc_io Wtoy d0)), (mkSC 2 false 1 17 x0), olpA, olpB.
    split; [exact Hr|]. split; [exact Hl|]. split; [exact Ho|]. split; [exact Ho'|].
    exists VCompiles, None, (VFails 1 false), (Some cap_msg).
    split; [exact G1|]. split; [exact G2|]. split; [discriminate|].
    split; [exact HkA|exact HkB].
Qed.

(* ---------------------------------------------------------------- §O (o): the path to the split call *)

(* §O (o) (version 22; review 21, R21K-1 LOW; brief §0.4, §2.1): AN OVERFLOW ON A SPLIT PASS WHOSE PATH TO THE SPLIT CALL,
   AND WHOSE EARLIER PASSES' PATHS, PASS ONE CONFIGURATION OF EVERY OBSERVATION FIELD'S EVERY CASE. Rule (iii) of the
   derivation, applied to every configuration a run relation binds (derive.py, version 22), gives table (B) axes version
   21 lacked: the events on the path LReach takes to the split call (B23) and on the path of an earlier pass whose files
   the split pass starts from (B24, B24b). Every §O toy's split call follows its body start's dispatch point at once, and
   its earlier passes' paths are as short, so NoCapOut asked only where no page builder entry lies on the path to the
   split call (review 21's PathProbe.v, DSP and DSPV) kept every Sentinels.v statement true [M:
   ~/.cache/lp-ai0c/review21/killmeaning/work/AI/PathProbe.v, rc 0, re-run on version 22's tree in
   ~/.cache/lp-ai0c/v22/coq/probes/]. The shape is realistic [R: pdftex.web l.29937]: new_graf runs "if nest_ptr=1 then
   build_page", so a top-level paragraph's line_break call follows a page builder entry. THE FAMILY Rpo out k, for a
   halting outcome [out]: pc 0 the start; pc 1 build_page's entry (pb Some true, first, as new_graf's) and pc 2 its
   exit, pc 3 a dispatch point (big_switch) and pc 4 a reswitch point, pc 5 and 6 a level's push and pop, pc 7 an
   argument's end (scan), pc 8, 10 and 12 a decision call of each kind, each returning at the next point (pc 9, 11 and
   13, a return of that kind) (po_events, po_cout), then pc 14 a decision call of the kind k, whose own decision returns
   with the bit set (pc 15, a return of the kind k; dout gives either bit), and pc 15's step halts with out's outcome
   for the bit. Where out overflows a bit-set return on files whose tag is not 2 (rc 1, cap_msg, fsA), compiles a
   bit-clear one with no first error, and halts both alike where the tag is 2, no DecisionSplit or DecisionSplitV holds
   on any document at any legality, for every k (po_no_split, whose proof states the capacity step itself), and no KILL
   (po_no_kill); the earlier calls have one outcome each, pdfTeX's own return. Rpp k (pp_out: the bit-clear return of
   the first pass leaves fsD, of any other fsB) and Rpq k (pq_out: of the first pass and of a pass from fsA, fsD) are
   two members (pp_no_split, pq_no_split, pp_no_kill, pq_no_kill). THE SPLITS, each with every conjunct but the capacity
   one: Rpp k's RETRY pass from fsA, whose earlier pass is pdfTeX's own first pass (pp_pair_retry, po_pass0_own); Rpp
   k's CONFIRMING pass from fsD, whose earlier pass is a pdfTeX_L first pass that jumps to the bit-clear return
   (pp_pair_confirm, po_pass_jump); Rpq k's CONFIRMING pass from fsD after TWO passes, pdfTeX's own first pass and a
   pdfTeX_L retry pass from fsA (pq_pair_confirm2). On each, the split pass's own path and every earlier pass's path
   pass every event before the call (po_lreach_mid). Graded, pdfTeX's own outcome and the bit-clear return are VFails 1
   false with cap_msg and VCompiles; pdfTeX's own outcome is not NoCapOut (po_ret_cap). WEAKENINGS: NoCapOut asked only
   where no configuration of a given event's case lies on the path to the split call (review 21's DSP is the case pb
   Some true: B23), on the earlier pass's path (B24), or on the path of the pass before it (B24b); under each,
   pp_pair_retry, pp_pair_confirm or pq_pair_confirm2 is a DecisionSplit and a DecisionSplitV on d0, so pp_no_split's
   or pq_no_split's statement is false [M: ~/.cache/lp-ai0c/v22/coq/plants/PP, PE, PE2 and their probes; probes/
   EventProbe22.v, a definitional probe over every event cell of the three axes, and PathProbe22.v, review 21's DSP on
   version 22's tree]. *)

Definition fsD : fsnap := [([4], [])].   (* the files a bit-clear return leaves, from which a confirming pass splits *)

(* Rpp's halting outcome: the bit-clear return of the first pass (the document's own files, tag 0) leaves fsD, of any
   other pass fsB *)
Definition pp_out (b : bool) (x : io) : Z * state :=
  if c2_tag x =? 2 then (0, hst 0 true fsB x)
  else if b then (1, hst 1 false fsA x)
  else if c2_tag x =? 0 then (0, hst 0 true fsD x) else (0, hst 0 true fsB x).
(* Rpq's: the bit-clear return of the first pass and of the retry pass from fsA (tags 0 and 1) leaves fsD, of any other
   pass fsB, so a confirming pass from fsD may follow two passes (pq_pair_confirm2) *)
Definition pq_out (b : bool) (x : io) : Z * state :=
  if c2_tag x =? 2 then (0, hst 0 true fsB x)
  else if b then (1, hst 1 false fsA x)
  else if (c2_tag x =? 0) || (c2_tag x =? 1) then (0, hst 0 true fsD x) else (0, hst 0 true fsB x).

Section PathFamily.
Variable out : bool -> io -> Z * state.

Definition po_step (c : SC) : StepRes SC :=
  match sc_pc c with
  | O => SNext (mkSC 1 false (fst (pos_of (io_stdin (sc_io c)))) (snd (pos_of (io_stdin (sc_io c))))
                     (sc_io c))
  | pc => if Nat.ltb pc 14 then SNext (mkSC (S pc) (sc_bit c) (sc_line c) (sc_col c) (sc_io c))
          else if Nat.eqb pc 14 then SNext (mkSC 15 true (sc_line c) (sc_col c) (sc_io c))
          else if Nat.eqb pc 15 then SHalted (fst (out (sc_bit c) (sc_io c))) (snd (out (sc_bit c) (sc_io c)))
          else SStuck StFuel (halt_st (sc_io c))
  end.

Definition po_dispatch (c : SC) : option (option (Z * Z * Z)) :=
  if Nat.eqb (sc_pc c) 3 then Some None else if Nat.eqb (sc_pc c) 4 then Some (Some (0, 0, 0)) else None.
Definition po_lev (c : SC) : option LevelEvent :=
  if Nat.eqb (sc_pc c) 5 then Some (EvPush LvTerminal 0)
  else if Nat.eqb (sc_pc c) 6 then Some (EvPop LvTerminal 0) else None.
Definition po_scan (c : SC) : option (Z * list Z * bool) :=
  if Nat.eqb (sc_pc c) 7 then Some (0, [], false) else None.
Definition po_pb (c : SC) : option bool :=
  if Nat.eqb (sc_pc c) 1 then Some true else if Nat.eqb (sc_pc c) 2 then Some false else None.
Definition po_dret (k : DKind) (c : SC) : option DKind :=
  if Nat.eqb (sc_pc c) 9 then Some DLine else if Nat.eqb (sc_pc c) 11 then Some DPage
  else if Nat.eqb (sc_pc c) 13 then Some DSplit else if Nat.eqb (sc_pc c) 15 then Some k else None.
Definition po_dcall (k : DKind) (c : SC) : option DKind :=
  if Nat.eqb (sc_pc c) 8 then Some DLine else if Nat.eqb (sc_pc c) 10 then Some DPage
  else if Nat.eqb (sc_pc c) 12 then Some DSplit else if Nat.eqb (sc_pc c) 14 then Some k else None.
(* dout at the split call (pc 14): a return with either bit (pc 15, the same position and io); no halt *)
Definition po_dout (_ : Legality) (c : SC) (o : DOut SC) : Prop :=
  sc_pc c = 14%nat /\
  match o with
  | DRet c' => sc_pc c' = 15%nat /\ sc_line c' = sc_line c /\ sc_col c' = sc_col c /\ sc_io c' = sc_io c
  | DHalt _ _ => False
  end.

Definition Rpo (k : DKind) : Resumable :=
  mkRes SC (fun c => mkst (PArray.make 4%uint63 empty_block) (sc_line c) (sc_col c)
                          (Z.of_nat (sc_pc c)) (sc_io c))
        (fun x => mkSC 0 false 0 0 x) po_step po_dispatch po_lev po_scan po_pb (po_dret k) (po_dcall k)
        po_dout (fun _ _ => False).
Definition po_pout (b : bool) (x : io) : option (Z * state) := Some (out b x).
Definition Epo : Engine := Ec (ct_fin ao_own ao_hout ao2_cont po_pout).
End PathFamily.

Definition x0A : io := pass_io Wtoy d0 fsA.
Definition x0D : io := pass_io Wtoy d0 fsD.

Section PathToy.
Variables (out : bool -> io -> Z * state) (k : DKind).
(* the halting outcome's three properties the sentinel rests on: a bit-set return overflows where the files' tag is not
   2; a bit-clear return compiles with no first error; where the tag is 2 both returns halt alike *)
Hypothesis out_cap : forall x, c2_tag x <> 2 -> out true x = (1, hst 1 false fsA x).
Hypothesis out_clear : forall x, exists fs, out false x = (0, hst 0 true fs x).
Hypothesis out_two : forall x, c2_tag x = 2 -> out true x = out false x.

(* the path from the start (pc 0) to the split call (pc 14) passes one configuration of every observation field's
   every case: pb's entry (pc 1, first) and exit, dispatch's big_switch and reswitch points, lev's push and pop, scan's
   argument end, dcall's three kinds and dret's three kinds (pc 8 to 13), then the split call of the kind k *)
Lemma po_events : forall b l co x,
  pb (Rpo out k) (mkSC 1 b l co x) = Some true /\ pb (Rpo out k) (mkSC 2 b l co x) = Some false /\
  dispatch (Rpo out k) (mkSC 3 b l co x) = Some None /\ dispatch (Rpo out k) (mkSC 4 b l co x) = Some (Some (0, 0, 0)) /\
  lev (Rpo out k) (mkSC 5 b l co x) = Some (EvPush LvTerminal 0) /\
  lev (Rpo out k) (mkSC 6 b l co x) = Some (EvPop LvTerminal 0) /\
  scan (Rpo out k) (mkSC 7 b l co x) = Some (0, [], false) /\
  dcall (Rpo out k) (mkSC 8 b l co x) = Some DLine /\ dret (Rpo out k) (mkSC 9 b l co x) = Some DLine /\
  dcall (Rpo out k) (mkSC 10 b l co x) = Some DPage /\ dret (Rpo out k) (mkSC 11 b l co x) = Some DPage /\
  dcall (Rpo out k) (mkSC 12 b l co x) = Some DSplit /\ dret (Rpo out k) (mkSC 13 b l co x) = Some DSplit /\
  dcall (Rpo out k) (mkSC 14 b l co x) = Some k.
Proof. intros b l co x. repeat split. Qed.

(* from pc 1 on, each step moves to the next program point up to pc 14, whose step sets the bit (pdfTeX's own decision),
   and pc 15's step halts with out's outcome *)
Lemma po_step_late : forall pc b l co x, (1 <= pc)%nat ->
  step (Rpo out k) (mkSC pc b l co x) =
  if Nat.ltb pc 14 then SNext (mkSC (S pc) b l co x)
  else if Nat.eqb pc 14 then SNext (mkSC 15 true l co x)
  else if Nat.eqb pc 15 then SHalted (fst (out b x)) (snd (out b x)) else SStuck StFuel (halt_st x).
Proof. intros [|pc] b l co x H; [lia|reflexivity]. Qed.

Lemma po_hist : forall c, hist_ok Lsplit (Rpo out k) c.
Proof. intros c. exists 0. split; [reflexivity|unfold warning_issued; lia]. Qed.

Lemma po_doutD_ret : forall lg l co x b,
  doutD Lsplit (Rpo out k) lg (mkSC 14 false l co x) (DRet (mkSC 15 b l co x)).
Proof.
  intros lg l co x b. split; [unfold po_dout; cbn; repeat split|]. exists k. split; [reflexivity|].
  split; [reflexivity|]. unfold KeepsCall. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [split; intros _; apply po_hist|]. split; reflexivity.
Qed.

Lemma po_start_step : forall fs,
  step (Rpo out k) (start (Rpo out k) (pass_io Wtoy d0 fs)) = SNext (mkSC 1 false 1 17 (pass_io Wtoy d0 fs)).
Proof.
  intros fs.
  change (step (Rpo out k) (start (Rpo out k) (pass_io Wtoy d0 fs))) with
    (SNext (mkSC 1 false (fst (pos_of (d_main d0))) (snd (pos_of (d_main d0))) (pass_io Wtoy d0 fs))).
  unfold pos_of. rewrite pos_d0. reflexivity.
Qed.

(* pdfTeX's own steps from pc m to pc n, 1 <= m <= n <= 14 *)
Lemma po_reach_mid : forall j m b l co x, (1 <= m)%nat -> (m + j <= 14)%nat ->
  Reach (Rpo out k) (mkSC m b l co x) (mkSC (m + j) b l co x).
Proof.
  induction j as [|j IH]; intros m b l co x Hm Hj.
  - rewrite Nat.add_0_r. constructor.
  - eapply reach_step; [rewrite po_step_late by lia; destruct (Nat.ltb_spec m 14); [reflexivity|lia]|].
    replace (m + S j)%nat with (S m + j)%nat by lia. apply IH; lia.
Qed.

(* on every pass of d0, from any files: pdfTeX's own path from the start passes the configuration at every pc n,
   1 <= n <= 14, and reaches the split call (pc 14) from it *)
Lemma po_lreach_mid : forall lg fs n, (1 <= n)%nat -> (n <= 14)%nat ->
  LReach Lsplit (Rpo out k) lg (start (Rpo out k) (pass_io Wtoy d0 fs)) (mkSC n false 1 17 (pass_io Wtoy d0 fs)) /\
  LReach Lsplit (Rpo out k) lg (mkSC n false 1 17 (pass_io Wtoy d0 fs)) (mkSC 14 false 1 17 (pass_io Wtoy d0 fs)).
Proof.
  intros lg fs n H1 H2. split.
  - apply reach_lreach. eapply reach_step; [apply po_start_step|].
    pose proof (po_reach_mid (n - 1) 1 false 1 17 (pass_io Wtoy d0 fs) ltac:(lia) ltac:(lia)) as R.
    replace (1 + (n - 1))%nat with n in R by lia. exact R.
  - apply reach_lreach.
    pose proof (po_reach_mid (14 - n) n false 1 17 (pass_io Wtoy d0 fs) ltac:(lia) ltac:(lia)) as R.
    replace (n + (14 - n))%nat with 14%nat in R by lia. exact R.
Qed.

Lemma po_reach_call : forall lg fs,
  LReach Lsplit (Rpo out k) lg (start (Rpo out k) (pass_io Wtoy d0 fs)) (mkSC 14 false 1 17 (pass_io Wtoy d0 fs)).
Proof. intros lg fs. exact (proj1 (po_lreach_mid lg fs 14 ltac:(lia) ltac:(lia))). Qed.

Lemma po_hb15 : forall b l co x,
  HaltsBefore (Rpo out k) (fun _ => False) (fun _ => True) (mkSC 15 b l co x) (fst (out b x)) (snd (out b x)).
Proof. intros b l co x. apply hb_now; [exact I|]. rewrite po_step_late by lia. reflexivity. Qed.

Lemma po_halts15 : forall (P Q : SC -> Prop) b l co x rc st,
  HaltsBefore (Rpo out k) P Q (mkSC 15 b l co x) rc st -> (rc, st) = out b x.
Proof.
  intros P Q b l co x rc st H.
  destruct (halts_functional (Rpo out k) _ _ _ _ _ _ _ _ _ H (po_hb15 b l co x)) as [-> ->].
  destruct (out b x). reflexivity.
Qed.

(* the decision calls: pc 8, 10, 12 (of the kinds DLine, DPage, DSplit) and pc 14 (of the kind k) *)
Lemma po_dcall_cases : forall c k', dcall (Rpo out k) c = Some k' ->
  (sc_pc c = 8%nat /\ k' = DLine) \/ (sc_pc c = 10%nat /\ k' = DPage) \/ (sc_pc c = 12%nat /\ k' = DSplit) \/
  (sc_pc c = 14%nat /\ k' = k).
Proof.
  intros [pc b l co x] k' H. change (po_dcall k (mkSC pc b l co x) = Some k') in H. unfold po_dcall in H.
  change (sc_pc (mkSC pc b l co x)) with pc in H |- *.
  destruct (Nat.eqb_spec pc 8); [injection H as <-; left; split; [exact e|reflexivity]|].
  destruct (Nat.eqb_spec pc 10); [injection H as <-; right; left; split; [exact e|reflexivity]|].
  destruct (Nat.eqb_spec pc 12); [injection H as <-; right; right; left; split; [exact e|reflexivity]|].
  destruct (Nat.eqb_spec pc 14); [injection H as <-; right; right; right; split; [exact e|reflexivity]|]. discriminate.
Qed.

(* every outcome of a call: at pc 8, 10 or 12 pdfTeX's own return at the next point; at pc 14 a return with some bit *)
Lemma po_cout : forall lg c o, COut Lsplit (Rpo out k) lg c o ->
  (((sc_pc c = 8%nat \/ sc_pc c = 10%nat \/ sc_pc c = 12%nat)) /\
     o = DRet (mkSC (S (sc_pc c)) (sc_bit c) (sc_line c) (sc_col c) (sc_io c))) \/
  (sc_pc c = 14%nat /\ exists b, o = DRet (mkSC 15 b (sc_line c) (sc_col c) (sc_io c))).
Proof.
  intros lg [pc b l co x] o [[k' [Hk Ho]]|Hd].
  - assert (Hs : step (Rpo out k) (mkSC pc b l co x) =
                 if Nat.ltb pc 14 then SNext (mkSC (S pc) b l co x) else SNext (mkSC 15 true l co x)).
    { destruct (po_dcall_cases _ _ Hk) as [[Hp _]|[[Hp _]|[[Hp _]|[Hp _]]]]; cbn in Hp; subst pc; reflexivity. }
    assert (Hr : forall c1, step (Rpo out k) (mkSC pc b l co x) = SNext c1 -> dret (Rpo out k) c1 = Some k').
    { intros c1 E. rewrite Hs in E.
      destruct (po_dcall_cases _ _ Hk) as [[Hp ->]|[[Hp ->]|[[Hp ->]|[Hp ->]]]]; cbn in Hp; subst pc;
        cbn in E; injection E as <-; reflexivity. }
    destruct o as [c'|rc st].
    + inversion Ho as [c1 c2 _ Hs1 Hp1|c1 c2 c3 _ Hs1 Hnp _]; subst.
      * destruct (po_dcall_cases _ _ Hk) as [[Hp ->]|[[Hp ->]|[[Hp ->]|[Hp ->]]]]; cbn in Hp; subst pc;
          rewrite Hs in Hs1; cbn in Hs1; injection Hs1 as <-.
        -- left. split; [left; reflexivity|reflexivity].
        -- left. split; [right; left; reflexivity|reflexivity].
        -- left. split; [right; right; reflexivity|reflexivity].
        -- right. split; [reflexivity|]. exists true. reflexivity.
      * exfalso. exact (Hnp (Hr _ Hs1)).
    + exfalso. inversion Ho as [c1 code st1 _ Hs1|c1 c2 code st1 _ Hs1 Hnp _]; subst.
      * rewrite Hs in Hs1. destruct (Nat.ltb pc 14); discriminate.
      * exact (Hnp (Hr _ Hs1)).
  - destruct Hd as [[Hpc Ho] _]. cbn in Hpc. subst pc. right. split; [reflexivity|].
    destruct o as [[pc' b' l' co' x']|rc st]; cbn in Ho; [|destruct Ho].
    destruct Ho as (H1 & H2 & H3 & H4). cbn in H1, H2, H3, H4. subst. exists b'. reflexivity.
Qed.

(* the run from a return with the bit set, where the files' tag is not 2, overflows on the same pass *)
Theorem po_ret_cap : forall l co x, c2_tag x <> 2 ->
  ~ NoCapOut Ocap2 (Rpo out k) (DRet (mkSC 15 true l co x)).
Proof.
  intros l co x Ht Hn. apply (Hn (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
  pose proof (po_hb15 true l co x) as H. rewrite (out_cap x Ht) in H.
  exists 1, (hst 1 false fsA x). split; [exact H|reflexivity].
Qed.

(* a bit-clear return is NoCapOut: its run halts with no first error *)
Lemma po_clear_nocap : forall l co x, NoCapOut Ocap2 (Rpo out k) (DRet (mkSC 15 false l co x)).
Proof.
  intros l co x po (rc & st & Hh & ->). pose proof (po_halts15 _ _ _ _ _ _ _ _ Hh) as Heq.
  destruct (out_clear x) as [fs Ef]. rewrite Ef in Heq. injection Heq as -> ->. exact caperro_none.
Qed.

(* THE SENTINEL, for every halting outcome with the three properties. Its proof states the capacity step itself (a
   bit-set return's run overflows where the files' tag is not 2), that where the tag is 2 both returns halt alike, and
   that each earlier call has one outcome *)
Theorem po_no_split : forall lg d,
  ~ DecisionSplit (Epo out) Ocap2 Wtoy Lsplit (Rpo out k) lg d /\
  ~ DecisionSplitV (Epo out) Ocap2 Wtoy Lsplit (Rpo out k) lg d.
Proof.
  intros lg d.
  assert (Hn : forall ro l co x b v e, NoCapOut Ocap2 (Rpo out k) (DRet (mkSC 15 b l co x)) ->
            GradedOut (Epo out) Ocap2 Wtoy (Rpo out k) d ro (DRet (mkSC 15 b l co x)) v e ->
            GradedOut (Epo out) Ocap2 Wtoy (Rpo out k) d ro (DRet (mkSC 15 false l co x)) v e).
  { intros ro l co x b v e Hk G. destruct (Z.eq_dec (c2_tag x) 2) as [Et|Et].
    - destruct G as (rc & st & Hh & Hm). pose proof (po_halts15 _ _ _ _ _ _ _ _ Hh) as Heq.
      assert (Eb : out b x = out false x) by (destruct b; [exact (out_two x Et)|reflexivity]).
      rewrite Eb in Heq. pose proof (po_hb15 false l co x) as H. revert H Heq.
      destruct (out false x) as [rc0 st0]. intros H Heq. injection Heq as -> ->.
      exists rc0, st0. split; [exact H|exact Hm].
    - destruct b; [|exact G]. exfalso. apply (Hk (PO 1 false (Some cap_msg) fsA)); [|exact cap_msg_caperr].
      pose proof (po_hb15 true l co x) as H. rewrite (out_cap x Et) in H.
      exists 1, (hst 1 false fsA x). split; [exact H|reflexivity]. }
  assert (H : forall ro c o o' v e v' e', COut Lsplit (Rpo out k) lg c o -> COut Lsplit (Rpo out k) lg c o' ->
            GradedOut (Epo out) Ocap2 Wtoy (Rpo out k) d ro o v e ->
            GradedOut (Epo out) Ocap2 Wtoy (Rpo out k) d ro o' v' e' ->
            NoCapOut Ocap2 (Rpo out k) o -> NoCapOut Ocap2 (Rpo out k) o' -> v = v' /\ e = e').
  { intros ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'.
    destruct (po_cout lg c o Hc) as [[Hp ->]|[Hp [b ->]]];
    destruct (po_cout lg c o' Hc') as [[Hp' ->]|[Hp' [b' ->]]];
    try (exfalso; destruct Hp as [Hp|[Hp|Hp]]; lia);
    try (exfalso; destruct Hp' as [Hp'|[Hp'|Hp']]; lia).
    - exact (graded_out_functional (Epo out) Ocap2 Wtoy (Rpo out k) (ct_fuel _ _ _ _) d ro _ v e v' e' G1 G2).
    - exact (graded_out_functional (Epo out) Ocap2 Wtoy (Rpo out k) (ct_fuel _ _ _ _) d ro _ v e v' e'
               (Hn ro _ _ _ b v e Hk G1) (Hn ro _ _ _ b' v' e' Hk' G2)). }
  split.
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk')).
  - intros (ro & fs & c & o & o' & _ & _ & Hc & Hc' & v & e & v' & e' & G1 & G2 & Hne & Hk & Hk').
    exact (Hne (proj1 (H ro c o o' v e v' e' Hc Hc' G1 G2 Hk Hk'))).
Qed.

(* pdfTeX's own first pass of d0 (from the document's own files): its own path through every event to the split call,
   whose own decision sets the bit, and the overflow leaving fsA *)
Lemma po_pass0_own : forall lg,
  LPass Ocap2 Wtoy Lsplit (Rpo out k) lg d0 (io_fs (w_doc_io Wtoy d0)) (PO 1 false (Some cap_msg) fsA).
Proof.
  intros lg. exists (mkSC 15 true 1 17 x0), 1, (hst 1 false fsA x0). split.
  - eapply rt_trans; [exact (po_reach_call lg (io_fs (w_doc_io Wtoy d0)))|].
    apply rt_step. left. reflexivity.
  - split; [|reflexivity]. left.
    change (step (Rpo out k) (mkSC 15 true 1 17 x0)) with (@SHalted SC (fst (out true x0)) (snd (out true x0))).
    rewrite (out_cap x0 ltac:(discriminate)). reflexivity.
Qed.

(* a pdfTeX_L pass of d0 from files fs that jumps to the bit-clear return at the split call and halts with the bit-clear
   outcome *)
Lemma po_pass_jump : forall lg fs fs',
  out false (pass_io Wtoy d0 fs) = (0, hst 0 true fs' (pass_io Wtoy d0 fs)) ->
  LPass Ocap2 Wtoy Lsplit (Rpo out k) lg d0 fs (PO 0 true None fs').
Proof.
  intros lg fs fs' Ef. exists (mkSC 15 false 1 17 (pass_io Wtoy d0 fs)), 0, (hst 0 true fs' (pass_io Wtoy d0 fs)). split.
  - eapply rt_trans; [exact (po_reach_call lg fs)|].
    exact (jump_lreach Lsplit (Rpo out k) lg _ _ (po_doutD_ret lg 1 17 (pass_io Wtoy d0 fs) false)).
  - split; [|reflexivity]. left.
    change (step (Rpo out k) (mkSC 15 false 1 17 (pass_io Wtoy d0 fs))) with
      (@SHalted SC (fst (out false (pass_io Wtoy d0 fs))) (snd (out false (pass_io Wtoy d0 fs)))).
    rewrite Ef. reflexivity.
Qed.

(* the split call's two returns on a pass from files fs whose tag is not 2, with the bit-clear outcome's files fs' *)
Lemma po_pair_at : forall lg fs fs', c2_tag (pass_io Wtoy d0 fs) <> 2 ->
  out false (pass_io Wtoy d0 fs) = (0, hst 0 true fs' (pass_io Wtoy d0 fs)) ->
  LReach Lsplit (Rpo out k) lg (start (Rpo out k) (pass_io Wtoy d0 fs)) (mkSC 14 false 1 17 (pass_io Wtoy d0 fs)) /\
  COut Lsplit (Rpo out k) lg (mkSC 14 false 1 17 (pass_io Wtoy d0 fs)) (DRet (mkSC 15 true 1 17 (pass_io Wtoy d0 fs))) /\
  COut Lsplit (Rpo out k) lg (mkSC 14 false 1 17 (pass_io Wtoy d0 fs)) (DRet (mkSC 15 false 1 17 (pass_io Wtoy d0 fs))) /\
  ~ NoCapOut Ocap2 (Rpo out k) (DRet (mkSC 15 true 1 17 (pass_io Wtoy d0 fs))) /\
  NoCapOut Ocap2 (Rpo out k) (DRet (mkSC 15 false 1 17 (pass_io Wtoy d0 fs))) /\
  HaltsBefore (Rpo out k) (fun _ => False) (fun _ => True) (mkSC 15 true 1 17 (pass_io Wtoy d0 fs))
    1 (hst 1 false fsA (pass_io Wtoy d0 fs)) /\
  HaltsBefore (Rpo out k) (fun _ => False) (fun _ => True) (mkSC 15 false 1 17 (pass_io Wtoy d0 fs))
    0 (hst 0 true fs' (pass_io Wtoy d0 fs)) /\
  dcall (Rpo out k) (mkSC 14 false 1 17 (pass_io Wtoy d0 fs)) = Some k.
Proof.
  intros lg fs fs' Ht Ef.
  split; [exact (po_reach_call lg fs)|].
  split; [left; exists k; split; [reflexivity|]; apply until_one; [exact I|reflexivity|reflexivity]|].
  split; [right; apply po_doutD_ret|].
  split; [exact (po_ret_cap 1 17 _ Ht)|]. split; [apply po_clear_nocap|].
  split; [pose proof (po_hb15 true 1 17 (pass_io Wtoy d0 fs)) as H; rewrite (out_cap _ Ht) in H; exact H|].
  split; [pose proof (po_hb15 false 1 17 (pass_io Wtoy d0 fs)) as H; rewrite Ef in H; exact H|reflexivity].
Qed.

Theorem po_no_kill : forall lg Inv same_obs d,
  ~ ai0c_kill_stmt (Epo out) Ocap2 Wtoy Lsplit (Rpo out k) lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt (Epo out) Ocap2 Wtoy Lsplit (Rpo out k) lg Inv same_obs d.
Proof.
  intros lg Inv same_obs d. split.
  - intros (_ & _ & Hs & _). exact (proj1 (po_no_split lg d) Hs).
  - intros (_ & _ & Hs & _). exact (proj2 (po_no_split lg d) Hs).
Qed.

End PathToy.

(* ---- the two toys: Rpp k (pp_out) and Rpq k (pq_out) *)
Definition Rpp (k : DKind) : Resumable := Rpo pp_out k.
Definition Epp : Engine := Epo pp_out.
Definition Rpq (k : DKind) : Resumable := Rpo pq_out k.
Definition Epq : Engine := Epo pq_out.

Lemma pp_out_cap : forall x, c2_tag x <> 2 -> pp_out true x = (1, hst 1 false fsA x).
Proof. intros x H. unfold pp_out. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma pp_out_clear : forall x, exists fs, pp_out false x = (0, hst 0 true fs x).
Proof.
  intros x. unfold pp_out. destruct (c2_tag x =? 2); [eexists; reflexivity|].
  destruct (c2_tag x =? 0); eexists; reflexivity.
Qed.
Lemma pp_out_two : forall x, c2_tag x = 2 -> pp_out true x = pp_out false x.
Proof. intros x H. unfold pp_out. rewrite H. reflexivity. Qed.
Lemma pq_out_cap : forall x, c2_tag x <> 2 -> pq_out true x = (1, hst 1 false fsA x).
Proof. intros x H. unfold pq_out. rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity. Qed.
Lemma pq_out_clear : forall x, exists fs, pq_out false x = (0, hst 0 true fs x).
Proof.
  intros x. unfold pq_out. destruct (c2_tag x =? 2); [eexists; reflexivity|].
  destruct ((c2_tag x =? 0) || (c2_tag x =? 1)); eexists; reflexivity.
Qed.
Lemma pq_out_two : forall x, c2_tag x = 2 -> pq_out true x = pq_out false x.
Proof. intros x H. unfold pq_out. rewrite H. reflexivity. Qed.

(* THE SENTINELS *)
Theorem pp_no_split : forall k lg d,
  ~ DecisionSplit Epp Ocap2 Wtoy Lsplit (Rpp k) lg d /\ ~ DecisionSplitV Epp Ocap2 Wtoy Lsplit (Rpp k) lg d.
Proof. intros k. apply po_no_split; first [exact pp_out_cap|exact pp_out_clear|exact pp_out_two]. Qed.
Theorem pp_no_kill : forall k lg Inv same_obs d,
  ~ ai0c_kill_stmt Epp Ocap2 Wtoy Lsplit (Rpp k) lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Epp Ocap2 Wtoy Lsplit (Rpp k) lg Inv same_obs d.
Proof. intros k. apply po_no_kill; first [exact pp_out_cap|exact pp_out_clear|exact pp_out_two]. Qed.
Theorem pq_no_split : forall k lg d,
  ~ DecisionSplit Epq Ocap2 Wtoy Lsplit (Rpq k) lg d /\ ~ DecisionSplitV Epq Ocap2 Wtoy Lsplit (Rpq k) lg d.
Proof. intros k. apply po_no_split; first [exact pq_out_cap|exact pq_out_clear|exact pq_out_two]. Qed.
Theorem pq_no_kill : forall k lg Inv same_obs d,
  ~ ai0c_kill_stmt Epq Ocap2 Wtoy Lsplit (Rpq k) lg Inv same_obs d /\
  ~ ai0c_kill_v_stmt Epq Ocap2 Wtoy Lsplit (Rpq k) lg Inv same_obs d.
Proof. intros k. apply po_no_kill; first [exact pq_out_cap|exact pq_out_clear|exact pq_out_two]. Qed.

Section PathPairs.
Variable k : DKind.

(* Rpp k's RETRY pass from fsA: its earlier pass is pdfTeX's own first pass, whose path passes every event; every
   conjunct of a split but the capacity one *)
Theorem pp_pair_retry : forall lg,
  LRunsAs Ocap2 Wtoy Lsplit (Rpp k) lg d0 (RLoop 1) fsA /\
  LReach Lsplit (Rpp k) lg (start (Rpp k) x0A) (mkSC 14 false 1 17 x0A) /\
  COut Lsplit (Rpp k) lg (mkSC 14 false 1 17 x0A) (DRet (mkSC 15 true 1 17 x0A)) /\
  COut Lsplit (Rpp k) lg (mkSC 14 false 1 17 x0A) (DRet (mkSC 15 false 1 17 x0A)) /\
  GradedOut Epp Ocap2 Wtoy (Rpp k) d0 (RLoop 1) (DRet (mkSC 15 true 1 17 x0A)) (VFails 1 false) (Some cap_msg) /\
  GradedOut Epp Ocap2 Wtoy (Rpp k) d0 (RLoop 1) (DRet (mkSC 15 false 1 17 x0A)) VCompiles None /\
  ~ NoCapOut Ocap2 (Rpp k) (DRet (mkSC 15 true 1 17 x0A)) /\ NoCapOut Ocap2 (Rpp k) (DRet (mkSC 15 false 1 17 x0A)) /\
  dcall (Rpp k) (mkSC 14 false 1 17 x0A) = Some k.
Proof.
  intros lg.
  destruct (po_pair_at pp_out k pp_out_cap pp_out_clear lg fsA fsB ltac:(discriminate) eq_refl)
    as (Hl & Hc & Hc' & Hnk & Hk' & H1 & H2 & Hd).
  split; [eapply llp_next; [apply llp_first|apply (po_pass0_own pp_out k pp_out_cap)|discriminate|unfold max_passes; lia]|].
  split; [exact Hl|]. split; [exact Hc|]. split; [exact Hc'|].
  split.
  - exists 1, (hst 1 false fsA x0A). split; [exact H1|].
    eapply la_retry; [discriminate|unfold max_passes; lia|].
    eapply lr_fail_last; [exists 3%nat, 1, (hst 1 false fsA (pass_io Wtoy d0 fsA)); split; reflexivity
                         |discriminate|reflexivity].
  - split; [|split; [exact Hnk|split; [exact Hk'|exact Hd]]].
    exists 0, (hst 0 true fsB x0A). split; [exact H2|].
    change VCompiles with (verdict_of 0 true). eapply la_confirm.
    exists 3%nat, 0, (hst 0 true fsB (pass_io Wtoy d0 fsB)). split; reflexivity.
Qed.

(* Rpp k's CONFIRMING pass from fsD: its earlier pass is a pdfTeX_L first pass that jumps to the bit-clear return, whose
   path passes every event *)
Theorem pp_pair_confirm : forall lg,
  LRunsAs Ocap2 Wtoy Lsplit (Rpp k) lg d0 RConfirm fsD /\
  LReach Lsplit (Rpp k) lg (start (Rpp k) x0D) (mkSC 14 false 1 17 x0D) /\
  COut Lsplit (Rpp k) lg (mkSC 14 false 1 17 x0D) (DRet (mkSC 15 true 1 17 x0D)) /\
  COut Lsplit (Rpp k) lg (mkSC 14 false 1 17 x0D) (DRet (mkSC 15 false 1 17 x0D)) /\
  GradedOut Epp Ocap2 Wtoy (Rpp k) d0 RConfirm (DRet (mkSC 15 true 1 17 x0D)) (VFails 1 false) (Some cap_msg) /\
  GradedOut Epp Ocap2 Wtoy (Rpp k) d0 RConfirm (DRet (mkSC 15 false 1 17 x0D)) VCompiles None /\
  ~ NoCapOut Ocap2 (Rpp k) (DRet (mkSC 15 true 1 17 x0D)) /\ NoCapOut Ocap2 (Rpp k) (DRet (mkSC 15 false 1 17 x0D)) /\
  dcall (Rpp k) (mkSC 14 false 1 17 x0D) = Some k.
Proof.
  intros lg.
  destruct (po_pair_at pp_out k pp_out_cap pp_out_clear lg fsD fsB ltac:(discriminate) eq_refl)
    as (Hl & Hc & Hc' & Hnk & Hk' & H1 & H2 & Hd).
  split; [exists 0%nat, (io_fs (w_doc_io Wtoy d0)), true, None; split;
          [apply llp_first|exact (po_pass_jump pp_out k lg (io_fs (w_doc_io Wtoy d0)) fsD eq_refl)]|].
  split; [exact Hl|]. split; [exact Hc|]. split; [exact Hc'|].
  split; [exists 1, (hst 1 false fsA x0D); split; [exact H1|split; reflexivity]|].
  split; [exists 0, (hst 0 true fsB x0D); split; [exact H2|split; reflexivity]|].
  split; [exact Hnk|split; [exact Hk'|exact Hd]].
Qed.

(* Rpq k's CONFIRMING pass from fsD after TWO passes: pdfTeX's own first pass overflows and leaves fsA, the retry pass
   from fsA, a pdfTeX_L one, jumps to the bit-clear return and leaves fsD; the first pass's path and the retry pass's
   path pass every event *)
Theorem pq_pair_confirm2 : forall lg,
  LLoopPass Ocap2 Wtoy Lsplit (Rpq k) lg d0 1 fsA /\
  LPass Ocap2 Wtoy Lsplit (Rpq k) lg d0 fsA (PO 0 true None fsD) /\
  LRunsAs Ocap2 Wtoy Lsplit (Rpq k) lg d0 RConfirm fsD /\
  LReach Lsplit (Rpq k) lg (start (Rpq k) x0D) (mkSC 14 false 1 17 x0D) /\
  COut Lsplit (Rpq k) lg (mkSC 14 false 1 17 x0D) (DRet (mkSC 15 true 1 17 x0D)) /\
  COut Lsplit (Rpq k) lg (mkSC 14 false 1 17 x0D) (DRet (mkSC 15 false 1 17 x0D)) /\
  GradedOut Epq Ocap2 Wtoy (Rpq k) d0 RConfirm (DRet (mkSC 15 true 1 17 x0D)) (VFails 1 false) (Some cap_msg) /\
  GradedOut Epq Ocap2 Wtoy (Rpq k) d0 RConfirm (DRet (mkSC 15 false 1 17 x0D)) VCompiles None /\
  ~ NoCapOut Ocap2 (Rpq k) (DRet (mkSC 15 true 1 17 x0D)) /\ NoCapOut Ocap2 (Rpq k) (DRet (mkSC 15 false 1 17 x0D)) /\
  dcall (Rpq k) (mkSC 14 false 1 17 x0D) = Some k.
Proof.
  intros lg.
  destruct (po_pair_at pq_out k pq_out_cap pq_out_clear lg fsD fsB ltac:(discriminate) eq_refl)
    as (Hl & Hc & Hc' & Hnk & Hk' & H1 & H2 & Hd).
  assert (H0 : LLoopPass Ocap2 Wtoy Lsplit (Rpq k) lg d0 1 fsA).
  { eapply llp_next; [apply llp_first|apply (po_pass0_own pq_out k pq_out_cap)|discriminate|unfold max_passes; lia]. }
  assert (Hp1 : LPass Ocap2 Wtoy Lsplit (Rpq k) lg d0 fsA (PO 0 true None fsD))
    by exact (po_pass_jump pq_out k lg fsA fsD eq_refl).
  split; [exact H0|]. split; [exact Hp1|].
  split; [exists 1%nat, fsA, true, None; split; [exact H0|exact Hp1]|].
  split; [exact Hl|]. split; [exact Hc|]. split; [exact Hc'|].
  split; [exists 1, (hst 1 false fsA x0D); split; [exact H1|split; reflexivity]|].
  split; [exists 0, (hst 0 true fsB x0D); split; [exact H2|split; reflexivity]|].
  split; [exact Hnk|split; [exact Hk'|exact Hd]].
Qed.
End PathPairs.
