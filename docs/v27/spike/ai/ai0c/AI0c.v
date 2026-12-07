(* AI-0c part 1 (OPEN-129): the Coq STATEMENTS of the multi-pass and output-routine treatment, as row AI-0c of
   AI-scoping.md §8.2 lists them (spike/v27165-ai-scoping, b3828c3b): `decide` with the protocol's retry loop and
   per-pass start states (§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
   output-routine summaries keyed by read set (§2.4, §3.3), over the types of Interp.v (h2/coq at f4f50725), with
   `step*` as a parameter.

   VERSION 25, FIX PART (the design check of parts 1 and 2: C R25D-1 MEDIUM, C R25D-2 to C R25D-8 LOW;
   ~/.cache/lp-ai0c/v25/fix/, dcheck_dispositions.txt): comments only, no statement. C R25D-1: the dictated-run bullet
   of section 8 said, of a layout's continuation, "GRAY where a box or page sum passes 2^31 sp ..., a KILL where macro
   code reads a value of 2^30 sp or more", with neither (1b)'s "unless a KILL rests on other outcomes" nor (1c)'s "where
   R is not Stuck before the halt", and the self-check classed the sentence as history by a "withdrawn" that belongs to
   the clause after it; the sentence now says what (1b) and (1c) say, and ~/.cache/lp-ai0c/v25/coq/claims/claims.py
   scopes a history mark to its own clause and checks, rule R5, that a grade by a size or a read carries both hedges,
   here, in Sentinels.v, build.sh, sumsites.tsv and the NOTE's sections 5 to 7 (two more sentences, in the header and in
   dstuck's comment, now carry them). C R25D-3: (1c) and (4) state where a KILL's split call lies: at one call where the
   witness and a compiling row differ at one call, both measured (document fr_1100's hybrid chain, the late splits whose
   replacement ran once), and otherwise only where every hybrid run halts, the converse of split_runs that
   DecisionSplit's comment says is not proved, [I] (grades.tsv's column says which). C R25D-2, C R25D-7, C R25D-8: §8's
   generated blocks are regenerated from the battery's 292 rows (a rotated tabular and the hybrid chain added) with a
   coefficient read's operand counted as a printed size, pairs counted as pairs, every read site with both installations
   and a definition line glossed with the statement that reads it.
   VERSION 25, PART 2 (review 24, R24P-1 = R24C-2 MEDIUM; R24C-3 = R24P-4, R24C-4, R24C-5, R24C-6, R24VC-1, R24K-1,
   R24K-2, R24K-3, R24VK-1, R24VK-2, R24VK-3, R24P-2, R24P-3, R24VP-1 LOW; brief section 0 rule 2, section 2): comments
   only, no statement. A GRADE AT A LEGALITY BELONGS TO A DOCUMENT and depends on all its layouts; GRAY is not monotone
   in the legality (a document with no PASS at LegalChosen is a KILL at LegalAll, R not Stuck before the halt, where a
   dictated late split makes macro code read a band value: document lt_100x22). Version 24 wrote a grade per row and
   called lt_100x22's rows GRAY at both legalities (version 24, withdrawn). Now no row carries a grade: the battery's
   table holds the measured cells only (~/.cache/lp-ai0c/v25/coq/instances/instances25_tl2026-laptop.tsv and the pinned
   oracle's, instances25_oracle.tsv), and ~/.cache/lp-ai0c/v25/coq/grades/grade_docs.py computes each document's grade
   at LegalChosen and at LegalAll from all its rows, per installation (grades.tsv), its rule in its header with this
   file's lines cited and printed; §8's bullet (4) states it. A sentence states a grade only as grades.tsv has it, and
   ~/.cache/lp-ai0c/v25/coq/claims/claims.py checks every such sentence of this file, Sentinels.v, build.sh's LIMIT
   lines and header, sumsites.tsv and the NOTE's sections 5 to 7 against it. (1c)'s KILL checks R's state first
   (R24VK-3), and (2) names GRAY by (1c)'s coefficient step (R24VK-2). Read sites name both installations (R24C-3). The
   battery gains 43 rows: review 24's judge's three files and the pass verifier's two, mixes of a second chunk's rows, a
   late split for lx_100x12, the scaled tabular, ltablex, an [H] float, late rows that show whether the split ran, and
   two engine rows (R24C-6, R24K-2, R24P-2, R24P-3, R24VK-3).
   VERSION 24, FIX PART (version 24's design check: R24D-1 MEDIUM, R24D-2 to R24D-8 LOW;
   ~/.cache/lp-ai0c/v24/fix/dcheck_dispositions.txt): comments only, no statement. PART 2'S OWN TEXT STILL SAID A
   RESULT OF A SHAPE (of a breakable tcolorbox that opens with text), and the design check found text-only boxes with
   the other result (rows cw3_s480_hs and cw3_s480_rs halt, rc 1; rows cw3_s440_hs and cw3_s440_rs, the same text 40pt
   higher on the page, end rc 0). THE KIND OF SENTENCE IS REMOVED, not the example: a result (rc, KILL, GRAY) is said
   of ROWS of the table only (version 24, withdrawn: a grade is now a document's, VERSION 25 above), in lists that
   instances/mk_text.py writes from the table (§8's (3a) to (3h) and the
   reaches of the owner's item (6)), and claims/claims.py checks every committed clause that names a row against that
   row's cells. Also: the engine statements list the tests the derived table has for a band value and no longer say
   that there is no other (\multiply's test is one, row S21; scan_glue's and scan_int's reads make none) (R24D-3); the
   sum-site derivation parses every procedure (a cleaning defect had dropped two, and its counts were wrong), fails on
   its own self-test otherwise, and derives which integer storage carries a size (R24D-2); a stand-in is said to be a
   document and not a dictated run, with an rs row (\rightskip=\hsize alone) beside each hs row (R24D-5); the gloss
   that put one word on a line is gone (R24D-6); the three sentences about files outside the table cite rows now
   (R24D-7); the 462 cells that kept version 23's credit with no measurement carry none (Sentinels.v's header;
   R24D-8).
   VERSION 24, PART 2 (review 23, R23VP-1, R23P-1, R23P-2 MEDIUM; R23K-1 to R23K-5, R23VK-1, R23VK-2, R23VP-2,
   R23VP-3, R23P-4 LOW; brief §0 rule 1, §2.3, §2.4): comments only, no statement. NO SENTENCE HERE CLASSES A NAMED
   ENVIRONMENT any more. Versions 17 to 23 did, each time from a few measured files, and each review found a file of
   the same environment with another result (§8's class limits name the rows; part 2's own example here did it once
   more: the fix part, above). What dout (b)'s exception, dstuck's comment and
   §8's class limits now hold about a box or a page is of two kinds: ENGINE STATEMENTS, about pdfTeX's code and R's
   semantics alone, each with its pdftex.web lines and its Coq step (~/.cache/lp-ai0c/v24/coq/sumsites.tsv: 32 rows
   whose lines are DERIVED from pdftex.web by sumderive/derive.py and classify.py, not listed by hand), and MEASURED
   INSTANCES, rows of ~/.cache/lp-ai0c/v24/coq/instances.tsv, whose header reads "Measured instances on this
   installation. Not a classification: another shape of the same environment can fall in another row." What reads a
   box or a page is macro code, and which of it runs depends on the D1, D2 and D3 decisions, on where the material
   starts on the page and on its content: §8's class limits say so once, as the reason. The band from 2^30 to 2^31
   sp, D3's split-off part, scan_dimen's coefficient and the owner's item (6) are restated there by the same rule;
   dout (f) (ii)'s one-layout pairs are worded by what dout (a)'s decisions are (R23K-3).
   VERSION 23 (its part 2 and its fix part; review 22, R22P-1 MEDIUM, R22P-2, R22K-1, R22K-3, R22V-P1 LOW; its design
   check, C R23D-1 MEDIUM, C R23D-2 to C R23D-5 LOW, ~/.cache/lp-ai0c/v23/fix/dcheck_dispositions.txt): comments
   only, no statement: dout (b)'s class (i) text, dstuck's comment and §8's class limits restated from the sum sites
   of pdftex.web: build_page's l.28220 sums the current page's lines, its too-full fire tested only at legal
   breakpoints, l.28254 (R22P-1), and scan_dimen tests a dimension it reads at 2^30 sp, l.10425 (R22V-P1); the
   Legality comment's LegalAll sentence sets (g)'s capacity exception aside (R22P-2); dout (f) (ii): D2 (a)'s record
   without a fire splits two legal decisions of one layout, and a record also sets best_page_break, best_size and
   best_ins_ptr, which fire_up alone reads (R22K-1, R22K-3, C R23D-5). Its sentences that classed environments by
   name, and its wording of the one-layout pairs, are withdrawn by version 24, part 2.
   VERSION 22 (review 21, R21K-1, R21K-2, R21P-2, R21P-3 LOW; brief §2.1-§2.5): comments only, no statement:
   dout (f) (ii)'s transcript LIMIT also splits two legal decisions of one layout (R21K-2); dout (e)'s D3 is
   moved by no listed parameter (R21P-2); the Legality comment says no int32 operation (R21P-3);
   LTwinsHalt's and DecisionSplit's name Sentinels.v §O (o) and rule (iii) as now applied (R21K-1).
   VERSION 21 (review 20, R20P-3 LOW; brief §2.1): comments only, no statement: dstuck's comment (§3) names every toy
   whose dstuck is not empty; LTwinsHalt's and DecisionSplit's name Sentinels.v §O (i), (j), (k) and §R (i), (j).
   VERSION 20, PART 2 (review 19, R19K-1, R19P-1, R19P-2 LOW; brief §4): comments only, no statement: FaithfulCause's
   comment names file_line_error_style's prefix (R19P-2); LTwinsHalt's and DecisionSplit's name Sentinels.v §R (f),
   §R (g) and §O (g) and the dimension tables in Sentinels.v's header (R19P-1, R19K-1).
   VERSION 19 (review 18, R18C-6, R18C-7, R18K-1, R18P-1, R18P-2; C R19D-1, C R19D-5): comments only, no statement.
   VERSION 18, PART 2 (review 17, R17C-1 = R17K-1 = R17P-5, R17C-2, R17K-2, R17K-3, R17P-2..4; brief §3, §4):
   no statement here changes. LTwinsHalt's dstuck conjunct is now refused on EVERY pass of every pdfTeX_L protocol
   run and wherever a pdfTeX_L run reaches the call (Proofs.v's no_pass_of_dstuck restated over LRunsAs, through
   kpass_of_lruns; Sentinels.v §R's later-pass and jump-only sentinels); CapErr's body is tied to twin/caps.txt by
   build.sh's generated capm Examples (§1's comment); LTwinsHalt and ObsAdmissible are cited at §10c, where they are
   (R17K-2); FaithfulCause's comment names pdfTeX's own tracing lines as a third case where the cause mapping
   differs (R17K-3); Legality's comment gives dout (e)'s widening (R17P-3).
   VERSION 17, PART 3 (review 16, R16T-1; brief §3): cap_names (§1) in twin/caps.txt's order, which build.sh's
   generated CapsV.v states as a Coq value, and §1's comment says how CapErr's bytes are checked.
   VERSION 17, PART 2 (review 17's design checks, R17SP-1..4, R17S-1..3; review 16's R16C-1 = R16K-2, R16C-2,
   R16P-2, R16P-3; brief §4), prose only here: dout (f)'s transcript names \tracingstats>1's ship_out report beside
   \tracingparagraphs (R17SP-1); dout (g), §1 and the pdf_mem sentence say "on the split pass" (R17SP-3, R17SP-4);
   SplitPass's comment drops object numbers, which no search allocates (R17SP-4); dout (b), dstuck's comment and
   §8's class limits DISCLOSE that the absurd-layout rule stops at the span: a layout an enclosing \vbox sums past
   2^31 sp after the call's return leaves the document with no PASS at either legality, GRAY unless a KILL rests on
   other outcomes (R17S-1 MEDIUM, a LIMIT, the owner's item; the "unless" is dout (b)'s present wording); dstuck's
   and dout (b)'s bounds made exact (R17S-3); (c)'s check_expand_pars bullet cites break_width's replace-text checks
   (R16P-3); (e)'s widening keeps the numbering LIMIT and the residual aside (R16C-2).
   Sentinels.v §O (c) gains the room error's measured lines and §O (f) a retry pass's overflow, a KILL (R16C-1 =
   R16K-2, R17SP-2).
   VERSION 17, PART 1 (review 16, R16K-1, R16P-1 MEDIUM; brief §1, §2): NoCapOut (§10c) reads the SPLIT PASS alone
   (GradedPass and LaterPass dropped): a later pass is pdfTeX's own fresh run, whose overflow is the layout's or
   one of the disclosed numbering, transcript, name and pool LIMIT channels' (DecisionSplit's comment, dout (f)(i),
   §1, §8's class limits). Resumable gains dstuck (§3): the calls where a legal layout that is NOT ABSURD (no line,
   box, page or insertion box of it past 2^31 sp) has a dictated run Stuck in R; LTwinsHalt (§10c) refuses them, so
   no PASS lists such a document (GRAY unless a KILL rests on the outcomes that exist); an absurd layout keeps dout
   (b)'s "no outcome"; ChosenSub (§10e) gains dstuck's inclusion. dout (b)'s exception rewritten by the search's
   classes (i) and (ii) (~/.cache/lp-ai0c/v17/design/stuck/inventory.md), correcting "never wrongly decided" and
   moving l.28316's h out of the dictated-only examples.
   VERSION 16, PART 2 (review 16's design checks: R16S-1 HIGH, R16S-2, R16S-3 MEDIUM, R16S-4, R16S-5, R16R-1..5 LOW;
   review 15, R15C-2, R15K-2, R15K-3; brief §5, §6): DecisionSplit's and DecisionSplitV's capacity conjunct is
   NoCapOut (§10c), over EVERY pass of each graded continuation (the split pass and LaterPass's, §1), where part 1
   read the graded, last pass's, first error alone (R16S-1); CapErr leaves the prefix free and compares its fixed
   bytes after print_char's new-line substitution (nl_subst; R16S-2, R16S-4), so cap_prefix and cap_room_prefix are
   cap_text and cap_room_text; dout's prose: (b) the count-scaled insertion sums (R16R-3), (c) finite_shrink's error
   and the first error on δ (R16R-2), two unreachable instance-load checks marked (R16R-5), \ignoreprimitiveerror
   named (R16R-4), (f) the instances read by NAME (tfm_lookup and copy_expand_params' rebinding; R16S-3) and the
   pool's silent bounds (R16S-5) added to what persists and to the LIMIT, the existence argument's post-break case and
   edges (R16R-1). Sentinels.v §O (b), §O (c) and §P are the new sentinels.
   VERSION 16, PART 1 (review 15, R15K-1 HIGH, R15P-1, R15P-2, R15C-1, R15P-3, R15T-2; brief §1-§4, §8): CapErr
   and CapErrO (§1), a cumulative capacity's overflow or read_font_info's room error, by the message line's
   bytes (er_msg's comment made exact); DecisionSplit and DecisionSplitV (§10c) gain ~ CapErrO e /\ ~ CapErrO
   e', so no KILL rests on a capacity in either direction (part 2: on every pass, NoCapOut). dout's prose:
   (b)'s arithmetic exception stated generally; (c)'s main-list font checks on δ through an earlier post-break
   check, and the five errs.txt sites it left unclassified; (e)'s one parameter list, with what each can move
   per call kind, and ChosenDec widened by (f)'s property; (f) corrected clause by clause (the search's
   persisting state and what reads it, the own-outcome equality restated with its exceptions, the resolution
   defined by its halt, with the existence argument and one residual); (g)'s KILL side checked in Coq.
   VERSION 15, PART 2 (review 15's design checks, R15A-1..5, R15CH-1..7; review 14, R14K-3, R14K-6;
   NOTE.md §1.7, §5, §6; brief §1 (i), §2): dout's prose answers the design checks (D2's fire forced at a
   too-full page and legal only where least_page_cost<awful_bad or p is recorded, a property of c; P3 only
   where \emergencystretch>0; l.25284 dictated, so a dictated run sums no demerits, and a dictated run
   Stuck in R has no outcome; the font-expansion sites of try_break's evaluation and check_expand_pars'
   post-break case on δ; pdfTeX's own outcome its decision's up to font and string numbers, a LIMIT; the
   resolution widened to every error a search raises before it decides; read_font_info's room check among
   the trusted capacities). §10e adds ChosenSub, the subset premise of Proofs.v's monotonicity theorems
   (§Mono). DecisionSplit's comment drops "exactly" (R14K-3), and the class limits at the fold list an
   outcome whose own continuation does not halt (R14K-6). No statement of version 14 changes.
   VERSION 15, PART 1 (review 14, R14P-1, R14P-2, R14K-1, R14K-2, R14P-3, R14P-4, R14K-5; NOTE.md §1.7, §6;
   brief §1 (a)-(h)): dout is defined BY DECISION, in ONE declarative definition (§3, the prose before
   Resumable's dout field, items (a)-(h)), which Legality's comment cites. A decision is data per call kind
   with its legality; the span's run under it is pdfTeX's own span code with the document's own values, each
   choosing test DICTATED by the decision (the tests, with their pdftex.web lines, are twin/tests.txt's,
   which build.sh checks against pdftex.web); LegalAll takes every legal decision, LegalChosen those
   pdfTeX's code arrives at under some values of the owner's parameters, so LegalChosen's outcomes are among
   LegalAll's by construction. Comments only: no statement or proof changes in this part.
   VERSION 14, PART 2a (review 13, R13P-1, R13T-2, R13P-2, R13P-3; NOTE.md §1.7, §5; brief §2):
   pdfTeX_L's decisions are taken at their CALLS. Resumable gets the trusted field [dcall] (§3: the
   call of D1 line_break, D2 the champion test and one insertion's choice, D3 vsplit's
   vert_break; the spans do not nest), and [dout] REPLACES [twin] (§3: the OUTCOMES of a call's
   span under a legal decision, a return DRet or a halt DHalt inside the span, change-file
   errors included; LegalChosen's and LegalAll's runs of the span; the capacities clause). Coq
   sees doutD (§10b: a call, a return of its kind, the kept items KeepsCall); twin and twinD are
   DEFINITIONS (two returns of one call, pdfTeX's own, OwnOut, or a doutD one); pdfTeX_L jumps
   from a call to a doutD return and a run ends at a DHalt too (LStep, LEnds). The fold is forced
   at calls (§4 DecCall, AtBoundary; §9 SegEnd, dec_segments_stmt over calls, call_segments_stmt
   as DesignRequirements' dr_call: no kernel segment end inside a span); a treatment's case at a
   call covers every outcome (§10c CallsCovered, over res_branches and OutHolds), DecAfterBody is
   at calls, ObsAdmissible closes Inv under the jump, and DecisionSplit compares two OUTCOMES of
   a reached call (GradedOut: a halt's graded outcome is the pass ending there). The meaning
   statements keep their form; Proofs.v proves them with no Obligation added, and without
   ObsClosed or same_obs (measured, NOTE.md §6). Version 13's halting-span LIMIT is gone: a
   decision that halts inside its span is a DHalt outcome. Version 13's statements are kept as
   *13 records (§10d; version 12's DesignRequirements as DesignRequirements13) for Split.v and
   Sentinels.v, whose version 13 toys make each call its own return (dcall = dret); part 2b adds
   the version 14 sentinels and ports (Sentinels.v §L-§M, §H (d), §A and §K ported; Split.v's
   version 14 block).
   VERSION 14, PART 1 (review 13, R13K-1; NOTE.md §1.7; brief §1): the kernel class is the
   BRANCHING class. A summary case may branch (Res's Branches, §7): a nonempty finite list of
   branches, each a continuation (BPost w d, what Post states) or an end alternative (BEnd al,
   AExact or ARc with its own write set), sound where ONE branch describes pdfTeX's run from
   the case's configuration (SoundRes and BrHolds, §9); a hole's continuation may branch too.
   The fold carries a worklist of (frames, abstract state) items with one shared, decreasing
   fuel, and ends a pass with every leaf's alternatives, or Outside with the first failing
   item's reason (fold, §8); loop_dec and retry are unchanged. Version 13's class made every
   alternative of an EndsAlt halt before the same segment end, so on review 13's RG.v
   (rg0/rg1's real shape) every treatment was Outside with no DecisionSplit. Post, Ends, EndsRc
   and EndsAlt stay as constructors and are the one-branch cases (Proofs.v, sound_one_branch,
   res_one_branch, res_one_alt; fold_one_path: a kernel whose cases hold no Branches folds as
   version 13's did). What the class still cannot express (guards uniform on γ, a hole
   spanning its level's life, fuel), and whether a layout-independent document can be GRAY
   because of it, is stated at the fold (§8).
   VERSION 13 (review 12; NOTE.md §1.7, §2; brief §0): PASS and KILL are stated as MEANINGS
   (§10c). PASS: every pdfTeX_L run of a member's protocol (any legal decision at every
   decision call, on every pass) grades as the treatment says (pass_meaning_stmt, proved in
   Proofs.v for every treatment and every legality). KILL: a DecisionSplit, two legal
   decisions at one decision return graded differently, every treatment Outside as a theorem
   (kill_of_decision_split), the verdict-only strength beside it (DecisionSplitV,
   ai0c_kill_v_stmt). Part 2a (R12C-1 = R12W-1, R12W-2..6, R12C-3, R12T-2): [twin] is two
   RETURNS OF ONE DECISION CALL (of D1 line_break, D2 the page builder's choice, D3 vsplit's
   vert_break) under two LEGAL decisions, nothing else (§3), legality a parameter with two
   instances (Legality: LegalAll, LegalChosen); a new trusted field [dret] marks the
   returns. Abstraction is forced at EVERY decision: SegEnd lists decision returns (§9),
   dec_segments_stmt empties the frames there, a treatment's body start precedes every
   decision return (DecAfterBody), and Reached, Inv and the bounds are taken under pdfTeX_L
   (LReach13 since version 14: R's step and the jump to a twinD13, §10d). Part 1 (R12K-1, R12K-2): the
   kernel class is the ALTERNATIVE-OUTCOME class: a summary may end a pass with a finite set
   of alternatives (EndsAlt over Alt, §7), each stating only what LoopRel consumes of that
   pass in its role, and the fold ends the pass with PEndedAlt; the loop decides (verdict,
   cause) (Decision, loop_dec) only where EVERY alternative's continuation decides the same,
   else Outside (agree, over_alts, WAlternatives; retry is loop_dec's KVerdict, §8). Ends and
   EndsRc are its one-alternative cases. Version 12's statements are kept under *12 names
   (ObsAdmissible12, Treatment12, ai0c_pass12_stmt, ai0c_kill12_stmt, §10b) for Sentinels.v's
   §A, §B and §E, not yet ported, and for the records of a weakening; part 1's KILL, with
   BodySplit \/ PageSplit as a conjunct, is ai0c_kill12_stmt. Part 2b (R12K-3): the sentinels
   under pdfTeX_L (Split.v, Sentinels.v §C, §D, §F-§K), and twinD's comment checked against what
   the decision spans write, G being evidence (§10b). Part 3 (R12T-1, R12T-2, R12C-2): here only
   twinD's comment, citing twin/G.txt; build.sh pins every eliminator and G's roots.
   VERSION 12 (review 11, R11F-1, R11F-2, R11X-1): the kernel class stated only what the
   protocol consumes of a pass the loop may retry, its rc bit and files (EndsRc, PEndedRc,
   WUngraded), and BodySplit and PageSplit compared the GRADED outcome (GradedIn) on any
   pass the protocol runs in its role (RunsAs); [twin] was ALIGNED on the input ((A1)-(A3),
   gone in version 13), and the bounds used only twins that keep what same_obs must keep
   (twinK = twin /\ Keeps; keeps_chain, keeps_admissible; Sentinels.v §I ports review 11's
   CatConflict.v and builds cq0's shape). Its statements are §10b's with a 12 in their names,
   and its kernel class's ends (EndsRc, PEndedRc) are version 13's one-alternative cases.
   BEFORE VERSION 12. Reviews 1 and 2 found versions 1 and 2 MISLEADING: each built, in Coq, a
   kernel that met every obligation and answered READY on a job that fails. Version 3
   closed both routes, and review 3 PROVED its composition (Proofs.v, ported here). Review
   3 also found that version 3 could not state the scoping's own holes (\emph's #1, a
   macro's second argument, an argument scanned before the page builder runs), that its
   stack coherence forced AI-7's step to be atomic over pdfTeX's multi-statement stack
   windows, and that its PASS and KILL did not discriminate; version 4 answered that.
   Reviews 4 to 7 found no wrong verdict. Version 6 answered review 5: a treatment's
   body start was bounded, the observer equivalence was bounded from below, the None
   rule for an argument's scan could no longer be dodged by an earlier push. Version 7
   answered review 6: version 6's pin ("no page builder entry first") bound inside
   \documentclass, its body start came after the .aux read, its split needed a REACHED
   twin that no io-keeping observer equivalence can give for pdfTeX, a Stuck twin could
   split a class, and the tokenization-time table was tested on the stack's top at the
   scan's end. Version 8 answered review 7 (NOTE.md §2): the literal's column is TeX's
   buffer column only where no ^^ reduction can shift the line (R7F-1), so body_pos is
   GRAY on three lexical classes; a closure restricted to halting twins let PASS (3) rest
   on the model being Stuck on a twin (R7C-1), so each PASS member must have halting
   twins; the pin is asked on every pass (R7C-2, R7F-7); and nothing bounded the observer
   equivalence or the invariant from below in Coq (R7F-2), so both lower bounds are now
   fields of ObsAdmissible over AI-7's trusted twin relation. Version 9 answered review 8
   (NOTE.md §2): the UPPER bounds are Coq fields too, relative to the same [twin]
   (R8F-2): the observer equivalence relates, on Inv, only configurations a chain of twins
   joins (adm_obs_upper), and Inv holds nothing beyond the runs from reached
   configurations and their twins (adm_inv_upper), so Inv is determined by [twin]
   (Proofs.v, inv_determined) and the trust for PASS and KILL alike rests on the one
   definition [twin] and scan's flag; a `%&` first line, which can pick another format and
   TCX, is GRAY (R8F-3, rule (d) of body_pos); [twin]'s memory clause says that no run from
   a twin exceeds AI-5's proved bound (R8F-5); and Check.v pins the body of every
   Prop-valued definition the PASS, KILL and ready_iff statements reach by a definitional
   equation, while Sentinels.v proves in the build that the member conditions and the
   upper bounds refute what they were added to refute (R8C-2, R8F-4). Version 10 answered
   review 9 (NOTE.md §2): its [twin] kept every field pdfTeX's layout routines copy but do
   not compute, whatsit and mark fields included, not only their token lists (R9F-2; a
   field-by-field table, which version 11 replaces, below); records get eliminators (the flag after
   the imports), so that Check.v pins every inductive's and record's shape and the body of
   every definition the statements reach, computational and toy ones included (R9F-1,
   R9F-3, R9C-F1); and Sentinels.v adds a PASS with a non-trivial halting twin, a Stuck twin
   on the second pass only, and a KILL that only adm_obs_upper refutes where [twin] is not
   equality (R9F-1, R9F-4). Version 11 answered review 10 (NOTE.md §2): [twin] was GENERATED
   by layout's decisions in pdfTeX_L (line_break's breakpoints, build_page's page break
   and insertion splits, vsplit's split point), every value downstream computed by
   pdfTeX's own code, and a twin differed from c only in node lists and allocation, in G
   (the globals and eqtb entries those routines assign) and in O_L (what ship_out and the
   output routine write) (§3; R10F-1, R10F-2, R10F-5, R10F-6); no segment passes a page
   builder entry strictly inside it, holes included (page_segments_stmt), so a split at
   ONE page builder entry after the body start (PageSplit) makes every treatment Outside
   (Proofs.v, treatment_outside_if_page_split, kill_of_page_split), where BodySplit, which
   fails at a real LaTeX pass's first boundary, does not reach (R10F-3; Sentinels.v §G);
   and Sentinels.v §F is rebuilt on §D's relocation toy, where weakening adm_obs_upper
   turns a PASS into a KILL (R10F-4). Here:
   (i) the world owns the job; (ii) a hole is the j-th push, after the current
   configuration, of a parameter level holding argument i's tokens, and it lasts until
   the first pop at its depth; (iii) the fold resumes a hole exactly there, by an observer
   that must report every pop at an open hole's depth; (iv) AI-7's stack events agree with
   the stack's HEIGHT on every reachable step; (v) segments stop at every open hole's pop
   and at the page builder's entry; (vi) every scan that TOKENIZED an argument's text
   meets the argument's table; (vii) a TREATMENT, what AI-0c's PASS (3) and KILL quantify
   over, starts its body no later than the step at which the main file passes the end of
   its unique literal \begin{document}, and cannot tell apart configurations of part (3)'s
   INVARIANT that part (3)'s observer equivalence relates, toward every twin from which
   the model halts; (viii) a PASS member's twins halt wherever its passes halt
   (TwinsHalt), so there the closure is unrestricted; (ix) the invariant contains, and
   the equivalence relates, every twin of a reached configuration (ObsAdmissible's lower
   bounds), and the equivalence relates on Inv only twins, and Inv holds only the runs
   from reached configurations and their twins (its upper bounds); the KILL is about what
   that equivalence forgets, for ONE (invariant, equivalence) that grades both PASS and
   KILL.

   STATEMENTS ONLY. Every statement is a Definition of a Prop, so nothing here can be
   mistaken for proved. The only proof terms are the tests of §11. The theorems of §10 are
   proved from the Obligations in Proofs.v, a separate file; Holes.v shows that the
   scoping's holes can be stated; Toy.v that the Obligations hold together.

   PARAMETERS, in records: [Engine] (the translated program), [World] (a document's job),
   [Observation] (what the oracle reads), [Layout] (readers of TeX's data structures from a
   PS state), [Resumable] (AI-7's `step*` and the control events it must expose), [Kernel]
   (the static kernel and the meaning it claims). [Obligations] are what the theorems rest
   on; some of their conjuncts only decide which summaries are ADMISSIBLE and are marked
   so (exactness comes from the run semantics alone). [DesignRequirements] are whole
   properties §10's theorems do not need (each says why it is there); since version 11 the
   treatment theorem for a page-builder split uses page_segments_stmt (§9). NOTE.md maps every
   definition to AI-scoping.md, lists what is trusted (§5), and records the report's gaps. *)

From Coq Require Import ZArith List Bool PArray Relation_Operators.
From PS Require Import Syntax Values Interp.
Import ListNotations.
Local Open Scope Z_scope.
(* Version 10 (review 9, R9F-1): Coq generates the eliminators (_rect, _ind, _rec, _sind) of
   every Record here too, as it does for every Inductive, so that Check.v pins each record's
   field set, order and types, and each inductive's constructors, by its _ind's type, which
   Coq computes from the declaration (build.sh refuses any hand-written declaration of a name
   ending in _ind, _rect, _rec or _sind, and every command that names schemes). An added,
   dropped or reordered field or constructor changes that type. *)
Set Nonrecursive Elimination Schemes.

(* ======================================================================== §0 engine *)

(* Main.v's `run` is `callp procs_array nglobals ext fuel P_mainbody [] (initial_state x)`. *)
Record Engine : Type := mkEngine {
  e_procs : array proc;
  e_strings_base : Z;
  e_ext : (Z -> list cell -> state -> eres) -> Z -> list xarg -> state -> eres;
  e_main : Z;                         (* P_mainbody *)
  e_init : io -> state;               (* Main.initial_state *)
  e_rev : list Z }.                   (* the pdfTeX source revision it was translated from *)

Definition job (E : Engine) (fuel : nat) (x : io) : eres :=
  callp (e_procs E) (e_strings_base E) (e_ext E) fuel (e_main E) [] (e_init E x).

Fixpoint stuck_is_fuel (s : stuck) : bool :=
  match s with StFuel => true | StIn _ s' => stuck_is_fuel s' | _ => false end.

Definition out_of_fuel (r : eres) : bool :=
  match r with EStk s _ => stuck_is_fuel s | _ => false end.

(* §2.1: "Protocol must be stated with ∃ fuel, with a fuel-monotonicity lemma". *)
Definition fuel_monotone_stmt (E : Engine) : Prop :=
  forall x f1 f2, (f1 <= f2)%nat -> out_of_fuel (job E f1 x) = false ->
    job E f2 x = job E f1 x.

(* ======================================================================== §1 the world *)

Definition fsnap : Type := list (list Z * list Z).   (* io_fs: name, contents *)

(* A document: the files of its directory, and [d_main], the bytes of the file the engine
   opens for the toplevel name the World's argv gives (main.tex). Only body_pos (§10b)
   reads d_main. That d_main IS those bytes is a TRUSTED binding (NOTE.md §5): nothing
   here ties it to what kpathsea's lookup of the toplevel name opens, which may be a
   case-folded match (F23) (review 6, F6-4). *)
Record Doc : Type := mkDoc { d_files : fsnap; d_main : list Z }.

(* The world fixes what a job IS; the kernel never chooses it (review 1, H1). World and
   Observation are DEFINITIONS the verdict trusts: only FaithfulEngine connects them to
   the oracle (NOTE.md §5). *)
Record World : Type := mkWorld {
  (* the job's io: argv `-interaction=nonstopmode -halt-on-error main.tex`, as the oracle
     passes it (15c59737:scripts/tools/_oracle.py l.1666: the toplevel name carries its
     extension), the oracle's environment, the installation's kpathsea tables, io_fs =
     the installation's tree with the document's directory *)
  w_doc_io : Doc -> io;
  (* the io of a pass that starts from file system fs: it re-derives everything the C
     boundary computes from the files. On f4f50725 `io_kpsefind` is a per-run table (a
     lookup of job.aux is NULL on pass 1 and ./job.aux on pass 2), so replacing io_fs
     alone is wrong; on spike/v27165-boundary the lookups search io_fs (review 1, M1) *)
  w_next_pass : io -> fsnap -> io;
  (* the files the oracle removes before EVERY pass, pass 1 included:
     <job>.pdf, .log, .fls, .fmt (`_oracle.run_pdflatex`, C-95; review 2, F-6) *)
  w_clear : Doc -> fsnap -> fsnap;
  w_tree_digest : io -> list Z }.

(* Every pass, pass 1 included, starts from the files with the job's outputs cleared. *)
Definition pass_io (W : World) (d : Doc) (fs : fsnap) : io :=
  w_next_pass W (w_doc_io W d) (w_clear W d fs).

(* er_msg (version 16; brief §1 (b)) is THE ERROR'S MESSAGE LINE: the bytes printed from print_err's
   start to error's "." (that "." included), as printed, before the transcript wraps it at
   max_print_line: print_err's prefix, its argument, what the raising routine prints after it
   (overflow's name, "=", the number and "]", l.2220), and error's "." (l.2029), which
   show_context's lines follow. The prefix is print_nl("! ") (pdftex.web l.1888) or, where
   file_line_error_style_p holds, print_file_line's "<file>:<line>: " (tex.ch l.808-812,
   l.4655-4668), which -file-line-error or the installation's file_line_error_style sets
   (texmfmp.c l.975 reads it from texmf.cnf or the environment; version 16, part 2: review 16,
   R16S-4 [M: ~/.cache/lp-ai0c/v16/coq/verify/fle/, "./mem.tex:5: TeX capacity exceeded, sorry
   [main memory size=5000000]." under file_line_error_style=t and under -file-line-error]). Every
   byte goes through print_char, which prints a LINE BREAK (byte 10, print_ln's write_ln, l.1595)
   instead of a character equal to \newlinechar (l.1621-1623), so where the document sets
   \newlinechar to a byte of the message the line holds 10 there (version 16, part 2: review 16,
   R16S-2 [M: ~/.cache/lp-ai0c/v16/coq/verify/caps/r2/, nl_mem.log, "! TeX capacity exceeded, sorry
   [main memory size" 10 "5000000]." under \newlinechar=`\=]); the wrap at max_print_line is not
   in er_msg. Versions 1-15 said "the bytes print_err printed", which for an overflow are
   "! TeX capacity exceeded, sorry [" alone (l.2218) and name no capacity [R]. The transcript holds
   the line above [M: ~/.cache/lp-ai0c/v16/design/tex/caps/results.txt: main memory, the pool, the
   strings, font memory, font_max, font_mem_size and read_font_info's room error, each provoked by a
   tiny constructed file, each "! ... ." on the line(s) 15c59737's _oracle.first_error_block starts
   with, a line of 79 bytes continuing on the next]. *)
Record ErrInfo : Type := mkErr {
  er_msg : list Z;                    (* the error's message line (above) *)
  er_context : list (list Z);         (* show_context's lines *)
  er_line : option Z }.               (* the l.N it printed, if any *)

Record Observation : Type := mkObs {
  ob_pdf : state -> bool;             (* OracleRun.pdf: "Output written on" (C-99) *)
  ob_err : state -> option ErrInfo;   (* the first error, from the pass's log *)
  ob_files : state -> fsnap }.        (* the file system after the pass, every file it
                                         wrote included (a direct exit through
                                         pdftex_fail as well as do_final_end) *)

(* CUMULATIVE CAPACITIES' FIRST ERRORS (version 16; review 15, R15K-1 HIGH; brief §1 (b)). CapErr e
   holds iff e's message line (er_msg, above) is overflow's for a CUMULATIVE CAPACITY, one that
   pdfTeX's own line-break search, or a dictated run, can consume differently from another run of
   the same layout (the search's persisting state, dout (f)), or read_font_info's room error: after
   ANY prefix, "TeX capacity exceeded, sorry [<name>=" and anything after it, for the seven names
   below, or "Font <anything> not loaded: Not enough room left.", each of those fixed bytes with
   every byte equal to some c replaced by 10 (nl_subst (Some c)) or none replaced (nl_subst None).
   VERSION 16, PART 2 (review 16): the prefix is free, since print_err prints "! " or
   print_file_line's "<file>:<line>: " (er_msg's comment; R16S-4: under the installation's
   file_line_error_style no overflow matched part 1's "! "-anchored test, so the conjunct was
   vacuous there), and the fixed bytes are compared after print_char's new-line substitution
   (R16S-2: part 1's test missed an overflow printed under a \newlinechar that is one of its bytes,
   so review 15's own4370 pair with \newlinechar=`\= was a KILL again [M: review 16's
   own4370nl/tol200_4370nl, VFails 1 no against VCompiles]); both widen CapErr, so both are
   conservative (GRAY, never a wrong KILL). Sentinels.v §O (c) proves the measured lines CapErr.
   The names, with their overflow sites and why each is in, and every other overflow site of
   pdftex.web with why it is out, are twin/caps.txt's lines, which build.sh checks against
   pdftex.web byte for byte and against these definitions' bytes in every copy (version 17;
   review 16, R16T-1: as Coq VALUES, by eq_refl Examples build.sh generates from twin/caps.txt and
   compiles against this library, cap_names in twin/caps.txt's order, below; and every cap_
   definition of this file's comment-blanked text must be bracketed bytes):
   - "main memory size" (get_avail, l.3127; get_node, l.3224): the search's active, passive and
     delta nodes grow lo_mem_max (l.3240-3242), which never shrinks and which get_avail's test
     reads (l.3125), and leave the free list's layout (rover) behind;
   - "pool size" (str_room, l.1322) and "number of strings" (make_string, l.1333; end_name,
     l.12217): each expanded font instance the search loads makes a string or two that persist
     (load_expand_font's, l.17535, and under autoexpand auto_expand_font's name, l.17420, through
     expand_font_name's make_string, l.17408);
   - "font memory" (find_font_dimen, l.13527), "maximum internal font number (font_max)"
     (auto_expand_font, l.17419; copy_font_info, l.17880) and "number of words of font memory
     (font_mem_size)" (l.17446, l.17912): the instance's font number and words (font_ptr, l.17417;
     fmem_ptr, l.17450);
   - "PDF memory size (pdf_mem_size)" (pdf_get_mem, l.15327): copy_expand_params' lp, rp and ef
     arrays of a base font at its first instance (init_font_base, l.17469-17474);
   - read_font_info's room error (l.13215-13216, l.13228-13236; start_font_error_message,
     l.13124): font_ptr and fmem_ptr again, for an instance loaded as a TFM (l.17541).
   Every other overflow is of a stack or buffer that the spans reset or do not use, or of a table
   only the document's own commands fill (twin/caps.txt): an ordinary outcome, counted as layout.
   DecisionSplit and DecisionSplitV (§10c) refuse a pair of outcomes either of whose SPLIT PASSES
   has a first error that is CapErr (NoCapOut; version 16, part 2, review 16's R16S-1: part 1 tested
   only the LAST pass's first error), so no KILL rests on a cumulative capacity's overflow ON THE
   SPLIT PASS, where the search's state can reach it, in either direction (version 17, part 2:
   review 17's R17SP-4, the qualification): such a document is GRAY, as AI-5's clause already makes
   it never
   READY (Sentinels.v §O, cap_gray; §O (b), cap2_no_split). VERSION 17 (review 16, R16K-1): ON THE
   SPLIT PASS ONLY. A later pass is pdfTeX's own fresh run from the files the split pass left: the
   search's state reaches it only through what those files carry, dout (f)'s (ii) channels
   (numbers, transcript, names, pool) under their disclosed LIMIT, so its overflow is the layout's
   and is not excluded (version 16's every-pass reading was not sound-making, only GRAY-making:
   review 16's lp_own/lp_fire, Sentinels.v §O (e)). CONSERVATIVE (GRAY, never a wrong KILL): a
   document's own \errmessage with these bytes on the split pass (its message line is "! " ++ its
   text ++ "." too [M: the same results.txt, errmsg]), and any message holding them after its
   prefix; a genuine layout split whose split pass also overflows such a capacity. NOT EXCLUDED, a
   LIMIT: a later pass's overflow that one of (ii)'s channels causes (a number, the transcript read
   back, a name or the pool, carried in the files), as (ii)'s other manifestations. The test is on
   the bytes alone, so an overflow is recognized whatever its number, wherever it is raised and
   whatever prefix and new-line character print it. *)
Definition cap_text : list Z :=            (* "TeX capacity exceeded, sorry [" *)
  [84; 101; 88; 32; 99; 97; 112; 97; 99; 105; 116; 121; 32; 101; 120; 99; 101; 101;
   100; 101; 100; 44; 32; 115; 111; 114; 114; 121; 32; 91].
Definition cap_main_memory : list Z :=     (* "main memory size" *)
  [109; 97; 105; 110; 32; 109; 101; 109; 111; 114; 121; 32; 115; 105; 122; 101].
Definition cap_pool : list Z :=            (* "pool size" *)
  [112; 111; 111; 108; 32; 115; 105; 122; 101].
Definition cap_strings : list Z :=         (* "number of strings" *)
  [110; 117; 109; 98; 101; 114; 32; 111; 102; 32; 115; 116; 114; 105; 110; 103; 115].
Definition cap_font_memory : list Z :=     (* "font memory" *)
  [102; 111; 110; 116; 32; 109; 101; 109; 111; 114; 121].
Definition cap_font_max : list Z :=        (* "maximum internal font number (font_max)" *)
  [109; 97; 120; 105; 109; 117; 109; 32; 105; 110; 116; 101; 114; 110; 97; 108; 32; 102; 111;
   110; 116; 32; 110; 117; 109; 98; 101; 114; 32; 40; 102; 111; 110; 116; 95; 109; 97; 120;
   41].
Definition cap_font_mem_size : list Z :=   (* "number of words of font memory (font_mem_size)" *)
  [110; 117; 109; 98; 101; 114; 32; 111; 102; 32; 119; 111; 114; 100; 115; 32; 111; 102; 32;
   102; 111; 110; 116; 32; 109; 101; 109; 111; 114; 121; 32; 40; 102; 111; 110; 116; 95;
   109; 101; 109; 95; 115; 105; 122; 101; 41].
Definition cap_pdf_mem : list Z :=         (* "PDF memory size (pdf_mem_size)" *)
  [80; 68; 70; 32; 109; 101; 109; 111; 114; 121; 32; 115; 105; 122; 101; 32; 40; 112; 100;
   102; 95; 109; 101; 109; 95; 115; 105; 122; 101; 41].
(* in twin/caps.txt's order, the order of the cap_ lines' first sites in pdftex.web (version 17;
   review 16, R16T-1: build.sh's generated Example states this list's value in that order). Version
   18 (review 17, R17C-2): build.sh's generated CapsV.v also states, for each cap_ line, that the
   message line "! TeX capacity exceeded, sorry [<name>=1]." is CapErr, by one fixed tactic that
   names no capacity, so a CapErr whose body reads fewer names than this list fails there; version
   19, part 2 (review 18, R18C-7, R18K-1): followed by ANY bytes after its "=", with ANY
   show_context lines and ANY line (capm), and each of twin/caps.txt's out lines' message lines is
   NOT CapErr (capn), so the names are tied in both directions and the tail, context and line free;
   version 19, part 3 (the design check of part 2, C R19D-1): after ANY prefix and under ANY new-line
   character too, and the room form so on every axis (capr), so every narrowing of CapErr, on one axis
   or several, makes one of them false [I: every message CapErr holds of is an instance of one capm or
   capr statement] *)
Definition cap_names : list (list Z) :=
  [cap_pool; cap_strings; cap_main_memory; cap_font_memory; cap_pdf_mem; cap_font_max;
   cap_font_mem_size].
Definition cap_room_text : list Z :=       (* "Font " *)
  [70; 111; 110; 116; 32].
Definition cap_room_suffix : list Z :=     (* " not loaded: Not enough room left." *)
  [32; 110; 111; 116; 32; 108; 111; 97; 100; 101; 100; 58; 32; 78; 111; 116; 32; 101; 110;
   111; 117; 103; 104; 32; 114; 111; 111; 109; 32; 108; 101; 102; 116; 46].

(* print_char's new-line substitution (l.1621-1623): every byte equal to c printed as a line
   break, byte 10; None, no \newlinechar among the bytes. *)
Definition nl_subst (nl : option Z) (m : list Z) : list Z :=
  match nl with
  | Some c => map (fun b => if b =? c then 10 else b) m
  | None => m
  end.

Definition CapErr (e : ErrInfo) : Prop :=
  exists nl pre,
    (exists nm rest, In nm cap_names /\
       er_msg e = pre ++ nl_subst nl (cap_text ++ nm ++ [61]) ++ rest) \/
    (exists mid, er_msg e = pre ++ nl_subst nl cap_room_text ++ mid ++ nl_subst nl cap_room_suffix).

Definition CapErrO (e : option ErrInfo) : Prop :=
  match e with Some x => CapErr x | None => False end.

(* The oracle GRADES only (rc, PDF written): `OracleRun.compiles` is `rc == 0 and pdf`,
   and `_oracle.py` l.2295-2302 calls the first-error text "A DIAGNOSTIC, NOT EVIDENCE".
   The cause rides beside the verdict (review 1, M2). *)
Inductive Verdict : Type := VCompiles | VFails (rc : Z) (pdf : bool).

Definition verdict_of (rc : Z) (pdf : bool) : Verdict :=
  if (rc =? 0) && pdf then VCompiles else VFails rc pdf.

Definition max_passes : nat := 3.     (* _oracle.MAX_PASSES *)

Inductive PassOut (St : Type) : Type := PO (rc : Z) (pdf : bool) (err : option ErrInfo) (next : St).
Arguments PO {St} rc pdf err next.

(* _oracle.run_to_fixpoint (origin/main 15c59737, scripts/tools/_oracle.py l.1673-1699),
   as a relation over a pass relation [P]: up to 3 passes, stopping at the first rc 0; if
   none had rc 0 the verdict is the 3rd pass's (rc, pdf); otherwise ONE confirming pass,
   whose (rc, pdf) is the verdict. The last pass's first error rides beside. [k] counts
   the passes already run. The oracle's per-pass timeout is its caller's parameter (300 s
   in regrade_sample) and has no model counterpart. *)
Inductive LoopRel {St : Type} (P : St -> PassOut St -> Prop)
  : nat -> St -> Verdict -> option ErrInfo -> Prop :=
| lr_fail_last : forall k s rc pdf err s',
    P s (PO rc pdf err s') -> rc <> 0 -> S k = max_passes ->
    LoopRel P k s (VFails rc pdf) err
| lr_retry : forall k s rc pdf err s' v e,
    P s (PO rc pdf err s') -> rc <> 0 -> (S k < max_passes)%nat ->
    LoopRel P (S k) s' v e -> LoopRel P k s v e
| lr_confirm : forall k s pdf err s' rc2 pdf2 err2 s'',
    P s (PO 0 pdf err s') -> P s' (PO rc2 pdf2 err2 s'') ->
    LoopRel P k s (verdict_of rc2 pdf2) err2.

(* Version 12 (review 11, R11F-1): the protocol's CONTINUATION once the loop's pass k has
   ended with [po], rule for rule LoopRel's from that pass's outcome on: the verdict and
   cause if it failed on the last pass, another pass of the loop if it failed earlier, the
   confirming pass if its rc is 0. So LoopRel P k s v e holds iff P s po for some po with
   LoopAfter P k po v e (Proofs.v, looprel_after). §10b grades a configuration by it. *)
Inductive LoopAfter {St : Type} (P : St -> PassOut St -> Prop) (k : nat)
  : PassOut St -> Verdict -> option ErrInfo -> Prop :=
| la_fail_last : forall rc pdf err s',
    rc <> 0 -> S k = max_passes -> LoopAfter P k (PO rc pdf err s') (VFails rc pdf) err
| la_retry : forall rc pdf err s' v e,
    rc <> 0 -> (S k < max_passes)%nat -> LoopRel P (S k) s' v e ->
    LoopAfter P k (PO rc pdf err s') v e
| la_confirm : forall pdf err s' rc2 pdf2 err2 s'',
    P s' (PO rc2 pdf2 err2 s'') -> LoopAfter P k (PO 0 pdf err s') (verdict_of rc2 pdf2) err2.

(* A pass's first error (version 16, part 2). §10c's NoCapOut reads it on the split pass alone
   (version 17; review 16, R16K-1: version 16 read it also on every pass the protocol runs after
   the split pass, through an inductive LaterPass that version 17 drops, nothing else using it). *)
Definition po_err {St : Type} (po : PassOut St) : option ErrInfo :=
  match po with PO _ _ err _ => err end.

(* One pass of document d from files fs: the job HALTS. The model has ONE modelled exit,
   uexit from web2c's do_final_end, which exits 1 if history is error_message_issued or
   worse and 0 otherwise (tex.ch l.858-865; Boundary.v l.909-910). pdfTeX's pdftex_fail
   (called only from C) and the process's other exits (texmfmp.c's buffer and pool
   overflows, a failed format dump, kpathsea's FATAL) are Stuck where the model reaches
   them (Boundary.v l.284-294: maketexstring's pool overflow); a failed write is outside
   the environment class (Boundary.v l.522-523) (review 4, FA-5; review 5, R5C-7). A run
   that is Stuck, out of fuel at every fuel, or returns without halting has no
   outcome. *)
Definition Pass (E : Engine) (O : Observation) (W : World) (d : Doc) (fs : fsnap)
    (r : PassOut fsnap) : Prop :=
  exists fuel code st, job E fuel (pass_io W d fs) = EHalt code st /\
    r = PO code (ob_pdf O st) (ob_err O st) (ob_files O st).

(* Pass 1 starts from the document's job's own files: a stale .aux in the document's
   directory is read (F22: the scoping's `aux#_empty` is not the oracle's pass 1). *)
Definition Protocol (E : Engine) (O : Observation) (W : World) (d : Doc)
    (v : Verdict) (err : option ErrInfo) : Prop :=
  LoopRel (Pass E O W d) 0 (io_fs (w_doc_io W d)) v err.

Definition protocol_functional_stmt (E : Engine) (O : Observation) (W : World) : Prop :=
  forall d v1 e1 v2 e2, Protocol E O W d v1 e1 -> Protocol E O W d v2 e2 -> v1 = v2 /\ e1 = e2.

(* The real pdflatex under the oracle; it may also time out or refuse a nondeterministic
   run (C-196, on the oracle-measure-clock branch; origin/main refuses through
   OracleError, C-99). *)
Inductive OracleOut : Type := OVerdict (v : Verdict) | OTimeout | ORefused.

(* How the work root's FILE SYSTEM resolves names. The model's file-system operations
   compare names byte for byte (e.g. the output-name check, Boundary.v l.386-395). Name
   LOOKUP is a separate layer: kpathsea retries an exact miss case-insensitively in each
   disk-searched path element (the work root among them) before it tries the next
   element, and an absolute name's too (texmf_casefold_search = 1 in the pinned
   texmf.cnf; pathsearch.c l.397-409, l.466-485), so a caseless match in the work root
   shadows an exact one later in the path (review 5, R5F-7). An ls-R-covered element is
   case-folded only in kpathsea's second, must_exist search, after the whole path missed
   (tex-file.c l.1102-1124; review 6, F6-6). That is engine behaviour, modelled per
   element in Kpse.v on
   spike/v27165-boundary; on f4f50725 kpse_find_file is
   the measured table io_kpsefind and TeX input files are not opened at all. The oracle's
   container work root on the Mac folds case and Unicode normalisation in the file system
   itself (_oracle.py l.906-921, measured there); CI's Linux root is asserted
   case-sensitive there, not measured (review 4, FA-4). *)
Record FsSem : Type := mkFsSem { fs_case_fold : bool; fs_normalise : bool }.
Definition fs_exact : FsSem := mkFsSem false false.

(* Owner ruling of 2026-11-07, item 5: a verdict names its installation: the pdfTeX
   revision, the architecture's char signedness, the tree's digest, and the work root's
   file-system semantics, which must be the model's. These are LABELS: [Installed]
   compares them with the engine's revision, the world's io and digest, and fs_exact, and
   nothing else reads [inst_fs]. That an oracle's runs were made on the installation it is
   indexed by (§10's corollaries) is a trusted binding (NOTE.md §5; review 4, M4-3). *)
Record Installation : Type := mkInst {
  inst_rev : list Z; inst_char_signed : bool; inst_tree : list Z; inst_fs : FsSem }.

Definition Installed (E : Engine) (W : World) (inst : Installation) (d : Doc) : Prop :=
  e_rev E = inst_rev inst /\
  io_char_signed (w_doc_io W d) = inst_char_signed inst /\
  w_tree_digest W (w_doc_io W d) = inst_tree inst /\
  inst_fs inst = fs_exact.

(* ADR-015's one premise about the world: wherever the model has a verdict, the oracle
   has no other one. Stuck models, timeouts and refusals do not falsify it; an oracle
   that only ever times out satisfies it, so the corollary claims nothing about such
   runs (F12). It does not ask the oracle to have run: version 6 also required SOME
   outcome (a verdict, a timeout or a refusal) on every document the model decides, which
   no theorem used and which is false for an oracle relation that records only the runs
   made, such as a battery's grades (review 6, R6M-8). So for a document nobody ran it
   says nothing. *)
Definition FaithfulEngine (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle : Doc -> OracleOut -> Prop) : Prop :=
  forall d, Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall v', oracle d (OVerdict v') -> v' = v.

(* The cause: the real log's first error, as the oracle's extractor reads it, is the
   model's. Needed only to call a reported cause the real one. The extractor is
   _oracle.first_error_block (15c59737:scripts/tools/_oracle.py l.2290-2311): the first
   log line beginning with '!', joined with up to three more lines. ErrInfo (what
   print_err printed, show_context's lines, the l.N) relates to that text by a TRUSTED
   mapping (NOTE.md §5) which is not the identity. IN GENERAL (version 19, part 2; review 18,
   R18P-1): the first '!' line is ANY line pdfTeX writes to the log that starts with '!' before
   the error's, and pdfTeX writes such lines that are no error's: its RUNAWAY displays (runaway
   prints "Runaway <kind>?", a line break and the token list from column 0, pdftex.web
   l.7852-7869); ANY LINE WRAPPED AT max_print_line (79, l.534; print_char ends the log's line where
   file_offset reaches it, l.1626-1633), a box warning's short_display among them (l.21210); its
   TRACING OUTPUT, which prints the document's material from column 0 (version 18; review 17,
   R17K-3: under \tracingparagraphs each feasible break's line but the first starts with the
   material since the previous one, l.25338-25345); \show-family halts (the shown meaning starts
   with '>', so the first '!' line is the fatal-error line); and lines the document writes itself
   (\immediate\write17{! ...}; review 6, F6-5). Measured [M: ~/.cache/lp-ai0c/v19/coq/tex/cause/,
   plain pdftex -interaction=nonstopmode -halt-on-error, rc 1 each]: ra.tex (`\def\g#1;{#1}`,
   `\g !xx yy`, a blank line): ra.log's first '!' line is l.8, "!xx yy ", the runaway display, the
   error's "! Paragraph ended before \g was complete." l.9; wrap.tex (an \hbox to 10pt of 72 "a"
   and "!bb"): wrap.log l.8 is the overfull box's short_display cut at 79 bytes and l.9 its rest,
   "!bb|", the first '!' line, the error's "! Undefined control sequence." l.19; the tracing case
   [M: ~/.cache/lp-ai0c/v18/wording/bang/]: plain b.log's first '!' line l.11, "!hh !ii ...", the
   error l.19; LaTeX main.log's l.52 and l.97. first_error_block's rule returns the line that is
   no error's in each. AND THE ERROR'S OWN LINE NEED NOT START WITH '!' (version 20, part 2; review 19,
   R19P-2): print_err (pdftex.web l.1887-1889) prints print_nl("! ") and its message, and web2c's tex.ch
   prints print_file_line instead where file_line_error_style_p holds (l.808-810, its change of l.806), which
   -file-line-error (one of 15c59737's _oracle.py GRADED_FLAGS, l.655) or the installation's
   file_line_error_style sets; print_file_line prints "<file>:<line>: " where a named source file is open and
   print_nl("! ") only where none is (tex.ch l.4655-4669). So print_err has exactly those two forms, and under
   the second, for an error print_err prints, first_error_block returns no line, or a '!' line that is no
   error's, even where nothing precedes the error. Two other sites print an error's own line with a '!' first
   under either form (version 20, fix part; the design check of part 2, R20D-4): pdftex_fail's "!pdfTeX error: "
   (pdftexdir/utils.c l.231) and pdftex.web l.19473's print_nl("! ") before pdf_error's "ext5" [M:
   ~/.cache/lp-ai0c/v20/fix/tex/fail/, -file-line-error, rc 1 each: img.tex (\pdfximage of a file that is not
   a PNG), img.log l.8 "!pdfTeX error: pdftex (file ./bad.png): libpng: internal error"; obj.tex
   (\immediate\pdfobj file {nonexist.txt}), obj.log l.8 "! nonexist.txt not found.", l.9 "./obj.tex:2: pdfTeX
   error (ext5): ..."; first_error_block returns each error's own line, feb.txt]. Measured [M:
   ~/.cache/lp-ai0c/v20/coq/tex/fle/, plain pdftex -interaction=nonstopmode
   -halt-on-error -file-line-error, rc 1 each; feb.txt, 15c59737's first_error_block run on each log]: fle.tex
   (hello, \undefinedcs, \bye): no line of fle.log starts with '!' (l.8 "./fle.tex:2: Undefined control
   sequence.", l.17 the fatal-error line with the same prefix), and first_error_block returns ''; nobye.tex
   (hello, no \bye): the error is raised after the file has closed, so l.8 is "! Emergency stop."; ctl.tex,
   fle.tex run without the flag: l.7 "! Undefined control sequence.". The model's e, which DecisionSplit
   compares, is not touched: only the cause corollary is vacuous on such documents. *)
Definition FaithfulCause (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle_cause : Doc -> option ErrInfo -> Prop) : Prop :=
  forall d, Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall e', oracle_cause d e' -> e' = e.

(* What §10's corollaries USE of those premises: on the one document d, the oracle has no
   verdict (cause) other than the model's. FaithfulEngine (FaithfulCause) is it at every
   document (Proofs.v, faithful_agrees_at; since review 6's R6M-8 dropped the unused
   totality conjunct, the two say the same). The *_at forms of §10 take it (review 4, M4-5);
   on a document the kernel decides it is as strong as their conclusion (review 5,
   R5M-6). *)
Definition OracleAgreesAt (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle : Doc -> OracleOut -> Prop) (d : Doc) : Prop :=
  Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall v', oracle d (OVerdict v') -> v' = v.

Definition CauseAgreesAt (E : Engine) (O : Observation) (W : World) (inst : Installation)
    (oracle_cause : Doc -> option ErrInfo -> Prop) (d : Doc) : Prop :=
  Installed E W inst d ->
    forall v e, Protocol E O W d v e -> forall e', oracle_cause d e' -> e' = e.

(* ======================================================================== §2 layout *)

(* tex.web's token_type codes (pdftex.web l.7948-7954) and history codes (l.1936-1939). *)
Definition tt_parameter : Z := 0.
Definition tt_backed_up : Z := 3.
Definition tt_output_text : Z := 6.
Definition warning_issued : Z := 1.

Inductive LevelView : Type :=
| LvTerminal                                  (* level 0: the terminal / first line *)
| LvFile (name line col scan : Z)             (* name field, line, loc - start, state_field *)
| LvToks (ttype startp : Z) (rest : list Z).  (* token_type, start pointer, unread tokens *)

(* A token as the kernel sees it: a character with its category, or a control sequence
   BY NAME (a concrete cs token is a hash address, AI-2). *)
Inductive ktok : Type := KChar (cat chr : Z) | KCs (name : list Z).

Record Layout : Type := mkLayout {
  l_stack : state -> option (list LevelView);  (* top first; None if unreadable *)
  l_tok : state -> Z -> option ktok;
  l_toklist : state -> Z -> option (list Z);   (* the token list at a mem pointer *)
  l_cat : state -> Z -> option Z;              (* \catcode of byte b *)
  l_endlinechar : state -> option Z;
  l_history : state -> option Z;
  l_caps : list (Z * Z) }.                     (* capacity globals and their limits *)

Fixpoint decode (L : Layout) (st : state) (ts : list Z) : option (list ktok) :=
  match ts with
  | [] => Some []
  | t :: ts' =>
    match l_tok L st t, decode L st ts' with
    | Some k, Some ks => Some (k :: ks)
    | _, _ => None
    end
  end.

Definition cap_val (st : state) (g : Z) : option Z :=
  match cell_at st g 0 with Some (KInt z) => Some z | _ => None end.

(* ======================================================================== §3 step* *)

Inductive StepRes (C : Type) : Type :=
| SNext (c : C)
| SHalted (code : Z) (st : state)
| SStuck (s : stuck) (st : state).
Arguments SNext {C} c.
Arguments SHalted {C} code st.
Arguments SStuck {C} s st.

(* Version 13 (review 12, R12C-1 = R12W-1; brief §2): the kinds of pdfTeX_L's decisions, as
   Resumable's [dret] marks their returns: D1 line_break with post_line_break (DLine), D2 the
   page builder's choice of break (DPage), D3 vsplit's vert_break (DSplit). *)
Inductive DKind : Type := DLine | DPage | DSplit.

(* Version 15 (review 14, R14P-1, R14P-2, R14K-1, R14K-2, R14P-3; brief §1; axis 1 of the owner's
   decision, NOTE.md §6): which decisions pdfTeX_L may take at a decision call. The ONE definition
   is dout's (Resumable's field, §3, items (a)-(h)), which this comment only names:
   - LegalAll (dout (d)): every LEGAL decision δ, as data per call kind (dout (a): D1's pass,
     hyphenation and breakpoint sequence, D2's champion and fire, an insertion whole or split at a
     point, D3's split point), each giving the outcome of its DICTATED run: pdfTeX's own span code
     with the document's own values, each choosing test of twin/tests.txt taking the outcome δ
     dictates (dout (b), (c)). Its outcomes are the D1-D3 layouts with their halts, each whose
     dictated run R's arithmetic computes (dout (b)'s exception: no int32 operation out of range), (g)'s capacity
     exception aside (version 23: review 22, R22P-2: (g) trusts OUT of the PASS an outcome that exceeds AI-5's
     capacities where pdfTeX's own outcome of the call does not).
   - LegalChosen (dout (e)): the dictated runs of the decisions in ChosenDec(c), the legal
     decisions pdfTeX's own code arrives at from c with the owner's listed parameters (NOTE.md
     §6) set to some values, the run under those values serving only to name the decision, and,
     by (e)'s WIDENING (version 16; review 15, R15P-1; version 18, review 17's R17P-3), every legal
     decision whose dictated run, with c's own values, halts with an error that such a run raises
     before its decision, CapErr's aside. So
     every LegalChosen outcome is a LegalAll outcome BY CONSTRUCTION [R: the trusted prose of
     §3; not a Coq check].
   Versions 13 and 14 read the two operationally (LegalAll's freed tests, LegalChosen's span run
   under the changed parameters); review 14 refuted both readings, which are history (NOTE.md
   §2). Every theorem of Proofs.v about pdfTeX_L is stated for ANY legality and never inspects
   it, so it holds for whatever relation dout gives at that legality; the owner's decision
   selects one of the two and redesigns nothing. *)
Inductive Legality : Type := LegalAll | LegalChosen.

(* Version 14 (review 13, R13P-1, R13T-2; brief §2): the OUTCOME of a decision span from its call
   (Resumable's dout): the return configuration (DRet), or a halt inside the span with its exit
   code and final state (DHalt), as step*'s own halt is (SHalted). *)
Inductive DOut (C : Type) : Type :=
| DRet (c : C)
| DHalt (rc : Z) (st : state).
Arguments DRet {C} c.
Arguments DHalt {C} rc st.

(* The input-stack event of the step that PRODUCED a configuration: a level pushed or
   popped, with [depth] = the number of levels below it. *)
Inductive LevelEvent : Type :=
| EvPush (lv : LevelView) (depth : nat)
| EvPop (lv : LevelView) (depth : nat).

(* The report's `step*` (§2.1), the subject of AI-7, with the control events the kernel
   needs. A configuration may hold control state outside the PS store (AI-7's KILL (c)).
   [dispatch], [lev], [scan] (with its tokenized flag) and [pb] are AI-7's to define
   against the program text.
   [lev_coherent_stmt] (§9) ties [lev]'s depths to the stack's height; [lev]'s level
   labels, [dispatch], [scan], [pb], and R's step and store between a job's start and its
   outcome are TRUSTED for what the side claims mean (a hole is a level holding this
   argument's tokens, the one the kernel's j names; the table is the scanner's; the page
   builder is its own segment; review 5, R5C-10). The verdict trusts none of them: §10's
   theorems are proved for every Layout and Resumable that meet the Obligations (NOTE.md
   §5). At statement granularity a push is push_input's incr(input_ptr), after which
   cur_input still holds the old top (pdftex.web l.8206). For a PARAMETER level, the only
   kind PushOf reads, [lev]'s label comes from begin_token_list's arguments (get_next's
   begin_token_list(param_stack[...], parameter), l.8782, which sets loc := p, l.8239).
   For back_input's, begin_file_reading's and macro levels it comes from those
   procedures' own assignments (l.8282-8283, l.8324-8328, l.9360) (review 4, FA-8;
   review 5, R5F-4). *)
Record Resumable : Type := mkRes {
  conf : Type;
  store : conf -> state;
  start : io -> conf;
  step : conf -> StepRes conf;
  (* main_control's dispatch points (pdftex.web l.28752-28753): Some None at big_switch;
     Some (Some (cmd, chr, cs)) at reswitch with that token fetched *)
  dispatch : conf -> option (option (Z * Z * Z));
  lev : conf -> option LevelEvent;
  (* the step that produced c finished scanning one macro argument: macro_call stored
     the pointer p to its token list ts in pstack (pdftex.web l.9391-9542, "Tidy up the
     parameter just scanned"; later copied into param_stack, l.9362-9369). The bool is
     TRUE iff some token of this argument was TOKENIZED during this scan: get_next
     produced it from a file or terminal line (state <> token_list), not from a
     token-list level. Like [scan] itself it is trusted, and AI-7 defines it against the
     program text (review 6, R6C-4, R6M-5) *)
  scan : conf -> option (Z * list Z * bool);
  (* Some true: at build_page's entry; Some false: just returned from it *)
  pb : conf -> option bool;
  (* Version 13 (review 12, R12C-1 = R12W-1; brief §2): Some k iff the step that produced c
     RETURNED from a span of decision D_k of pdfTeX_L (twin, below), at its return point
     [R: pdftex.web]:
     - DLine: line_break (l.24195), whose span is "Find optimal breakpoints" (l.24200,
       l.25445-25490) and post_line_break (called at l.25767, declared at l.25781), returns
       to its caller after its last statement (pack_begin_line:=0, l.24204): to end_graf
       (l.29990) or to init_math (l.30616);
     - DPage: inside build_page (l.28104), between its entry (PageStart) and its return
       (PageEnd): at each legal page breakpoint p that the page builder tests ("Check if node
       p is a new champion breakpoint", l.28253-28278, entered only where pi < inf_penalty,
       l.28254), the test returns at fire_up(p)'s call (l.28274) where it fires and at the
       statement after it (l.28155) where it does not; and where an insertion is appended to
       the current page ("Append an insertion", l.28302-28324), the choice between the whole
       insertion (l.28317-28319) and a split ("Find the best way to split the insertion",
       l.28365-28380, vert_break at l.28371) returns at that choice's end (l.28322). fire_up's
       packaging (l.28410) and the output routine's run are downstream of the decision, so
       the page builder segment rule holds as before (page_segments_stmt, §9);
     - DSplit: vsplit's vert_break (declared at l.27588) returns to vsplit at l.27742;
     None elsewhere (D4 below: no other free decision; version 11's claim, NOTE.md §5).
     TRUSTED, like pb and dispatch: AI-7 defines it against the program text. *)
  dret : conf -> option DKind;
  (* Version 14 (review 13, R13P-1, R13T-2, R13P-2; brief §2): Some k iff c is at the CALL of a
     span of decision D_k of pdfTeX_L (dout, below): the configuration where the span's first
     statement is about to run [R: pdftex.web, each line printed and checked in part 2a,
     NOTE.md §1.7]:
     - DLine: line_break's entry (l.24195; its first statement pack_begin_line:=mode_line,
       l.24198), from end_graf (line_break(false), l.29990) and from init_math
       (line_break(true), l.30616), its only two calls [M: grep "line_break(" in pdftex.web];
       the span is line_break's body to its last statement (pack_begin_line:=0, l.24204):
       "Get ready to start line breaking" (l.24199), "Find optimal breakpoints" (l.24200),
       post_line_break (l.24201-24202; called at l.25767, declared at l.25781) with its hpack
       and append_to_vlist (l.26018), and "Clean up the memory" (l.24203);
     - DPage: inside build_page (l.28104), (a) at each legal page breakpoint p, the entry of
       "Check if node p is a new champion breakpoint" (l.28253, used at l.28152) where its
       test pi<inf_penalty (l.28254) holds, its span running to fire_up(p)'s call
       (l.28273-28274) or to the statement after the module (l.28155); (b) where an insertion
       is appended ("Append an insertion", l.28302, used at l.28205) and its page insertion
       node is not split_up (l.28311-28312), the entry of the choice between the whole
       insertion (l.28317-28319) and a split ("Find the best way to split the insertion",
       l.28320-28321, l.28365-28380), its span running to the choice's end (l.28322);
     - DSplit: vsplit's call of vert_break (l.27742; vsplit declared at l.27727, called at
       l.29807): vert_break's entry (l.27588) from there, the span running to the return
       into vsplit at l.27742. The vert_break that build_page's insertion split calls
       (l.28371) is code of D2's span (b), not a D3 call [M: grep "vert_break(": l.27742 and
       l.28371 only];
     None elsewhere. THE SPANS DO NOT NEST [R]: line_break's span calls no build_page,
     vsplit or vert_break, and vert_break's calls no line_break, build_page or vsplit (the
     call graph of twin/G.txt's closure from its roots line_break and vert_break, 124
     routines, has none of build_page, fire_up and vsplit [M: G.txt]); D2's spans (a) and (b)
     are code inside build_page after its entry, calling badness (l.28298, l.28300), x_over_n
     (l.28368, l.28375), the diagnostics of tracing_pages (l.28281-28291, l.28383-28391) and,
     in (b), vert_break (l.28371): no line_break, build_page or vsplit. So on pdfTeX's run the
     first decision return of kind k after a call of D_k is that call's own return (OwnOut,
     §10b), and no page builder entry, no decision call and no other decision return lies
     strictly inside a span [R]; nor does a pop of an input level (G's writes of input_ptr
     are begin_file_reading's, end_file_reading's, back_input's, begin_token_list's and
     end_token_list's, reached only from error's interaction branch, which nonstopmode never
     takes [R: G.txt]). TRUSTED, like dret: AI-7 defines it against the program text. *)
  dcall : conf -> option DKind;
  (* DECISION OUTCOMES, BY DECISION (version 15: review 14, R14P-1, R14P-2, R14K-1, R14K-2, R14P-3,
     R14P-4, R14K-5; brief §1 (a)-(h); version 14's dout: review 13, R13P-1, R13P-2, R13P-3, R13T-2;
     earlier versions' [twin]: review 7, R7F-2; review 10, R10F-1, R10F-2, R10F-5, R10F-6; review 12,
     R12C-1 = R12W-1, R12W-2..6, R12C-3, R12T-2). THIS IS THE ONE DEFINITION of the outcomes of a
     decision call; Legality's comment (§3), NOTE.md and build.sh cite it. pdfTeX_L is pdfTeX in
     which the DECISIONS layout makes are free and every other step is pdfTeX's own. A decision is
     DATA (a); the span's run under it is pdfTeX's own span code with each CHOOSING TEST taking the
     outcome that datum DICTATES (b); its outcomes are that run's return or halt (c); LegalAll takes
     every legal decision (d), LegalChosen those pdfTeX's own code arrives at under some values of
     the owner's parameters (e); pdfTeX's own outcome is among them, with (f)'s exceptions (f);
     capacities (g). The tests,
     each with the exact text of its pdftex.web line and what a decision dictates there, are
     twin/tests.txt's lines, which build.sh checks against pdftex.web (h); this prose cites them by
     line and does not repeat their text. Version 14 defined the span's run under a decision
     OPERATIONALLY (LegalAll: "every test that chooses may take either outcome"; LegalChosen: "the
     parameters set to some values, restored at the return"), which review 14 found wrong in both
     directions (R14P-1, R14P-2, R14K-1, R14K-2): that text is history (NOTE.md §2). [R: pdftex.web;
     every line cited here printed and checked, ~/.cache/lp-ai0c/v15/design/web/.]
     (a) THE DECISIONS, AS DATA, per call kind (dcall, above), each with its legality at c:
     (D1) at line_break's call: δ = (π, h, B).
          - π, THE PASS that takes the breaks: P1 the first (threshold \pretolerance, second_pass
            and final_pass false, l.25446-25450), P2 the second (threshold \tolerance,
            l.25452-25453), P3 the emergency pass (P2's iteration, then background[2] plus
            \emergencystretch and final_pass, l.25482-25485). P1 and P2 are always legal; P3 is
            LEGAL ONLY WHERE \emergencystretch>0, the only case in which pdfTeX's code reaches it
            (final_pass:=(emergency_stretch<=0), l.25453, l.25480): at 0 it would be P2 again, and
            below 0 its background[2] (l.25484) would lower \lastlinefit's active_glue and give a
            last line no pass computes (review 15, R15A-4, R15CH-7). δ names π so that
            pdfTeX's own decision's dictated run is pdfTeX's own outcome ((f)): P3's background
            enters e-TeX's \lastlinefit data (active_glue from cur_active_width[2],
            l.40090-40093, l.40133-40134, kept at l.25310-25311 and l.25071-25072) and so the last
            line's \parfillskip (l.25490, l.40162-40167) [M: ~/.cache/lp-ai0c/v15/design/cases.md,
            lfq: on pdfTeX's own breaks, P3 gives 80.07884pt, pdfTeX's own, and P2 83.25546pt].
            Otherwise the pass is read only by dictated tests (threshold, final_pass) and by the
            trace [R: tests.txt's "own:" lines], so P1 and P2 differ in the log alone.
          - h, WHETHER HYPHENATE RUNS (the guards l.25457, l.25544): either value is legal whatever
            π, so with \pretolerance<0, where pdfTeX's code starts with P2, "without
            hyphenation" is legal too (review 13's hy1).
          - B, a strictly increasing sequence of LEGAL BREAKPOINTS of L(h), the paragraph's list
            with hyphenate's discretionaries iff h (as every dictated iteration leaves it: (b)
            reaches every word), containing every FORCED breakpoint and ending with the final
            break. A legal breakpoint is a node at which the main loop calls try_break with a pi
            below inf_penalty (l.24751-24752): with auto_breaking (not inside math: the math
            node's subtype sets it, l.25564), a glue after a non-discardable node or a font kern
            (l.25599-25603) and an explicit kern or a math node followed by glue (kern_break,
            l.25530-25531, l.25547, l.25564-25565); a penalty (l.25567); a discretionary
            (l.25617, l.25622, whose pi is \exhyphenpenalty or \hyphenpenalty); forced are a pi at
            or below -inf_penalty (l.24753) and the final break (try_break(eject_penalty) at
            cur_p=null, l.25719). B names a breakpoint by POSITION, not by pointer: a node of the
            list at c, or the discretionary hyphenate makes after a given letter of a given word
            (hyphenate reads the word, its font, the patterns, \lccode, \uchyph and the hyphen
            minima frozen in prev_graf at c: l.24229-24231, l.26201-26283), so a B named by one
            run from c is read in another.
     (D2) (a) at the champion test's entry at a legal page breakpoint p (pi<inf_penalty, l.28254):
          δ = (rec, fire): whether p is recorded as the champion, whether fire_up runs. Fire is
          FORCED where l.28273's test holds with c's own values: pi<=eject_penalty, or c=awful_bad,
          a page too full or carrying insert_penalties of 10000 or more (l.28257-28262). Fire is
          LEGAL only where δ records p or least_page_cost<awful_bad at the call, A PROPERTY OF THE
          CONFIGURATION: least_page_cost is reset only by freeze_page_specs (l.28010) and set only
          at a record (l.28266), and every record at c=awful_bad fires, so least_page_cost<awful_bad
          iff a champion was recorded on the CURRENT page since its freeze, and the champion fire_up
          breaks at (best_page_break, with best_size and best_ins_ptr, set together at
          l.28265-28271) is a node of the current page. Version 15's part 1 asked for "a champion
          recorded on the current page", which no field of c records, and ruled that c=awful_bad
          forced no fire under LegalAll (review 15, R15A-1, R15CH-1, MEDIUM): read through
          best_page_break, that let a fire break at a node the output routine had put back from the
          previous page, with that page's best_size [M premise: review 15's stale2.tex, re-run in
          ~/.cache/lp-ai0c/v15/coq/dcheck/tex/results.txt]; and a LegalAll page then grew without
          bound between forced penalties, so build_page's unchecked int32 sums (l.28220, l.28251)
          passed 2^31 sp, Stuck in R's arithmetic (h2/coq Values.v), and every document with more
          than 32768pt of material between forced penalties was GRAY at LegalAll (version 14, withdrawn) [M: review 15's
          f4_sum.tex, same results.txt: a vbox's height sum wrapping past 2^31 sp in C]. With the
          fire forced at c=awful_bad a LegalAll page ends at the first legal breakpoint past its
          too-full point, as pdfTeX's own does. D1's overfull lines and D3's splits past the
          too-full point stay legal: their material is one paragraph's or one box's. pdfTeX's own
          code fires at c=awful_bad under every value of the parameters, so LegalChosen does too.
          (b) at an insertion's whole-or-split choice (its page insertion node not split_up,
          l.28311-28312): δ = whole, or a split at q, a legal breakpoint of the insertion's list
          (ins_ptr(p)) at or before its first forced one, as for D3; both are always legal.
     (D3) at vsplit's call of vert_break: δ = q, a legal breakpoint of the box's list at or before
          its first forced one: a glue after a non-discardable node (l.27645), a kern followed by
          glue (l.27647-27649) or a penalty (l.27651), with pi<inf_penalty (l.27660), or null, the
          end (l.27623); forced, a pi<=eject_penalty and null. vert_break stops at the first forced
          one whatever is decided (l.27671's forced disjunct), so no later point is a decision.
     (D4) no other test of the spans chooses among legal decisions [R, and [I] that the search is
          complete: every call of badness, l.21175, l.21257, l.21364, l.21417, l.25257, l.25270,
          l.27678, l.27680, l.28298, l.28300, l.40113, l.40123, and every "least" or "best" test,
          l.24809, l.24831, l.25307, l.25730, l.25746, l.25751, l.27667, l.28264, with the fire
          and pass tests l.25447, l.25720, l.25724, l.27671, l.28273, l.28317 (R14P-4: version 14
          cited a declaration, l.24786, and a module header, l.25742, for tests)]. hpack's and
          vpackage's badness only reports (\badness, the box warnings). The other places a layout
          routine picks among alternatives pick by rule from the material and are computed:
          append_to_vlist's \baselineskip or \lineskip by \lineskiplimit (l.21428),
          var_delimiter's first variant large enough (l.22025), where after_math puts a display's
          equation number (l.31396-31446), hyphenate's positions (its patterns').
     (b) THE DICTATED RUN of δ at c: pdfTeX's own span code from c, every value computed by
     pdfTeX's code with the DOCUMENT'S OWN parameters (c's); each test tests.txt lists as dictated
     takes the outcome δ dictates, every other test (tests.txt's "own:" lines, and every test it
     does not list) is pdfTeX's own, and a forced break stays forced. Test by test:
     - D1, the pass loop: l.25447 is TRUE iff π=P1, so P2 and P3 start in second-pass mode
       (l.25452-25453); where π=P3 the run makes that P2 iteration first, with l.25720 FALSE
       there (no exit: the clean-up, then l.25478, pdfTeX's own, takes the emergency branch,
       l.25482-25485); in π's iteration l.25720 is pdfTeX's own and l.25724 TRUE. In every
       iteration the guards l.25457 and l.25544 are h (with auto_breaking, pdfTeX's own: no
       hyphenation inside math), and try_break is dictated by B, r being the one active node,
       that of B's last element before cur_p (the start node before B's first): l.25223 is TRUE
       iff cur_p is the successor in B of r's break, so r STAYS ACTIVE past an overfull
       candidate unless that candidate is r's successor, and is deactivated there (a forced
       break, being in B, is always a successor);
       l.25227 is TRUE (where cur_p is not r's successor nothing is recorded); at r's successor
       l.25284 is TRUE (so its else, l.25288, is never reached, and artificial_demerits makes
       d:=0 at the record, l.25300: every line's demerits, every record's total and every active
       node's total_demerits are 0, and no demerits are summed; review 15, R15CH-2: computed, the
       demerits of B's lines were summed past 2^31-1, Stuck in R's arithmetic, where pdfTeX's own
       search, which records nothing above awful_bad, never sums them, so a legal B of 22 or more
       very bad lines had no outcome [M: dcheck's f3_dem, pdfTeX's own totals stopping at
       1000010000]) and l.25307 TRUE (the line from r is recorded, best_place[fit_class]:=
       break_node(r), l.25308-25309); l.24809 is TRUE iff that record was made in this call (at
       r=last_active after it), and l.24831 TRUE for its fitness class alone, so the break's one
       active node is created from best_place (l.25062-25077: its passive node's prev_break,
       line_number one more than r's, and with \lastlinefit active_short and active_glue,
       l.40148-40151). The final selection: l.25730 TRUE at B's final node, l.25746 and l.25751
       FALSE, so best_bet is B's final node.
     - D2 (a): l.28264 is rec and l.28273 is fire. (b): l.28317 is TRUE iff δ is whole; a split
       at q runs "Find the best way to split the insertion" (l.28365-28380) with vert_break
       dictated by q as for D3.
     - D3: l.27667 is TRUE exactly at q (best_place:=q and best_height_plus_depth,
       l.27668-27669); l.27671 is FALSE before q and pdfTeX's own at q and after, so the scan
       stops at the first too-full or forced point at or after q, and pdfTeX's own code reads
       every node it visits (review 13's vs1/vs0: a q past pdfTeX's own stop visits more).
     EVERY DICTATED RUN IS WELL DEFINED AND ENDS [R/I]. D1: at every call of try_break the active
     list holds exactly one active node, the start node (l.25498-25501) before B's first element
     and then that of the last element of B reached; a node is deactivated (l.25232,
     l.25383-25399) only in the call of try_break that creates its successor's
     (l.24809-24812, l.24824-24838) before that call returns, so the list is never empty before
     the final break, the main loop (l.25468) reaches every node and hyphenate every word, and the
     pass loop makes at most two iterations, each one scan (l.25456-25486). best_bet is set on
     this call (l.25731) to B's final node, created at cur_p=null by the final try_break
     (l.25719); post_line_break follows break_node(best_bet) and its prev_break chain
     (l.25821-25823), which is B's, and best_line=line_number(best_bet) (l.25735) is prev_graf+1
     plus B's length (l.25501, l.25068, l.25309), so its confusion test (l.25807-25808) does not
     fire; no demerits are summed (d:=0, above), and only dictated tests and the trace read d.
     D2: best_page_break and best_size are set on the current page (by rec, or by the record
     least_page_cost<awful_bad shows, (a)) before fire_up reads them (l.28443, l.28455, l.28462,
     l.28520); best_ins_ptr of
     the page insertion nodes is set with them (l.28267-28271), or null at a node created later
     (l.28337). D3 and D2 (b): best_place, vert_break's local (l.27597), is set at q (l.27668)
     before vert_break returns it (l.27607): the scan reaches q, since l.27671 is FALSE before q
     and no forced point precedes q, and ends at the latest at null (l.27623). Its LAYOUT IS δ:
     post_line_break breaks at B's nodes, with L(h)'s discretionaries and π's \lastlinefit
     adjustment; fire_up breaks at the recorded champion where δ fires; vsplit and the insertion
     split break at q. And every legal δ has its dictated run. So LegalAll's outcomes are EXACTLY
     the D1-D3 layouts, with their halts, BY CONSTRUCTION: no outcome follows a stale or unset
     best_bet, best_page_break or best_place (R14P-2, R14K-2), and no legal layout is lost to a
     test left to pdfTeX (R14P-1: l.25223's deactivation of an overfull candidate is dictated).
     THE EXCEPTION, BY R's ARITHMETIC (stated generally in version 16; review 15, R15P-2, R15C-1;
     VERSION 17, review 16, R16P-1 MEDIUM: CLASSED): a dictated run is pdfTeX's code in R's semantics
     (h2/coq), where an int32 sum outside the range is Stuck (C's signed overflow is undefined), so
     ANY int32 OPERATION A DICTATED RUN COMPUTES OUTSIDE THE RANGE makes it Stuck and its δ has NO
     outcome. After the dictation of l.25284 (no demerits) and the forced too-full fire ((a):
     page_total bounded as pdfTeX's own), version 17 SEARCHED the D1-D3 dictated paths for every
     int32 operation pdfTeX's own run of the same call need not make, and classes each (Resumable's
     dstuck, below, lists them with their lines; ~/.cache/lp-ai0c/v17/design/stuck/inventory.md):
     (i) A MATERIAL TOTAL of the dictated layout, a line's, box's, page's or insertion box's natural
     size, stretch or shrink, or such a sum over an initial part of its list, which leaves the range
     only where that material does, for parameters in their realistic ranges: D1's widths from an
     element of B to a candidate up to its successor (cur_active_width, break_width), which
     post_line_break's hpack sums again on B's lines (B = the final break alone, on a paragraph
     wider than 32768pt in all), lines pdfTeX's own search never evaluates, since it deactivates a
     node at its first overfull candidate (l.25223); D2 (b)'s whole, height(r):=height(r)+height(p)
     (l.28318), which pdfTeX's own takes only where (h<=0 or h<=delta) and
     height(p)+height(r)<=dimen(n) (l.28317), so that one class's insertions past 32768pt on one
     page wrap (review 15's three 16000pt \inserts with \count=1000 and \dimen=\maxdimen), with
     page_goal:=page_goal-h there at |count(n)|<=1000; D2 (b)'s split at a q past pdfTeX's own stop,
     height(r):=height(r)+best_height_plus_depth (l.28372), and D3's and D2 (b)'s scans' heights up
     to q (l.27641, l.27669, l.27709). Such a layout is ABSURD (dstuck's definition: some natural
     size of it at least 2^31 sp), material no pdfTeX run packs into one line, box or page: it KEEPS
     "no outcome", since pdfTeX's own run on that material never makes the sum and no verdict of a
     pdfTeX run depends on the dropped layout [I]. A paragraph of total natural width past 32768pt is the case: its
     one-line layout has no outcome. WHAT ITS OTHER LEGAL LAYOUTS' LINES SUM TO AFTER THE CALL'S RETURN is not this
     exception's but the continuation's (the last sentence of this exception; version 17, part 2: review 17's
     R17S-1). VERSION 24, PART 2 (review 23, R23VP-1, R23P-1, R23P-2 MEDIUM): versions 17 to 23 classed the document
     here by where the paragraph lies, and classed boxes by name, from a few measured files each; those sentences are
     withdrawn, and §8's class limits (AN OUTCOME WHOSE OWN CONTINUATION DOES NOT HALT) hold the statement, in ENGINE
     STATEMENTS and MEASURED INSTANCES only. The engine statements, in short [R: pdftex.web, the lines printed in
     ~/.cache/lp-ai0c/v24/coq/sumsites_lines.txt; M: the toys named in ~/.cache/lp-ai0c/v24/coq/sumsites.tsv's rows
     S1, S2, S8, S15, S19, S20, S23]: build_page adds each box to the current page at l.28220 and each glue or kern
     that is no breakpoint at l.28251 with no test of the sum, its too-full test (l.28295-28300) and fire (l.28273)
     lying inside l.28254's "if pi<inf_penalty", whose body control enters only at a legal breakpoint (a penalty of
     10000 or more is none, l.28203, nor the glue after it, l.28197); vpackage adds a vertical list's boxes and rules
     (l.21317), kerns (l.21309) and glue (l.21323-21324) and looks at no breakpoint; past 2^31 sp R is Stuck at such
     a sum (Values.v's arith, AStuck StOverflow: toy/SumSites.v, bp0_stuck, vp0_stuck), in pdfTeX's own continuation
     from the return; from 2^30 to 2^31 sp no sum is Stuck and none raises anything. THE TESTS THE DERIVED TABLE HAS
     FOR A VALUE THERE (the list is the table's, ~/.cache/lp-ai0c/v24/coq/sumsites.tsv, not a proof that pdfTeX has no
     other): "Dimension too large" for an internal dimension scan_dimen reads with no coefficient (l.10425,
     l.10437-10438, l.10627-10632; with a coefficient, l.10540 and row S23's rule); "Arithmetic overflow" where an
     e-TeX expression's sum or product passes its bound (l.38965-38969; add_or_sub, l.39140-39147; the product,
     l.39177-39179, through mult_and_add's test, l.2411) and where \multiply multiplies a register
     (do_register_command, l.32108-32110 and l.32029-32035, through the same test; row S21); and "Huge page cannot be
     shipped out" for the box shipped (l.15059-15062, which pdf_ship_out runs, l.19152-19154). scan_glue's and
     scan_int's reads of an internal dimension make no test (l.10652-10660 and l.10671; l.10272-10273) [M: rows
     eng_skipht_own, eng_vskipht_own and eng_ifnumht_own end rc 0; row eng_mul1_own ends rc 1]. WHAT READS A BOX OR A
     PAGE IS MACRO CODE (§8 says it once), so no environment is classed here; the measured files are rows of
     ~/.cache/lp-ai0c/v24/coq/instances.tsv (4000 words as one paragraph in the main vertical list, a legal page
     breakpoint after each line: rows mvl_4000_own, mvl_4000_hs and mvl_4000_rs end rc 0; the same words in one \hbox:
     row hb_4000_own prints wd -32071.87793pt, C wrapping).
     (ii) AN INTERMEDIATE COMPUTATION ON REALISTIC MATERIAL, which can leave the range while every
     line, box and page of the layout stays inside it: D2 (b)'s split's count-scaled room
     w:=x_over_n(w,count(n))*1000 (l.28368), computed before vert_break whatever q is, so that where
     pdfTeX's own run takes the insertion whole and \count n is small EVERY legal split's dictated
     run is Stuck [M: review 16's ~/.cache/lp-ai0c/review16/passmeaning/tex/cs/, re-run in
     ~/.cache/lp-ai0c/v17/design/tex/cs/: at \count=1, cs_whole, pdfTeX's own whole, rc 0, and
     cs_split, \dimen=10pt, "split252 to -30896.0", C wrapping, then rc 1 "! split insertion.";
     cs_split1000 "to 10.0"; the bound, ~/.cache/lp-ai0c/v17/design/tex/csb/: with 690pt of room,
     "to -32678.86804" at \count=21 and "to 10.0" at \count=22]; x_over_n(best_height_plus_depth,
     1000)*count(n) (l.28375) for |count(n)|>1000; vert_break's cur_height:=cur_height+prev_dp-d at
     every node (l.27633-27636) for a negative \splitmaxdepth or depth(p), past pdfTeX's own stop;
     post_line_break's hpack expansion ratio, divide_scaled(x,font_stretch,3) (l.21153) on a line of
     B with almost no font stretch; and parameter sums no document's values make overflow. Version
     16 said such a run was Stuck only where pdfTeX's own path was too, so that LTwinsHalt failed and
     "the document is GRAY, never wrongly decided": FALSE (R16P-1): where pdfTeX's own run takes the
     insertion whole it never computes l.28368, LTwinsHalt held, the call had the one outcome
     "whole", and a genuine layout split (whole compiling, the split failing with rc 1) was neither a
     DecisionSplit nor in the PASS's coverage. VERSION 17: such a call is dstuck (Resumable's field,
     below), which LTwinsHalt refuses, so no PASS lists the document: GRAY, unless a KILL rests on
     the outcomes that exist, which is sound (dstuck's comment). Version 16's example "under whole,
     h:=x_over_n(height(p),1000)*count(n) (l.28316-28318)" was not a dictated-only sum: h is computed
     at l.28316, before the call, in every run, pdfTeX's own included, so it is no outcome's and an
     overflow there is pdfTeX's own (LTwinsHalt's first conjunct); under whole the dictated-only
     terms are l.28318's page_goal-h, class (ii) once count-scaled heights above 1000 have lowered
     page_goal past -2^31, and height(r)+height(p), class (i). Version 15's [I] that a line's width
     sums were the only source is dropped. A layout a return's continuation overflows on is the
     fold's GRAY class (§8's class limits), not this one, EVEN WHERE IT IS ABSURD: the rule above
     stops at the span (version 17, part 2: review 17's R17S-1 MEDIUM, DISCLOSED, a LIMIT): a layout
     whose lines are each in range but whose enclosing \vbox, packed after the last call's return
     (vpackage's sums, pdftex.web l.21317, l.21323-21324, from package, l.29861), or (version 23: review
     22's R22P-1) whose main vertical list's current page, where no legal page breakpoint separates
     those lines (build_page's sums, l.28220, l.28251), sums past 2^31 sp
     leaves pdfTeX's own continuation Stuck at an LReached configuration, so LTwinsHalt fails (and
     where one call's return alone makes the box absurd, every treatment is Outside: Sentinels.v,
     stuck_outside_gen): no PASS at each legality that admits the layout, GRAY unless a KILL rests on other outcomes (which of the two a
     document is depends on the macro code that reads or splits the box or the page on that run: §8's class limits,
     version 24, part 2; versions 17 to 23 named environments here: withdrawn), although the material is what
     pdfTeX's own run packs into that box and only that layout inflates it [M: the plain-\vbox file,
     ~/.cache/lp-ai0c/v24/coq/instances.tsv's rows pv_3000_own, pv_3000_all and pv_3000_hs: one \vbox of 3000 words
     in plain TeX, 2574.94444pt under pdfTeX's own layout; under the every-breakpoint stand-in and under \hsize=0pt
     alone, a dimen dout (e)'s list holds, the height printed is -29541.05556pt, C wrapping; document pv_3000 is not
     measured at either legality, with no PASS at either legality, in ~/.cache/lp-ai0c/v25/coq/grades/grades.tsv].
     Not made "no outcome": the fold's
     soundness makes every configuration a continuing branch describes halt (Proofs.v, main;
     stuck_outside_gen), so admitting a non-halting continuation is a change to what a treatment
     proves, not a trusted field [R]; the owner's item (NOTE.md §6; build.sh's dstuck LIMIT line).
     (c) THE OUTCOMES of the dictated run of δ: DRet c', c' the configuration at the span's return,
     the first decision return of kind k after the call (dret c' = Some k: after line_break's last
     statement, l.24204; at fire_up(p)'s call, l.28274, or the statement after the champion test,
     l.28155; at the insertion choice's end, l.28322; vert_break's return into vsplit, l.27742);
     DHalt rc st, rc and the final state, at any error, fatal error or overflow it raises, which
     under the protocol's -interaction=nonstopmode and -halt-on-error (NOTE.md F14) halts the run
     (web2c's tex.ch changes error: with halt_on_error_p it sets history:=fatal_error_stop and
     calls jump_out, tex.ch l.879-895 [R]; jump_out then runs close_files_and_terminate and
     do_final_end, which exits 1 unless history is spotless or warning_issued, tex.ch l.858-871,
     twin/errs_ch.txt's jump_out block). The sites (twin/errs.txt and twin/errs_ch.txt, the
     evidence, not a definition), each WITH WHETHER IT CAN DEPEND ON δ:
     - finite_shrink's "Infinite glue shrinkage found in a paragraph" (l.24460-24472), at
       \leftskip and \rightskip (check_shrinkage, l.24481) before any test and at each glue the
       main loop reaches (l.25605), which in every dictated run is every glue of the list: RAISED in
       every dictated run that reaches the glue without an earlier error, but WHICH error comes
       first is ON δ (version 16, part 2; review 16, R16R-2; version 16's part 1 said only an earlier
       hyphenation error could): a post-break check at a node of B (l.24994, l.25004), a line
       evaluation's push_node or font load from an element of B, or hyphenation under h, can come
       first [M: review 16's ~/.cache/lp-ai0c/v16/dcheck/res/t3/: a post-break text of step 5, then
       a discretionary D whose post-break text has step 10, then a glue with infinite shrink; with
       no node at D rc 1 "! Infinite glue shrinkage found in a paragraph.", with D a break rc 1
       "using fonts with different step of expansion"];
     - char-warning-pdftex.ch's error for \tracinglostchars>2 (char-warning-pdftex.ch l.38-39,
       l.55-57; pdftex.am l.85), from hyphenate's new_character for a \hyphenchar the font lacks (l.26649,
       l.13566): on δ through h alone (review 13's hy1/hy0, t0/t1);
     - the sites in try_break's EVALUATION of a candidate line, before its first choosing test,
       ON δ through the lines the run evaluates, from each element of B to every candidate up to
       its successor: push_node's stack overflow (l.24573-24574) from total_pw (l.25192-25193,
       for \pdfprotrudechars>1; find_protchar_left, l.24603, and find_protchar_right,
       l.24630-24631; review 14's hz with \pdfprotrudechars=2); and, for \pdfadjustspacing>1 and
       \pdfprotrudechars>1 at a line with a nonzero shortfall, "Calculate variations of marginal
       kerns" (l.25194-25198, l.20632-20642): cal_margin_kern_var's do_subst_font on the line's
       edge characters (l.20619-20630), so expand_font, get_expand_font and load_expand_font
       (l.17597-17610, l.17578-17595, l.17528-17546), with do_subst_font's and expand_font's
       pdf_errors (l.20834, l.17608), read_font_info's errors and room check (l.13143, l.13236;
       l.13215-13216), auto_expand_font's overflows, the pool and pdf_mem, as for hpack below
       (read_font_info's l.13353 and tex.ch's 2048pt check, tex.ch l.2461-2470, are UNREACHABLE for
       an instance: load_expand_font reads it at font_size[f] (l.17541), so s>=0 and z:=s, while
       tex.ch's check replaces the s<0 branch and l.13353's z>=2048pt cannot hold for an already
       loaded base font's size; version 16, part 2, review 16's R16R-5, which part 1 listed as
       reachable, a harmless over-inclusion); those
       loads MAKE expanded font instances that persist after the return ((f); review 15,
       R15A-2, R15CH-6), and the overflows and the room error among them are CapErr's (§1), on
       which no split rests (§10c);
     - check_expand_pars's pdf_errors (l.20668, l.20674, l.20681, for \pdfadjustspacing>1),
       which the MAIN LOOP raises, not try_break's evaluation (R15CH-7): on the fonts of the main
       list, the pre-break texts and the replace texts (l.25557, l.25586, l.25637, l.25647,
       l.25670, l.25680), which every dictated run meets, and on a POST-BREAK text's fonts only
       where try_break creates a break node at that discretionary (break_width, l.24994,
       l.25004, in l.24809's TRUE branch, l.24825; and there the replace text's fonts are
       checked again, "Subtract the width of node v from break_width", l.24961, l.24971, the
       same fonts against the same state as the main loop's l.25670 and l.25680 right after
       try_break returns, so no error class these bullets lack; version 17, part 2: review 16's
       R16P-3): ON δ for a font met only in a post-break
       text, through whether that discretionary is in B (review 15, R15A-3, R15CH-3 [M:
       dcheck's pb_own_nobrk.tex rc 0, pb_forced.tex, its break forced, rc 1 "using fonts with
       different step of expansion"]); and since the first font checked fixes the step and the
       limits (l.20665-20682), which of the messages comes first can depend on δ [I]. A
       MAIN-LIST, PRE-BREAK OR REPLACE-TEXT FONT's check, which every dictated run meets, is ON δ
       TOO (version 16; review 15, R15P-1): whether it FAILS depends on what it is compared with,
       which an earlier post-break check at a node of B may have fixed [M: review 15's ce_own.tex,
       re-run in ~/.cache/lp-ai0c/v16/design/repro/results.txt: rc 1 "using fonts with different
       step of expansion" at X's main-list character, the step fixed by the post-break text at the
       discretionary D, whose node pdfTeX's search created and never continued; ce_nonode, the
       same material with \hyphenpenalty=10000, no node at D, rc 0];
     - post_line_break's packing of B's lines: push_node again (\pdfprotrudechars>0; review 14's
       hz0/hz1), new_margin_kern's (l.20902), hpack's font expansion (do_subst_font, l.20834;
       expand_font, l.17608; divide_scaled, l.15839, l.15841) and, through get_expand_font and
       load_expand_font (l.17541), read_font_info's errors (l.13143, l.13236; l.13353 and tex.ch's
       2048pt check, tex.ch l.2461-2470, unreachable there, as above), auto_expand_font's overflows (font_max,
       l.17418-17419; font_mem_size, l.17445-17446), the pool (expand_font_name's make_string,
       l.17408) and pdf_mem (pdf_get_mem, l.15326-15327, through init_font_base, l.17268): ON δ
       (which lines are packed, at which expansion);
     - vert_break's "Infinite glue shrinkage found in box being split" (l.27692-27703; D3, and
       D2 (b) through l.28371): ON δ, through the scan's extent ((b); review 13's vs1/vs0 and
       fn1/fn0); with \ignoreprimitiveerror (l.27694; the primitive, l.37273, version 16 part 2 corrects
       version 15's \pdfignoreprimitiveerror, review 16's R16R-4) it goes to the log and halts nothing;
     - D2 (a)'s span (the test, its badness and the \tracingpages diagnostics, l.28253-28300)
       raises none;
     - the confusion sites, as twin/errs.txt lists them (l.24986, l.25019, l.25569, l.25662,
       l.25695, l.25808, l.21110, l.21112, l.37970, l.27653, and show_node_list's l.35589,
       l.35605, with its pdf_error at l.35699), and pop_node's "stack underflow (internal error)"
       (l.24583; version 16, review 15, R15T-2), are reached in no dictated run [I], l.25808 by
       the argument above, l.24583 because find_protchar_left pops only while
       hlist_stack_level>0 (l.24607-24608) and find_protchar_right pops two only while it is
       positive after pushing pairs (l.24630-24631, l.24638-24640) [R];
     - pause_for_instructions' error (l.2284; R15T-2), reached through check_interrupt only where
       interrupt<>0 (l.2259), which only the C signal handler sets (an interrupt, texmfmp.c's
       catch_interrupt), never a document [R];
     - open_log_file's file-name sites (R15T-2): more_name's str_room (l.12203, the pool),
       end_name's overflow (l.12217, the strings) and prompt_file_name's fatal_error (l.12453),
       reached from a span only through normalize_selector's "if job_name=0 then open_log_file"
       (l.2193), and job_name is nonzero once main.tex is input (start_input, l.12567-12568),
       before any decision call [R];
     - the input side's and the terminal's (input_ln's buffer overflow, l.1176, defined in C by
       tex.ch l.474-501, term_input's fatal_error, l.1849, begin_file_reading's, (g)) and the trie's
       (first_fit, (g)): off the protocol's path, (g).
     (d) LEGALALL: dout LegalAll c o iff dcall c = Some k and o is the outcome of the dictated run
     of some δ legal at c for D_k.
     (e) LEGALCHOSEN: dout LegalChosen c o iff dcall c = Some k and o is the outcome of the
     dictated run of some δ in ChosenDec(c), the set of LEGAL decisions ((a), with c's own values)
     that pdfTeX's own span code ARRIVES AT, run from c with THE OWNER'S LIST set to SOME values P',
     the rest of c as it is. THE LIST (one list, NOTE.md §6's Axis 1 the same; version 16, review
     15, R15P-3): pdfTeX's integer, dimen and glue parameters (eqtb's, e-TeX's and pdfTeX's
     included), \parshape, and for D2 the frozen page specifications page_goal and page_max_depth
     (l.28008). WHAT EACH CAN MOVE, per call kind [R: the parameters the spans' choosing tests and
     the values they compare read, ~/.cache/lp-ai0c/v16/design/params.txt], so that no list is read
     as wider than it is:
     - D1: \pretolerance, \tolerance and \emergencystretch (the passes and thresholds,
       l.25446-25453, l.25480), \looseness (l.25722-25724, l.25746), \linepenalty,
       \doublehyphendemerits, \finalhyphendemerits and \adjdemerits (the demerits, l.25362-25370,
       l.24827-24829), \hyphenpenalty and \exhyphenpenalty (a discretionary's pi, l.25617,
       l.25622), the line widths' \hsize, \hangindent, \hangafter and \parshape (l.25098-25144),
       the background's \leftskip and \rightskip (l.24481-24486) and the last glue's \parfillskip
       (l.24227), e-TeX's \lastlinefit (l.40055, l.40094), pdfTeX's \pdfadjustspacing and
       \pdfprotrudechars (the shortfall's corrections, l.25192-25198), and \uchyph through
       hyphenate's output (l.26218); the penalties post_line_break puts between the lines
       (\interlinepenalty, \clubpenalty, \widowpenalty, \brokenpenalty and e-TeX's arrays,
       l.26053-26079) are read after the breaks are chosen and move none;
     - D2 (a): page_goal alone, through the page's badness (l.28255-28262). Its penalties are NODE
       values at the call, pi the node's (l.28254) and insert_penalties the sum of the insertions'
       float_cost (l.28311), which \floatingpenalty set when the \insert was read; page_max_depth
       is read at contribute (l.28158, l.28226-28228), after (a)'s return; \vsize only by
       freeze_page_specs (l.28008), before the call;
     - D2 (b): page_goal alone, and only the split point (w, l.28367; version 19, part 2: review
       18's R18P-2): whether the insertion goes whole or is split is fixed at the call, whose delta
       and h are computed before l.28317's test (l.28313-28316); count(n) and dimen(n) are registers
       and height(p) and depth(p) the insertion node's values (l.28315-28317, l.28366-28371), and
       page_max_depth is not read;
     - D3: none (version 22; review 21, R21P-2): vert_break's d (\splitmaxdepth) and h (the \vsplit's `to`
       dimension) are bound at l.27742, before the call (vert_break's entry, l.27588), and vert_break reads
       no listed parameter but \ignoreprimitiveerror, which decides only whether its error halts (l.27694-27703).
     So whatever else the owner's list names, it moves D2 only through page_goal and no D3 decision. That HYPOTHETICAL
     run serves only to name δ: D1's is the pass whose iteration exits (at l.25722 or l.25724), h
     true iff that pass is not P1, and B the chain from break_node(best_bet) at that exit
     (l.25821-25823); D2 (a)'s is the outcomes of l.28264 and l.28273; (b)'s is whole iff l.28317
     holds, else vert_break's result (l.28371); D3's is vert_break's result (l.27742). An error in
     it continues as nonstopmode without -halt-on-error does: finite_shrink and vert_break recover
     by putting a finite copy of the glue in its place (l.24475-24476, l.27705-27706), new_character
     by going on without the character (l.13566-13567); that recovery touches the hypothetical run
     alone. An error that ends a run even then (pdf_error's succumb, l.15637; an overflow; a
     confusion; the hundredth error, l.2033-2036) ends it with no decision, unless its decision is
     already taken (D1's, at the exit, before post_line_break); a hypothetical run Stuck in R's
     arithmetic names no decision either. THE WIDENING (version 16; review 15, R15P-1), BY (f)'s
     PROPERTY: for every P' whose hypothetical run raises an error before its decision, ended on or
     recovered from, ChosenDec(c) also holds every legal δ whose dictated run, with c's own values,
     HALTS WITH THAT ERROR, CapErr's aside ((f)'s resolution: LegalAll's added outcomes, by the same
     definition); with P' = c's own values, pdfTeX's own halt is therefore a LegalChosen outcome
     whatever the list holds, \hyphenpenalty or not (review 15's ce_own), the numbering LIMIT and
     the resolution's one residual aside ((f)'s ONE RESIDUAL; NOTE.md §6 (2); version 17, part 2:
     review 16's R16C-2). The ACTUAL outcome is
     the dictated run of δ, (b), with the DOCUMENT'S OWN values. So LEGALCHOSEN IS A SUBSET OF
     LEGALALL BY CONSTRUCTION: ChosenDec(c) holds legal decisions only, and dout LegalChosen uses
     LegalAll's dictated runs. Where the intersection with the legal decisions removes nothing
     [R/I]: D1's chain holds only breakpoints try_break recorded at (it is called at legal
     breakpoints only, and returns at an inhibited one, l.24751-24752), passes through every forced
     one (l.25223 deactivates every active node there) and ends at the final one (best_bet is chosen
     after try_break(eject_penalty), l.25719-25734); D2's fire is legal wherever pdfTeX's code fires
     (with no champion yet on the page least_page_cost is awful_bad, so l.28264 records p wherever
     l.28273 fires, c<=awful_bad, l.28257-28262; where it fires without recording p,
     c>least_page_cost, so least_page_cost<awful_bad); vert_break's best_place is a legal breakpoint
     at or before the first forced one (l.27660, l.27667, l.27671). That holds for every parameter
     that moves neither a breakpoint's legality, nor hyphenate's output, nor D2's cost: all of
     the list but four. (1) \hyphenpenalty and \exhyphenpenalty, which decide whether a
     discretionary is a breakpoint (l.25617, l.25622, l.24751-24752), in both directions: a P' below
     inf_penalty where c's value is at or above it can decide a B through a discretionary that is no
     breakpoint at c, and a P' above -inf_penalty where c's value is at or below it a B that skips a
     discretionary forced at c (R15CH-7); (2) for D2, page_goal, through c (l.28255-28262): a P'
     under which c<awful_bad where c's own value is awful_bad decides not to fire where the fire is
     forced at c ((a)); (3) \emergencystretch, where c's value is <=0 and the value in P' is >0: a
     P3 decision, not legal at c ((a)); (4) \uchyph (l.26218), which changes hyphenate's output, so
     a B through a discretionary hyphenate makes only under P' names no breakpoint of L(h) at c.
     ChosenDec leaves each such decision out (version 15 said \uchyph was on no list; with the one
     list of version 16 it is on it).
     Review 14's R14K-1 cases [M: ~/.cache/lp-ai0c/v15/design/cases.md]: \hsize' chooses the breaks,
     which are packed at the document's \hsize (w0/w1: \wd0 stays 5cm, rc 0); \lastlinefit' changes
     the choice only (lfa/lfb: the same decision, \parfillskip untouched, rc 0); \leftskip' raises
     no error the document does not (ls0/ls1: the error is the hypothetical run's, rc 0). Review
     13's hy1/hy0 with \pretolerance among the parameters: P' with \pretolerance=-1 decides (P2,
     true, B'), whose dictated run hyphenates and raises the \tracinglostchars error, a DHalt
     (\looseness=-1 alone does the same, forcing the second pass). Review 13's vs1/vs0 with
     \splitmaxdepth: every P' decides the penalty, so at vs0 no halt (version 14's run under d' made
     the hypothetical scan's error an outcome). ov3-ov5 and ovneg1: NOTE.md §6.
     (f) PDFTEX'S OWN OUTCOME [R/I, argued; version 16 corrects version 15's clause by clause:
     review 15, R15K-1 HIGH, R15P-1]. pdfTeX's own run from c arrives at its own decision δ_own (the
     hypothetical run with c's own values is pdfTeX's own run up to its first error), legal by
     (e)'s argument. D2's and D3's dictated runs of δ_own ARE pdfTeX's own (the same tests'
     outcomes; D3's scan stops at pdfTeX's own stop, the first too-full or forced point, which is at
     or after q), vert_break's dead locals aside, and allocate nothing. D1's packs the same lines
     with the same values (B's records carry pdfTeX's own chain's line data, \lastlinefit's
     included, l.25308-25311, since each node of the chain is created from the record of its own
     line), except in a paragraph whose fonts include two expanded base fonts of one name and size,
     where the order in which instances are loaded decides which base font each is bound to (the
     rebinding below) [I, not measured], but IT IS NOT pdfTeX's OWN RUN UP TO UNREAD STATE: version 15's "differs in what nothing
     after the return reads: the free list's layout and dyn_used" WAS FALSE (R15K-1).
     WHAT pdfTeX's OWN SEARCH LEAVES THAT THE DICTATED RUN OF δ_own DOES NOT, AND WHAT READS IT
     LATER [R, searched: every global D1's closure assigns (twin/G.txt) with every routine outside
     that closure whose body mentions it, gscan.py's own expansion, 206 globals, 123 of them
     mentioned outside, ~/.cache/lp-ai0c/v16/design/persist/readers.txt; main memory's allocator,
     which G's STOP list leaves out, by hand]:
     - MAIN MEMORY. The search's active, passive and delta nodes (get_node, l.3207-3231), far more
       than B's one active node and B's passive nodes, grow lo_mem_max (l.3240-3242), which never
       shrinks, so that hi_mem_min meets it sooner: get_avail's test (l.3125) and get_node's growth
       test (l.3222) read it for the rest of the run; and line_break frees them only in "Clean up
       the memory" (l.24203), after post_line_break (l.24201-24202), leaving the free list's layout
       (rover's ring) behind. var_used and dyn_used are statistics, read by \tracingstats's report
       in the log alone; that report, at every ship_out under \tracingstats>1 (pdftex.web
       l.15024-15037, used in pdf_ship_out at l.19149), also prints "still untouched: "
       hi_mem_min-lo_mem_max-1 (l.15036-15037), which the search's lo_mem_max lowers: a TRANSCRIPT
       difference, below (version 17, part 2: review 17's R17SP-1). [M: review 15's own4370.tex and
       tol200_4370.tex, re-run in
       ~/.cache/lp-ai0c/v16/design/repro/results.txt: the same layout (review 15's box dumps), 12718
       break nodes against 3580; rc 1 at "! TeX capacity exceeded, sorry [main memory size=5000000]."
       inside line_break, no PDF, against rc 0; ao70 against al70: rc 1 at the same overflow in a
       later \edef, after the return, against rc 0.]
     - THE EXPANDED FONT INSTANCES the search loads evaluating lines the dictated run does not
       (cal_margin_kern_var, (c); in a dropped first pass too): font_ptr (l.17417) and the new
       number's font arrays; fmem_ptr and font_info's words (l.17447-17460); the instance's
       font_id_text (l.17422, its own frozen slot: no hash entry is made, so the hash's capacity is
       not read); a string or two per instance (load_expand_font's name, l.17535, kept, and under
       autoexpand auto_expand_font's, l.17420) with their pool; the base font's pdf_font_elink chain
       (l.17592-17593); and at a base font's first instance its lp, rp and ef arrays in pdf_mem
       (copy_expand_params, l.17469-17474). Read later: by the CAPACITIES (read_font_info's room
       check, l.13215; auto_expand_font's and copy_font_info's tests, l.17418, l.17445, l.17879,
       l.17911; find_font_dimen's, l.13526; make_string's and str_room's, l.1332, l.1321;
       pdf_get_mem's, l.15326), by the POOL's SILENT BOUNDS (version 16, part 2; review 16, R16S-5:
       print_char drops a character when the pool is full, l.1643, and show_token_list is bounded by
       pool_size-pool_ptr in tokens_to_string, l.15782-15786, and in the PDF literals, specials, the
       colour stack and \pdfsetmatrix, l.18589-18592, l.18719-18722, l.18618-18621, l.18669-18671,
       while expand_font_name makes its name with no str_room, l.17398-17408, so within the
       instances' few tens of bytes of a full pool a later string is cut short with no error), by
       NAME (version 16, part 2; review 16, R16S-3: tfm_lookup, l.17500-17525, finds a loaded font
       by font_name and font_size alone; new_font never reuses an EXPANDED font, so a later \font of
       the same name and size makes a second base font [M: review 16's
       ~/.cache/lp-ai0c/v16/dcheck/state/fname/: after \pdffontexpand\c, \font\d=cmti10 gives
       \ifx\c\d false]; when it is expanded, load_expand_font's tfm_lookup (l.17536) HITS the
       search's instance and copy_expand_params (l.17544, l.17465-17499) REBINDS it to the new base
       font's step, auto_expand and \lpcode, \rpcode and \efcode arrays, and get_expand_font relinks
       it into that font's chain, l.17591-17593, so a later paragraph in the first font reads the
       second's codes [M: review 16's share/, re-run in ~/.cache/lp-ai0c/v16/coq/verify/share/:
       after v15's fx_own and fx_sim, the same P1 layout, a second expanded cmti10 \d with
       \lpcode\d`q=\rpcode\d`q=1000, a paragraph in \d, then P3 in the first font: P3's line 2 ends
       "...qbbaaa" with glue set -0.87115 after pdfTeX's own P1 and "...qbb" with 0.28287 after the
       stand-in; without \d, ctl_own and ctl_sim, the P3 boxes are identical]) and by NUMBER (the next \font's number, font_ptr+1; find_font_dimen's
       f<font_ptr, l.13507, which makes a \fontdimen beyond the parameters of the font loaded last
       before the paragraph an error once an instance follows it, l.13515-13518; \pdffontname and
       the PDF's font resource names; later string numbers). An instance's metrics are its base
       font's at a ratio (l.17411-17463) or that ratio's TFM, so no layout value differs [M:
       ~/.cache/lp-ai0c/v15/dcheck/all/tex/fz_own.tex, pdfTeX's own, rc 0, and fz_sim.tex, the same
       layout with ties standing for the dictated run of pdfTeX's own decision, two fonts fewer and
       rc 1, "! renumbered.", from \ifnum\pdffontname\z=57; review 15, R15A-2, R15CH-6], but WHERE
       A SECOND BASE FONT OF THE SAME NAME AND SIZE IS EXPANDED LATER, the rebinding above changes a
       later paragraph's layout values: version 16's part 1 said "no layout value differs",
       unconditionally (R16S-3).
     - THE TRANSCRIPT. The search's \tracingparagraphs lines go to the log (and, with
       \tracingonline>0, the terminal): pdfTeX's own search records every feasible break, the
       dictated run B's alone. And, WHATEVER \tracingparagraphs IS, under \tracingstats>1 every
       ship_out's memory report prints hi_mem_min-lo_mem_max-1 (l.15036-15037, from l.19149), which
       the search's growth of lo_mem_max lowers (version 17, part 2: review 17's R17SP-1: version
       16 named the \tracingparagraphs lines alone) [M: review 17's
       ~/.cache/lp-ai0c/v17/dcheck/pass/tstats/, its pass 1 re-run in
       ~/.cache/lp-ai0c/v17/coq/dcheck/tstats/: \tracingparagraphs=0, \tracingstats=2, one layout
       (the PDFs byte for byte equal) under \tolerance 10000 and 200, "still untouched: 4549632"
       against "4551632", the logs otherwise equal but for the end-of-job statistics; read back
       and written to a file, review 17's next pass overflows main memory under the one and
       compiles under the other, VFails 1 no against VCompiles]. No later code of pdfTeX's reads
       them, but a DOCUMENT CAN, by \openin of its own .log while the run writes it [M:
       ~/.cache/lp-ai0c/v16/design/tex/logread/ results.txt: one layout (the page's content stream
       byte for byte equal) under \tolerance 10000 and 200, 39957 against 1799 log lines read back,
       rc 1 against rc 0 through an \errmessage on the count]. Neither run's history differs:
       begin_diagnostic's
       history:=warning_issued (l.6214) is in both.
     - NOTHING ELSE READ AFTER THE RETURN [R/I, by hand over readers.txt], the instances' names and
       the pool's silent bounds above aside (version 16, part 2: review 16, R16S-3, R16S-5, which
       part 1's "nothing else" missed): the search's other globals are
       dead there (the 83 that no routine outside D1's closure mentions: minimal_demerits,
       best_place, threshold, pass_number, the font-expansion step and limits, the protrusion
       pointers and the like, each re-initialized at line_break's entry or before its use there,
       cur_font_step at l.24492) or set before every later read: arith_error (reset by scan_dimen,
       do_register_command and scan_expr before they read it), the scratch registers (remainder,
       scaled_out, dig, temp_ptr; reconstitute's cur_l, cur_q, cur_r, lft_hit, rt_hit, lig_stack and
       ligature_present, main_control's own before each use), cur_lang (set from \language before
       new_graf and resume_after_display read it), hyphenation's and the trie's (the same words
       hyphenated in both runs, through h; the trie built only under INITEX, l.26143); what
       post_line_break leaves (just_box, last_badness, adjust_tail, LR_ptr) is the same in both,
       B's lines being the same; e-TeX's \lastlinefit data lives in the freed active nodes; the
       ship-out marks (pdf_mark_char, from pdf_print_char at ship_out, l.15708, and at the end for
       the fonts used, l.20098-20104) are made on the material shipped, the same in both. The
       capacities the spans reset or do not use (the stacks, the buffer, the hash: twin/caps.txt)
       are consumed alike.
     THE OWN-OUTCOME EQUALITY, RESTATED. Where pdfTeX's own run raises no error before it decides, its graded
     outcome (rc, PDF written, first error) is δ_own's dictated graded outcome EXCEPT where that persisting
     state is read: (i) by a CUMULATIVE CAPACITY, an overflow or read_font_info's room error that one run
     reaches and the other does not, in EITHER direction (own4370: pdfTeX's own overflows inside the span;
     ao70: after the return), on the SPLIT PASS, EXCLUDED: no DecisionSplit rests on an outcome whose split
     pass has a CapErr first error (NoCapOut, §1, §10c; version 16, part 2: part 1 read the graded, last
     pass's, first error alone, and review 16's mp/ overflowed on the split pass and failed differently on
     the next two, R16S-1). ON A LATER PASS, NOT EXCLUDED (version 17; review 16, R16K-1 MEDIUM: version 16
     excluded every later pass too, which turned genuine layout KILLs GRAY with no soundness reason [M:
     review 16's lp_own.tex and lp_fire.tex, ~/.cache/lp-ai0c/v17/design/cases.md]): a later pass is pdfTeX's
     own fresh run, a new process that reads only the files the pass before it left, so none of the state
     above reaches it but through what those files carry, which is (ii)'s channels; an overflow there is the
     layout's, or one of (ii)'s manifestations, which rest on (ii)'s LIMIT as their other manifestations do;
     (ii) by a font or string NUMBER, by the transcript read back, by an instance's NAME (the rebinding) or
     by the pool's SILENT BOUNDS, NOT EXCLUDED: version 15's disclosed LIMIT, the transcript added in part 1
     and the names and the pool in part 2 (build.sh's dout LIMIT line; NOTE.md §6), under which a document
     can show a DecisionSplit between OwnOut and δ_own's dictated outcome on ONE layout, a KILL for a reason
     other than layout. VERSION 22 (review 21, R21K-2): through the decision's own trace read back (the pass
     π, l.25447-25453) the same LIMIT also splits TWO LEGAL DECISIONS OF
     ONE LAYOUT [M: ~/.cache/lp-ai0c/v22/coq/tex/pi]; NOTE.md §6 (4). VERSION 23 (review 22, R22K-1, R22K-3):
     version 22 also named "h where no hyphen break is taken", which is no such channel: two decisions that differ in
     h are TWO LAYOUTS WHERE HYPHENATE MAKES A DISCRETIONARY, since L(h) keeps the hyphenated words' discretionaries
     in the packed lines, which a later \unhbox or re-break reads with no transcript [M: review 22's
     ~/.cache/lp-ai0c/review22/killmeaning/tex/hdisc: (P1,false,B) rc 0, (P2,true,B) rc 1 at its re-break, the
     content streams byte-equal] (version 24, review 23's R23K-3: where hyphenate makes none, L(true) is L(false),
     (a), and the two decisions are one layout; no channel that splits such a pair is known [I: by reading]); a
     one-layout pair is any two decisions with equal h and B that differ only between P1 and P2, and between P2 and
     P3 where \lastlinefit does not act ((P1,false,B) against (P2,false,B), and (P1,true,B) against (P2,true,B):
     version 23, fix part, C R23D-5; version 24, R23K-3: versions 22 and 23 said "that differ in π", wider than (a)
     allows: where \lastlinefit acts, P3's background enters the last line's \parfillskip, l.40090-40093 and
     l.40162-40167, so (P2,h,B) and (P3,h,B) are two layouts there, (a)'s lfq). And D2 (a)'s record is one: a
     decision that records p without firing and
     one that does not record it differ in what a record sets (l.28265-28270): least_page_cost, which
     \tracingpages's '#' prints (l.28290), and best_page_break, best_size and best_ins_ptr, which fire_up alone
     reads; so they are one layout where a later record overwrites those three before a fire, and there the
     transcript read back splits two legal decisions of one layout at a page-builder call too [M: review 22's
     verification, ~/.cache/lp-ai0c/review22/verify/kill/tex/recpg: a stand-in, the PDFs byte-identical, the log
     read back rc 0 against rc 1]. D1's other differences are unread: the
     search's demerits (0 in the dictated run, l.25300), its dead globals, and, for π=P2 or P3, the first
     pass pdfTeX's own made and dropped where \pretolerance>=0 and, for π=P3, a P2 iteration run to the end
     (hyphenate leaves an already hyphenated word as it is, l.26246, l.26272-26280). AN ERROR AFTER THE
     DECISION (post_line_break's, the continuation's) IS RAISED BY BOTH, EXCEPT a cumulative capacity's
     ((i)): version 15 said "is raised by both" unconditionally, which ao70 refutes.
     WHERE pdfTeX's SEARCH RAISES AN ERROR BEFORE IT DECIDES (with -halt-on-error the own run then
     halts with no decision), a cumulative capacity's (CapErr's) aside, which no KILL rests on
     (§10c): RESOLUTION, BY PROPERTY (version 16; R15P-1: version 15 constructed one decision, "the
     chain of an active node r at that point", which never passes through a break node the search
     created and never continued, review 15's ce_own): the call's outcomes include, under both
     legalities, the halt of EVERY LEGAL δ WHOSE DICTATED RUN, WITH c's OWN VALUES, HALTS WITH THAT
     ERROR: the same message, and inside a D1 span every error has the call's input context and
     line, the span reading no input (its closure reaches get_next only through error's interaction
     branch [R: twin/G.txt]). For LegalChosen, (e)'s widening is the same property. EXISTENCE, for
     each class of error such a search raises [R/I, argued]: a dictated run raises nothing before
     the error's point p if, up to p in list order (in whichever iteration of its pass loop first
     reaches p), it hyphenates only words, checks only glues and fonts, creates only break nodes and
     evaluates only lines whose edges pdfTeX's search hyphenated, checked, created or evaluated
     before p without error; and it raises the error at p if it repeats there the step that raised
     it. Take π the pass the error is raised in and h that pass's (P1 false, else true), and B:
     - at a word hyphenate makes (\tracinglostchars), at a glue (finite_shrink), or in a line
       EVALUATED from an active node r to cur_p (total_pw's push_node; cal_margin_kern_var's font
       loads, cases.md's hz0_p2): B is r's chain (each of its nodes active from its creation to
       its successor's, so every line the dictated run evaluates before p was evaluated by
       pdfTeX's search), then cur_p where the point is a candidate, then every forced break after
       the point and the final one, legal since no forced break lies between r's break and the
       point (l.25223);
     - at a break node CREATED at cur_p after recording a line from r (break_width's
       check_expand_pars on a post-break text, l.24994-25005; R15A-3, R15CH-3): the same, cur_p in
       B, where the font the failing check compares with was fixed on r's chain or by the main
       list; where it was fixed by a post-break check at a node OFF r's chain, r's chain does not
       hold the fixer, and the next bullet's B does (version 16, part 2; review 16, R16R-1);
     - a check_expand_pars failure at a main-list, pre-break, replace or post-break text's font,
       whose step or limits an earlier POST-BREAK check fixed at a break node D that pdfTeX's
       search created (l.24994-25005) and never continued (R15P-1, ce_own): B is every forced break,
       D, and the final break, legal since D is a legal breakpoint (try_break created a node there)
       and B holds every forced break; WHERE p IS ITSELF A POST-BREAK CHECK, at a discretionary E,
       B also holds E (version 16, part 2; review 16, R16R-1: without it no node is created at E and
       E's post-break text is never checked [M: review 16's ~/.cache/lp-ai0c/v16/dcheck/res/t1/: D's
       post-break text of step 5 and E's of step 10 on an unexpanded main list; pdfTeX's own rc 1 at
       E; a node at E alone rc 0, D forced alone rc 0, D and E forced rc 1 with the same message at
       E]), legal since try_break created a node at E too; a forced discretionary before D whose post-break text fixes
       the step first is in B and in every run of the search alike, so both compare with the same
       values. Before p the dictated run checks the main list's fonts (every run's) and the
       post-break texts at B's nodes (D's and the forced ones, all checked by pdfTeX's search before
       p), each of which agrees in step and limits with what pdfTeX's search compared p's font with
       (it checked them all without error), while p's font differs from them in step, or else in
       limits; so the dictated run fails at p, or at the first of p's font and a fixing font it
       checks, with the same message (the step's, l.20668, where the steps differ, else the
       limits', l.20674 and l.20681, one text) [I]. Its lines from EACH ELEMENT OF B (the start, a
       forced break, D, E) to candidates past where pdfTeX's search deactivated that element are the
       dictated run's alone, but their LEFT edges are that element's (from which pdfTeX's search
       evaluated lines) and their RIGHT edges each candidate's (evaluated from another node), so
       they search no edge and load no instance pdfTeX's search did not, ONE RESIDUAL aside [I]
       (version 16, part 2, review 16's R16R-1: part 1 argued from D's node alone and named left
       edges only): cal_margin_kern_var runs only at a nonzero shortfall (l.25194), and an edge
       character whose \efcode is neither 0 nor 1000 expands to an instance other than its font's
       stretch and shrink fonts (l.20840-20847, which \pdffontexpand made, l.17618-17621); where
       every line pdfTeX's search evaluated with that character at its LEFT OR RIGHT edge had a zero
       shortfall and the font has no autoexpand (a TFM per instance, l.17541), the dictated run may
       load that instance first and halt earlier at read_font_info's error, and there pdfTeX's own
       halt may be no dout outcome, NOT EXCLUDED (what is left, NOTE.md §6). [M: review 15's ce_own.tex, ce_nonode.tex, re-run in
       ~/.cache/lp-ai0c/v16/design/repro/results.txt: ce_own rc 1, "using fonts with different
       step of expansion"; ce_forced, the same with \hyphenpenalty=-10000, so that pdfTeX's own
       breaks at D, the halt with the same message, a run whose B holds D; ce_nonode, no node at D,
       rc 0.] For π=P3 the dictated run reaches p first in its P2 iteration, whose evaluations up to
       p depend on the positions alone (shortfall and total_pw read no stretch, l.25179-25198), and
       halts there with the same error.
     So PDFTEX'S OWN OUTCOME IS AN OUTCOME AT BOTH LEGALITIES (version 15 said so unconditionally,
     "the numbering LIMIT aside"), EXCEPT where it or δ_own's dictated outcome differs through a
     cumulative capacity (excluded from every split, §10c), through a font or string number, the
     transcript read back, an instance's name or the pool's silent bounds (the LIMIT), or in the
     residual above: δ_own's where its run raises no
     error before deciding, and through the resolution where its search raises one, recovered from
     or not. The decision the recovering hypothetical run names AFTER such an error is in ChosenDec
     too, and its outcome can be another halt [M: review 15's f1_own.tex, re-run in
     ~/.cache/lp-ai0c/v15/coq/dcheck/tex/results.txt: pdfTeX's own halts in P1 at finite_shrink's
     error; recovering, the run with its own values decides (P2, true, B), whose dictated run,
     simulated by f1_p2.tex, halts first at hyphenate's \tracinglostchars error]: a cause-strength
     split between two decisions pdfTeX's code reaches, with -halt-on-error and without (R15CH-4;
     with \pretolerance listed, P' = -1 names that decision anyway). A DecisionSplit resting on
     pdfTeX's own halt compares two outcomes of the same dout.
     (g) CAPACITIES (version 9, review 8, R8F-5; applied to font expansion since version 13;
     version 15: review 14, R14K-5, and review 15, R15CH-5; version 16: review 15, R15K-1, the KILL
     side checked in Coq). A DRet return is coherent and
     well-formed; and NO dout OUTCOME, AND NO RUN FROM A dout RETURN, EXCEEDS AI-5's PROVED BOUND
     on main memory, nor font_max and font_mem_size (auto_expand_font's tests, l.17418-17419,
     l.17445-17446, and, for an instance of a font expanded WITHOUT autoexpand, which
     load_expand_font reads as a TFM, l.17541, read_font_info's room check, l.13215-13216, whose
     error, l.13236, halts under -halt-on-error), or the string pool (expand_font_name's
     make_string, l.17408, whose overflows are make_string's "number of strings", l.1333, and
     str_room's "pool size", l.1322), where pdfTeX's own outcome of the call, and the run from it,
     does not. AI-5 is the capacities milestone of AI-scoping.md
     (b3828c3b, §3.5 item 4 and §8.3's row AI-5): its fragmentation lemma bounds lo_mem_max by a
     function of var_used's peak and the finitely many node sizes, and a document past the proved
     bound is outside the tier, never READY [R]. Nothing there puts that bound BELOW the capacity
     with a margin [I: a proved bound is compared with the limit itself, §3.5 item 2's side
     condition v0 + peak <= limit]: so such capacity splits, an overflow DHalt under one decision
     where pdfTeX's own does not overflow, are trusted OUT of the PASS side by this definition
     (build.sh's LIMIT line; NOTE.md §6). THE KILL SIDE IS CHECKED IN COQ since version 16, in both
     directions: DecisionSplit and DecisionSplitV refuse any pair of outcomes either of whose SPLIT
     PASSES has a first error that is a cumulative capacity's (NoCapOut, CapErr, §1; §10c; version
     16's part 2 read every pass of the graded continuation, review 16's R16S-1; the split pass
     alone since version 17, review 16's R16K-1, and this sentence since its part 2, review 17's
     R17SP-3), the converse of this clause (pdfTeX's own outcome overflowing where a decision's
     does not, review 15's own4370 and ao70) included, so no KILL rests on a capacity's overflow ON
     THE SPLIT PASS in either direction and such a document is GRAY (Sentinels.v §O); a later
     pass's overflow is the layout's or a LIMIT channel's ((f)(i); §O (e), §O (f)). Applied to font
     expansion, the precedent has a
     bound no decision moves [R: pdftex.web]: fix_expand_value clamps a ratio to the font's
     stretch and shrink limits, in multiples of its step (l.17548-17576), and get_expand_font
     makes an instance only for a ratio not yet loaded (l.17578-17595), so an expandable font f
     has at most stretch_f/step_f + shrink_f/step_f instances, each with nw+ni+nk words of font
     memory under autoexpand (l.17442-17446), or its TFM's lf words without it (l.13213-13216),
     and one name string (l.17399-17408). Where that bound, summed over
     the document's expandable fonts and added to what the run has used, fits font_max,
     font_mem_size and the pool (the limit itself, as for main memory), NO legal decision
     overflows them; past it the document is outside the tier, never READY: a check for AI-5 to
     add, not made here [I]. EVERY OTHER CAPACITY HALT IS AN ORDINARY DHalt OUTCOME, counted as
     layout, never trusted out: push_node's hlist_stack (max_hlist_stack=512, l.3796; the error at
     l.24573-24574), the one fixed-size internal stack the spans reach on the protocol's path, from
     total_pw in try_break and from post_line_break's protrusion (review 14's hz0/hz1 is such a
     split [M: cases.md]); and pdf_mem (pdf_get_mem's overflow at sup_pdf_mem_size, l.15326-15327,
     through init_font_base, l.17268, which copy_expand_params calls for a BASE font's lp, rp and ef
     arrays at its FIRST expanded instance, l.17469-17474, the later instances sharing them,
     l.17479-17480), growable but capped: a PASS must cover its halts, but being cumulative (the
     search's instances consume it, (f)) it is CapErr's, so no KILL rests on one on the split pass
     (a later pass's is the layout's or a LIMIT channel's, (f)(i)). The other capacities
     twin/errs.txt lists in the spans'
     closures are off the protocol's path: trie_size (first_fit's overflow, l.27287, through
     init_trie, run only under INITEX while the patterns are not packed, l.26143) and the input
     stack and buffer (begin_file_reading's overflows, l.8320-8324; term_input's fatal_error,
     l.1849; input_ln's buffer overflow, l.1176), reached only from error's interaction branch
     (l.2030), which nonstopmode never takes [R]; hyphenate's
     arrays are bounded by its own code (hn<=63, l.26236, l.26263) [R]. An outcome's values are
     values pdfTeX computes on real material, so an outcome overflows an int32 sum only where some
     pdfTeX_L layout of the same material does (R10F-5; NOTE.md §6); a dictated run Stuck by such a
     sum has no outcome ((b)'s exception).
     (h) THE TEST TABLE: twin/tests.txt, one line per choosing test of (b), "D<k> l.<n> <the
     exact text of pdftex.web line n> | <what δ dictates>", the tests left to pdfTeX's own code
     marked "own:" with why. build.sh checks in every copy its header (pdftex.web's pinned
     sha256 and the counts) and the SEQUENCE of its lines' keys, (D<k>, l.<n>, dictated or own),
     pinned in build.sh, so a test deleted, added, swapped, relabelled or given another line or
     kind fails there (review 15, R15A-5), and each line's text against pdftex.web byte for byte
     where pdftex.web with that sha256 is found; elsewhere its last line names tests.txt. What
     each line dictates is prose, which nothing checks.
     WHAT TWO RETURNS OF ONE CALL DIFFER IN, including (not a definition; review 13, R13P-3):
     D1: everything line_break's span makes, post_line_break's hpack and append_to_vlist
     INCLUDED, since they are inside D1's span: the lines appended (their boxes, glue set,
     expansion and protrusion: do_subst_font l.20808, char_pw l.20862, new_margin_kern
     l.20894), the interline glue and prev_depth (append_to_vlist, prev_depth:=depth(b),
     l.21439), the vertical list's tail, the migrated adjust and pre-adjust material
     (l.26015-26020), prev_graf, the box warnings and last_badness, the last line's \parfillskip
     under \lastlinefit, and font expansion's new instances and their strings (hpack's
     do_subst_font, get_expand_font, auto_expand_font, l.17411-17450, and those try_break's
     evaluation of the run's candidate lines loads, l.25197-25198); D2: which material is on
     the current page and which is back on the contributions, best_page_break, least_page_cost,
     best_size, the page insertions' split nodes and insert_penalties; D3: the split box's
     material, the remainder and split_first_mark, split_bot_mark. EVERY VALUE DOWNSTREAM OF A
     RETURN IS COMPUTED BY PDFTEX'S CODE IN THAT OUTCOME'S OWN RUN: vpackage (l.21274), vsplit's
     vpack and vpackage after D3's return (l.27747, l.27749), mlist_to_hlist (l.22398),
     app_display (l.38380), fin_align (l.23880), fire_up (l.28410), the output routine's run (from
     output_active:=true, l.28633, to "Resume the page builder", l.28645-28650) and ship_out
     (l.19817), hpack and append_to_vlist outside D1's span, and every copy the document makes of
     a layout value (\count1=\prevgraf, an \edef of \the\pagetotal, \settoheight of a \parbox),
     every \catcode an output routine assigns by page, every later font number or string number.
     So a box packed `to 10pt` is 10pt wide on the same material (R10F-2), and page totals, marks,
     \prevgraf, \topskip glue and the display parameters are what pdfTeX computes on that layout,
     never free values (R10F-1, R10F-5, R10F-6). Later decisions of an outcome's run have outcomes
     of their own: pdfTeX_L jumps at every call (LStep, §10b).
     G (twin/G.txt, from twin/gscan.py) is EVIDENCE, not a definition: what the D1 and D3 spans'
     code may assign, which doutD's kept items (KeepsCall, §10b) are checked against (NOTE.md
     §5).
     What Coq sees of dout is doutD (§10b): the call is a call, a return is a return of the
     same kind, and the return keeps what no span writes (KeepsCall). twin and twinD are
     DEFINITIONS from outcomes (§10b): two returns of one call, pdfTeX's own or a dout one. No
     Coq field says that pdfTeX's own outcome is a dout outcome ((f) says it): pdfTeX_L's runs
     include pdfTeX's own through R's step (LStep, §10b), and the outcomes a DecisionSplit
     compares are pdfTeX's own (OwnOut, from R) or a doutD one. TRUSTED, like [scan]'s flag,
     dcall and dret: AI-7 defines it against the program text; nothing here checks the prose
     (NOTE.md §5), and build.sh checks tests.txt's texts, not what they dictate. How LARGE it is,
     is the owner's decision, on one axis (NOTE.md §6): which decisions are legal (Legality:
     LegalAll, or LegalChosen with its parameter list). Too small (only pdfTeX's own outcome
     where layout could decide otherwise) brings back a PASS where layout matters; too large (an
     outcome no legal decision of the call produces) lets a KILL fire for a reason other than
     layout. A deferred \openout's file name, which decides rc at ship_out without any layout [M:
     review 9's constructed w1.tex and w2.tex, which differ only in that name, end rc 0 and rc 1,
     ~/.cache/lp-ai0c/review9/fresh/tex/], is no decision's, so no two outcomes differ in it;
     neither does a `to` width, which hpack copies from the input (l.21135-21136). The toys'
     outcomes are instances of the abstract relation for their own step*, not pdfTeX's. It is on
     Resumable, not on Layout, because it relates CONFIGURATIONS, which may hold control state
     outside the PS store (AI-7's KILL (c)), and [conf] exists only here; the Layout reads PS
     states. *)
  dout : Legality -> conf -> DOut conf -> Prop;
  (* THE CALLS AT WHICH A LEGAL LAYOUT HAS NO OUTCOME WHILE IT IS NOT ABSURD (version 17; review 16,
     R16P-1 MEDIUM; brief §2). dstuck lg c holds iff c is a decision call (dcall c = Some k) and SOME
     decision δ legal at c under lg (dout (a), (d), (e)) has a dictated run from c (dout (b)) that is
     Stuck in R before the span's return and before any halt (h2/coq: an int32 sum, difference or
     product out of range, a division by zero, or any other step R does not take), WHILE THE LAYOUT
     δ NAMES AT c IS NOT ABSURD: no line, box, page or insertion box that δ makes at c (for D1 each
     line of B, from its \leftskip to its \rightskip; for D2 (a) the current page; for D2 (b) the
     current page with all its insertions' NATURAL heights (not count-scaled) counted in its
     height, and box n, with what δ puts in them; for D3 and D2 (b)'s split the part split off at
     q) has a natural size (its width, or its height plus depth), a stretch or a shrink total,
     or such a sum over an initial part of its list in list order, whose absolute value is 2^31 sp
     or more. THE RULE (brief §0): a layout dropped for its OWN absurdity keeps dout (b)'s "no
     outcome", since no pdfTeX run packs such material and no verdict of one can depend on it [I];
     a layout dropped for anything else (an intermediate computation on realistic material: a
     count-scaled room, a negative \splitmaxdepth's per-node term, an expansion ratio on a line
     with almost no font stretch, a parameter sum) makes the call dstuck, and LTwinsHalt (§10c)
     refuses every reached dstuck call, on every pass of every pdfTeX_L protocol run and on pdfTeX_L's
     dictated paths too (version 18), so NO PASS lists the document (Proofs.v, no_pass_of_dstuck)
     and it is GRAY unless a KILL rests on the outcomes that exist. Such a KILL is sound: a
     DecisionSplit is two pdfTeX_L protocol runs that END, with different outcomes (Proofs.v,
     split_runs), and a third legal layout that has no outcome changes neither run [R]. The
     definition is semantic, so a Stuck site the inventory below misses is still covered.
     EVIDENCE, not a definition [R: every int32 operation of the D1-D3 dictated paths that pdfTeX's
     own run of the same call need not make, from the spans' routines expanded module by module,
     ~/.cache/lp-ai0c/v17/design/stuck/inventory.md, each classed (i), a material total of the
     dictated layout, which leaves the range only where the layout is absurd (for parameters in
     their realistic ranges), or (ii), an intermediate computation on realistic material, with its
     realistic bound]. Its class (ii), each making its call dstuck where it overflows:
     - D2 (b)'s split, w:=x_over_n(w,count(n))*1000 (l.28368), before vert_break, where pdfTeX's own
       run takes the insertion whole (l.28317) and never computes it: Stuck iff 1<=count(n) and
       |w|>=2147484 sp·count(n), the room page_goal-page_total-page_depth (l.28367) being 32.768pt
       per unit of count(n): on a page with 690pt of room, count(n)<=21 [M:
       ~/.cache/lp-ai0c/v17/design/tex/csb/: \tracingpages prints "split252 to -32678.86804" at
       \count=21, C wrapping, and "to 10.0" at \count=22; review 16's tex/cs/, re-run in
       ~/.cache/lp-ai0c/v17/design/tex/cs/: cs_whole rc 0 whole, cs_split "to -30896.0" at \count=1];
       and vert_break's h-cur_height and cur_height-h (l.27678-27680) on a w so scaled near -2^31
       (an overfull room of about 32.768pt·count(n));
     - D2 (b)'s split, x_over_n(best_height_plus_depth,1000)*count(n) (l.28375) for |count(n)|>1000,
       Stuck iff floor(best_height_plus_depth/1000)·count(n)>=2^31 (count(n)>=46812 for 700pt), and
       page_goal-best_height_plus_depth (l.28376) and D2 (b)'s whole page_goal-h (l.28318) once
       count-scaled heights above 1000 have lowered page_goal past -2^31;
     - vert_break's cur_height:=cur_height+prev_dp-d (l.27634) with d<0 (a negative \splitmaxdepth,
       or an insertion's depth(p)), which adds |d| at every node where prev_dp>d, past pdfTeX's own
       stop: Stuck once |d| times the nodes scanned, plus the material, passes 2^31 sp;
     - post_line_break's hpack(q,cur_width,cal_expand_ratio) (l.26040-26041, under
       \pdfadjustspacing>0) on a line of B: divide_scaled(x,font_stretch,3) and
       divide_scaled(x,font_shrink,3) (l.21153, l.21216) multiply the quotient by 10 three times
       (l.15844-15846) and rounds (l.15848-15851), Stuck iff round(1000·|x|/m)>=2^31 for m the
       font_stretch (or font_shrink), about |x|/m>=2147483.65 (version 17, part 2: review 17's
       R17S-3 (b); part 1 said "iff |x|/m>=2147484", inexact at the boundary), a line whose
       expandable characters stretch by at most about 10 sp on a 345pt excess;
     - parameter sums the dictated layout makes and pdfTeX's own need not, Stuck only with
       parameter values no document uses: the line numbers prev_graf+1 plus B's length (l.25068,
       l.25803) past 2^31 (a \prevgraf within B's length of 2^31), post_line_break's interline
       penalty sums (l.26054-26079), background[2]+\emergencystretch for a P3 pdfTeX's own does not
       run (l.25484), insert_penalties' penalty(q) (l.28378-28379) for a dictated q.
     Its class (i), keeping "no outcome": D1's width, stretch and shrink sums from an element of B to a
     candidate up to its successor (act_width, disc_width, cur_active_width, break_width and the
     delta nodes; l.25540-25609, l.25636-25687, l.24757-24760, l.24859-25048, l.25379-25406),
     shortfall and its adjustments (l.25179, l.25193, l.25199-25213, l.25269-25270), \lastlinefit's
     width(q)+active_short-active_glue (l.40166), hpack's sums and excess on B's lines (l.21050-21123,
     l.21136, l.21244-21257) and append_to_vlist's (l.21432); D2 (b)'s whole height(r)+height(p) and,
     at |count(n)|<=1000, page_goal-h (l.28318); its split's dimen(n)-height(r) (l.28370),
     height(r)+best_height_plus_depth (l.28372), and at |count(n)|<=1000 l.28375-28376; vert_break's
     height sums to q (l.27641, l.27669, l.27689-27691, l.27709, l.36034). Neither class: what
     pdfTeX's own run of the call computes from the same operands (background, l.24482-24486; the
     line widths, l.25128-25144; delta and h, l.28313-28316, and l.28317's test; w's subtraction,
     l.28367, whose terms l.28313 subtracts first; D2 (a)'s champion test, l.28255-28298, its
     operands c's alone), and what is bounded by construction (hyphenation's and the trie's indices,
     counters, single characters' protrusion and expansion amounts, badness, l.2482-2493, and the
     demerits, which a dictated run never computes, l.25227 and l.25284 dictated, d:=0 at l.25300). A PARAGRAPH WHOSE
     TOTAL NATURAL WIDTH PASSES 32768pt: its one-line layout (B the final break alone) is Stuck at D1's class (i)
     sums, its one line past 2^31 sp, so it is absurd and not dstuck; every other D1 Stuck site needs
     \pdfadjustspacing>0 with an almost unstretchable line, or an absurd parameter [R]. THIS FIELD STOPS AT THE SPAN
     (VERSION 24, PART 2, review 23's R23VP-1, R23P-1: versions 17 to 23 classed such a paragraph here by where it
     lies, and classed boxes by name; withdrawn). What the paragraph's other legal layouts' lines sum to after the
     call's return, in a box (vpackage, l.21317, no test) or on the current page (build_page, l.28220 and l.28251,
     the too-full fire tested only at a legal breakpoint, l.28254: version 23, review 22's R22P-1), is the
     continuation's: past 2^31 sp R is Stuck there, no PASS at each legality that admits the layout, GRAY unless a KILL
     rests on other outcomes (the document's grade at a legality: §8's (4)),
     and from 2^30 sp pdfTeX halts wherever macro code reads the value through scan_dimen with no coefficient
     (l.10425), a KILL where R is not Stuck before the halt (dout (b)'s last sentence; §8's class limits, which hold the engine statements, the reason why
     no environment is classed by name, and the measured instances, ~/.cache/lp-ai0c/v24/coq/instances.tsv). The
     measured files are rows of that table [M]: 4000 words as one paragraph in the main vertical list with a legal
     page breakpoint after each line (rows mvl_4000_own, mvl_4000_hs, mvl_4000_rs: rc 0; 286 lines under its own
     layout, 4000 at hs and at rs); the same words in one \hbox (row hb_4000_own: wd -32071.87793pt, C wrapping); 3000
     words in a \vbox (rows pv_3000_own and pv_3000_all: 2574.94444pt under pdfTeX's own layout and -29541.05556pt, C
     wrapping, under every breakpoint); 4000 words under \interlinepenalty=10000 (rows nobp_4000_own and nobp_4000_hs:
     286 lines and \pagetotal 3430pt under its own layout, 4000 lines and \pagetotal -17538pt at \hsize=0pt alone, C
     wrapping, on one page). THE SUM SITES (version 24: derived, not listed by hand; review 23's R23P-4; the fix part,
     R24D-2): in every procedure that main_control, final_cleanup or close_files_and_terminate can enter
     (sumderive/derive.py parses 600 procedures and functions, 571 of them entered, and fails its own self-test if a
     token of the program lies outside a parsed body), every assignment that adds, subtracts or multiplies outside
     array subscripts, or calls mult_and_add, nx_plus_y, x_over_n, xn_over_d or their callers, and every test or call
     argument that does so and holds an operand declared scaled or integer storage the derivation finds to carry a
     size (sumderive/intsizes.tsv: 36 storages, by a stated closure; 1335 tests and arguments with neither are counted
     and not classed), classed by sumderive/classify.py [M: 2565 entries on 2257 lines; 873 in the table's rows, on
     752 lines; 1692 "not a size", each with its reason; 0 unclassified], in 32 rows, each with what pdfTeX tests
     there and the step that
     makes R Stuck there (h2/coq Values.v's arith, an int32 OAdd out of range AStuck StOverflow, through Interp.v's
     EBin and SAsg), computed on toy states for the translated statements of l.28220, l.28251, l.28227-28228, l.21317
     and l.21050 (~/.cache/lp-ai0c/v24/coq/toy/SumSites.v) and for xn_over_d's body
     (~/.cache/lp-ai0c/v24/coq/toy/XnProbe.v): ~/.cache/lp-ai0c/v24/coq/sumsites.tsv. TRUSTED, like dout:
     AI-7 defines it against the program text; Coq sees only that
     the PASS refuses it (LTwinsHalt) and that LegalChosen's dstuck calls are LegalAll's (ChosenSub).
     The toys' dstuck is their own (VERSION 21, PART 2: the list restated, review 20's R20P-3): every toy
     but those named here has none (fun _ _ => False). THE CALL FAMILY'S, ct_dstuck (Sentinels.v §L),
     marks the call of a document whose text holds the byte 83, the sentinel of §Q, and (version 18) the
     call of one whose text holds the byte 76 on a pass whose files are not empty, §R (a)'s; §R (f)'s Rgk k
     and §R (g)'s Rrp have ct_dstuck as theirs (version 20). Rj's marks its second call, reached only
     through a doutD jump, §R (b)'s; (version 19) Rjl's its second call on a pass whose files are not
     empty, §R (c)'s, and R2j's its third call, reached only after two jumps, §R (d)'s. THREE TOYS' dstuck
     READS THE LEGALITY: R2jla's, its third call on a pass whose files are not empty at LegalAll only, §R
     (e)'s (version 19, part 3); §R (h)'s Rjk k, its second call on a pass whose files are not empty at
     LegalAll only (version 20, fix part); and (version 21, part 2) §R (i)'s Rjm kj ks, Rjk's with its
     first call of the kind kj. §R (j)'s Rjp k (version 21, part 2) marks its FIRST call on a pass whose
     files are not empty, at every legality. *)
  dstuck : Legality -> conf -> Prop }.

Section Runs.
Variable R : Resumable.

(* c' is reached from c in zero or more steps. *)
Inductive Reach : conf R -> conf R -> Prop :=
| reach_refl : forall c, Reach c c
| reach_step : forall c c1 c', step R c = SNext c1 -> Reach c1 c' -> Reach c c'.

(* c' is the first configuration after c (at least one step) where P holds; Q holds at c
   and at every configuration strictly between. *)
Inductive Until (P Q : conf R -> Prop) : conf R -> conf R -> Prop :=
| until_one : forall c c1, Q c -> step R c = SNext c1 -> P c1 -> Until P Q c c1
| until_more : forall c c1 c', Q c -> step R c = SNext c1 -> ~ P c1 ->
    Until P Q c1 c' -> Until P Q c c'.

(* c' is the n-th configuration after c (from 0) where P holds; Q holds at every
   configuration STRICTLY between c and c' (not at c: a segment may start where its own
   end condition holds, e.g. at the page builder's entry; review 3, PORT-L1). *)
Inductive NthAfter (P Q : conf R -> Prop) : nat -> conf R -> conf R -> Prop :=
| nth_here : forall c c1, step R c = SNext c1 -> P c1 -> NthAfter P Q 0 c c1
| nth_skip : forall n c c1 c', step R c = SNext c1 -> ~ P c1 -> Q c1 ->
    NthAfter P Q n c1 c' -> NthAfter P Q n c c'
| nth_count : forall n c c1 c', step R c = SNext c1 -> P c1 -> Q c1 ->
    NthAfter P Q n c1 c' -> NthAfter P Q (S n) c c'.

Inductive HaltsBefore (P Q : conf R -> Prop) : conf R -> Z -> state -> Prop :=
| hb_now : forall c code st, Q c -> step R c = SHalted code st -> HaltsBefore P Q c code st
| hb_more : forall c c1 code st, Q c -> step R c = SNext c1 -> ~ P c1 ->
    HaltsBefore P Q c1 code st -> HaltsBefore P Q c code st.

Inductive StuckFrom : conf R -> stuck -> state -> Prop :=
| sf_now : forall c s st, step R c = SStuck s st -> StuckFrom c s st
| sf_more : forall c c1 s st, step R c = SNext c1 -> StuckFrom c1 s st -> StuckFrom c s st.

End Runs.

(* AI-7's step* agrees with the engine at the start and on the outcome. It says nothing
   about the configurations in between: that they are pdfTeX's program points is AI-7's
   construction and is trusted for the side claims' meaning (review 3, M4; NOTE.md §5). *)
Definition ai7_agrees_stmt (E : Engine) (R : Resumable) : Prop :=
  forall x,
    store R (start R x) = e_init E x /\
    (forall code st,
       (exists fuel, job E fuel x = EHalt code st) <->
       HaltsBefore R (fun _ => False) (fun _ => True) (start R x) code st) /\
    (forall s st,
       (exists fuel, job E fuel x = EStk s st /\ stuck_is_fuel s = false) <->
       StuckFrom R (start R x) s st).

(* ======================================================================== §4 boundaries *)

Section Boundaries.
Variables (L : Layout) (R : Resumable).

(* Bnd(s, p, τ) of §2.1: at a dispatch point, the main file's level at (line, col) over
   the terminal level, with backed-up token lists τ on top (F4: position is (line, col);
   input_ln strips trailing spaces and next_line's file branch appends \endlinechar,
   pdftex.web l.8862-8863). *)
Definition Bnd (c : conf R) (main line col scan : Z) (tau : list (Z * list Z))
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  l_stack L (store R c) =
    Some (map (fun lv => LvToks tt_backed_up (fst lv) (snd lv)) tau
          ++ [LvFile main line col scan; LvTerminal]).

(* BndTok(s, ℓ, k) of §2.1: at a dispatch point, the top of the input stack is a
   token-list level of type [ty] with [rest] unread, over [depth] levels. This is where a
   kernel is meant to cut inside a hole; nothing requires it (AtBoundary also admits
   every stack and page-builder event). *)
Definition BndTok (c : conf R) (ty startp : Z) (rest : list Z) (depth : nat)
    (pend : option (Z * Z * Z)) : Prop :=
  dispatch R c = Some pend /\
  exists below, l_stack L (store R c) = Some (LvToks ty startp rest :: below) /\
                List.length below = depth.

(* Version 13 (review 12, R12C-1 = R12W-1; brief §2): c is a DECISION RETURN, the return of a
   span of D1, D2 or D3 (Resumable's dret, §3). Every one a pass reaches is where every kernel
   run's fold stops (SegEnd, §9; Proofs.v, dec_trace), and the one place twins are (twinD,
   §10b). *)
Definition DecRet (c : conf R) : Prop := exists k, dret R c = Some k.

(* Version 14 (review 13, R13P-1; brief §2): c is a DECISION CALL, the call of a span of D1, D2
   or D3 (Resumable's dcall, §3): where pdfTeX_L's jump starts (LStep, §10b), where every kernel
   run's fold stops (SegEnd, §9; Proofs.v, call_trace) and where a treatment's case must cover
   every outcome (CallsCovered, §10c). *)
Definition DecCall (c : conf R) : Prop := exists k, dcall R c = Some k.

(* Version 13: a decision return is a boundary, as the page builder's events and the stack's
   are; version 14: so is a decision call (the last disjunct). *)
Definition AtBoundary (c : conf R) : Prop :=
  (exists m l co s t p, Bnd c m l co s t p) \/ (exists ty sp r d p, BndTok c ty sp r d p) \/
  (exists e, lev R c = Some e) \/ (exists b, pb R c = Some b) \/ DecRet c \/ DecCall c.

Definition hist_ok (c : conf R) : Prop :=
  exists h, l_history L (store R c) = Some h /\ h <= warning_issued.

(* The page builder is entered: from here to its return is a segment of its own
   (build_page and fire_up; review 2, F-3). *)
Definition PageStart (c : conf R) : Prop := pb R c = Some true.
Definition PageEnd (c : conf R) : Prop := pb R c = Some false.

(* The level at depth d is popped. With the stack's height coherent (§9), the first such
   pop after a push at depth d is that level's own pop, whatever [lev] calls the level;
   one step may hide a matched pop and push (review 3, F3), which only lengthens what a
   hole spans. *)
Definition HoleEnd (d : nat) (c : conf R) : Prop :=
  exists lv, lev R c = Some (EvPop lv d).

(* The stack events of the step from c to c1 agree with the stack's HEIGHT: a push at
   depth d goes from d levels to d+1, a pop at depth d from d+1 to d, and a step with no
   event keeps the height. lev_coherent_stmt (§9) asks it on every step of a job;
   ObsAdmissible (§10c; version 12's ObsAdmissible12, §10b) on every step from part (3)'s invariant
   (review 6, A6-1). *)
Definition HeightStep (c c1 : conf R) : Prop :=
  exists lvs lvs1, l_stack L (store R c) = Some lvs /\ l_stack L (store R c1) = Some lvs1 /\
  match lev R c1 with
  | Some (EvPush _ d) => List.length lvs = d /\ List.length lvs1 = S d
  | Some (EvPop _ d) => List.length lvs = S d /\ List.length lvs1 = d
  | None => List.length lvs1 = List.length lvs
  end.

End Boundaries.

(* ======================================================================== §5 tokens, Copy *)

(* The tokenization-time environment of §2.1: what get_next reads besides the bytes.
   §2.1 also lists the scanner's state; the state that shapes an argument's first token
   is the one at the scan's START, which no event marks, so it is not stated (review 3,
   F7). *)
Record TokEnv : Type := mkTokEnv {
  te_cat : list Z;                    (* \catcode of bytes 0..255 *)
  te_endlinechar : Z }.

(* An argument as the kernel cut it: its tokens, the environment the kernel derived them
   under, and where the engine scans it: [Some n], the n-th argument scan (from 0) after
   the segment's start; [None], scanned before this segment began (by a command whose
   execution a page-builder segment or a hole's pop interrupted; review 3, F2). A hole
   ties to its argument by these tokens (§9), not by the scan. So which scan [Some n]
   names, among scans of equal tokens, is the kernel's choice, as a hole's j is among
   pushes (review 5, R5M-4). *)
Record Arg : Type := mkArg { arg_toks : list ktok; arg_env : TokEnv; arg_scan : option nat }.

(* Copy(Arg i, C_i) of §2.2, as a template. A copy made through \protected@write holds
   the \edef-expansion of the argument, with protected and unexpandable tokens kept (for
   \label, \thepage stays a token); a [CArgCopy] piece is valid only where guards make
   the argument's expansion equal its tokens (F17). *)
Inductive CTok : Type := CLit (t : ktok) | CArgCopy (a : Arg).
Definition CopyVal : Type := list CTok.

Fixpoint flatten (cv : CopyVal) : list ktok :=
  match cv with
  | [] => []
  | CLit t :: cv' => t :: flatten cv'
  | CArgCopy a :: cv' => arg_toks a ++ flatten cv'
  end.

(* ======================================================================== §6 read sets *)

(* The observation set of §4.1 (the scoping's M3): every cell read through cell_at, plus
   hp, fp, fsp, every block size consulted, and every field of the I/O record consulted. *)
Inductive iofield : Type :=
| FOut | FStdin | FArgv | FCharSigned | FFiles | FNextHandle | FFs | FEnv | FKpse
| FKpsefind | FIn | FGz | FClock | FCstate.

Inductive obsloc : Type :=
| OCell (b o : Z) | OHp | OFp | OFsp | OBsize (b : Z) | OIo (f : iofield).

Definition io_agree (f : iofield) (x y : io) : Prop :=
  match f with
  | FOut => io_out x = io_out y
  | FStdin => io_stdin x = io_stdin y
  | FArgv => io_argv x = io_argv y
  | FCharSigned => io_char_signed x = io_char_signed y
  | FFiles => io_files x = io_files y
  | FNextHandle => io_next_handle x = io_next_handle y
  | FFs => io_fs x = io_fs y
  | FEnv => io_env x = io_env y
  | FKpse => io_kpse x = io_kpse y
  | FKpsefind => io_kpsefind x = io_kpsefind y
  | FIn => io_in x = io_in y
  | FGz => io_gz x = io_gz y
  | FClock => io_clock x = io_clock y
  | FCstate => io_cstate x = io_cstate y
  end.

(* Two states agree at a location: the meaning of a read-set location. *)
Definition obs_agree (l : obsloc) (s1 s2 : state) : Prop :=
  match l with
  | OCell b o => cell_at s1 b o = cell_at s2 b o
  | OHp => hp s1 = hp s2
  | OFp => fp s1 = fp s2
  | OFsp => fsp s1 = fsp s2
  | OBsize b => bsize (hget s1 b) = bsize (hget s2 b)
  | OIo f => io_agree f (st_io s1) (st_io s2)
  end.

Record Key (SK AV : Type) : Type := mkKey { key_kind : SK; key_reads : list (obsloc * AV) }.
Arguments mkKey {SK AV}.
Arguments key_kind {SK AV}.
Arguments key_reads {SK AV}.

(* ======================================================================== §7 summaries *)

Definition Delta : Type := list (Z * (Z * Z)).   (* capacity global, (peak, end) increment *)

(* R of §2.2, RELATIVE to the use-site state (review 1, H4):
   - [Post w d]: the segment runs to its end; the state there is the use-site state with
     the abstract write set w applied; d gives the capacity increments FROM the use-site
     state, so they may grow with the arguments' sizes (§2.2: "affine in the argument's
     size"; review 3, F10);
   - [Ends rc pdf err w]: the job halts inside the segment with exactly (rc, pdf, err), and
     the pass's abstract files are the use-site state's with w applied (earlier
     \immediate\writes kept, F8);
   - [EndsRc rc0 w] (version 12; review 11, R11F-1): the job halts inside the segment, its
     rc is 0 iff rc0, and the files are as for Ends; NOTHING is said of rc's value, the PDF
     or the first error. That is all the protocol reads of a pass it does not grade: the
     oracle's loop reads such a pass's rc only as 0 or not, to confirm or to retry, and
     hands on the files it leaves (LoopRel's lr_retry and lr_confirm, §1); it grades only the
     confirming pass, and the last pass when it fails, and with max_passes = 3 never the
     first. A pass the loop grades must end in Ends: retry (§8) makes the job Outside
     (WUngraded) where it would grade an EndsRc pass. Version 11 had Ends only, so a kernel
     had to state every pass's exact (rc, pdf, err): on review 11's lo0, whose first pass's
     error moves with the line breaks while its verdict and cause do not, no treatment
     could decide it;
   - [EndsAlt alts] (version 13; review 12, R12K-1): the job halts inside the segment, and
     its outcome is ONE OF a finite set of alternatives, each an exact end (AExact rc pdf
     err w, what Ends states) or an rc-bit end (ARc rc0 w, what EndsRc states), each with
     its own abstract files. Version 12's class made a kernel fix, of every pass of the
     loop, whether its rc is 0; on review 12's Rc.v (Sentinels.v §H (c)) and its
     constructed rg0/rg1 that bit moves with layout while both continuations reach the same
     (verdict, cause), and every treatment was Outside. With alternatives the kernel states,
     per alternative, only what LoopRel consumes from that pass in its role (§8's retry:
     the rc bit and the files at a pass it may retry or confirm from; the exact triple where
     it grades), and retry decides (v, e) only where EVERY alternative's continuation
     decides the same (v, e) (Proofs.v, over_alts_iff, loop_dec_S). Ends and EndsRc are the
     one-alternative cases (Proofs.v, sound_one_alt, res_one_alt, loop_one_alt), so every
     version 12 kernel and toy keeps its meaning, and mutants/'s mutants of the exact end's
     branch are refused by the same table rows. A set with no alternative is never sound where the
     run halts (its SoundRes is an empty disjunction) and retry makes it Outside. Version 13's
     class asked every alternative to halt before the SAME segment end (review 13, R13K-1),
     which Branches lifts;
   - [Branches b bs] (version 14; review 13, R13K-1; brief §1): the segment's run is ONE OF
     the branches b :: bs, a NONEMPTY finite list (nonempty by construction), each a
     continuation (BPost w d, what Post states) or an end alternative (BEnd al, what one
     alternative of EndsAlt states), each with its own write set (Branch, below). Version
     13's EndsAlt made every alternative halt before the same segment end and its fold
     carried ONE abstract state, so two legal layouts whose runs part at a decision return,
     one halting at once and the other running on past later forced segment ends, could not
     both be summarized: on review 13's RG.v (rg0/rg1's real shape: rg1's first pass halts at
     the \errmessage after the paragraph, rg0's ships the page) every treatment was Outside
     with no DecisionSplit, so GRAY, and the KILL without its split conjunct held. A branching
     case is sound where ONE branch describes the run from c (SoundRes, §9); the fold carries
     a WORKLIST of (frames, abstract state) items with one shared fuel, one item per
     continuing branch, and ends the pass with every leaf's alternatives (fold, §8). Post is
     the one-branch case Branches (BPost w d) [], and EndsAlt (al :: als) is Branches (BEnd al)
     (map BEnd als) (Proofs.v, sound_one_branch, res_one_branch); so are Ends and EndsRc,
     through their one-alternative EndsAlt (sound_one_alt, res_one_alt). What the class still
     cannot express is stated at the fold (§8);
   - [Hole i j w_h k]: the j-th time from here that the engine pushes a parameter level
     holding argument i's tokens, in the state the use-site state becomes under w_h; k
     gives the rest of the segment from the state where that level is popped. Version 14:
     the continuation k may itself be a Branches case (a hole's continuation may branch). *)
Inductive Alt (X : Type) : Type :=
| AExact (rc : Z) (pdf : bool) (err : option ErrInfo) (x : X)
| ARc (rc0 : bool) (x : X).
Arguments AExact {X} rc pdf err x.
Arguments ARc {X} rc0 x.

(* An alternative with its write set (or files) mapped. *)
Definition alt_map {X Y : Type} (g : X -> Y) (al : Alt X) : Alt Y :=
  match al with
  | AExact rc pdf err x => AExact rc pdf err (g x)
  | ARc rc0 x => ARc rc0 (g x)
  end.

(* Version 14 (review 13, R13K-1; brief §1): ONE BRANCH of a branching case: the segment runs to
   its end, in the use-site state with w applied and with d's capacity increments, as Post
   says (BPost w d), or the job halts inside the segment in the alternative al, as one
   alternative of EndsAlt says (BEnd al). *)
Inductive Branch (Wr A : Type) : Type :=
| BPost (w : Wr) (d : A -> Delta)
| BEnd (al : Alt Wr).
Arguments BPost {Wr A} w d.
Arguments BEnd {Wr A} al.

(* A branch list's end alternatives, in order. *)
Fixpoint br_ends {Wr A : Type} (bs : list (Branch Wr A)) : list (Alt Wr) :=
  match bs with
  | [] => []
  | BPost _ _ :: bs' => br_ends bs'
  | BEnd al :: bs' => al :: br_ends bs'
  end.

Inductive Res (Wr A : Type) : Type :=
| Post (w : Wr) (d : A -> Delta)
| Ends (rc : Z) (pdf : bool) (err : option ErrInfo) (w : Wr)
| EndsRc (rc0 : bool) (w : Wr)
| EndsAlt (alts : list (Alt Wr))
| Branches (b : Branch Wr A) (bs : list (Branch Wr A))
| Hole (i j : nat) (w_h : Wr) (k : A -> Res Wr A).
Arguments Post {Wr A} w d.
Arguments Ends {Wr A} rc pdf err w.
Arguments EndsRc {Wr A} rc0 w.
Arguments EndsAlt {Wr A} alts.
Arguments Branches {Wr A} b bs.
Arguments Hole {Wr A} i j w_h k.

(* Version 14 (review 13, R13P-1; brief §2): the BRANCHES a case states, for CallsCovered (§10c):
   a Post's one continuation, an Ends' or EndsRc's one end, an EndsAlt's ends, a Branches case's
   branches; a Hole states none (Proofs.v, res_one_branch: Post and EndsAlt are their one-branch
   and all-end Branches cases). *)
Definition res_branches {Wr A : Type} (r : Res Wr A) : list (Branch Wr A) :=
  match r with
  | Post w d => [BPost w d]
  | Ends rc pdf err w => [BEnd (AExact rc pdf err w)]
  | EndsRc rc0 w => [BEnd (ARc rc0 w)]
  | EndsAlt alts => map BEnd alts
  | Branches b bs => b :: bs
  | Hole _ _ _ _ => []
  end.

Record Seg (SK : Type) : Type := mkSeg { sg_kind : SK; sg_args : list Arg }.
Arguments mkSeg {SK}.
Arguments sg_kind {SK}.
Arguments sg_args {SK}.

Definition Summary (G Wr A : Type) : Type := list (G * Res Wr A).
Definition K_cases : nat := 64.

Inductive CutRes (SK : Type) : Type :=
| CutSeg (u : Seg SK) | CutBodyEnd | CutStuck.
Arguments CutSeg {SK} u.
Arguments CutBodyEnd {SK}.
Arguments CutStuck {SK}.

(* ======================================================================== §8 the kernel *)

Record Kernel (L : Layout) (R : Resumable) : Type := mkKernel {
  kA : Type; kF : Type; kWr : Type; kSK : Type; kG : Type; kAV : Type;
  kCfg : Type; kBody : Type; kCopyId : Type;
  (* computable side *)
  k_parse : Doc -> option (kCfg * kBody);         (* None: outside the tier *)
  k_init_files : kCfg -> kF;
  k_a0 : kCfg -> kF -> option kA;
  k_apply : kA -> kWr -> kA;
  k_files : kA -> kF;
  k_cut : kBody -> kA -> CutRes kSK;
  k_cache : list (Key kSK kAV * Summary kG kWr kA);
  k_key_agrees : kA -> Key kSK kAV -> bool;
  k_sk_eqb : kSK -> kSK -> bool;
  k_geval : kG -> kA -> Seg kSK -> option bool;
  k_cap_ok : kA -> Delta -> bool;
  k_depth : kA -> nat;                            (* levels below the input stack's top *)
  k_open : kA -> list nat;                        (* depths of the open holes, innermost first *)
  k_popped : kA -> option nat;                    (* the level at this depth was just popped *)
  k_copies : kA -> list (kCopyId * CopyVal);
  k_fuel : nat;
  (* meaning side *)
  k_gamma : kA -> conf R -> Prop;
  k_gamma_files : kF -> fsnap -> Prop;
  k_av_gamma : kAV -> obsloc -> state -> Prop;
  k_gmean : kG -> conf R -> Seg kSK -> Prop;
  k_occurs : kBody -> Seg kSK -> conf R -> Prop;
  k_segend : kBody -> Seg kSK -> conf R -> conf R -> Prop;
  k_body_start : kCfg -> kBody -> conf R -> Prop;
  k_inst : kCfg -> Installation;
  k_copy_ptr : conf R -> kCopyId -> option Z }.

Arguments kA {L R} k.          Arguments kF {L R} k.          Arguments kWr {L R} k.
Arguments kSK {L R} k.         Arguments kG {L R} k.          Arguments kAV {L R} k.
Arguments kCfg {L R} k.        Arguments kBody {L R} k.       Arguments kCopyId {L R} k.
Arguments k_parse {L R} k _.           Arguments k_init_files {L R} k _.
Arguments k_a0 {L R} k _ _.            Arguments k_apply {L R} k _ _.
Arguments k_files {L R} k _.           Arguments k_cut {L R} k _ _.
Arguments k_cache {L R} k.             Arguments k_key_agrees {L R} k _ _.
Arguments k_sk_eqb {L R} k _ _.        Arguments k_geval {L R} k _ _ _.
Arguments k_cap_ok {L R} k _ _.        Arguments k_depth {L R} k _.
Arguments k_open {L R} k _.            Arguments k_popped {L R} k _.
Arguments k_copies {L R} k _.          Arguments k_fuel {L R} k.
Arguments k_gamma {L R} k _ _.         Arguments k_gamma_files {L R} k _ _.
Arguments k_av_gamma {L R} k _ _ _.    Arguments k_gmean {L R} k _ _ _.
Arguments k_occurs {L R} k _ _ _.      Arguments k_segend {L R} k _ _ _ _.
Arguments k_body_start {L R} k _ _ _.  Arguments k_inst {L R} k _.
Arguments k_copy_ptr {L R} k _ _.

(* WUngraded (version 12): the loop would grade a pass the kernel ended with EndsRc (since
   version 13 also an rc-bit alternative, ARc). WAlternatives (version 13): the alternatives a
   pass ended with do not all decide one (verdict, cause), or there is none. *)
Inductive Why : Type :=
| WFuel | WCut | WNoEnd | WHole | WNoSummary | WTooManyCases | WNoCase | WUndecided
| WCapacity | WPreamble | WParse | WUngraded | WAlternatives.

(* One abstract pass: Outside; ended with exactly (rc, pdf, err) and abstract files (from
   an Ends); or ended with rc 0 iff rc0 and abstract files, nothing else stated (from an
   EndsRc; version 12, review 11, R11F-1); or ended in ONE OF a finite set of such ends, each
   with its own abstract files (from an EndsAlt; version 13, review 12, R12K-1). Version 14
   (review 13, R13K-1): a pass the fold ends with several leaves (from a Branches case, or
   several items) ends with the set of all their ends (fold, pass_of_leaves). *)
Inductive PassRes (F : Type) : Type :=
| POutside (w : Why)
| PEnded (rc : Z) (pdf : bool) (err : option ErrInfo) (files : F)
| PEndedRc (rc0 : bool) (files : F)
| PEndedAlt (alts : list (Alt F)).
Arguments POutside {F} w.
Arguments PEnded {F} rc pdf err files.
Arguments PEndedRc {F} rc0 files.
Arguments PEndedAlt {F} alts.

Inductive KVerdict : Type :=
| KReady | KNotReady (rc : Z) (pdf : bool) (err : option ErrInfo) | KOutside (w : Why).

(* Version 13 (review 12, R12K-1): what the kernel's loop decides: the graded (verdict, cause)
   of §1, or Outside with a reason. KReady drops the cause, so the alternatives of a pass are
   compared here, on the verdict AND the cause (agree): a kernel that decides gives one cause
   for every alternative too (Proofs.v, cont_uniform). *)
Inductive Decision : Type := DDecided (v : Verdict) (e : option ErrInfo) | DOutside (w : Why).

Definition dec_kverdict (dc : Decision) : KVerdict :=
  match dc with
  | DDecided v e => match v with VCompiles => KReady | VFails rc pdf => KNotReady rc pdf e end
  | DOutside w => KOutside w
  end.

(* Equality of graded outcomes, as booleans. *)
Fixpoint zs_eqb (x y : list Z) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => (a =? b) && zs_eqb x' y'
  | _, _ => false
  end.

Fixpoint zss_eqb (x y : list (list Z)) : bool :=
  match x, y with
  | [], [] => true
  | a :: x', b :: y' => zs_eqb a b && zss_eqb x' y'
  | _, _ => false
  end.

Definition err_eqb (x y : option ErrInfo) : bool :=
  match x, y with
  | None, None => true
  | Some e1, Some e2 =>
      zs_eqb (er_msg e1) (er_msg e2) && zss_eqb (er_context e1) (er_context e2) &&
      match er_line e1, er_line e2 with
      | None, None => true
      | Some l1, Some l2 => l1 =? l2
      | _, _ => false
      end
  | _, _ => false
  end.

Definition verdict_eqb (v1 v2 : Verdict) : bool :=
  match v1, v2 with
  | VCompiles, VCompiles => true
  | VFails rc1 pdf1, VFails rc2 pdf2 => (rc1 =? rc2) && Bool.eqb pdf1 pdf2
  | _, _ => false
  end.

(* Two decisions agree: both decided, on one verdict and one cause. *)
Definition dec_eqb (d1 d2 : Decision) : bool :=
  match d1, d2 with
  | DDecided v1 e1, DDecided v2 e2 => verdict_eqb v1 v2 && err_eqb e1 e2
  | _, _ => false
  end.

(* The one decision of the alternatives' decisions: their common (verdict, cause) where every
   one is decided and all are equal; else Outside, with the first Outside alternative's
   reason, or WAlternatives where two decided ones differ or there is none. One
   alternative's is its own (agree [d] = d, by computation). *)
Fixpoint agree (ds : list Decision) : Decision :=
  match ds with
  | [] => DOutside WAlternatives
  | [d] => d
  | d :: ds' =>
      match d with
      | DOutside w => DOutside w
      | DDecided _ _ =>
          match agree ds' with
          | DOutside w => DOutside w
          | DDecided v e => if dec_eqb d (DDecided v e) then d else DOutside WAlternatives
          end
      end
  end.

(* A pass result's ends: none if Outside, one for PEnded and PEndedRc, the set for
   PEndedAlt. *)
Definition alts_of {Fx : Type} (r : PassRes Fx) : list (Alt Fx) :=
  match r with
  | POutside _ => []
  | PEnded rc pdf err f => [AExact rc pdf err f]
  | PEndedRc rc0 f => [ARc rc0 f]
  | PEndedAlt alts => alts
  end.

(* A pass result's decision from k, the decision after each end: k's on PEnded's and
   PEndedRc's one end, agree over k's on PEndedAlt's set. *)
Definition over_alts {Fx : Type} (r : PassRes Fx) (k : Alt Fx -> Decision) : Decision :=
  match r with
  | POutside w => DOutside w
  | PEnded rc pdf err f => k (AExact rc pdf err f)
  | PEndedRc rc0 f => k (ARc rc0 f)
  | PEndedAlt alts => agree (map k alts)
  end.

(* The one-alternative form of a pass result: PEnded and PEndedRc as sets of one end
   (Proofs.v, loop_one_alt: the loop decides the same). *)
Definition one_alt {Fx : Type} (r : PassRes Fx) : PassRes Fx :=
  match r with
  | POutside w => POutside w
  | PEnded rc pdf err f => PEndedAlt [AExact rc pdf err f]
  | PEndedRc rc0 f => PEndedAlt [ARc rc0 f]
  | PEndedAlt alts => PEndedAlt alts
  end.

(* Version 14 (review 13, R13K-1): the pass result of the fold's LEAVES, the ends its worklist's
   items reached. One leaf is its own result, so a pass the fold ends along one path is version
   13's result term for term (an Ends ends it PEnded, an EndsRc PEndedRc); several, or none, are
   the set of all their ends, in order (Proofs.v, alts_of_leaves). *)
Definition pass_of_leaves {Fx : Type} (ls : list (PassRes Fx)) : PassRes Fx :=
  match ls with
  | [l] => l
  | _ => PEndedAlt (concat (map alts_of ls))
  end.

(* The protocol's loop over an abstract pass, case for case as run_to_fixpoint. Version 12
   (review 11, R11F-1): a PEndedRc pass is read as LoopRel reads a pass it may retry, for
   whether its rc is 0 and for its files; where the loop would GRADE it (as the confirming
   pass, or as the last pass when it fails) the job is Outside, WUngraded. Version 13 (review
   12, R12K-1): every END of a pass is read so, an exact one (AExact) as version 11's PEnded,
   an rc-bit one (ARc) as version 12's PEndedRc, and a pass that ended in a set of
   alternatives decides (v, e) only where EVERY alternative's continuation decides the same
   (v, e) (over_alts, agree); otherwise it is Outside. The confirming pass is read the same
   way: each of its ends is graded, and they must agree. On PEnded and PEndedRc passes it is
   version 12's loop, term for term (over_alts applies the continuation to their one end). *)
Fixpoint loop_dec {Fx : Type} (pass : Fx -> PassRes Fx) (left : nat) (f : Fx) : Decision :=
  match left with
  | O => DOutside WFuel
  | S left' =>
    over_alts (pass f) (fun al =>
      match al with
      | AExact rc pdf err f' =>
        if rc =? 0 then
          over_alts (pass f') (fun al2 =>
            match al2 with
            | AExact rc2 pdf2 err2 _ => DDecided (verdict_of rc2 pdf2) err2
            | ARc _ _ => DOutside WUngraded
            end)
        else
          match left' with
          | O => DDecided (VFails rc pdf) err
          | S _ => loop_dec pass left' f'
          end
      | ARc rc0 f' =>
        if rc0 then
          over_alts (pass f') (fun al2 =>
            match al2 with
            | AExact rc2 pdf2 err2 _ => DDecided (verdict_of rc2 pdf2) err2
            | ARc _ _ => DOutside WUngraded
            end)
        else
          match left' with
          | O => DOutside WUngraded
          | S _ => loop_dec pass left' f'
          end
      end)
  end.

Definition retry {Fx : Type} (pass : Fx -> PassRes Fx) (left : nat) (f : Fx) : KVerdict :=
  dec_kverdict (loop_dec pass left f).

Definition protocol_loop {Fx : Type} (pass : Fx -> PassRes Fx) (f0 : Fx) : KVerdict :=
  retry pass max_passes f0.

Fixpoint nat_list_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Nat.eqb x y && nat_list_eqb xs' ys'
  | _, _ => false
  end.

Section Fold.
Variables (L : Layout) (R : Resumable) (K : Kernel L R).

Definition lookup (sk : kSK K) (a : kA K) : option (Summary (kG K) (kWr K) (kA K)) :=
  match find (fun e => k_sk_eqb K (key_kind (fst e)) sk && k_key_agrees K a (fst e))
             (k_cache K) with
  | Some e => Some (snd e)
  | None => None
  end.

Inductive Sel (X : Type) : Type := SelOk (x : X) | SelNone | SelUndecided.
Arguments SelOk {X} x.
Arguments SelNone {X}.
Arguments SelUndecided {X}.

Fixpoint select (a : kA K) (u : Seg (kSK K)) (cs : Summary (kG K) (kWr K) (kA K))
  : Sel (Res (kWr K) (kA K)) :=
  match cs with
  | [] => SelNone
  | (g, r) :: cs' =>
    match k_geval K g a u with
    | Some true => SelOk r
    | Some false => select a u cs'
    | None => SelUndecided
    end
  end.

Definition Frame : Type := (nat * (kA K -> Res (kWr K) (kA K)))%type.

(* Version 14 (review 13, R13K-1; brief §1): one item of the fold's WORKLIST, a path the fold
   follows: its own frame stack and abstract state. *)
Definition Item : Type := (list Frame * kA K)%type.

(* A branching case's capacity check: every continuing branch's increments fit (an end branch
   has none), as Post's check does for its one. *)
Definition br_caps_ok (a : kA K) (bs : list (Branch (kWr K) (kA K))) : bool :=
  forallb (fun b => match b with BPost _ d => k_cap_ok K a (d a) | BEnd _ => true end) bs.

(* The items a branching case continues with: one per continuing branch, in order, each with
   the use site's frames and its own write set applied. *)
Fixpoint br_items (fr : list Frame) (a : kA K) (bs : list (Branch (kWr K) (kA K))) : list Item :=
  match bs with
  | [] => []
  | BPost w _ :: bs' => (fr, k_apply K a w) :: br_items fr a bs'
  | BEnd _ :: bs' => br_items fr a bs'
  end.

(* The leaf a branching case ends with: its end branches' alternatives, each with its files,
   as one set; none where no branch ends. *)
Definition br_leaves (a : kA K) (bs : list (Branch (kWr K) (kA K))) : list (PassRes (kF K)) :=
  match br_ends bs with
  | [] => []
  | al :: als => [PEndedAlt (map (alt_map (fun w => k_files K (k_apply K a w))) (al :: als))]
  end.

(* §2.3's fold, ONE pass. Version 14 (review 13, R13K-1; brief §1): the fold carries a WORKLIST
   of items, each with its own frames and abstract state, and the LEAVES the finished items
   ended with; one fuel n, shared by every item, decreases at every step of any of them. It
   takes the first item: where every item has ended (no item left) the pass ends with the
   leaves (pass_of_leaves: one leaf is its own result, several are the set of all their ends);
   where any item is Outside, or the fuel runs out, the pass is Outside with that item's
   reason. An item at a boundary is version 13's fold state: the fold first asks whether the
   level at some depth was just popped (k_popped, exact at every open hole's depth by
   popped_exact_stmt): if so it MUST be the innermost frame's depth, and that frame's
   continuation resumes here and nowhere else (review 2, S1); otherwise the abstract open-hole
   depths must equal the frames', and the case the guards select is applied (res). A Post, a
   Hole or a popped frame's continuation continues the item; an Ends, EndsRc or EndsAlt ends
   it with its leaf; a Branches case replaces it by one item per continuing branch, in order,
   and a leaf of its end branches. New items go first, so a pass the fold follows along one
   path (no Branches) is version 13's fold, step for step and fuel for fuel, with version 13's
   result.
   WHAT THE CLASS STILL CANNOT EXPRESS (version 14; brief §1), each with whether a document
   whose graded outcome does not depend on layout can still be GRAY because of it [I]:
   - GUARDS ARE UNIFORM ON γ (guard_sound_stmt): one item selects ONE case for every
     configuration its γ holds, and at a decision return γ holds every twin there (ObsClosed),
     so the twins' runs of the next segment must all be covered by that one case's branches;
     its segment kind is one (k_cut reads the abstract state only), and a branch is a
     continuation or an end, never a hole. GRAY because of it: no, not by itself; the case
     may hold one branch per twin's run, each continuing branch is its own item with its own
     abstract state and guards from that segment's end, and a hole can be replaced by running
     the argument inline; what is lost is a summary that is a hole for one layout and not for
     another.
   - A HOLE SPANS ITS LEVEL'S LIFE (SoundRes Hole): it lasts from the push of the argument's
     parameter level to that level's own pop, which can be mid-command, and it cannot stay
     open across a decision return or a page builder entry (dec_segments_stmt,
     page_segments_stmt); its continuation, which may branch, starts at the pop. GRAY because
     of it: no; a kernel may run the argument inline, cutting at the push and at the pop
     (popped_exact_stmt asks for the pops of open holes only), so it costs the reuse of the
     argument's summary, not a verdict.
   - FUEL (k_fuel, one number per kernel): one fuel bounds the steps of all items together,
     and the fold never merges two items, even with equal abstract states (it has no join), so
     a pass whose N decisions each branch into m continuations that never rejoin needs fuel
     growing like m^N, and the loop folds the next pass once per alternative of each. GRAY
     because of it: not in principle (a pass's worklist is finite and a kernel may pick any
     k_fuel), in practice yes: a real-time kernel's fuel can run out (WFuel) on a document
     with many such decisions.
   - AN OUTCOME WHOSE OWN CONTINUATION DOES NOT HALT (version 15, part 2; review 14, R14K-6): at a
     reached decision call, an outcome (a doutD return) from which pdfTeX's own run is Stuck in R
     or diverges makes every treatment Outside: CallsCovered and the fold's soundness make the
     case at the call describe that return's run, which no halting branch describes
     (stuck_outside_gen and twins_halt_fails_gen, Sentinels.v; §A ported's sa_outside), while
     the protocol's HALTING runs may all agree (sa_lprotocol); and the converse of split_runs
     fails there (§10c, DecisionSplit's comment). GRAY because of it: YES, by design (F21: a
     Stuck run is not graded). After version 15's dout no outcome follows a stale or unset
     pointer (R14P-2, R14K-2), no demerits are summed in a dictated run (R15CH-2) and no
     LegalAll page grows past pdfTeX's own bound AT A LEGAL PAGE BREAKPOINT (R15A-1, R15CH-1: the
     forced too-full fire is tested only there, pdftex.web l.28254; between two legal breakpoints a page
     has no bound under any layout, pdfTeX's own included: version 23, review 22's R22P-1), so what can still cause it
     is a layout under which the run AFTER a return reaches a configuration R does not step: an
     int32 overflow computed on that layout downstream (a box or a page sum of the layout's lines,
     or an insertion class's count-scaled sum, which pdfTeX's own run can make too: dout (b),
     version 16, part 2, review 16's R16R-3), a construct the model leaves Stuck that only that
     layout reaches, or a loop that ends only for some layouts (an output routine re-contributing
     material for some page breaks). THE BOX OR PAGE SUM (VERSION 24, PART 2: review 23's R23VP-1, R23P-1, R23P-2
     MEDIUM; brief §0 rule 1). Version 17's part 1 called the box sum's material one "no pdfTeX run packs together":
     WRONG (review 17's R17S-1 MEDIUM): the material is pdfTeX's own, packed into that box by pdfTeX's own run too,
     and only the layout inflates the box. Versions 17 to 23 then CLASSED NAMED ENVIRONMENTS here, as GRAY, as KILL (versions 17 to 23, withdrawn) or
     as boxes that no code reads, each time from a few measured files, and each check found a file of the same
     environment with another result (version 23's design check, C R23D-1; review 23's R23VP-1, R23P-1 and R23P-2;
     version 24's design check, R24D-1, of part 2's own wording; the rows are in (3a) to (3d) below). THOSE SENTENCES
     ARE WITHDRAWN: a count of files that did not fail describes the files. What stands is of two kinds, and every
     sentence of this bullet, of dout (b)'s exception and of dstuck's comment about a box or a page is one or the
     other.
     (1) ENGINE STATEMENTS, about pdfTeX's code and R's semantics alone; they say nothing of macro code [R:
     pdftex.web, each cited line printed in ~/.cache/lp-ai0c/v24/coq/sumsites_lines.txt; the table
     ~/.cache/lp-ai0c/v24/coq/sumsites.tsv, rows S1 to S32, whose lines are derived from pdftex.web by
     sumderive/derive.py and classed by sumderive/classify.py: 2565 entries (assignments, tests and call arguments) on
     2257 lines, listed in the 571 procedures main_control, final_cleanup or close_files_and_terminate can enter, 873
     in the rows, 1692 "not a size", 0 unclassified [M: sumderive/counts.txt; what is listed, and what is counted and
     not classed, is dstuck's comment's]].
     (1a) SUMS WITH NO TEST. vpackage adds every box and rule (l.21317), kern (l.21309) and glue (l.21323-21324) of a
     vertical list and looks at no breakpoint (S8). build_page adds each box or rule to the current page at l.28220
     and each glue or kern that is no breakpoint at l.28251 (S1, S2); its too-full test (l.28295-28300) and its fire
     (l.28273) lie inside l.28254's "if pi<inf_penalty", whose body control enters only at a legal breakpoint: a
     penalty below 10000 (l.28203), a glue after a non-discardable node (l.28197), a kern before glue (l.28201). So
     neither a box nor a run of lines of the current page that only penalties of 10000 or more separate has a bound,
     under any layout, pdfTeX's own included (version 23, review 22's R22P-1).
     (1b) PAST 2^31 sp R IS STUCK at such a sum (h2/coq Values.v's arith, l.324-350: an int32 OAdd out of range is
     AStuck StOverflow) [M: ~/.cache/lp-ai0c/v24/coq/toy/SumSites.v, the translated statements: bp0_stuck (l.28220 at
     32760pt+2pt+10pt), vp0_stuck (l.21317); in range at exactly 2^31-1 sp, bp0_edge]. Where a legal layout's run
     after a call's return reaches such a sum, pdfTeX's own continuation from an LReached configuration is Stuck:
     LTwinsHalt fails, and where one call's return alone does it every treatment is Outside (Sentinels.v,
     stuck_outside_gen). No PASS, at LegalChosen too where \hsize alone gives such a layout (\hsize is a dimen dout
     (e)'s list holds); GRAY unless a KILL rests on other outcomes. The rule of dstuck's class (i) notwithstanding:
     it stops at the span, since the fold's soundness makes every configuration a continuing branch describes halt
     (Proofs.v, main) and admitting a non-halting one would change what a treatment proves.
     (1c) FROM 2^30 TO 2^31 sp (THE BAND) no sum is Stuck and no sum raises anything [M: bp0_band, vp0_band:
     24000pt+12pt in range]. THE TESTS THE DERIVED TABLE HAS FOR A VALUE IN THE BAND are these (sumsites.tsv's rows
     S15, S19, S20, S21 and S23; the list is the table's, not a proof that pdfTeX has no other test). scan_dimen's
     attach_sign tests "if arith_error or(abs(cur_val)>=2^30)" (l.10425), then "Dimension too large" (l.10627-10632):
     an internal dimension read with no coefficient goes there directly (l.10437-10438; a box dimension is fetched at
     l.9953 and a page total at l.9965 with no test) (S15). With a coefficient n+f, n its whole part and f its
     fraction, the value is l.10540's nx_plus_y(n, v, xn_over_d(v, f, 2^16)) (S23). The fraction's product is computed
     first and with no test (xn_over_d, l.2444-2460): once f*v reaches about 2^30 sp R is Stuck at l.2451's store
     (Values.v's store_conv, l.227), whatever n is [M: ~/.cache/lp-ai0c/v24/coq/toy/XnProbe.v: xn_p8_21000_stuck,
     xn_p99_17000_stuck; in range: xn_p8_20000_ok, xn_half_21000_ok; pdfTeX's own C arithmetic wraps there and goes on
     with no error: row eng_coef08_21000_own ends rc 0 and prints -15967.93591pt for 0.8 times 21000pt]. Below that,
     mult_and_add (l.2406-2414) gives the error once n*v plus the product would pass 2^30-1 sp: for a whole
     coefficient n from about 2^30/n sp; a fraction alone, below 1, gives no error (review 23's R23K-2, R23VK-2).
     e-TeX's expressions test before they add (add_or_sub, l.39143-39145) and before they multiply (the product,
     l.39177-39179, through mult_and_add's test, l.2411; fract, l.39255-39260), an error flag giving "Arithmetic
     overflow" (l.38965-38969), each operand of a \dimexpr being scanned by scan_dimen first (S20) [M: rows
     eng_dimexpr_sum_own and eng_dimexpr_prod_own end rc 1 at "Arithmetic overflow", row eng_dimexpr_band_own rc 1 at
     "Dimension too large"]. \multiply on a register goes through the same test (do_register_command, l.32108-32110:
     nx_plus_y(w,cur_val,0), w the register's value, l.32075) and gives "Arithmetic overflow" (l.32029-32035) for a
     register in the band and any multiplier but 0, 1 included; \divide goes through x_over_n, which tests a zero
     divisor alone (l.2419-2435); \advance's sum has no test (l.32081) (S21) [M: row eng_mul1_own ends rc 1 at
     "Arithmetic overflow"; rows eng_div1_own and eng_adv_own end rc 0 with 20000.0pt in the register]. ship_out and
     pdf_ship_out test the box they ship (l.15059-15062, "Huge page cannot be shipped out"; l.19152-19154) (S19). NOT
     EVERY READ TESTS: scan_glue takes an internal dimension as a glue's width (l.10652-10660, l.10671) and scan_int
     takes one as an integer (l.10272-10273, l.10138-10141), each with no test [M: rows eng_skipht_own,
     eng_vskipht_own and eng_ifnumht_own end rc 0]. Under -halt-on-error each of these errors halts the run, rc 1
     (tex.ch l.879-895), and no PDF (close_files_and_terminate removes the file where history is fatal_error_stop,
     l.33437-33439). So where a legal layout's run reaches one of them and the own layout's run does not, AND THE TWO
     LAYOUTS DIFFER AT ONE CALL (version 25, fix part, the design check's C R25D-3), that call has a DRet outcome whose
     continuation halts; where they differ at MANY calls (a stand-in at every paragraph), the chain of HYBRID runs between
     them (the first i calls at the layout's decisions, the rest at pdfTeX's own) has such a call only where every hybrid
     run halts, the converse of split_runs that DecisionSplit's comment (§10c) says is not proved: [I] where the hybrids
     are not measured [M: document fr_1100's chain, (3l)]. GradedOut grades a DRet by pdfTeX's
     continuation from it: in a loop pass that is not the last a failing pass is retried (LoopAfter's la_retry), and
     on the confirming pass the pass's own (rc, pdf) is the verdict, so for a document whose own run compiles the two
     graded outcomes differ in the confirming role [R; M: review 23's hand protocol,
     ~/.cache/lp-ai0c/review23/killmeaning/tex/t1/: p_confirm_all VFails 1 no, p_first_all VCompiles as p_own]
     (R23K-3): a DecisionSplit, with NoCapOut (none of the three messages is a CapErr's): a KILL, at each legality
     whose decisions hold that layout, WHERE R IS NOT STUCK BEFORE THE HALT (version 25, review 24's R24VK-3): a read
     with a fraction coefficient whose product leaves R Stuck at xn_over_d's store is GRAY unless a KILL rests on
     other outcomes, not a KILL, whatever pdfTeX's own C run does after its wrapped product [M: row
     eng_coef18_30000_own, 1.8 times a 30000pt box: rc 1, its operand printed, R Stuck by grade_docs.py's computation
     of l.2450-2451]. Whether a document whose legal layout puts a box or a page in the band halts
     thus depends on which macro code runs on that run and on how it reads or splits the value (2).
     (1d) A SPLIT. vsplit packs the remainder at its natural size (l.27747) and the split-off part to the dimension
     asked (l.27749) after vert_break has chosen the break (l.27742), and tests nothing of either part's natural
     size: the split-off part's height is summed at l.21317 and set to the dimension asked, and its excess is
     reported (l.21338, l.21396-21417), no error (S14). So a dictated D3 split at a late q (dout (a), D3) makes a
     split-off part as large as the material before q, with no engine test.
     (2) WHAT READS A BOX OR A PAGE IS MACRO CODE: the document's, the class's, a package's, the LaTeX kernel's.
     Which of that code runs, and on which box, depends on the D1, D2 and D3 decisions, on where the material starts
     on the page and on its content. THAT IS WHY NO ENVIRONMENT IS CLASSED BY NAME HERE: whether a document has no
     PASS by (1b) or by (1c)'s coefficient step (version 25, review 24's R24VK-2), is a KILL by (1c)'s tests, or
     neither, is a fact about its runs under ALL the layouts a legality admits, which the engine statements and a
     reading of the macro code each run executes decide, and no list of environments does; its grade at a legality is
     the DOCUMENT's (4).
     (3) MEASURED INSTANCES [M]: ~/.cache/lp-ai0c/v25/coq/instances/instances25_tl2026-laptop.tsv, one row per file of a
     FIXED BATTERY of 292 constructed files (instances/gen.py: version 24's 234 files byte for byte, and 58 of version
     25; instances/run_battery.zsh re-runs it on an installation; instances/mk_instances25.py writes the table), on this
     laptop's TeX Live 2026 (pdfTeX 1.40.29, LaTeX2e 2026-11-01; the version lines are each row's, read from its log, or
     for a run the alarm stopped from the terminal output: row pg_ftn_all); and
     ~/.cache/lp-ai0c/v25/coq/instances/instances25_oracle.tsv, the same cells of version 24's runs of its 234 files on
     the project's pinned oracle image (LaTeX2e 2026-06-01; ~/.cache/lp-ai0c/v24/evidence/instances/), where the 58 rows
     of version 25 were not run. A ROW SAYS ONLY WHAT WAS MEASURED: rc on both passes, pages, every printed size and
     which wrapped past 2^31 sp, the error line, the read site (file:line of the macro code on that installation,
     written below as "<file> l.N on the laptop, l.M on the oracle") with the halting read's text and whether a
     coefficient stands before its dimension, the layout (its D1 and D3 cells) and how a dictated decision was stood in
     for (own; all: every breakpoint, stood in for by \hsize=0pt with the tolerances opened; hs: \hsize=0pt alone; rs:
     \rightskip=\hsize alone; ps: \parshape 1 0pt 0pt alone; mix: some of a document's calls at a stand-in, the others
     at their own decisions; a dictated late D3 split, stood in for by packing the whole box to the split's dimension),
     and whether that split ran. NO ROW CARRIES A GRADE (version 25, brief rule 2; review 24's R24P-1 = R24C-2): a grade
     at a legality belongs to a DOCUMENT and depends on all its layouts; (4) gives them.
     A STAND-IN IS A DOCUMENT, NOT A DICTATED RUN (version 24's design check, R24D-5). dout (e) chooses a decision under
     other values of the listed parameters and runs it with the document's OWN values. An hs file breaks at every
     breakpoint and also packs every line to 0pt; an rs file gives the breaker the same line width and packs each line
     to the document's own width, with a right skip the dictated run does not have. Macro code that reads a WIDTH sees
     the difference. Of the 63 pairs of an hs and an rs row (of 60 documents; a document and its _probe twin each have a
     pair), 63 pairs end with the same rc on both passes and 63 with the same read site, 62 print the same sizes and 43
     have the same page count; the 20 pairs whose page counts differ are 19 breakable tcolorbox pairs and pair lst_45_hs
     and lst_45_rs. A LINE AT EVERY BREAKPOINT IS NOT ONE WORD A LINE (R24D-6): the battery's prose breaks at
     hyphenation points too, 20 lines for 12 words, 31 for 22, 62 for 40, 198 for 120 and 1624 for 1000 under hs and
     under rs alike (row lines_prose_own; 84 lines for the 1000 words under their own layout).
     THE BATTERY'S RESULT DESCRIBES THE BATTERY. From here to (3k) every sentence is of ROWS, named by id, says what
     they measured and no grade, and its lists are written from the table by instances/mk_text25.py; none says what an
     environment does. An id is its document's name and its layout (a probe file's ends in _probe); in a name, sN is the
     position, N points down page 1, at which the document's box starts.
     (3a) ROWS THAT HALT AT A READ under one listed parameter (D1 hs, rs or ps): rc 1 at "Dimension too large" with no
     printed size wrapped, 44 rows, by read site: framed.sty l.379 on the laptop, l.379 on the oracle: fr_1100_hs,
     fr_1100_rs; mdframed.sty l.1006 on the laptop, l.1006 on the oracle: md_1100_hs, md_1100_rs;
     beamerbaseframesize.sty l.219 on the laptop, l.219 on the oracle: bm_1000_hs, bm_1000_rs; latex.ltx l.16694 on the
     laptop, l.16306 on the oracle (the line that defines \height; the statement that reads it is \@begin@tempboxa's
     \totalheight\height, 3 lines below it in latex.ltx on each installation): mp_1200_hs, mp_1200_rs, cjk_1500_hs,
     cjk_1500_rs, nb_1200_hs, nb_1200_rs; latex.ltx l.18205 on the laptop, l.17787 on the oracle: fl_1100_hs,
     fl_1100_rs; tcbbreakable.code.tex l.538 on the laptop, l.538 on the oracle: tcd_1300_s470_hs, tcd_1300_s470_rs,
     cw3_s480_hs, cw3_s480_rs, cw3_s485_hs, cw3_s485_rs, sec_s480_hs, sec_s480_rs, img_s390_hs, img_s390_rs,
     img_s480_hs, img_s480_rs, nest_s0_hs, nest_s0_rs, nest_s480_hs, nest_s480_rs; latex.ltx l.16862 on the laptop,
     l.16474 on the oracle: xl_100x12_hs, xl_100x12_rs, tabc_30x40_hs, tabc_30x40_rs; latex.ltx l.21288 on the laptop,
     l.20841 on the oracle: pg_mpend_hs, pg_mpend_rs, pg_figend_hs, pg_figend_rs; latex.ltx l.16695 on the laptop (the
     oracle: not run) (the line that defines \depth; the statement that reads it is \@begin@tempboxa's
     \advance\totalheight\depth, 3 lines below it in latex.ltx on each installation): rb_25x60_hs, rb_25x60_rs;
     latex.ltx l.16862 on the laptop (the oracle: not run): ltx_100x12_hs, ltx_100x12_rs; graphics.sty l.479 on the
     laptop (the oracle: not run): rot_25x60_hs, rot_25x60_rs.
     (3b) ROWS THAT END rc 0 ON BOTH PASSES under one listed parameter, no printed size wrapped: with a printed size in
     the band, 68 rows: mc_1100_hs, mc_1100_rs, fn_1100_hs, fn_1100_rs, mn_1100_hs, mn_1100_rs, tct_1300_s0_hs,
     tct_1300_s0_rs, tct_1300_s200_hs, tct_1300_s200_rs, tct_1300_s470_hs, tct_1300_s470_rs, tcd_1300_s0_hs,
     tcd_1300_s0_rs, tcd_1300_s200_hs, tcd_1300_s200_rs, lst_45_ps, lst_45_rs, lt_100x12_hs, lt_100x12_rs,
     lt_100x12_hs_probe, lt_100x12_rs_probe, st_100x12_hs, st_100x12_rs, xt_100x12_hs, xt_100x12_rs, tblr_100x12_hs,
     tblr_100x12_rs, lx_100x12_hs, lx_100x12_rs, pg_none_hs, pg_none_rs, pv_2000_hs, pv_2000_rs, cw3_s440_hs,
     cw3_s440_rs, cw3_s500_hs, cw3_s500_rs, cw3n_s480_hs, cw3n_s480_rs, cw3n_s485_hs, cw3n_s485_rs, sec_s470_hs,
     sec_s470_rs, sec_s490_hs, sec_s490_rs, img_s0_hs, img_s0_rs, img_s360_hs, img_s360_rs, img_s510_hs, img_s510_rs,
     nest_s490_hs, nest_s490_rs, ttl_s480_hs, ttl_s480_rs, itm_s480_hs, itm_s480_rs, bf_s480_hs, bf_s480_rs, aflt_s0_hs,
     aflt_s0_rs, sb_25x60_hs, sb_25x60_rs, sb_25x60_hs_probe, sb_25x60_rs_probe, flH_1100_hs, flH_1100_rs; with no
     printed size in the band, 3 rows: lst_45_hs, mvl_4000_hs, mvl_4000_rs.
     (3c) ONE TEXT IN BOTH LISTS, the start position alone differing (this is why no environment is classed): tcd_1300
     at hs and at rs: s470 in (3a), s0, s200 in (3b); cw3 at hs and at rs: s480, s485 in (3a), s440, s500 in (3b); sec
     at hs and at rs: s480 in (3a), s470, s490 in (3b); img at hs and at rs: s390, s480 in (3a), s0, s360, s510 in (3b);
     nest at hs and at rs: s0, s480 in (3a), s490 in (3b).
     (3d) A DICTATED LATE SPLIT (D3 late: layout all + late split, or a mix + late split; no listed parameter moves D3,
     dout (e)). WHERE THE SPLIT RAN (its replacement's own message printed): rc 1, by read site: tcbbreakable.code.tex
     l.538 on the laptop, l.538 on the oracle: tct_1300_s0_late, tcd_1300_s0_late, lst_45_late; longtable.sty l.231 on
     the laptop, l.230 on the oracle: lt_100x12_late; longtable.sty l.231 on the laptop (the oracle: not run):
     lt22m_k50all_late, lt22m_k50rs_late, lx_100x12_late; rc 0 on both passes: lt22m_k30all_late,
     lt2m_k50all_late_probe, lt2m_k50rs_late_probe, mc_1100_latem, bm_1000_latem, fr_600_latem, md_600_latem; a printed
     size wrapped: lt2_300x22_late_probe (rc 0/0). WHERE IT DID NOT RUN before the run ended (version 25's [SPLIT ...]
     not printed: the run halted at a read of the whole box before the split, review 24's R24P-2): rc 1, by read site:
     framed.sty l.379 on the laptop (the oracle: not run): fr_1100_latem; mdframed.sty l.1006 on the laptop (the oracle:
     not run): md_1100_latem. WHERE THE LOG CANNOT SHOW IT (version 24's rows, whose [PATCHED ...] is \patchcmd's
     success message at preamble time): rc 1, by read site: framed.sty l.379 on the laptop, l.379 on the oracle:
     fr_1100_late; mdframed.sty l.1006 on the laptop, l.1006 on the oracle: md_1100_late; rc 0 on both passes:
     mc_1100_late, bm_1000_late. Rows fr_1100_late and md_1100_late halt at framed.sty l.379 on the laptop, l.379 on the
     oracle and mdframed.sty l.1006 on the laptop, l.1006 on the oracle, a read of the whole box before the replaced
     split: they measure the all layout's read, not the split; rows fr_600_latem and md_600_latem, a box below 2^30 sp,
     reach the replaced split. The replaced splits are framed.sty l.398 and mdframed.sty l.1069 on the laptop (the
     oracle's lines of the two splits not read).
     (3e) ROWS THE ALARM STOPPED after 90 s, no halting outcome measured: pg_ftn_hs, pg_ftn_rs, pg_ftn_all (review 23's
     R23VK-1 traced the kernel's mark extraction, latex.ltx l.18585-18608 on the laptop, calling itself on the same
     material): the loop class above.
     (3f) ROWS THAT PRINT A WRAPPED SIZE, past 2^31 sp, under one listed parameter (R is Stuck at that sum, (1b)), while
     pdfTeX's own C arithmetic wraps and goes on: ending rc 0 on both passes: lt_100x22_hs, lt_100x22_rs,
     lt_100x22_hs_probe, lt_100x22_rs_probe, pv_3000_hs, pv_3000_rs, lt2_300x22_hs_probe, lt2_300x22_rs_probe,
     nobp_4000_hs, nobp_4000_rs; ending rc 1: poster_hs (multicol.sty l.618 on the laptop, l.618 on the oracle).
     (3g) ROWS AT THE all LAYOUT with pdfTeX's own D3: rc 1, by read site: framed.sty l.379 on the laptop, l.379 on the
     oracle: fr_1100_all; mdframed.sty l.1006 on the laptop, l.1006 on the oracle: md_1100_all; beamerbaseframesize.sty
     l.219 on the laptop, l.219 on the oracle: bm_1000_all; latex.ltx l.16694 on the laptop, l.16306 on the oracle (the
     line that defines \height; the statement that reads it is \@begin@tempboxa's \totalheight\height, 3 lines below it
     in latex.ltx on each installation): mp_1200_all, cjk_1500_all, nb_1200_all; latex.ltx l.18205 on the laptop,
     l.17787 on the oracle: fl_1100_all; tcbbreakable.code.tex l.538 on the laptop, l.538 on the oracle:
     tcd_1300_s470_all; latex.ltx l.16862 on the laptop, l.16474 on the oracle: xl_100x12_all, tabc_30x40_all; latex.ltx
     l.21288 on the laptop, l.20841 on the oracle: pg_mpend_all, pg_figend_all; latex.ltx l.16695 on the laptop (the
     oracle: not run) (the line that defines \depth; the statement that reads it is \@begin@tempboxa's
     \advance\totalheight\depth, 3 lines below it in latex.ltx on each installation): rb_25x60_all; latex.ltx l.16862 on
     the laptop (the oracle: not run): ltx_100x12_all; graphics.sty l.479 on the laptop (the oracle: not run):
     rot_25x60_all; rc 0 on both passes: mc_1100_all, fn_1100_all, mn_1100_all, tct_1300_s0_all, tct_1300_s200_all,
     tct_1300_s470_all, tcd_1300_s0_all, tcd_1300_s200_all, lst_45_all, lt_100x12_all, lt_100x12_all_probe,
     st_100x12_all, xt_100x12_all, tblr_100x12_all, lx_100x12_all, pg_none_all, pv_2000_all, sb_25x60_all,
     sb_25x60_all_probe, flH_1100_all, fr_600_all, md_600_all; a printed size wrapped: lt_100x22_all (rc 0),
     lt_100x22_all_probe (rc 0), pv_3000_all (rc 0), lt2_300x22_all_probe (rc 0).
     (3h) THE ENGINE'S TESTS ON A BAND VALUE, one statement a file (plain TeX, the rows eng_*; box 0 is 20000pt high,
     box 1 9000pt, box 3 21000pt, box 5 as the row's shape says; the statement is the row's shape cell): rc 1 at
     "Dimension too large": eng_dimht_own, eng_ifdimht_own, eng_kernht_own, eng_coef2_9000_own, eng_dimexpr_band_own,
     eng_coef18_30000_own; rc 1 at "Arithmetic overflow": eng_mul1_own, eng_dimexpr_sum_own, eng_dimexpr_prod_own,
     eng_glueexpr_band_own; rc 0, with the value the statement left: eng_adv_own (dimen0=20000.0pt), eng_div1_own
     (dimen0=20000.0pt), eng_skipht_own (skip0=20000.0pt), eng_vskipht_own (ht4=20000.0pt), eng_ifnumht_own (count0=1),
     eng_coef08_20000_own (dimen0=16000.06104pt), eng_coef08_21000_own (dimen0=-15967.93591pt), eng_coef18_25000_own
     (dimen0=12232.0763pt). The rows eng_coef18_30000_own and eng_coef18_25000_own print their coefficient read's
     operand: eng_coef18_30000_own: f=1.8 n=1 vsp=1966080000 product=-; eng_coef18_25000_own: f=1.8 n=1 vsp=1638400000
     product=-.
     (3i) THE OTHER OWN-LAYOUT ROWS, 68, end rc 0 on both passes: each is the reference of its document's other rows.
     (3j) ROWS AT A MIX OF D1 DECISIONS with pdfTeX's own D3 (some calls at a stand-in, the others at their own
     decisions; the D1 cell names them): lt22m_k50all_own (mix: rows 1-50 all, rows 51-100 own: rc 0/0; CHUNK ht
     23036.39996pt); lt22m_k50rs_own (mix: rows 1-50 rs, rows 51-100 own: rc 0/0; CHUNK ht 23036.39996pt);
     lt2m_k50all_own_probe (mix: rows 201-250 all, rows 1-200 and 251-300 own: rc 0/0; CHUNK1 ht 2396.39996pt; CHUNK2 ht
     23036.39996pt); lt2m_k50rs_own_probe (mix: rows 201-250 rs, rows 1-200 and 251-300 own: rc 0/0; CHUNK1 ht
     2396.39996pt; CHUNK2 ht 23036.39996pt); fr_1100_hyb_g00 (mix: framed paragraphs 1-0 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g01 (mix: framed paragraphs 1-1 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g02 (mix: framed paragraphs 1-2 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g03 (mix: framed paragraphs 1-3 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g04 (mix: framed paragraphs 1-4 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g05 (mix: framed paragraphs 1-5 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g06 (mix: framed paragraphs 1-6 hs, the others own (the twin
     box hs): rc 0/0; TWIN ht 21414.94444pt); fr_1100_hyb_g07 (mix: framed paragraphs 1-7 hs, the others own (the twin
     box hs): rc 1, framed.sty l.379 on the laptop (the oracle: not run); TWIN ht 21414.94444pt); fr_1100_hyb_g08 (mix:
     framed paragraphs 1-8 hs, the others own (the twin box hs): rc 1, framed.sty l.379 on the laptop (the oracle: not
     run); TWIN ht 21414.94444pt); fr_1100_hyb_g09 (mix: framed paragraphs 1-9 hs, the others own (the twin box hs): rc
     1, framed.sty l.379 on the laptop (the oracle: not run); TWIN ht 21414.94444pt); fr_1100_hyb_g10 (mix: framed
     paragraphs 1-10 hs, the others own (the twin box hs): rc 1, framed.sty l.379 on the laptop (the oracle: not run);
     TWIN ht 21414.94444pt).
     (3k) A COEFFICIENT READ PRINTED (R24K-2): the _probe files of the scaled tabular set the same tabular in box 0 and
     print its depth and 0.9 times it, the read graphics.sty's \Gscale@box makes (\dp\tw@#2\dp\z@): sb_25x60_own_probe:
     f=0.9 n=0 vsp=46258563 product=635.26038pt; sb_25x60_hs_probe: f=0.9 n=0 vsp=1372379523 product=-13921.36311pt;
     sb_25x60_rs_probe: f=0.9 n=0 vsp=1372379523 product=-13921.36311pt; sb_25x60_all_probe: f=0.9 n=0 vsp=1372379523
     product=-13921.36311pt; rows sb_25x60_own, sb_25x60_hs, sb_25x60_rs, sb_25x60_all end rc 0/0 and rows rb_25x60_hs,
     rb_25x60_rs, the same tabular under \resizebox{\textwidth}{!}, end rc 1 at latex.ltx l.16695 on the laptop (the
     oracle: not run) (the line that defines \depth; the statement that reads it is \@begin@tempboxa's
     \advance\totalheight\depth, 3 lines below it in latex.ltx on each installation).
     (3l) A HYBRID CHAIN (version 25, fix part; the design check's C R25D-3): rows fr_1100_hyb_g00 to fr_1100_hyb_g10
     are document fr_1100 with framed paragraphs 1 to N at hs and the others at their own width (the twin box at hs in
     each), N = 0 to 10, so that two successive rows differ at ONE call, paragraph N's line break, and are continued by
     pdfTeX's own decisions: rc 0 on both passes: fr_1100_hyb_g00, fr_1100_hyb_g01, fr_1100_hyb_g02, fr_1100_hyb_g03,
     fr_1100_hyb_g04, fr_1100_hyb_g05, fr_1100_hyb_g06; rc 1, framed.sty l.379 on the laptop (the oracle: not run):
     fr_1100_hyb_g07, fr_1100_hyb_g08, fr_1100_hyb_g09, fr_1100_hyb_g10. The rows of (3j) list each one's cells.
     THE PLAIN-\vbox FILE is the one file of which this text says that nothing reads its box but the file's own \the:
     instances/files/pv_3000_hs/pv_3000_hs.tex is plain TeX, the macros it runs are its own \words and plain.tex's
     \newcount, \loop, \bye and output routine (\plainoutput, which ships a box packed to \vsize, plain.tex
     l.1198-1209), and it prints the box's height by \the, which is no scan_dimen. That is said of that file, not of
     "a plain \vbox".
     (4) THE DOCUMENTS' GRADES (version 25, brief rule 2; review 24's R24P-1 = R24C-2 MEDIUM, R24VK-2, R24VK-3):
     ~/.cache/lp-ai0c/v25/coq/grades/grades.tsv, written by grades/grade_docs.py from ALL of each document's rows, per
     installation; a sentence states a grade only as that table has it, and ~/.cache/lp-ai0c/v25/coq/claims/claims.py
     checks each against it. THE RULE (the script's header, each step tied to these definitions, its cited lines printed
     by the script): (0) a document is the battery's document cell, and its rows every row with that cell (a _probe file
     is its document with a \message, which makes no node); (1) LegalAll admits every row (dout (d): every legal
     decision); LegalChosen admits a row whose D3 is pdfTeX's own and whose D1 is own, hs, rs, ps, all or a mix of these
     over the calls (dout (e): the decisions pdfTeX's code arrives at with the owner's list, which holds \hsize,
     \rightskip, \parshape, \pretolerance and \tolerance, set per call; no listed parameter moves D3), so every row
     LegalChosen admits LegalAll admits too (ChosenSub); (2) R is Stuck on a row where a printed size wrapped past 2^31
     sp ((1b)) or where a printed coefficient read's fraction leaves R Stuck at xn_over_d's store ((1c)'s coefficient
     step, computed exactly from the printed operand); a Stuck the row does not print is not seen; (3) THE KILL STEP
     CHECKS R'S STATE FIRST: an admitted row is a witness where the document's own-layout row ends rc 0 on both passes
     with R not Stuck, and the row halts at an error that is no capacity error (NoCapOut) with R not Stuck on it and no
     fraction coefficient of unprinted operand at its halting read; a read whose fraction's product leaves R Stuck is
     GRAY unless a KILL rests on other outcomes, not a KILL (R24VK-3); a witness, R not Stuck before its halt, makes the
     document a KILL at the legality ((1c): "a KILL, at each legality whose decisions hold that layout") AT THE CALL
     THAT SPLITS (version 25, fix part, C R25D-3): where the witness and a row that ends rc 0 on both passes with R not
     Stuck differ at ONE call (a hybrid chain's previous row; a late row's own-split twin, the replacement run once
     before the halt), that call's two outcomes are both measured [M]; where the witness differs from the own layout at
     many calls (a stand-in at every paragraph), a split at some call holds where every HYBRID run between them halts,
     the converse of split_runs that DecisionSplit's comment says is not proved, [I] unless the chain is measured;
     grades.tsv says which, per document and legality; (4) an admitted row on which R is Stuck, by a sum ((1b)) or by
     (1c)'s coefficient step (R24VK-2), gives no PASS at that legality; (5) NOTHING IS GRADED BY INFERENCE: a GRAY
     grade, and "no KILL", are statements about every layout a legality admits, at every call, which no battery covers,
     so a document with no witness among its admitted rows is "not measured at" that legality, never GRAY; GRAY IS NOT
     MONOTONE IN THE LEGALITY: a document with no PASS and no witness at LegalChosen can be a KILL at LegalAll, R not
     Stuck before the halt, where a late split or a mix makes macro code read a band value. Every grade rests on the
     stand-in method (a stand-in is a document, not a dictated run).
     ON THIS LAPTOP'S INSTALLATION, 83 documents: a KILL at both legalities: documents fr_1100, md_1100, bm_1000,
     mp_1200, fl_1100, tcd_1300_s470, xl_100x12, tabc_30x40, pg_mpend, pg_figend, cjk_1500, cw3_s480, cw3_s485,
     sec_s480, img_s390, img_s480, nest_s0, nest_s480, nb_1200, rb_25x60, ltx_100x12, rot_25x60; a KILL at LegalAll and
     not measured at LegalChosen: documents tct_1300_s0, tcd_1300_s0, lst_45, lt_100x12, lt_100x22, lx_100x12; not
     measured at either legality, with no PASS at either legality (an admitted row leaves R Stuck): documents poster,
     pv_3000, lt2_300x22, nobp_4000, hb_4000, sb_25x60; not measured at either legality, with rows stopped by the alarm:
     documents pg_ftn; not measured at either legality, every admitted row ending rc 0 on both passes with R not Stuck
     as printed: documents mc_1100, fn_1100, mn_1100, tct_1300_s200, tct_1300_s470, tcd_1300_s200, st_100x12, xt_100x12,
     tblr_100x12, pg_none, pv_2000, cw3_s440, cw3_s500, cw3n_s480, cw3n_s485, sec_s470, sec_s490, img_s0, img_s360,
     img_s510, nest_s490, ttl_s480, itm_s480, bf_s480, aflt_s0, mvl_4000, flH_1100, fr_600, md_600; not graded, probe
     files: lines_prose, eng_adv, eng_mul1, eng_div1, eng_dimht, eng_ifdimht, eng_kernht, eng_skipht, eng_vskipht,
     eng_ifnumht, eng_coef08_20000, eng_coef08_21000, eng_coef2_9000, eng_dimexpr_sum, eng_dimexpr_prod,
     eng_dimexpr_band, eng_glueexpr_band, eng_coef18_30000, eng_coef18_25000.
     ON THE PINNED ORACLE (version 24's runs; the 58 rows of version 25 not run there, so a document graded from them on
     the laptop is graded there from its other rows only): a KILL at both legalities: documents fr_1100, md_1100,
     bm_1000, mp_1200, fl_1100, tcd_1300_s470, xl_100x12, tabc_30x40, pg_mpend, pg_figend, cjk_1500, cw3_s480, cw3_s485,
     sec_s480, img_s390, img_s480, nest_s0, nest_s480, nb_1200; a KILL at LegalAll and not measured at LegalChosen:
     documents tct_1300_s0, tcd_1300_s0, lst_45, lt_100x12; not measured at either legality, with no PASS at either
     legality (an admitted row leaves R Stuck): documents lt_100x22, poster, pv_3000, lt2_300x22, nobp_4000, hb_4000;
     not measured at either legality, with rows stopped by the alarm: documents pg_ftn; not measured at either legality,
     every admitted row ending rc 0 on both passes with R not Stuck as printed: documents mc_1100, fn_1100, mn_1100,
     tct_1300_s200, tct_1300_s470, tcd_1300_s200, st_100x12, xt_100x12, tblr_100x12, lx_100x12, pg_none, pv_2000,
     cw3_s440, cw3_s500, cw3n_s480, cw3n_s485, sec_s470, sec_s490, img_s0, img_s360, img_s510, nest_s490, ttl_s480,
     itm_s480, bf_s480, aflt_s0, mvl_4000, sb_25x60, rb_25x60, ltx_100x12, flH_1100, fr_600, md_600, rot_25x60; not
     graded, probe files: lines_prose, eng_adv, eng_mul1, eng_div1, eng_dimht, eng_ifdimht, eng_kernht, eng_skipht,
     eng_vskipht, eng_ifnumht, eng_coef08_20000, eng_coef08_21000, eng_coef2_9000, eng_dimexpr_sum, eng_dimexpr_prod,
     eng_dimexpr_band, eng_glueexpr_band, eng_coef18_30000, eng_coef18_25000.
     THE OWNER'S ITEM (6) (NOTE.md section 6; build.sh's dstuck LIMIT line), A QUESTION, NOT DECIDED HERE: should a
     legal layout that makes a box or a page absurd AFTER its call's return be "no outcome", as dstuck's class (i) makes
     one that is absurd inside the span; and from which size: 2^31 sp, R's range, where "absurd" is defined now, or 2^30
     sp, TeX's max_dimen, which would turn the band's halts from KILLs into "no outcome" and would decide the band's
     coefficient reads that leave R Stuck at xn_over_d too (review 23's R23K-5; review 24's R24VK-2)? The grades below
     are grades.tsv's, at the 2^31 sp threshold that holds now.
     A LONGTABLE WITH WRAPPED CELLS (its table is one chunk: \LTchunksize is 200 on the laptop, longtable.sty l.65).
     Document lt_100x22, a longtable of 100 rows with a wrapped cell of 22 words each, 8 pages under its own layout (row
     lt_100x22_own), is a KILL at LegalAll (witnesses lt22m_k50all_late, lt22m_k50rs_late: some of its rows at a
     stand-in put the chunk's box in the band, and the dictated late split makes \LT@start read it, longtable.sty l.231
     on the laptop (the oracle: not run)) and not measured at LegalChosen (no PASS at LegalChosen: R Stuck at rows
     lt_100x22_all ((1b), a wrapped sum), lt_100x22_hs ((1b), a wrapped sum), lt_100x22_rs ((1b), a wrapped sum),
     lt_100x22_all_probe ((1b), a wrapped sum), lt_100x22_hs_probe ((1b), a wrapped sum), lt_100x22_rs_probe ((1b), a
     wrapped sum); rc 0 on both passes with R not Stuck as printed: rows lt_100x22_own, lt_100x22_own_probe,
     lt22m_k50all_own, lt22m_k50rs_own). So at the 2^31 sp threshold document lt_100x22 is a KILL at LegalAll, and only
     a 2^30 sp threshold would make its band halt no outcome: the question is not about rare documents. Document
     lt2_300x22, whose band chunk comes after the first (rows 201 to 300, after 200 one-word rows), is not measured at
     LegalAll and not measured at LegalChosen (no PASS at LegalAll: R Stuck at rows lt2_300x22_all_probe ((1b), a
     wrapped sum), lt2_300x22_hs_probe ((1b), a wrapped sum), lt2_300x22_rs_probe ((1b), a wrapped sum),
     lt2_300x22_late_probe ((1b), a wrapped sum); rc 0 on both passes with R not Stuck as printed: rows
     lt2_300x22_own_probe, lt2m_k50all_own_probe, lt2m_k50all_late_probe, lt2m_k50rs_own_probe, lt2m_k50rs_late_probe).
     ITS REACHES are a LOWER BOUND: measured so far; the list has grown in each of reviews 22, 23 and 24 and is not
     closed. At the 2^31 sp threshold, on this laptop: a KILL at both legalities, 22 documents: fr_1100 (row
     fr_1100_own: 3 pages, TWIN ht 1170.94444pt; witnesses fr_1100_all, fr_1100_hs, fr_1100_rs, fr_1100_late,
     fr_1100_latem, fr_1100_hyb_g07, fr_1100_hyb_g08, fr_1100_hyb_g09, fr_1100_hyb_g10; the split's call measured:
     fr_1100_hyb_g06 / fr_1100_hyb_g07 (framed paragraph 7's line break (D1))); md_1100 (row md_1100_own: 3 pages, TWIN
     ht 1170.94444pt; witnesses md_1100_all, md_1100_hs, md_1100_rs, md_1100_late, md_1100_latem; a stand-in over many
     calls, every hybrid run halting assumed [I]); bm_1000 (row bm_1000_own: 7 pages, TWIN ht 1408.40479pt; witnesses
     bm_1000_all, bm_1000_hs, bm_1000_rs; a stand-in over many calls, every hybrid run halting assumed [I]); mp_1200
     (row mp_1200_own: 1 page, TWIN ht 566.05556pt; witnesses mp_1200_all, mp_1200_hs, mp_1200_rs; a stand-in over many
     calls, every hybrid run halting assumed [I]); fl_1100 (row fl_1100_own: 2 pages, TWIN ht 774.94444pt; witnesses
     fl_1100_all, fl_1100_hs, fl_1100_rs; a stand-in over many calls, every hybrid run halting assumed [I]);
     tcd_1300_s470 (row tcd_1300_s470_own: 4 pages, TWIN ht 1386.94444pt; witnesses tcd_1300_s470_all, tcd_1300_s470_hs,
     tcd_1300_s470_rs; a stand-in over many calls, every hybrid run halting assumed [I]); xl_100x12 (row xl_100x12_own:
     5 pages, CELLS ht 2394.94444pt; witnesses xl_100x12_all, xl_100x12_hs, xl_100x12_rs; a stand-in over many calls,
     every hybrid run halting assumed [I]); tabc_30x40 (row tabc_30x40_own: 2 pages, CELLS ht 851.05556pt; witnesses
     tabc_30x40_all, tabc_30x40_hs, tabc_30x40_rs; a stand-in over many calls, every hybrid run halting assumed [I]);
     pg_mpend (row pg_mpend_own: 2 pages, TWIN ht 1002.94444pt; witnesses pg_mpend_all, pg_mpend_hs, pg_mpend_rs; a
     stand-in over many calls, every hybrid run halting assumed [I]); pg_figend (row pg_figend_own: 3 pages, TWIN ht
     1002.94444pt; witnesses pg_figend_all, pg_figend_hs, pg_figend_rs; a stand-in over many calls, every hybrid run
     halting assumed [I]); cjk_1500 (row cjk_1500_own: 1 page, TWIN ht 536.54323pt; witnesses cjk_1500_all, cjk_1500_hs,
     cjk_1500_rs; a stand-in over many calls, every hybrid run halting assumed [I]); cw3_s480 (row cw3_s480_own: 4
     pages, TWIN ht 1386.94444pt; witnesses cw3_s480_hs, cw3_s480_rs; a stand-in over many calls, every hybrid run
     halting assumed [I]); cw3_s485 (row cw3_s485_own: 4 pages, TWIN ht 1386.94444pt; witnesses cw3_s485_hs,
     cw3_s485_rs; a stand-in over many calls, every hybrid run halting assumed [I]); sec_s480 (row sec_s480_own: 4
     pages, TWIN ht 1386.94444pt; witnesses sec_s480_hs, sec_s480_rs; a stand-in over many calls, every hybrid run
     halting assumed [I]); img_s390 (row img_s390_own: 5 pages, TWIN ht 1386.94444pt; witnesses img_s390_hs,
     img_s390_rs; a stand-in over many calls, every hybrid run halting assumed [I]); img_s480 (row img_s480_own: 5
     pages, TWIN ht 1386.94444pt; witnesses img_s480_hs, img_s480_rs; a stand-in over many calls, every hybrid run
     halting assumed [I]); nest_s0 (row nest_s0_own: 4 pages, TWIN ht 1386.94444pt; witnesses nest_s0_hs, nest_s0_rs; a
     stand-in over many calls, every hybrid run halting assumed [I]); nest_s480 (row nest_s480_own: 5 pages, TWIN ht
     1386.94444pt; witnesses nest_s480_hs, nest_s480_rs; a stand-in over many calls, every hybrid run halting assumed
     [I]); nb_1200 (row nb_1200_own: 1 page, TWIN ht 566.05556pt; witnesses nb_1200_all, nb_1200_hs, nb_1200_rs; a
     stand-in over many calls, every hybrid run halting assumed [I]); rb_25x60 (row rb_25x60_own: 1 page, no size
     printed; witnesses rb_25x60_hs, rb_25x60_rs, rb_25x60_all; a stand-in over many calls, every hybrid run halting
     assumed [I]); ltx_100x12 (row ltx_100x12_own: 5 pages, CELLS ht 2394.94444pt; witnesses ltx_100x12_all,
     ltx_100x12_hs, ltx_100x12_rs; a stand-in over many calls, every hybrid run halting assumed [I]); rot_25x60 (row
     rot_25x60_own: 1 page, no size printed; witnesses rot_25x60_hs, rot_25x60_rs, rot_25x60_all; a stand-in over many
     calls, every hybrid run halting assumed [I]). A KILL at LegalAll and not measured at LegalChosen, 6 documents:
     tct_1300_s0 (row tct_1300_s0_own: 3 pages, TWIN ht 1386.94444pt; witnesses tct_1300_s0_late; the split's call
     measured: tct_1300_s0_all / tct_1300_s0_late (the dictated split (D3))); tcd_1300_s0 (row tcd_1300_s0_own: 4 pages,
     TWIN ht 1386.94444pt; witnesses tcd_1300_s0_late; the split's call measured: tcd_1300_s0_all / tcd_1300_s0_late
     (the dictated split (D3))); lst_45 (row lst_45_own: 3 pages, TWIN ht 1167pt; witnesses lst_45_late; the split's
     call measured: lst_45_all / lst_45_late (the dictated split (D3))); lt_100x12 (row lt_100x12_own: 5 pages, CELLS ht
     2394.94444pt; witnesses lt_100x12_late; the split's call measured: lt_100x12_all / lt_100x12_late (the dictated
     split (D3))); lt_100x22 (row lt_100x22_own: 8 pages, no size printed; witnesses lt22m_k50all_late,
     lt22m_k50rs_late; the split's call measured: lt22m_k50all_own / lt22m_k50all_late (the dictated split (D3));
     lt22m_k50rs_own / lt22m_k50rs_late (the dictated split (D3))); lx_100x12 (row lx_100x12_own: 5 pages, CELLS ht
     2394.94444pt; witnesses lx_100x12_late; the split's call measured: lx_100x12_all / lx_100x12_late (the dictated
     split (D3))). Not measured at either legality with no PASS at either legality (an admitted row leaves R Stuck, by a
     wrapped sum or a coefficient read): documents poster, pv_3000, lt2_300x22, nobp_4000, hb_4000, sb_25x60.
     THE OWNER'S ITEM (1), THE LEGALITY AND LegalChosen'S PARAMETER LIST (review 23's R23VP-3; review 24's R24VP-1): the
     documents the legality's choice matters to on the rows measured are those graded a KILL at LegalAll and not
     measured at LegalChosen in grades.tsv: documents tct_1300_s0, tcd_1300_s0, lst_45, lt_100x12, lt_100x22, lx_100x12
     (each a KILL at LegalAll through a dictated late split, a decision no listed parameter moves; no row admitted at
     LegalChosen is a witness); and 22 documents are a KILL at both legalities, each with a witness at hs or rs (\hsize
     alone or \rightskip alone, each a listed parameter): documents fr_1100, md_1100, bm_1000, mp_1200, fl_1100,
     tcd_1300_s470, xl_100x12, tabc_30x40, pg_mpend, pg_figend, cjk_1500, cw3_s480, cw3_s485, sec_s480, img_s390,
     img_s480, nest_s0, nest_s480, nb_1200, rb_25x60, ltx_100x12, rot_25x60 (cjk_1500 is one page of CJK text in a
     minipage, xl_100x12 an xltabular of 100 rows of 12 words). The late-split KILLs rest on a split at one call, both
     outcomes measured; of the KILLs at both legalities, fr_1100 rests on a measured hybrid chain and the others on a
     stand-in over many calls, every hybrid run halting assumed [I] ((4)'s step (3)). Which of the documents not
     measured at LegalChosen are a KILL there is not measured.
   - A DICTATED RUN STUCK INSIDE ITS SPAN (version 17; review 16, R16P-1 MEDIUM): it is no outcome at
     all (dout (b)'s exception). Version 16 said that where pdfTeX's own run was Stuck there too,
     LTwinsHalt failed and the document was GRAY, and left the other case unsaid: where pdfTeX's own
     run of the call computes no such operation (review 16's tex/cs/: pdfTeX's own takes the
     insertion whole and never computes l.28368's count-scaled room), the layout was dropped with
     the document still decided. Version 17 classes the run by its layout (Resumable's dstuck): if
     the layout is ABSURD, some line, box, page or insertion box of it past 2^31 sp (class (i), e.g. the one-line
     layout of a paragraph wider than 32768pt in all), it keeps no outcome (what the same material's other legal
     layouts sum to after the call's return is the bullet above's, by its engine statements (1a) to (1d): no PASS at
     each legality that admits a layout whose continuation passes 2^31 sp in a box or page sum, GRAY unless a KILL
     rests on other outcomes; a KILL where a read that tests ((1c)) halts on a value of 2^30 sp or more with R not
     Stuck before it, at the call that splits ((1c), (4); version 25, fix part, the design check's C R25D-1); version
     24, part 2: versions 17 to 23 classed the document here by where the material lies: withdrawn);
     otherwise (class (ii): a
     count-scaled room or height, a negative \splitmaxdepth's per-node term, an expansion ratio on
     an almost unstretchable line, a parameter sum) the call is dstuck, LTwinsHalt refuses it, and
     no PASS lists the document: GRAY unless a KILL rests on the outcomes that exist (a sound KILL:
     dstuck's comment). GRAY because of it: YES, by design, for class (ii) (Sentinels.v §Q,
     dst_no_pass); NO for class (i) inside the span, by the rule that a layout no pdfTeX run packs
     decides no verdict [I], the continuation's case aside (the bullet above).
   - A CUMULATIVE CAPACITY'S OVERFLOW ON THE SPLIT PASS (version 16; review 15, R15K-1): a
     DecisionSplit one of whose outcomes has a split pass whose first error is CapErr's (AI0c.v §1;
     version 16's part 2, review 16's R16S-1, read the split pass where part 1 read the graded, last
     pass's, error) is no split, so a document whose graded outcome depends on a layout decision
     only through such an overflow, or whose only splits carry one, is neither KILLed nor (its
     protocol having two outcomes) PASSed: GRAY (Sentinels.v §O, cap_gray). GRAY because of it: YES,
     by design, as AI-5's clause already makes such a document never READY (§O (b), cap2_no_split,
     its two-pass case: the overflow on the split pass, carried to later passes by its files).
     VERSION 17 (review 16, R16K-1 MEDIUM): a LATER pass's overflow is NOT excluded, and no
     longer makes a genuine layout split GRAY: a later pass is pdfTeX's own fresh run, a new
     process reading only the files the split pass left, which carry the search's state only
     through dout (f)'s (ii) channels (numbers, transcript, names, pool), so its overflow is the
     layout's, or one of those channels' manifestations under their disclosed LIMIT (build.sh's
     dout LIMIT line; NOTE.md §6). Version 16 read every later pass too, which turned layout
     KILLs GRAY with no soundness reason (review 16's lp_own/lp_fire: layout B's confirming pass
     overflows main memory from the \markpage{2} its rc 0 pass 1 wrote, layout A compiles;
     Sentinels.v §O (e), lp_kill: a KILL, which the every-pass reading refuses). *)
Fixpoint fold (n : nat) (B : kBody K) (wl : list Item) (acc : list (PassRes (kF K))) {struct n}
  : PassRes (kF K) :=
  match wl with
  | [] => pass_of_leaves acc
  | (fr, a) :: wl' =>
    match n with
    | O => POutside WFuel
    | S n' =>
      match k_popped K a with
      | Some d =>
        match fr with
        | (d', k) :: fr' => if Nat.eqb d d' then res n' B wl' acc fr' a (k a) else POutside WHole
        | [] => POutside WHole
        end
      | None =>
        if negb (nat_list_eqb (k_open K a) (map fst fr)) then POutside WHole else
        match k_cut K B a with
        | CutStuck => POutside WCut
        | CutBodyEnd => POutside WNoEnd
        | CutSeg u =>
          match lookup (sg_kind u) a with
          | None => POutside WNoSummary
          | Some cs =>
            if Nat.ltb K_cases (List.length cs) then POutside WTooManyCases else
            match select a u cs with
            | SelOk r => res n' B wl' acc fr a r
            | SelNone => POutside WNoCase
            | SelUndecided => POutside WUndecided
            end
          end
        end
      end
    end
  end
with res (n : nat) (B : kBody K) (wl : list Item) (acc : list (PassRes (kF K)))
  (fr : list Frame) (a : kA K) (r : Res (kWr K) (kA K)) {struct n} : PassRes (kF K) :=
  match n with
  | O => POutside WFuel
  | S n' =>
    match r with
    | Post w d =>
        if k_cap_ok K a (d a) then fold n' B ((fr, k_apply K a w) :: wl) acc
        else POutside WCapacity
    | Ends rc pdf err w => fold n' B wl (acc ++ [PEnded rc pdf err (k_files K (k_apply K a w))])
    | EndsRc rc0 w => fold n' B wl (acc ++ [PEndedRc rc0 (k_files K (k_apply K a w))])
    | EndsAlt alts =>
        fold n' B wl (acc ++ [PEndedAlt (map (alt_map (fun w => k_files K (k_apply K a w))) alts)])
    | Branches b bs =>
        if br_caps_ok a (b :: bs)
        then fold n' B (br_items fr a (b :: bs) ++ wl) (acc ++ br_leaves a (b :: bs))
        else POutside WCapacity
    | Hole _ _ w_h k =>
      let a_h := k_apply K a w_h in fold n' B (((k_depth K a_h, k) :: fr, a_h) :: wl) acc
    end
  end.

Definition kpass (cfg : kCfg K) (B : kBody K) (f : kF K) : PassRes (kF K) :=
  match k_a0 K cfg f with
  | None => POutside WPreamble
  | Some a => fold (k_fuel K) B [([], a)] []
  end.

Definition decide (cfg : kCfg K) (B : kBody K) : KVerdict :=
  protocol_loop (kpass cfg B) (k_init_files K cfg).

Definition decide_doc (d : Doc) : KVerdict :=
  match k_parse K d with
  | None => KOutside WParse
  | Some (cfg, B) => decide cfg B
  end.

End Fold.

(* ======================================================================== §9 the judgement *)

Section Judgement.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (K : Kernel L R).

Definition caps_complete (d : Delta) : Prop :=
  forall g lim, In (g, lim) (l_caps L) -> exists pk en, In (g, (pk, en)) d.

Definition caps_fit (d : Delta) (c : conf R) : Prop :=
  forall g pk en, In (g, (pk, en)) d ->
    exists v lim, cap_val (store R c) g = Some v /\ In (g, lim) (l_caps L) /\ v + pk <= lim.

Definition caps_within (d : Delta) (c0 c : conf R) : Prop :=
  forall g pk en, In (g, (pk, en)) d ->
    exists v0 v, cap_val (store R c0) g = Some v0 /\ cap_val (store R c) g = Some v /\
                 v <= v0 + pk.

Definition caps_end (d : Delta) (c0 c : conf R) : Prop :=
  forall g pk en, In (g, (pk, en)) d ->
    exists v0 v, cap_val (store R c0) g = Some v0 /\ cap_val (store R c) g = Some v /\
                 v = v0 + en.

Definition is_scan (c : conf R) : Prop := exists p ts b, scan R c = Some (p, ts, b).

(* The engine's environment at configuration c, as the kernel's TokEnv states it: all 256
   catcodes (a shorter table would assert catcode 0 for the bytes it omits; review 4, A5)
   and \endlinechar. *)
Definition env_holds (env : TokEnv) (c : conf R) : Prop :=
  List.length (te_cat env) = 256%nat /\
  (forall b, 0 <= b < 256 -> l_cat L (store R c) b = Some (nth (Z.to_nat b) (te_cat env) 0)) /\
  l_endlinechar L (store R c) = Some (te_endlinechar env).

(* The n-th argument scan after the segment's start c, before the segment's end, stored
   tokens that decode to the kernel's. Which scan [Some n] names, among scans of equal
   tokens, is the kernel's choice (review 5, R5M-4); the table is NOT tied to that choice
   (TokScan below), so naming a later token-list re-scan skips no table (review 6,
   R6C-4). *)
Definition ArgScanned (endP : conf R -> Prop) (n : nat) (arg : Arg) (c c_s : conf R) : Prop :=
  exists p ts b, NthAfter R is_scan (fun x => ~ endP x) n c c_s /\
    scan R c_s = Some (p, ts, b) /\ decode L (store R c_s) ts = Some (arg_toks arg).

(* A scan in the segment from c, before its end, that TOKENIZED some token of its
   argument (scan's flag: get_next made it from a file or terminal line during this
   scan) and stored tokens that decode to [toks]. Every such scan is where the
   TOKENIZATION-TIME TABLE (§2.1, the scoping's M2) is stated (review 2, F-1). It is read
   at the scan's END: exact for catcodes, since macro_call scans without expansion and no
   assignment can run during the scan. Version 6 asked instead whether a FILE level was
   on top at the scan's end, and missed a scan whose delimiter came from \everyeof's list,
   pushed above the file when it ended (pdftex.web l.8836, l.8845; catchfile's
   \CatchFileDef; review 6, R6M-5): the flag covers it. *)
Definition TokScan (endP : conf R -> Prop) (toks : list ktok) (c c_s : conf R) : Prop :=
  exists n p ts, NthAfter R is_scan (fun x => ~ endP x) n c c_s /\
    scan R c_s = Some (p, ts, true) /\ decode L (store R c_s) ts = Some toks.

(* Every scan in the segment that tokenized this argument's tokens meets its table. *)
Definition TokScansHold (endP : conf R -> Prop) (arg : Arg) (c : conf R) : Prop :=
  forall c_s, TokScan endP (arg_toks arg) c c_s -> env_holds (arg_env arg) c_s.

(* An argument declared scanned before the segment ([arg_scan] = None): no scan in the
   segment that stores its tokens tokenizes any of them, so no table is owed here. Scans
   of a copy, or of an unrelated list with equal tokens, read from token-list levels
   (\text@command's scan of \emph's #1; NFSS's shape names) and are free (review 5,
   R5C-1, R5M-3, R5F-1). *)
Definition NoTokScan (endP : conf R -> Prop) (arg : Arg) (c : conf R) : Prop :=
  forall c_s, ~ TokScan endP (arg_toks arg) c c_s.

(* Where a segment's summary must stop: its own end, the page builder's entry (so the
   page builder, fire_up and the \output tokens it pushes are always outside the
   triggering summary, looked up per state: no page-safety assumption anywhere), or a
   pop at an OPEN hole's depth, which the use-site state lists (review 2, F-5). Version 13
   (review 12, R12C-1 = R12W-1; brief §2): or a DECISION RETURN (DecRet, §4), so that every
   return of D1, D2 or D3 a pass reaches is a fold state of every kernel run (Proofs.v,
   dec_trace), where ObsClosed binds γ toward its twins (Proofs.v, pass_meaning). Version
   12 forced folds only at page builder entries, so a layout decision made in internal
   vertical mode and copied before the next entry (review 12's cp0/cp1, ka0/ka1) reached no
   fold, and a treatment could read it exactly. Version 14 (review 13, R13P-1; brief §2): or a
   DECISION CALL (DecCall, §4, the last disjunct), so that every call a pass reaches after the
   body start is a fold state of every kernel run (Proofs.v, call_trace), where the case the
   fold selects must cover every outcome of the call (CallsCovered, §10c). The segment from a
   call ends at its return or a halt: with no hole open there (dec_segments_stmt) and no
   kernel segment end inside a span (call_segments_stmt), its first SegEnd is a decision
   return, a decision call or a page builder entry (Proofs.v, call_segend), and on pdfTeX's run
   the first of these after a call is the span's own return [R: dcall's prose, §3: spans do not
   nest and hold no page builder entry]. *)
Definition SegEnd (opens : list nat) (B : kBody K) (u : Seg (kSK K)) (c c' : conf R) : Prop :=
  k_segend K B u c c' \/ PageStart R c' \/ (exists d, In d opens /\ HoleEnd R d c') \/
  DecRet R c' \/ DecCall R c'.

(* The step that produced x pushed a parameter level whose token list decodes to toks:
   the start pointer is [lev]'s label, the list at it is read through the Layout. *)
Definition PushOf (toks : list ktok) (x : conf R) : Prop :=
  exists p r d ts, lev R x = Some (EvPush (LvToks tt_parameter p r) d) /\
    l_toklist L (store R x) p = Some ts /\ decode L (store R x) ts = Some toks.

(* Version 13 (review 12, R12K-1): what one end says of a halt with (rc, pdf, err) that leaves
   the files fs: the exact triple (AExact), or only whether rc is 0 (ARc), and the files in
   γ_files either way. *)
Definition AltHolds (al : Alt (kF K)) (rc : Z) (pdf : bool) (err : option ErrInfo) (fs : fsnap)
    : Prop :=
  match al with
  | AExact rc' pdf' err' f => rc = rc' /\ pdf = pdf' /\ err = err' /\ k_gamma_files K f fs
  | ARc rc0 f => (rc =? 0) = rc0 /\ k_gamma_files K f fs
  end.

(* Version 14 (review 13, R13K-1; brief §1): what ONE BRANCH of a branching case says of the run
   from c, which the use-site state a describes: a continuation runs to the segment's end with
   Post's conjuncts (hist_ok and the capacities on the way, hist_ok and the capacities' end
   there [admission], and γ of a under w at the end); an end halts before the segment's end
   [admission: "before the end"] with its alternative's outcome and files (AltHolds). *)
Definition BrHolds (endP : conf R -> Prop) (a : kA K) (c : conf R)
    (br : Branch (kWr K) (kA K)) : Prop :=
  match br with
  | BPost w d =>
      exists c', Until R endP (fun x => hist_ok L R x /\ caps_within (d a) c x) c c' /\
                 hist_ok L R c' /\ caps_end (d a) c c' /\
                 k_gamma K (k_apply K a w) c'
  | BEnd al =>
      exists rc st, HaltsBefore R endP (fun _ => True) c rc st /\
        AltHolds (alt_map (fun w => k_files K (k_apply K a w)) al) rc (ob_pdf O st)
                 (ob_err O st) (ob_files O st)
  end.

(* A continuing branch's capacity premise, as Post's (an end branch has none). *)
Definition BrCaps (a : kA K) (c : conf R) (br : Branch (kWr K) (kA K)) : Prop :=
  match br with
  | BPost _ d => caps_complete (d a) /\ caps_fit (d a) c
  | BEnd _ => True
  end.

(* What one case of a summary promises from c, which the use-site state a describes.
   Conjuncts marked [admission] decide which summaries are admissible; no theorem of §10
   uses them (Proofs.v), since exactness comes from the run semantics alone. *)
Fixpoint SoundRes (endP : conf R -> Prop) (u : Seg (kSK K)) (a : kA K) (c : conf R)
    (r : Res (kWr K) (kA K)) {struct r} : Prop :=
  match r with
  | Post w d =>
      caps_complete (d a) -> caps_fit (d a) c ->
      exists c', Until R endP (fun x => hist_ok L R x /\ caps_within (d a) c x) c c' /\
                 hist_ok L R c' /\ caps_end (d a) c c' /\      (* [admission] *)
                 k_gamma K (k_apply K a w) c'
  | Ends rc pdf err w =>
      (* halts before the segment's end [admission: "before the end"] *)
      exists st, HaltsBefore R endP (fun _ => True) c rc st /\
                 ob_pdf O st = pdf /\ ob_err O st = err /\
                 k_gamma_files K (k_files K (k_apply K a w)) (ob_files O st)
  | EndsRc rc0 w =>
      (* the same, with rc 0 iff rc0: rc's value, the PDF and the first error are not
         stated (version 12; review 11, R11F-1) *)
      exists rc st, HaltsBefore R endP (fun _ => True) c rc st /\ (rc =? 0) = rc0 /\
                    k_gamma_files K (k_files K (k_apply K a w)) (ob_files O st)
  | EndsAlt alts =>
      (* the same, the outcome ONE OF the alternatives, each as Ends or EndsRc says with its
         own files (version 13; review 12, R12K-1): the real outcome lies in one
         alternative's γ *)
      exists rc st, HaltsBefore R endP (fun _ => True) c rc st /\
        exists al, In al alts /\
          AltHolds (alt_map (fun w => k_files K (k_apply K a w)) al) rc (ob_pdf O st)
                   (ob_err O st) (ob_files O st)
  | Branches b bs =>
      (* ONE branch describes pdfTeX's run from c (version 14; review 13, R13K-1): either the
         run reaches the segment's end in that continuation's γ, with Post's conjuncts, or it
         halts before the end in that alternative (BrHolds); the premise is every continuing
         branch's capacities, as Post's is its own. Which branch is the run's need not be
         known: the fold follows every one (§8) *)
      Forall (BrCaps a c) (b :: bs) ->
      exists br, In br (b :: bs) /\ BrHolds endP a c br
  | Hole i j w_h k =>
      (* the j-th push from c, before the segment's end, of a parameter level holding
         argument i's tokens [admission: which push, and its tokens]; it is pushed in
         γ(a under w_h), at depth d. The continuation is kept from the first pop at
         depth d after the push, which is that level's own (lev_coherent_stmt).
         - j counts every push of a parameter level whose tokens decode equal to these:
           other macros' copies, and unrelated lists that happen to hold equal tokens
           (NFSS's shape names it, sl, n). So j depends on the use-site state as well as
           on the argument's tokens: \emph{x}'s execution is the 6th push (j = 5) in
           upright text; \emph{n}'s is the 7th (j = 6) in italic text, where \em's
           \upshape pushes NFSS's {n} first; \emph{it}'s is the 6th in upright text
           (review 4, FA-1; review 5, R5F-1). A case's constant j must therefore be
           guarded on that state. Any j that names a push of these tokens is
           admissible; that the kernel's j is the execution is its choice, and two
           arguments with equal tokens are told apart only by it (review 4, M4-8, A4).
         - The hole spans the LEVEL's life, not the argument's execution: the level is
           popped at the first get_next, back_input or macro_call that finds it
           exhausted. That can be mid-command (a number, dimen, glue or keyword scan, an
           optional space, \expandafter, \futurelet's second token, a macro whose
           arguments lie beyond), in main_loop's look-ahead with a ligature or kern
           pending (pdftex.web l.28952-28965), at back_input's cleanup for a \futurelet
           peek (l.8276-8277), or in macro_call's conserve-stack-space loop before a
           final macro's body is pushed (l.9358-9359); and at \end or \dump,
           final_cleanup pops every remaining level, exhausted or not (l.33520-33521).
           \aftergroup and \afterassignment tokens that the argument's LAST command
           inserts act after the pop; ones inserted earlier in the argument act inside
           it. So the
           argument's last command may finish in the continuation (review 3, F1, F8;
           review 4, FA-3, FA-6; review 5, R5F-3). *)
      exists arg c_h lv d,
        nth_error (sg_args u) i = Some arg /\
        NthAfter R (PushOf (arg_toks arg)) (fun x => hist_ok L R x /\ ~ endP x) j c c_h /\
        lev R c_h = Some (EvPush lv d) /\
        k_gamma K (k_apply K a w_h) c_h /\
        forall c_after, Until R (HoleEnd R d) (fun _ => True) c_h c_after ->
          forall a_after, k_gamma K a_after c_after ->
            SoundRes endP u a_after c_after (k a_after)
  end.

Definition FirstCase (c : conf R) (u : Seg (kSK K)) (cs : Summary (kG K) (kWr K) (kA K))
    (r : Res (kWr K) (kA K)) : Prop :=
  exists pre g post, cs = pre ++ (g, r) :: post /\ k_gmean K g c u /\
                     Forall (fun e => ~ k_gmean K (fst e) c u) pre.

Definition KeyHolds (key : Key (kSK K) (kAV K)) (c : conf R) : Prop :=
  Forall (fun p => k_av_gamma K (snd p) (fst p) (store R c)) (key_reads key).

(* Sound Σ (§2.2), KEYED BY READ SET: from every configuration at a boundary whose
   observations satisfy the key, where an occurrence of u starts, and from every abstract
   state describing it, the case it selects is kept. The occurrence predicate and γ are
   the kernel's, so "keyed by read set" binds only together with av_local_stmt and, for
   AI-0c's PASS and KILL, the Treatment of §10c. *)
Definition SoundEntry (key : Key (kSK K) (kAV K)) (cs : Summary (kG K) (kWr K) (kA K))
  : Prop :=
  forall B u c a r,
    k_sk_eqb K (key_kind key) (sg_kind u) = true ->
    KeyHolds key c -> k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    FirstCase c u cs r -> SoundRes (SegEnd (k_open K a) B u c) u a c r.

(* ---- obligations: what the theorems rest on ---- *)

Definition cache_sound_stmt : Prop :=
  forall key cs, In (key, cs) (k_cache K) -> SoundEntry key cs.

Definition key_agrees_sound_stmt : Prop :=
  forall a key c, k_key_agrees K a key = true -> k_gamma K a c -> KeyHolds key c.

Definition guard_sound_stmt : Prop :=
  forall g a u b B, k_geval K g a u = Some b ->
    forall c, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
      (k_gmean K g c u <-> b = true).

Definition cut_sound_stmt : Prop :=
  forall B a c, k_gamma K a c -> AtBoundary L R c ->
    match k_cut K B a with CutSeg u => k_occurs K B u c | _ => True end.

(* What the kernel says was just popped was popped, and it reports every pop at an open
   hole's depth, so the fold cannot pass a hole's own pop and resume at a later one
   (review 2, S1). It need not report pops at other depths (review 3, COMP-2), so a
   kernel may cut at the pop of an argument it runs inline. *)
Definition popped_exact_stmt : Prop :=
  forall a c, k_gamma K a c ->
    (forall d, k_popped K a = Some d -> HoleEnd R d c) /\
    (forall d, In d (k_open K a) -> HoleEnd R d c -> k_popped K a = Some d).

Definition segend_boundary_stmt : Prop :=
  forall B u c c', k_segend K B u c c' -> AtBoundary L R c'.

Definition depth_sound_stmt : Prop :=
  forall a c, k_gamma K a c ->
    exists lvs, l_stack L (store R c) = Some lvs /\ List.length lvs = S (k_depth K a).

Definition cap_ok_sound_stmt : Prop :=
  forall a d c, k_cap_ok K a d = true -> k_gamma K a c -> caps_complete d /\ caps_fit d c.

(* AI-7's stack events agree with the stack's HEIGHT on every step of a job: a push at
   depth d goes from d levels to d+1, a pop at depth d from d+1 to d, and a step with no
   event keeps the height. Only heights: pdfTeX changes the top level's fields in place
   inside push_input/begin_token_list, begin_file_reading/start_input, back_input's
   callers and show_context's walk, so comparing the levels' identities would force
   AI-7's step to be atomic over each such window (review 3, PORT-M1, COMP-4). Quantified
   over reachable configurations only, so unreadable states never reached are free. The
   step condition itself is HeightStep (§4), which ObsAdmissible also asks on part (3)'s
   invariant. *)
Definition lev_coherent_stmt : Prop :=
  forall x c c1, Reach R (start R x) c -> step R c = SNext c1 -> HeightStep L R c c1.

(* Per-pass start states (§2.4, §5): for every file system the abstract files allow, the
   pass's run of the WORLD's job reaches the body start in γ(a0). No history condition
   on the way: history is fatal_error_stop during initialization (pdftex.web l.33384,
   then spotless at l.33402; review 2, S2); under -halt-on-error any error halts. The
   body start is the kernel's predicate: nothing here says it is \begin{document}
   (review 3, L3). *)
Definition a0_sound_stmt : Prop :=
  forall d cfg B f fs a,
    k_parse K d = Some (cfg, B) -> k_gamma_files K f fs -> k_a0 K cfg f = Some a ->
    exists c, Until R (k_body_start K cfg B) (fun _ => True) (start R (pass_io W d fs)) c /\
              AtBoundary L R c /\ hist_ok L R c /\ k_gamma K a c.

Definition init_files_sound_stmt : Prop :=
  forall d cfg B, k_parse K d = Some (cfg, B) ->
    k_gamma_files K (k_init_files K cfg) (io_fs (w_doc_io W d)).

Definition parse_installed_stmt : Prop :=
  forall d cfg B, k_parse K d = Some (cfg, B) -> Installed E W (k_inst K cfg) d.

Record Obligations : Prop := mkObligations {
  ob_fuel : fuel_monotone_stmt E;
  ob_ai7 : ai7_agrees_stmt E R;
  ob_lev : lev_coherent_stmt;
  ob_cache : cache_sound_stmt;
  ob_keys : key_agrees_sound_stmt;
  ob_guard : guard_sound_stmt;
  ob_cut : cut_sound_stmt;
  ob_popped : popped_exact_stmt;
  ob_segend : segend_boundary_stmt;
  ob_depth : depth_sound_stmt;
  ob_caps : cap_ok_sound_stmt;
  ob_a0 : a0_sound_stmt;
  ob_init : init_files_sound_stmt;
  ob_inst : parse_installed_stmt }.

(* ---- design requirements: stated, not needed by §10's theorems (page_segments_stmt is
   needed, since version 11, by Proofs.v's treatment_outside_if_page_split) ---- *)

(* A read-set location's meaning: an abstract value constrains a state only through the
   location it was read at. This is what "keyed by read set" means; soundness does not
   need it (SoundEntry is quantified over KeyHolds whatever it means), reuse does. *)
Definition av_local_stmt : Prop :=
  forall av l s1 s2, obs_agree l s1 s2 -> (k_av_gamma K av l s1 <-> k_av_gamma K av l s2).

(* The engine's argument scans in a segment agree with the kernel's declarations: the
   tokenization-time table for shape-tested and copied arguments (guards and Copy rely on
   the tokens, the composition does not).
   - [arg_scan] = Some n: the n-th scan after the segment's start stores this
     argument's tokens (ArgScanned), AND every scan in the segment that tokenized these
     tokens meets the declared table (TokScansHold). Version 6 checked the table only at
     the scan [Some n] names, so naming a later token-list re-scan of equal tokens left
     the file scan's table unstated (review 6, R6C-4; Holes.v test 8).
   - [arg_scan] = None, "scanned before this segment began": no scan in the segment
     that stores these tokens tokenized any of them (NoTokScan). So a kernel cannot
     declare None for an argument whose tokens the engine tokenizes during a scan in the
     segment, whatever was pushed before (review 4, M4-4; review 5, R5C-1, R5M-3), and
     whatever is on top when the scan ends (review 6, R6M-5; Holes.v test 7). A token
     tokenized inside the segment but BEFORE the scan that stores it (exception (1)
     below) does not count (review 7, R7C-4 (b)).
   Both rules tie by tokens, so they also refuse a truthful declaration when another
   argument with equal tokens is tokenized in the same segment under another table; the
   kernel then cuts the segment there (completeness only).
   What is still NOT stated (NOTE.md §6): (1) a look-ahead token made by \futurelet or
   \@ifnextchar before the scan began and scanned from a backed-up list, for Some and
   None alike (no TokScan sees it: the scan that stores it tokenized nothing); (2) a line
   next_line loaded, with its \endlinechar, before an assignment to \endlinechar (review
   3, F7, L4); (3) a delimited argument mixing tokens of a token-list level, made earlier,
   with tokens from the file: the scan is a TokScan, and the table is checked at its end,
   which is right for the file's tokens only (review 4, FA-9); (4) the table of an
   argument scanned before the segment, whose tokens are checked where a hole pushes
   them; (5) anything about an argument the kernel does not list, or lists with tokens no
   scan stores. Such an argument binds nothing, since no hole and no copy can be stated
   on it (holes tie by PushOf of the listed tokens, copies by flatten). \everyeof is now
   covered. *)
Definition args_scanned_stmt : Prop :=
  forall B u c a, k_gamma K a c -> AtBoundary L R c -> k_occurs K B u c ->
    forall i arg, nth_error (sg_args u) i = Some arg ->
      let endP := SegEnd (k_open K a) B u c in
      match arg_scan arg with
      | Some n => (exists c_s, ArgScanned endP n arg c c_s) /\ TokScansHold endP arg c
      | None => NoTokScan endP arg c
      end.

(* γ keeps every Copy it records: the token list in mem decodes to the template, so a
   shipout or .aux read executes exactly those tokens. Consumed by output-routine
   summaries' design, not by the theorems. *)
Definition gamma_copies_stmt : Prop :=
  forall a c, k_gamma K a c ->
    forall cid cv, In (cid, cv) (k_copies K a) ->
      exists p ts, k_copy_ptr K c cid = Some p /\ l_toklist L (store R c) p = Some ts /\
                   decode L (store R c) ts = Some (flatten cv).

(* The page builder is a segment of its own: from build_page's entry to its return. And
   (version 11; review 10, R10F-3) NO SEGMENT PASSES A PAGE BUILDER ENTRY STRICTLY INSIDE
   IT, its holes included: where γ describes a configuration at build_page's entry, the
   kernel has no hole open there and resumes none (k_open is empty, k_popped is None).
   Without its holes a segment already stops there: SegEnd (§9) lists PageStart, so every
   Post's Until, every Hole's push and every Ends's HaltsBefore ends at the first entry
   after the segment's start [R: SegEnd's second disjunct]. Only a hole can span one: an
   argument's level pushed before the entry and popped after it, whose continuation is
   sound only on configurations its own push reaches. With this conjunct the fold resumes
   every page builder entry after its start at a top-level boundary, with no frame
   (Proofs.v, main_trace), so a twin of that entry is decided by the same fold from there
   (treatment_outside_if_page_split). Version 10 stated the first conjunct only; under it a
   kernel that holds a hole open across a split entry is a treatment that decides the
   document (Sentinels.v §G, page_weak_rest). What a kernel gives up [I]: it may still run
   such an argument inline and cut at its push and at its pop (popped_exact_stmt asks it
   to report pops at its OPEN holes' depths only), the continuation becoming the summary of
   the segment that starts at the pop. *)
Definition page_segments_stmt : Prop :=
  (forall B u c c', PageStart R c -> (k_segend K B u c c' <-> PageEnd R c')) /\
  (forall a c, k_gamma K a c -> PageStart R c -> k_open K a = [] /\ k_popped K a = None).

Definition world_clears_stmt : Prop :=
  forall d fs, io_fs (pass_io W d fs) = w_clear W d fs.

(* Version 13 (review 12, R12C-1 = R12W-1; brief §2): the analogue of page_segments_stmt's
   second conjunct at DECISION RETURNS: no segment passes a decision return strictly inside it,
   its holes included. Without its holes a segment already stops at the first one after its
   start: SegEnd (§9) lists DecRet, so every Post's Until, every Hole's push and every end's
   HaltsBefore ends there [R: SegEnd's last disjunct]. With this one the fold resumes every
   decision return a pass reaches after the kernel's body start at a TOP-LEVEL boundary, with
   no frame open (Proofs.v, dec_trace, dec_no_frames, dec_fold_state: every decision return
   that pdfTeX's run of a pass reaches is a fold state of every kernel run, for a kernel that
   also meets DecAfterBody): so a twin of that return, which γ holds
   there by ObsClosed, is decided by the same fold from there (Proofs.v, lmain, pass_meaning).
   It is a DesignRequirement, as dr_page is: §10's theorems do not need it, PASS and KILL do.
   What a kernel gives up [I]: holding an argument's hole open across a paragraph that ends
   inside the argument (an \mbox{\parbox{..}{..}}); it may still run such an argument inline
   and cut at its push and its pop, as for the page builder (page_segments_stmt). The
   page-builder segment rule itself is unchanged: the triggering summary stops at build_page's
   entry; the segment from the entry ends at the first D2 return inside build_page, if there is
   one before its return, and the segments from there are the kernel's (k_segend), fire_up's
   packaging and the output routine's tokens among them. *)
(* Version 14 (review 13, R13P-1; brief §2): and at DECISION CALLS (the second disjunct): no frame
   is open where a span starts, so the fold resumes every call a pass reaches after the body start
   at a top-level boundary too (Proofs.v, call_trace, call_no_frames), where the case it selects
   must cover every outcome of the call (CallsCovered, §10c; Proofs.v, lmain). What a kernel
   gives up [I]: holding an argument's hole open across a paragraph's line breaking, a page
   builder's break test or a \vsplit; it may run such an argument inline, as above. *)
Definition dec_segments_stmt : Prop :=
  forall a c, k_gamma K a c -> DecRet R c \/ DecCall R c -> k_open K a = [] /\ k_popped K a = None.

(* Version 14 (review 13, R13P-1; brief §2): NO KERNEL SEGMENT END LIES STRICTLY INSIDE A DECISION
   SPAN: a segment that starts at a decision call ends, by the kernel's own k_segend, only at a
   decision return. With dec_segments_stmt (no hole open at a call) the first SegEnd after a call
   is then a decision return, a decision call or a page builder entry (Proofs.v, call_segend), and
   on pdfTeX's run that is the span's own return or a halt inside the span [R: dcall's prose, §3:
   spans do not nest and hold no page builder entry]. So the case at a call describes the span,
   and its continuing branches' γ the span's return, which is where CallsCovered (§10c) asks the
   other outcomes' returns to lie. A DesignRequirement, as dr_page is: no theorem of Proofs.v
   needs it (pass_meaning's proof does not ask where a continuing branch's γ lies); it makes "the
   case at a call describes its span" a Coq fact. A kernel meets it by cutting nowhere inside a
   span [I]. *)
Definition call_segments_stmt : Prop :=
  forall B u c c', DecCall R c -> k_segend K B u c c' -> DecRet R c'.

Record DesignRequirements : Prop := mkDesign {
  dr_av_local : av_local_stmt;
  dr_args : args_scanned_stmt;
  dr_copies : gamma_copies_stmt;
  dr_page : page_segments_stmt;
  dr_world : world_clears_stmt;
  dr_dec : dec_segments_stmt;
  dr_call : call_segments_stmt }.

(* Version 13's DesignRequirements, without call_segments_stmt, for the version 12 and version 13
   records (§10b's *12 and §10d's *13 statements): their toys make each decision call its own
   return (dcall = dret, §10b's twin13), so a kernel segment from a page builder entry that is
   also such a call ends at the page builder's return, which call_segments_stmt would refuse
   (Sentinels.v §G's K0p, K1p). *)
Record DesignRequirements13 : Prop := mkDesign13 {
  dr13_av_local : av_local_stmt;
  dr13_args : args_scanned_stmt;
  dr13_copies : gamma_copies_stmt;
  dr13_page : page_segments_stmt;
  dr13_world : world_clears_stmt;
  dr13_dec : dec_segments_stmt }.

(* ======================================================================== §10 theorems *)

(* One pass is exact where the kernel ends it, from every file system its abstract files
   allow: the triple exactly where the kernel states it (PEnded), whether rc is 0 where it
   states only that (PEndedRc; version 12, review 11, R11F-1), one of the alternatives where
   it states a set (PEndedAlt; version 13, review 12, R12K-1), and the files in γ every way.
   The first conjunct is version 11's statement. *)
Definition kpass_exact_stmt : Prop :=
  Obligations ->
  (forall d cfg B f rc pdf err f',
    k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = PEnded rc pdf err f' ->
    forall fs, k_gamma_files K f fs ->
      exists fs', Pass E O W d fs (PO rc pdf err fs') /\ k_gamma_files K f' fs') /\
  (forall d cfg B f rc0 f',
    k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = PEndedRc rc0 f' ->
    forall fs, k_gamma_files K f fs ->
      exists rc pdf err fs', Pass E O W d fs (PO rc pdf err fs') /\ (rc =? 0) = rc0 /\
                             k_gamma_files K f' fs') /\
  (forall d cfg B f alts,
    k_parse K d = Some (cfg, B) -> kpass L R K cfg B f = PEndedAlt alts ->
    forall fs, k_gamma_files K f fs ->
      exists rc pdf err fs', Pass E O W d fs (PO rc pdf err fs') /\
        exists al, In al alts /\ AltHolds al rc pdf err fs').

Definition is_outside (v : KVerdict) : bool :=
  match v with KOutside _ => true | _ => false end.

(* §2.3's static_decider_exact, over EVERY document. *)
Definition static_decider_exact_stmt : Prop :=
  Obligations ->
  forall d, is_outside (decide_doc L R K d) = false ->
    (decide_doc L R K d = KReady <-> exists e, Protocol E O W d VCompiles e) /\
    (forall rc pdf err,
       decide_doc L R K d = KNotReady rc pdf err <-> Protocol E O W d (VFails rc pdf) err).

(* The pdflatex corollaries, over ADR-015's world premise. The oracle is indexed by the
   installation its runs were made on, and the corollary is about the oracle on the
   installation the kernel names; that the index is true of the runs is trusted (NOTE.md
   §5; review 4, M4-3). The index is a label: Installed and ob_inst fix it from E, W and d.
   The premise is FaithfulEngine, for every installed document (review 5, R5M-6). *)
Definition static_ready_iff_pdflatex_stmt : Prop :=
  forall oracle : Installation -> Doc -> OracleOut -> Prop,
    Obligations ->
    forall d cfg B, k_parse K d = Some (cfg, B) ->
      FaithfulEngine E O W (k_inst K cfg) (oracle (k_inst K cfg)) ->
      (decide L R K cfg B = KReady ->
         forall v, oracle (k_inst K cfg) d (OVerdict v) -> v = VCompiles) /\
      (oracle (k_inst K cfg) d (OVerdict VCompiles) -> is_outside (decide L R K cfg B) = false ->
         decide L R K cfg B = KReady).

Definition static_not_ready_pdflatex_stmt : Prop :=
  forall oracle : Installation -> Doc -> OracleOut -> Prop,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      FaithfulEngine E O W (k_inst K cfg) (oracle (k_inst K cfg)) ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall v, oracle (k_inst K cfg) d (OVerdict v) -> v = VFails rc pdf.

(* "Exactly why", against the real log (review 2, L-C3). *)
Definition static_cause_pdflatex_stmt : Prop :=
  forall oracle_cause : Installation -> Doc -> option ErrInfo -> Prop,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      FaithfulCause E O W (k_inst K cfg) (oracle_cause (k_inst K cfg)) ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall e', oracle_cause (k_inst K cfg) d e' -> e' = err.

(* The same three from agreement at d alone, which is all their proofs use (review 4,
   M4-5). Document by document this premise and the conclusion coincide whenever the
   kernel decides d (review 5, R5M-6): for a document nobody has run, what the corollary
   says about pdflatex comes from FaithfulEngine, or from running the oracle on it. *)
Definition static_ready_iff_at_stmt : Prop :=
  forall oracle : Installation -> Doc -> OracleOut -> Prop,
    Obligations ->
    forall d cfg B, k_parse K d = Some (cfg, B) ->
      OracleAgreesAt E O W (k_inst K cfg) (oracle (k_inst K cfg)) d ->
      (decide L R K cfg B = KReady ->
         forall v, oracle (k_inst K cfg) d (OVerdict v) -> v = VCompiles) /\
      (oracle (k_inst K cfg) d (OVerdict VCompiles) -> is_outside (decide L R K cfg B) = false ->
         decide L R K cfg B = KReady).

Definition static_not_ready_at_stmt : Prop :=
  forall oracle : Installation -> Doc -> OracleOut -> Prop,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      OracleAgreesAt E O W (k_inst K cfg) (oracle (k_inst K cfg)) d ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall v, oracle (k_inst K cfg) d (OVerdict v) -> v = VFails rc pdf.

Definition static_cause_at_stmt : Prop :=
  forall oracle_cause : Installation -> Doc -> option ErrInfo -> Prop,
    Obligations ->
    forall d cfg B rc pdf err, k_parse K d = Some (cfg, B) ->
      CauseAgreesAt E O W (k_inst K cfg) (oracle_cause (k_inst K cfg)) d ->
      decide L R K cfg B = KNotReady rc pdf err ->
      forall e', oracle_cause (k_inst K cfg) d e' -> e' = err.

(* AI-0c part 2's PASS clause "0 contradictions with the oracle on the battery". *)
Record Witness : Type := mkWitness { w_doc : Doc; w_grade : OracleOut }.

Definition agrees_with (v : KVerdict) (g : OracleOut) : Prop :=
  match v, g with
  | KOutside _, _ => True
  | _, (OTimeout | ORefused) => True
  | KReady, OVerdict VCompiles => True
  | KNotReady rc pdf _, OVerdict (VFails rc' pdf') => rc = rc' /\ pdf = pdf'
  | _, _ => False
  end.

Definition ai0c_no_contradiction_stmt (battery : list Witness) : Prop :=
  forall w, In w battery -> agrees_with (decide_doc L R K (w_doc w)) (w_grade w).

End Judgement.

(* ======================================================================== §10b treatment *)

(* VERSIONS 13 AND 14 (reviews 12, 13; brief §0, §2). This section is version 12's text, and the
   statements it introduces are version 12's, kept under *12 names (ObsAdmissible12, ObsClosed12,
   Treatment12, ai0c_pass12_stmt, ai0c_kill12_stmt, ai0c_kill12_v_stmt) for Sentinels.v's
   sections A, B and E as version 12 records (A and B are also ported to version 14 there) and
   the version-12 records in §D and §F (reloc_pass12, wide_reloc_flip12); §10c states version
   14's PASS and KILL under the same names without the 12, §10d version 13's as *13 records.
   - version 13: twin was two returns of one decision call, and the bounds used twinD under its
     pdfTeX_L (LReach13: R's step and the jump from a decision RETURN to a twinD13); version 14:
     dout gives a decision CALL's outcomes, its returns and its halts (§3), pdfTeX_L jumps from
     a call to a doutD return and a run ends at a DHalt too (LStep, LEnds), Inv is what it reaches;
   - SegEnd lists decision returns (version 13) and calls (version 14), dec_segments_stmt empties
     the frames there, so every decision call after the body start is a fold state of every
     kernel run (dec_fold_state);
   - a treatment's body start comes before every decision call of its passes (DecAfterBody;
     version 13's: every return), and its case at every call covers every outcome (CallsCovered);
   - PASS MEANS that every pdfTeX_L run of a member's protocol grades as the treatment says
     (pass_meaning_stmt; Proofs.v, pass_meaning), and the KILL is a DecisionSplit (two outcomes of
     one decision call grade differently), its every-treatment-Outside conjunct a theorem
     (kill_of_decision_split). BodySplit and PageSplit are retired from the KILL: under twinD
     they need a decision return at a page builder entry, or at every boundary where a body
     could start, which dret never gives (Proofs.v, page_split_needs_dec13, body_split_needs_dec13).
   Where the bullets below say "twin", "Reached" or a split, they describe version 12.

   What AI-0c's PASS (3) and KILL quantify over (row AI-0c of §8.2; reviews 3 H1, 4, 5, 6,
   7). §10's theorems hold for EVERY kernel that meets the Obligations, an
   engine-simulating one included, so "a sound treatment exists" is met trivially and "the
   only sound treatment is Outside" can never fire against such a kernel. The KILL's own
   words name the restriction: "without concrete layout". A TREATMENT is a kernel that
   (a) meets the Obligations and the DesignRequirements;
   (b) starts its body no LATER than the STATEMENT's body start (Pinned);
   (c) has γ, occurrence predicate and cached keys closed under part (3)'s observer
       equivalence [same_obs], on part (3)'s invariant [Inv], toward every twin from
       which the model halts (ObsClosed).
   PASS (3) also asks, of each member it lists, that the member's twins halt wherever its
   passes do (TwinsHalt): there the closure of (c) is unrestricted.
   - THE BODY START (review 5, R5M-1; review 6, R6C-1, R6M-1, F6-1, F6-2, R6M-6). A kernel
     that chose its own body start could put it after the last page is shipped and
     compute everything before it in k_a0: PASS (3) was then met by an engine run, and
     the KILL could not fire on any document that compiles. The statement's body start
     (BodyStart) is any configuration at which the main file's level (the file level
     DIRECTLY over the terminal, under ANY levels above it) has (line, column) at or past
     the END of the unique literal `\begin{document}` of d_main (body_pos). A run's first
     such configuration is the one produced by the step that reads the literal's `}`
     while \begin's argument is scanned [R: \begin is \protected\def\begin#1, latex.ltx
     l.15951; get_x_token calls macro_call before it returns, pdftex.web l.9192-9205,
     review 6 F6-2]. So the latest pinned body start is the last boundary up to that
     configuration: at the latest the pop of a backed-up `\begin` (when a preamble
     command's \@ifnextchar peeked it, as \@fileswith@ptions does after a package's
     name, latex.ltx l.19421-19424), otherwise the dispatch before `\begin` is fetched;
     in either case before \begin's body, env/document/before, \document, the .aux read
     and the begindocument hooks (scoping §2.4 (i); review 7, R7C-4 (c), R7F-5). Version 6
     asked for a Bnd, which only backed-up lists may cover: its body start first held
     after \document's hooks and the .aux read (F6-2). A pinned kernel's body start comes
     no later than that on every pass its abstract files allow; it may come earlier, so a
     document that fails in its preamble can still be decided from a preamble boundary.
   - NO PAGE-BUILDER CLAUSE. Version 6 also forbade a page builder entry before the body
     start. Every standard class enters build_page while it loads [M, review 6:
     review6/completeness/tex/pre2.log and pre3.log: article.cls l.274, a blank line,
     and l.640, where \onecolumn's \clearpage fires \output], so that clause forced every
     pinned kernel to start inside \documentclass (R6C-1, R6M-1, F6-1). The literal alone
     stops R5M-1's late start. Every page builder entry after the body start is a
     segment end (SegEnd), so it passes through a γ closed under [same_obs]. Version 11
     (review 10, R10F-3) checked this sentence against Coq: it rests on SegEnd's second
     disjunct (§9), not on page_segments_stmt, whose version 10 form said only that a
     segment STARTING at a PageStart ends at a PageEnd; so no Post, Hole push or Ends runs
     past an entry [R], and the fold resumes there in a state whose γ holds the entry
     (Proofs.v, main_trace, proved). What version 10 did not have is that the entry is a
     TOP-LEVEL boundary: a hole open across it keeps a frame whose continuation is sound
     only on its own push's run, so a split there did not make a treatment Outside
     (Sentinels.v §G, page_weak_rest). page_segments_stmt's second conjunct closes that, and
     treatment_outside_if_page_split uses it.
   - THE LITERAL'S COLUMN (review 7, R7F-1). BodyStart compares the main file's column,
     loc - start in TeX's BUFFER, with body_pos's column, which counts FILE BYTES. They
     differ when the buffer is changed before the literal on its line, and pdfTeX changes
     it there in one way [R]: an expanded code (^^A, ^^41) in or just after a
     control-sequence name is reduced IN PLACE and the rest of the line shifts left two
     or three places (pdftex.web l.8675-8678 and l.8700-8726, "If an expanded code is
     present", used again by the scan ahead, l.8728-8737). Its trigger is
     buffer[k] = buffer[k-1] with that byte's catcode sup_mark: a reduction needs two
     consecutive EQUAL bytes, whatever byte has catcode 7, and it can create a new pair
     only from one. Nothing else moves positions before the literal on its line [R]: a
     line is read at buffer[start..] with line := 1 for a file's first line (l.12587-12594)
     and incr(line) for the next (l.8827-8869), lines ending at LF, CR or CR LF
     (texmfmp.c input_line, l.2616-2617, l.2652-2658); input_ln strips trailing spaces
     only, at the line's end (pdftex.web l.1084-1103, texmfmp.c l.2661-2668), and its
     xord loop keeps the length (texmfmp.c l.2670-2674; the pinned pdflatex format is
     made with cp227.tcx, fmtutil.cnf l.79, whose 131 entries all map a byte to itself
     [R: local TL2026's copy]); firm_up_the_line moves the line only when pausing > 0 and
     interaction > nonstop_mode (l.8874-8888), and the oracle runs nonstopmode; the first
     line's %& is parsed from a separate read of the file (texmfmp.c parse_first_line,
     l.2128-2196), so it moves no column, but it can pick ANOTHER format and a TCX file
     (below, (d)), and then the pinned format and its identity xord do not hold: they hold
     only WITHOUT a `%&` first line (review 8, R8F-3); the terminal's `**main.tex` line lies
     below the main file's own start (begin_file_reading sets start := first, l.8319-8329);
     the UTF-8 BOM is skipped on WIN32 only (texmfmp.c l.2581-2611), not on the oracle's
     Linux, so its bytes count as columns; the normal sup_mark branch moves loc, not the
     buffer (l.8643-8657). So body_pos is None (GRAY) when
     (a) the literal's line, from its start up to and including the literal's first
         byte, holds two consecutive equal bytes: exact for the shift, conservative
         otherwise. `\usepackage{hyperref}\begin{document}` is GRAY by its `pp`, and so
         is review 7's hat0.tex by `\foo`'s `oo`; the cost on a corpus is unmeasured;
     (b) a `%` byte comes before the literal on its line: the literal is in a comment,
         or follows `\%`; GRAY either way, which is conservative;
     (c) d_main also holds another spelling of the environment's start: `\begin`, then
         one or more spaces, tabs, CRs, LFs or `%`-comments to their line's end, then
         `{document}` (review 7, R7C-2, R7F-6). `\begin{ document}` is not one: its
         argument is ` document`, another environment, so it does not make d GRAY;
     (d) d_main's first line begins with `%&` (review 8, R8F-3). texmfmp.c calls
         parse_first_line on the main input file when texmf.cnf's parse_first_line is
         set and no format or no TCX was named on the command line (l.984-987; local
         TL2026's texmf-dist/web2c/texmf.cnf l.746 sets parse_first_line = t, unset
         only for tex and initex at l.752-753 [R]; the pinned image's copy is unchecked
         here; the oracle's argv names neither); its test is first_line[0] == '%' &&
         first_line[1] == '&' (l.2138) on kpathsea's read_line, which reads up to the
         first LF or CR and silently drops NUL bytes (kpathsea/line.c l.57-61). The line
         may name a format, which is loaded instead of the pinned one (texmfmp.c
         l.2155-2171), and a TCX by -translate-file or --translate-file (l.2175-2193),
         whose xord replaces the format's (tex.ch l.4703-4707) [R: texk/web2c of
         ~/.cache/lp-spike-h1/src]. Then neither rule (a)'s identity xord nor the pinned
         format holds, so d is GRAY whatever the line names (conservative where it names
         nothing loadable). By the same test a leading space, a UTF-8 BOM (on Linux) or a
         line end (CR or LF) before the `%&` leaves the line unparsed, and a NUL before
         it does not (the bp_pct_amp tests of §11). The oracle's graded argv is an
         allow-list that refuses a format selector and -translate-file on the command
         line (15c59737:scripts/tools/_oracle.py l.629-652, check_engine_argv l.677-700
         [R]); it does not see this in-file route: that is for the oracle and World
         owners (NOTE.md §6), outside AI-0c.
   - GRAY BY THE LITERAL. body_pos is also None when the literal is absent from d_main or
     occurs in it twice or more: the literal only in an \input file or built by
     \csname, a commented copy on another line, filecontents or verbatim examples of it,
     a second literal after \end{document} (review 7, R7F-6). No pinned kernel decides
     such a document (Pinned's first conjunct, which pinned_needs_body_start restates),
     so it is neither a PASS member nor a KILL witness.
   - THE LATE-LITERAL RESIDUAL. A body begun before its literal is reached (by \csname
     document\endcsname, or by a `\begin{document}` in an \input file, with the unique
     literal later in d_main: after \end{document}, never executed) leaves the pin loose
     on that document: no configuration before the body is a BodyStart, so Pinned does
     not bound it. KILL side: conservative, since a loose pin only admits more treatments
     and so makes the KILL harder. PASS side: ai0c_pass_stmt asks ReachesBody of every
     listed member: a BodyStart on its first pass AND on every pass its kernel's abstract
     files allow, so a later pass whose files (written by pass 1) hold the body is covered
     too (review 7, R7C-2, R7F-7). A kernel that decides d runs that later pass (Proofs.v,
     decided_kpass_next), and Sentinels.v's two-pass toy, whose second pass never reaches a
     BodyStart, has its PASS refuted by this clause alone (two_pass_refuted,
     only_every_pass_fails; review 8, R8C-2, R8F-4). [I] ReachesBody does not exclude a
     literal the run passes only AFTER the real body began: one skipped inside \iffalse
     after a body begun by \csname. There the pin is loose up to that literal on both sides,
     and part (3) must keep such documents out of PASS (3)'s members. Version 7's other
     example of this class, the real begin written `\begin {document}` with the unique
     literal in a later comment, is GRAY by (c) since version 8.
   - THE EARLY-LITERAL RESIDUAL (review 7, R7F-6). A unique literal the run passes BEFORE
     the real body starts, without executing it: skipped inside \iffalse, in a macro
     body (\newcommand, \typeout's text), or in a comment made by a catcode-14 byte other
     than `%`, while the real begin is in an \input file, is \csname document\endcsname,
     or is spelled with bytes (c) does not list (a catcode-9 byte, a ^^ notation, an
     active character). A comment is skipped by loc := limit + 1 (pdftex.web l.8596,
     l.8625-8627), so the main file passes the literal's end at once. There the pin lands
     too EARLY: a treatment must start its body in the preamble. KILL side: NOT
     conservative (fewer kernels are Pinned, so fewer treatments need be Outside, and the
     KILL is graded over preamble twins). PASS side: harder. Part (3) must keep such
     documents out of KILL witnesses as well as out of PASS members.
   - [same_obs] is §3.1's observer equivalence, a parameter part (3) fixes. It must be
     ADMISSIBLE: an equivalence (review 5, R5M-7) that relates every two configurations
     of Inv that are twins keeping what it keeps (adm_obs_lower over twinK; review 7, R7F-2;
     version 12), relates two configurations of Inv only if a chain of such twins joins them
     (adm_obs_upper: the reflexive, symmetric and transitive closure of twinK; review 8,
     R8F-2), and keeps (Keeps, adm_keeps) what the
     Obligations read at a configuration of γ and what the Layout names outside node
     lists: the dispatch SHAPE (big_switch or reswitch, and the reswitch's cmd, but not
     chr or cs, which with e-TeX's sparse registers can be a mem pointer), lev's shape
     (push or pop, and the depth, which popped_exact reads), pb's VALUE (an entry and a
     return are not related; review 6, R6M-7), the input stack's shape (level kinds,
     token types, height), whether history lets the run go on (hist_ok, which every Post
     needs where it starts), every \catcode and \endlinechar (eqtb entries, which node
     lists do not change; review 6, R6C-5). Under version 11's twin a twin could differ in
     them where an output routine's run assigns them differently on two layouts (review 11's
     cq0/cq1, an \ifdim\pagetotal test around \catcode64=11), and version 11's bounds,
     over every twin, then left no pair admissible for any document (R11F-2, R11X-1: not
     a question of measurement, since ObsAdmissible ranges over every document); version
     12's bounds used twinK, which left such a pair out (since version 13 the assignment is
     downstream of a decision return, the twin's own run's: §3, §10c; Sentinels.v §I's
     cq_kill). It need NOT keep pointers, positions, unread
     tokens, level labels, scan's pointer or history's value (review 5, R5C-2): those
     differ between configurations whose node lists differ, since tokens and character
     nodes share one free list (pdftex.web l.3117-3157, l.9100, l.28850), and box
     warnings change history. A [same_obs] that forgot a kept item would leave only
     degenerate treatments.
   - [Inv] is part (3)'s INVARIANT (review 6, R6C-2, R6M-2, F6-3, A6-1): every pass starts
     in it, step keeps it, on every step from it the stack's height is coherent
     (HeightStep), it contains every twin (twinK) of a reached configuration (adm_inv_lower;
     review 7, R7F-2), and it holds nothing else: every configuration of Inv is reached by
     a run from a reached configuration or from one of its twins (twinK; adm_inv_upper; review 8,
     R8F-2). So Inv is NOT a free parameter: it is exactly that set (Proofs.v,
     inv_determined), fixed by [twin], and part (3) chooses only [same_obs]. Proofs.v's
     run lemmas hold from any configuration of Inv, not only from one job's reached ones,
     and Inv contains every reached configuration (reached_inv). Inv is MEANT to contain
     unreached twins: io_fs never changes along a
     run (Values.v has no setter for it, l.192-204), so a REACHED twin of c that shares
     c's io lies on c's own deterministic run, and version 6's split over reached twins
     could not hold for pdfTeX under any io-keeping [same_obs] (review 6's
     no_reached_split; Split.v got its twin only because its toy erased the text from
     the io).
   - CLOSURE ONLY TOWARD HALTING TWINS (ObsClosed; review 6, R6M-3; review 7, R7C-1). In
     ObsClosed a twin from which the model is Stuck, or never halts, binds nothing, and
     BodySplit asks that both runs halt: on the KILL side a Stuck twin cannot split a
     class. That restriction alone lets a treatment read forgotten state wherever the
     twins that would tell it apart are Stuck or diverge, and PASS (3) then rests on the
     MODEL being Stuck on an unreached twin: review 7's R7StuckPass proved PASS on a d0
     under the very (Inv, same_obs) under which Split.v's KILL fires on d0 when that twin
     halts (Sentinels.v ports it and refutes it in the build: stuck_pass_refuted,
     only_twins_halt_fails). So PASS (3) asks, per member and exactly where the kernel
     decides it, that every Inv twin of a configuration from which the model halts, reached
     on a pass the protocol may run on the member (KPass), halts too (TwinsHalt). There
     ObsClosed is the unrestricted closure (Proofs.v, closed_on_member,
     pass_closed_on_members), and the unrestricted closure always implies ObsClosed
     (obs_closed_weaker), so the restriction only ADDS treatments: the KILL side stays
     conservative toward Stuck twins. A member with a Stuck twin cannot be listed: F21's
     grading precondition (the translator's sites the model is Stuck on) is a Coq obligation
     on each member, TwinsHalt, and not a statement about the battery's reach. It is not
     global: a layout-dependent loop in one document forbids no other document's PASS.
   - WHAT CLOSURE BUYS (Proofs.v, treatment_outside_if_split): a treatment is Outside on
     d whenever, on some pass the protocol runs on d, every boundary where its body could
     start (NotLate) has a twin in Inv, related by [same_obs], whose GRADED outcome differs
     (BodySplit). So the KILL fires there (kill_of_split; Split.v builds one over a twin
     that no run reaches). THE GRADED OUTCOME (version 12; review 11, R11F-1): the run from
     each configuration halts, and the protocol goes on as LoopRel does, from the files
     that run leaves, to the (verdict, cause) the oracle grades (GradedIn, below): after a
     pass of the loop (PassRole RLoop k) it confirms or retries, and on the confirming pass
     (RConfirm) the run's own (rc, pdf) is the verdict. Version 11 compared the FIRST
     pass's (rc, pdf, err), which the protocol never grades: so it counted a split in an
     error the protocol throws away (review 11's lo0/lo1, NOTE.md §6; Sentinels.v §H (a)),
     and it missed a split that shows only through a later pass's files, which the graded
     outcome counts (Sentinels.v §H (b)). The split may be on ANY pass the protocol runs
     (RunsAs), not only the first [I from R: where no pass writes a file every pass of d is
     the same run, so a first-pass twin is followed by passes that behave as d's own and,
     whatever its rc, gets d's graded outcome: with the first pass alone, none of the toys
     (Split.v, Sentinels.v §C, §F, §G) had a split; the confirming pass's own outcome is
     graded, and it has twins like every pass]. On real
     LaTeX BodySplit FAILS (review 10, R10F-3) [I from M: review 10's constructed
     startstate.tex and box27.log found only \@arstrutbox laid out before
     \documentclass]: under version 12's twin, aligned on the input (A1)-(A3), the twins
     of a pass's first boundary had consumed the same input and differed only in
     what layout has done before it, so a document that does not read that box before a
     tabular has no split there, and kill_of_split cannot fire on it. Version 11's route is
     a split at ONE page builder entry after the body start (PageSplit; Proofs.v,
     treatment_outside_if_page_split and kill_of_page_split, proved with nothing admitted):
     the fold resumes every such entry at a top-level boundary (page_segments_stmt), a
     treatment's γ there holds the twin too, and the same fold decides both runs.
     Sentinels.v §G builds one where BodySplit fails at the first boundary. The
     per-case fact treatment_case_blind is cache_sound moved along the closure (review
     5, R5M-5).
   - THE ONE GRADING (review 6, R6C-3, R6M-4). PASS and KILL are claims about ONE (Inv,
     same_obs), which part (3) commits before any battery is graded (since version 9 Inv is
     fixed by [twin], inv_determined, so what part (3) commits is same_obs). That is what
     makes them exclusive: a listed PASS member is never a KILL witness
     (pass_kill_exclusive). The KILL is entirely about what [same_obs] forgets: under
     equality the KILL's own K0 is a treatment, so the KILL never fires
     (kill_never_under_eq).
   - WHAT IS TRUSTED, AND WHAT COQ CHECKS (NOTE.md §5; review 8, R8F-2). Since version 9
     both bounds of both parameters are Coq fields of ObsAdmissible, each relative to
     [twin] (since version 12 to twinK, its pairs that keep): Inv's lower bound
     (adm_inv_lower) and upper bound (adm_inv_upper), and [same_obs]'s (adm_obs_lower,
     adm_obs_upper). Version 8 stated the upper bounds in prose only ("they need a Layout
     reader for node lists"), but [twin]'s trusted meaning (§3) is exactly what that prose
     said, so they need no reader: what layout decides is what [twin] relates. So the trust
     for PASS and KILL alike is the one definition [twin] (with [scan]'s flag and §5's other
     bindings), not a per-grading choice. What a wrong [twin] does: too SMALL (equality
     where layout could differ) brings back a trivial PASS where layout matters, since
     [same_obs := eq] is then admissible and makes the KILL impossible (kill_never_under_eq;
     kill_needs_twin: wherever twinK is contained in equality no KILL holds, whatever
     same_obs); too LARGE (relating configurations that differ in something no decision
     of D1-D3 changes, such as a deferred \openout's file name, a \write's stream or
     tokens, a mark's tokens or class, a `to` width, a run that exhausts memory, or
     anything outside node lists, G and O_L, version 11's and 12's lists, which version 13
     drops: §3) lets a KILL fire for a reason other than layout. A node-list observer's value (a
     page or contribution total, a word count) is layout's, and twins may differ in it
     (review 10, R10F-1); version 10 kept it. How large [twin] should be, the free
     decisions or only those pdfTeX's code makes for some values of the layout parameters,
     is the owner's decision (NOTE.md §6). Plainly: [same_obs := eq] is not
     admissible wherever some reached configuration has a twin other than itself,
     whatever Inv (eq_not_admissible, proved; Split.v has one). [Inv := Reached] is not
     admissible wherever some reached configuration has a twin no run reaches, whatever
     same_obs (reached_not_admissible, proved; Split.v has one); for pdfTeX that is [I]
     every reached configuration whose node lists could be otherwise, since a twin that
     shares c's io and is reached lies on c's own run. [Inv := True] is not admissible
     wherever some configuration is neither reached nor run from a twin of a reached one
     (adm_inv_upper): Kill68's no-layout KILL (review 6's toy, ported by part 2 of
     version 8), admissible in version 8, is now REFUTED in the build (Sentinels.v), by
     either upper bound. Split.v's KILL, which is about a forgotten node list, survives
     both (split_kill_with_upper).
   - PASS (2) and (3) are about ONE kernel (review 4, M4-10): no contradiction on the
     battery, and a verdict for each listed member. That the kernel was frozen before the
     sealed witnesses were drawn is protocol, not Coq: a kernel keyed on one document's
     text is otherwise admitted.
   - THE KILL: some kernel that meets the Obligations and the DesignRequirements and is
     Pinned, with no observer restriction, decides d, d is SPLIT (BodySplit or PageSplit;
     version 13, review 12, R12K-1: a conjunct, so no KILL holds without a layout split,
     whatever the kernel class misses), and EVERY treatment is Outside on d, which follows
     from the others (Proofs.v, kill_iff_split). Its verdict-only strength (ai0c_kill_v_stmt,
     R12K-2) asks the split's VERDICTS to differ. So the KILL fires neither because the model has no verdict on d (a Stuck site,
     F21; kill_has_verdict, which covers d only: a Stuck TWIN is excluded by ObsClosed,
     BodySplit and PageSplit instead) nor because of where the body starts.
   - A document the model is Stuck on is neither a PASS member nor a KILL witness
     (pass_member_has_verdict, kill_has_verdict): AI-0c is GRAY on it by construction
     (review 5, R5C-6).
   - All of it binds only with a step* that is not coarser than pdfTeX's program (Toy.v:
     a step* that runs the whole job in one step makes every configuration alike;
     NOTE.md §5). *)

(* The bytes of `\begin{document}`. Its backslash occurs only at its first byte, so two
   occurrences in a text cannot overlap: uniqueness may be checked on the text after the
   first occurrence's end. It is begin_cs ++ env_document (test begin_document_split). *)
Definition begin_document : list Z :=
  [92; 98; 101; 103; 105; 110; 123; 100; 111; 99; 117; 109; 101; 110; 116; 125].
Definition begin_cs : list Z := [92; 98; 101; 103; 105; 110].                 (* \begin *)
Definition env_document : list Z :=
  [123; 100; 111; 99; 117; 109; 101; 110; 116; 125].                          (* {document} *)

Fixpoint is_prefix (p t : list Z) : bool :=
  match p, t with
  | [], _ => true
  | b :: p', b' :: t' => (b =? b') && is_prefix p' t'
  | _ :: _, [] => false
  end.

(* (line, column) of the first occurrence of p in t, the bytes of its line before it
   (nearest first), and the text after the occurrence: TeX's line number (from 1) and
   loc - start, with input_line ending a line at LF, CR or CR LF (texmfmp.c). [pre]
   carries the current line's bytes read so far. *)
Fixpoint locate (p t : list Z) (line col : Z) (pre : list Z) {struct t}
  : option (Z * Z * list Z * list Z) :=
  if is_prefix p t then Some (line, col, pre, List.skipn (List.length p) t) else
  match t with
  | [] => None
  | b :: t' =>
      if b =? 13 then
        match t' with
        | b2 :: t'' =>
            if b2 =? 10 then locate p t'' (line + 1) 0 [] else locate p t' (line + 1) 0 []
        | [] => None
        end
      else if b =? 10 then locate p t' (line + 1) 0 []
      else locate p t' line (col + 1) (b :: pre)
  end.

(* Two consecutive equal bytes (§10b's (a): where a ^^ reduction could start). *)
Fixpoint has_pair (t : list Z) : bool :=
  match t with
  | a :: t' => match t' with b :: _ => (a =? b) || has_pair t' | [] => false end
  | [] => false
  end.

Definition is_blank (b : Z) : bool := (b =? 32) || (b =? 9) || (b =? 13) || (b =? 10).

(* t follows `\begin` and one separator: zero or more further separators (a space, tab,
   CR or LF, or a `%`-comment to its line's end; [inc]: inside one), then `{document}`. *)
Fixpoint seps_then_document (inc : bool) (t : list Z) {struct t} : bool :=
  match t with
  | [] => false
  | b :: t' =>
      if inc then seps_then_document (negb ((b =? 10) || (b =? 13))) t'
      else if is_prefix env_document t then true
      else if is_blank b then seps_then_document false t'
      else if b =? 37 then seps_then_document true t'
      else false
  end.

(* §10b's (c): t holds `\begin`, one or more separators, then `{document}`. *)
Fixpoint other_begin (t : list Z) : bool :=
  match t with
  | [] => false
  | _ :: t' =>
      (is_prefix begin_cs t &&
       match List.skipn (List.length begin_cs) t with
       | b :: u => (is_blank b || (b =? 37)) && seps_then_document (b =? 37) u
       | [] => false
       end) || other_begin t'
  end.

(* The file's first line as kpathsea's read_line returns it to texmfmp.c's
   parse_first_line: the bytes up to the first LF or CR, NUL bytes dropped
   (kpathsea/line.c l.57-61). *)
Fixpoint first_line (t : list Z) : list Z :=
  match t with
  | [] => []
  | b :: t' =>
      if (b =? 10) || (b =? 13) then [] else
      if b =? 0 then first_line t' else b :: first_line t'
  end.

(* §10b's (d): parse_first_line's test, first_line[0] == '%' && first_line[1] == '&'
   (texmfmp.c l.2138). *)
Definition pct_amp_line (t : list Z) : bool := is_prefix [37; 38] (first_line t).

(* The END of the unique literal \begin{document} in the main file's text: its line, and
   the column after its closing brace (the literal has no line end, so its 16 bytes are
   16 columns). None (GRAY) if the literal is absent or occurs twice or more (review 6,
   R6M-6), on §10b's four classes, three lexical (review 7, R7F-1, R7C-2) and one since
   version 9: (a) two consecutive equal bytes on the literal's line up to and including its
   first byte, where a ^^ reduction could shift TeX's buffer; (b) a `%` before it on its
   line; (c) another spelling `\begin <separators> {document}` anywhere in the text; and
   (d) a first line that parse_first_line reads as `%&`, which can pick another format and
   TCX (review 8, R8F-3). *)
Definition body_pos (main : list Z) : option (Z * Z) :=
  if pct_amp_line main || other_begin main then None else
  match locate begin_document main 1 0 [] with
  | Some (l, c, pre, rest) =>
      if has_pair (92 :: pre) || existsb (Z.eqb 37) pre then None else
      match locate begin_document rest l (c + 16) [] with
      | None => Some (l, c + 16)
      | Some _ => None
      end
  | None => None
  end.

Inductive LvShape : Type := ShTerminal | ShFile | ShToks (ttype : Z).

Definition lv_shape (lv : LevelView) : LvShape :=
  match lv with LvTerminal => ShTerminal | LvFile _ _ _ _ => ShFile | LvToks ty _ _ => ShToks ty end.

Definition ev_shape (e : option LevelEvent) : option (bool * nat) :=
  match e with
  | Some (EvPush _ d) => Some (true, d)
  | Some (EvPop _ d) => Some (false, d)
  | None => None
  end.

(* The dispatch point's SHAPE: big_switch (Some None), reswitch with its token's cmd
   (Some (Some cmd)), or none. Not chr or cs: with e-TeX's sparse registers chr can be a
   mem pointer, which node lists rename (review 6, R6M-7). *)
Definition disp_shape (o : option (option (Z * Z * Z))) : option (option Z) :=
  option_map (option_map (fun p => fst (fst p))) o.

(* Version 12 (review 11, R11F-2, R11X-1): what an admissible same_obs must keep (adm_keeps,
   below): what the Obligations read at a configuration of γ and what the Layout names outside
   node lists (§10's list). And the twins the bounds of ObsAdmissible use: twins that keep
   it. Version 11's bounds used every twin, so ONE twin pair anywhere that differed in a kept
   item (a \catcode an output routine's run assigns by page: review 11's cq0/cq1) made every
   (Inv, same_obs) inadmissible, and PASS and KILL false for every document (Sentinels.v §I,
   cat_conflict11). With twinK no pair can (Proofs.v, keeps_chain, keeps_admissible). Keeps
   is in Coq and not a field of Resumable because it reads the Layout, which Resumable does
   not have. Version 13 (brief §2): Keeps also keeps dret's value, which SegEnd and
   dec_segments_stmt read at a configuration of γ, as it keeps pb's; version 14: and dcall's
   (its last conjunct), which they now read too. *)
Definition Keeps (L : Layout) (R : Resumable) (c c' : conf R) : Prop :=
  disp_shape (dispatch R c) = disp_shape (dispatch R c') /\
  ev_shape (lev R c) = ev_shape (lev R c') /\
  pb R c = pb R c' /\
  option_map (map lv_shape) (l_stack L (store R c)) =
    option_map (map lv_shape) (l_stack L (store R c')) /\
  (hist_ok L R c <-> hist_ok L R c') /\
  (forall b, l_cat L (store R c) b = l_cat L (store R c') b) /\
  l_endlinechar L (store R c) = l_endlinechar L (store R c') /\
  dret R c = dret R c' /\
  dcall R c = dcall R c'.

(* Version 14 (review 13, R13P-1; brief §2): what a decision RETURN keeps of its CALL: Keeps' first
   seven conjuncts, the dispatch, lev and pb shapes, the input stack's shape, hist_ok, every
   \catcode and \endlinechar, without dret and dcall, which a call and its return differ in by
   definition (the call has dcall Some k, the return dret Some k). WHAT A DECISION SPAN WRITES OF
   A KEPT ITEM, checked against twin/G.txt's narrowed evidence and the change files (version 13,
   part 2b, corrected for version 14; NOTE.md §5). Evidence: gscan.py with its roots the D1 and D3
   spans (line_break, whose span includes post_line_break, and vert_break; twin/G.roots) reaches
   124 layout routines and 223 globals [M: twin/G.txt]; D2's test and insertion choice are code
   inside build_page, read by hand (pdftex.web l.28253-28278, l.28302-28324, l.28365-28380) [R];
   the 23 change files pdftex.am ties in (pdftexdir/am/pdftex.am l.69-86, with synctex.am's
   pdftex_ch_synctex) were scanned for every @x/@y block whose new text writes history, a
   \catcode or \endlinechar or the input stack, or raises an error (27 blocks flagged, one in
   prose only [M: ~/.cache/lp-ai0c/v14/p2a/chk/chscan.py, chscan.out]). Of the kept items:
   - history (hist_ok): begin_diagnostic sets warning_issued from spotless (l.6214), from hpack's
     underfull, overfull, tight and loose reports inside post_line_break (l.21178-21211), from
     \tracingparagraphs and \tracingpages (l.28263); hist_ok compares history <= warning_issued
     (§4), so it does NOT see it [R]. Every ERROR a span raises, pdftex.web's (finite_shrink's,
     vert_break's, read_font_info's, pdf_error's) or a change file's (char-warning-pdftex.ch's
     for \tracinglostchars>2, tex.ch's 2048pt check), HALTS the run inside the span under
     -halt-on-error (tex.ch l.879-895): it is a DHalt outcome, never a return [R/M: chscan.out's
     flagged blocks in the spans are exactly these errors]. So no legal return differs from its
     call in hist_ok (version 13 left the halting decisions out of every run, the halting-span
     LIMIT; version 14 makes them DHalt outcomes). With \ignoreprimitiveerror (is_bit_set(..,
     1), l.27694) vert_break's report goes to the log only and history is not changed [R].
   - the input stack (input_ptr, input_stack, cur_input, in_open, line): written in the narrowed
     closure only on error's interaction branch (error_stop_mode, l.2030: get_token, term_input,
     begin_file_reading) and by show_context's save and restore of base_ptr; the protocol runs
     -interaction=nonstopmode (15c59737:scripts/tools/_oracle.py l.102, PROTOCOL), where that
     branch is not taken [R/I]; no change-file block in the spans pushes or pops a level (the
     flagged input-stack blocks are partoken.ch's back_input of \par in handle_right_brace's
     cases and do_endv, pdftex.web l.29861, l.30031, l.30049, l.30477, l.30512, l.30974, tex.ch's
     file-name scan, tex.ch l.1975, and its source specials' ins_list, tex.ch l.5106, all outside
     the spans) [M/R: chscan.out]. At a
     call and at its return pdfTeX is inside the same caller (end_graf or init_math; build_page;
     vsplit), at no dispatch point, with no stack event and pb None: the dispatch and lev shapes
     and pb agree [R].
   - \catcode and \endlinechar: the narrowed scan's eqtb sites are line_break's \leftskip and
     \rightskip (l.24481, finite_shrink's replacement glue), and \newlinechar and
     \tracingonline, which print (l.1674, l.1680) and char_warning (l.13543, l.13550) save and
     restore [M]; no catcode or \endlinechar [M]; the one change-file block that names
     \endlinechar (enctex2.ch l.705, at l.782-786) READS it, in enc\TeX's buffer reading on the
     input side, outside the spans [M/R].
   So doutD's kept items exclude no return of dout [R/M]: they are what Coq can see of dout's
   prose, a filter that a wrong dout would have to pass. *)
Definition KeepsCall (L : Layout) (R : Resumable) (c c' : conf R) : Prop :=
  disp_shape (dispatch R c) = disp_shape (dispatch R c') /\
  ev_shape (lev R c) = ev_shape (lev R c') /\
  pb R c = pb R c' /\
  option_map (map lv_shape) (l_stack L (store R c)) =
    option_map (map lv_shape) (l_stack L (store R c')) /\
  (hist_ok L R c <-> hist_ok L R c') /\
  (forall b, l_cat L (store R c) b = l_cat L (store R c') b) /\
  l_endlinechar L (store R c) = l_endlinechar L (store R c').

(* Version 14 (review 13, R13P-1, R13T-2; brief §2): THE COQ-VISIBLE PART OF dout. An outcome o of
   the call at c under a decision legal by lg: dout says so (§3), c is a call of some D_k, and a
   return is a decision return of the same kind that keeps what no span writes (KeepsCall). A
   halt needs nothing more: its (rc, st) is the pass's end. *)
Definition doutD (L : Layout) (R : Resumable) (lg : Legality) (c : conf R) (o : DOut (conf R))
    : Prop :=
  dout R lg c o /\
  exists k, dcall R c = Some k /\
    match o with
    | DRet c' => dret R c' = Some k /\ KeepsCall L R c c'
    | DHalt _ _ => True
    end.

(* Version 14: PDFTEX'S OWN OUTCOME of the call at c, from R's step alone: the first decision
   return of the call's kind after it (OwnRet, the DRet case), or a halt before any (the DHalt
   case). On pdfTeX's run that is the span's own return or a halt inside the span [R: dcall's
   prose, §3]. *)
Definition OwnOut (R : Resumable) (c : conf R) (o : DOut (conf R)) : Prop :=
  exists k, dcall R c = Some k /\
    match o with
    | DRet c' => Until R (fun y => dret R y = Some k) (fun _ => True) c c'
    | DHalt rc st => HaltsBefore R (fun y => dret R y = Some k) (fun _ => True) c rc st
    end.

(* Version 14: an OUTCOME OF A CALL: pdfTeX's own, or a doutD one. *)
Definition COut (L : Layout) (R : Resumable) (lg : Legality) (c : conf R) (o : DOut (conf R))
    : Prop :=
  OwnOut R c o \/ doutD L R lg c o.

(* Version 14 (review 13; brief §2): TWIN IS A DEFINITION: c and c' are two returns of one call,
   each pdfTeX's own return or a dout return. Version 13's twin, a trusted field of returns, is
   twin13 below, read off dout for the version 13 records. *)
Definition twin (L : Layout) (R : Resumable) (lg : Legality) (c c' : conf R) : Prop :=
  exists c0, COut L R lg c0 (DRet c) /\ COut L R lg c0 (DRet c').

(* The twins the bounds of ObsAdmissible use (version 13's form over version 14's twin): two
   returns of one call, of the same decision kind, that keep what same_obs must keep (Keeps,
   version 12's guard against global vacuity, R11F-2). Every twinD pair is a pair of decision
   returns, so every observer equivalence the bounds allow relates a configuration that is no
   decision return to itself alone (Proofs.v, same_obs_off_dec). *)
Definition twinD (L : Layout) (R : Resumable) (lg : Legality) (c c' : conf R) : Prop :=
  twin L R lg c c' /\ (exists k, dret R c = Some k /\ dret R c' = Some k) /\ Keeps L R c c'.

(* Version 14 (brief §2): pdfTeX_L as a relation: pdfTeX's own step, or the jump from a decision
   CALL to a doutD return of it (version 13 jumped from a return pdfTeX's run had reached to a
   twin of it, so a call whose own decision halts inside its span had no alternative in any run:
   review 13, R13P-1); LReach its reflexive and transitive closure. A pdfTeX_L run ENDS where R
   halts or where a call it reaches has a DHalt outcome (LEnds), so a decision that halts inside
   its span is in pdfTeX_L. LHalts: some pdfTeX_L run from c ends. *)
Definition LStep (L : Layout) (R : Resumable) (lg : Legality) (c c' : conf R) : Prop :=
  step R c = SNext c' \/ (dcall R c <> None /\ doutD L R lg c (DRet c')).

Definition LReach (L : Layout) (R : Resumable) (lg : Legality) : conf R -> conf R -> Prop :=
  clos_refl_trans (conf R) (LStep L R lg).

Definition LEnds (L : Layout) (R : Resumable) (lg : Legality) (c : conf R) (rc : Z) (st : state)
    : Prop :=
  step R c = SHalted rc st \/ (dcall R c <> None /\ doutD L R lg c (DHalt rc st)).

Definition LHalts (L : Layout) (R : Resumable) (lg : Legality) (c : conf R) : Prop :=
  exists c_e code st, LReach L R lg c c_e /\ LEnds L R lg c_e code st.

(* ---- version 13's twin and pdfTeX_L, kept for the version 13 records (§10d) ---- *)

(* Version 13's twin (a trusted field until version 14): read off dout as the returns dout gives
   at a configuration. Sentinels.v's and Split.v's toys give their returns dout outcomes of
   themselves (dcall = dret), so twin13 is each toy's version 13 twin. *)
Definition twin13 (R : Resumable) (lg : Legality) (c c' : conf R) : Prop := dout R lg c (DRet c').

(* Version 12's twins that keep (version 13: version 12's twin was LegalAll's size, D1-D3
   free; kept for version 12's statements, §10b's *12 definitions, which Sentinels.v's
   version-12 sections still prove until they are ported). *)
Definition twinK (L : Layout) (R : Resumable) (c c' : conf R) : Prop :=
  twin13 R LegalAll c c' /\ Keeps L R c c'.

(* Version 13's twinD, LStep, LReach and LHalts, over twin13. *)
Definition twinD13 (L : Layout) (R : Resumable) (lg : Legality) (c c' : conf R) : Prop :=
  twin13 R lg c c' /\ (exists k, dret R c = Some k /\ dret R c' = Some k) /\ Keeps L R c c'.

Definition LStep13 (L : Layout) (R : Resumable) (lg : Legality) (c c' : conf R) : Prop :=
  step R c = SNext c' \/ twinD13 L R lg c c'.

Definition LReach13 (L : Layout) (R : Resumable) (lg : Legality) : conf R -> conf R -> Prop :=
  clos_refl_trans (conf R) (LStep13 L R lg).

Definition LHalts13 (L : Layout) (R : Resumable) (lg : Legality) (c : conf R) : Prop :=
  exists c_e code st, LReach13 L R lg c c_e /\ step R c_e = SHalted code st.

(* Version 12 (review 11, R11F-1): the role of a pass in the protocol: the loop's pass k
   (from 0), whose rc decides whether the loop confirms or retries, or the confirming pass,
   whose (rc, pdf) is the verdict. *)
Inductive PassRole : Type := RLoop (k : nat) | RConfirm.

Section Treatment.
Variables (E : Engine) (O : Observation) (W : World) (L : Layout) (R : Resumable)
          (lg : Legality) (Inv : conf R -> Prop) (same_obs : conf R -> conf R -> Prop).

(* d's body start: any configuration at which the main file's level, the file level
   DIRECTLY over the terminal, under any levels above it, has (line, column) at or past
   the end of d's unique literal `\begin{document}`. A run's FIRST such configuration is
   where its body starts. *)
Definition BodyStart (d : Doc) (c : conf R) : Prop :=
  exists bl bc, body_pos (d_main d) = Some (bl, bc) /\
  exists above m l co s, l_stack L (store R c) = Some (above ++ [LvFile m l co s; LvTerminal]) /\
    (bl < l \/ (bl = l /\ bc <= co)).

(* c is reached from x's start, in one or more steps, with no statement body start of d
   before it: a body start that is not late. *)
Definition NotLate (d : Doc) (x : io) (c : conf R) : Prop :=
  Until R (fun y => y = c) (fun y => ~ BodyStart d y) (start R x) c.

(* A kernel whose body start is never late, on every pass its abstract files allow, and
   which decides only documents with a statement body start. Unchanged since version 7;
   its antecedent without the Until is KPass below. *)
Definition Pinned (K : Kernel L R) : Prop :=
  forall d cfg B f fs a c, k_parse K d = Some (cfg, B) -> k_gamma_files K f fs ->
    k_a0 K cfg f = Some a ->
    Until R (k_body_start K cfg B) (fun _ => True) (start R (pass_io W d fs)) c ->
    body_pos (d_main d) <> None /\
    Until R (k_body_start K cfg B) (fun y => ~ BodyStart d y) (start R (pass_io W d fs)) c.

(* The passes the protocol may run on d for K: from every file system fs that some
   abstract file state f of K's describes, where K parses d and has a start state. Pinned
   binds the body start on each of them (review 7, R7C-2). *)
Definition KPass (K : Kernel L R) (d : Doc) (fs : fsnap) : Prop :=
  exists cfg B f a, k_parse K d = Some (cfg, B) /\ k_gamma_files K f fs /\
                    k_a0 K cfg f = Some a.

(* d's passes reach its statement body start: its first pass (version 7's condition),
   and every pass the protocol may run on d for K, so the pin binds on each of them
   (review 7, R7C-2, R7F-7: a later pass that never passes the main file's literal is
   no longer outside the pin). *)
Definition ReachesBody (K : Kernel L R) (d : Doc) : Prop :=
  (exists c, Reach R (start R (pass_io W d (io_fs (w_doc_io W d)))) c /\ BodyStart d c) /\
  (forall fs, KPass K d fs -> exists c, Reach R (start R (pass_io W d fs)) c /\ BodyStart d c).

(* Some document's pass reaches c, from any file system. *)
Definition Reached (c : conf R) : Prop := exists d fs, Reach R (start R (pass_io W d fs)) c.

(* The model halts from c. *)
Definition Halts (c : conf R) : Prop :=
  exists code st, HaltsBefore R (fun _ => False) (fun _ => True) c code st.

(* Part (3)'s (Inv, same_obs) is ADMISSIBLE: Inv is an invariant of every pass that keeps
   the stack's height coherent, contains every twin of a reached configuration and holds
   nothing but the runs from reached configurations and their twins; same_obs is an
   equivalence that relates every two twins in Inv, relates two configurations of Inv only
   if a chain of twins joins them, and keeps what the Obligations read and the Layout
   names outside node lists (the list above). The two lower bounds (adm_inv_lower,
   adm_obs_lower) are review 7's R7F-2: without them same_obs := eq, or Inv := Reached,
   met every bound and gave review 1's trivial PASS (review 7's pass_under_eq); Proofs.v's
   eq_not_admissible and reached_not_admissible say when they now fail. The two upper
   bounds (adm_inv_upper, adm_obs_upper) are review 8's R8F-2: without them a KILL could
   fire over a pair that forgets state no layout holds (Kill68, refuted in Sentinels.v),
   and an observer equivalence could relate configurations of different documents
   (Toy.v's obs_toy, now not admissible: toy_obs_not_admissible). With all four, Inv is
   determined by [twin] (Proofs.v, inv_determined). Since version 12 (review 11, R11F-2) the
   four bounds are over twinK, the twins that keep what adm_keeps keeps (Keeps, above):
   adm_keeps then holds on every chain of them (Proofs.v, keeps_chain), and wherever Inv
   meets its own bounds the closure of twinK is an admissible same_obs (keeps_admissible),
   so the lower bounds can no longer conflict with adm_keeps. Under version 11's bounds one
   reached configuration with a twin of another \catcode refuted ObsAdmissible for every
   (Inv, same_obs) of every document (Sentinels.v §I, cat_conflict11). *)
Record ObsAdmissible12 : Prop := mkAdmissible12 {
  adm12_start : forall d fs, Inv (start R (pass_io W d fs));
  adm12_step : forall c c1, Inv c -> step R c = SNext c1 -> Inv c1;
  adm12_height : forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1;
  adm12_inv_lower : forall c c', Reached c -> twinK L R c c' -> Inv c';
  adm12_inv_upper : forall c, Inv c ->
    exists c0 c1, Reached c0 /\ (c1 = c0 \/ twinK L R c0 c1) /\ Reach R c1 c;
  adm12_refl : forall c, same_obs c c;
  adm12_sym : forall c c', same_obs c c' -> same_obs c' c;
  adm12_trans : forall c1 c2 c3, same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3;
  adm12_obs_lower : forall c c', Inv c -> Inv c' -> twinK L R c c' -> same_obs c c';
  adm12_obs_upper : forall c c', Inv c -> Inv c' -> same_obs c c' ->
    clos_refl_sym_trans (conf R) (twinK L R) c c';
  adm12_keeps : forall c c', same_obs c c' -> Keeps L R c c' }.

(* P is closed toward every twin in Inv, related by same_obs, from which the model halts.
   A Stuck or diverging twin binds nothing HERE; PASS (3) asks TwinsHalt of its members,
   so that on them none is left out (review 7, R7C-1). *)
Definition ObsClosed12 (P : conf R -> Prop) : Prop :=
  forall c c', Inv c -> Inv c' -> same_obs c c' -> Halts c' -> P c -> P c'.

(* d's twins halt where its passes do: on every pass the protocol may run on d for K,
   every Inv twin, related by same_obs, of a reached configuration from which the model
   halts, halts too. On such a member ObsClosed is the unrestricted closure (Proofs.v,
   closed_on_member). F21's grading precondition, as a Coq obligation per member. *)
Definition TwinsHalt (K : Kernel L R) (d : Doc) : Prop :=
  forall fs, KPass K d fs ->
    forall c, Reach R (start R (pass_io W d fs)) c -> Halts c ->
      forall c', Inv c' -> same_obs c c' -> Halts c'.

Definition Treatment12 (K : Kernel L R) : Prop :=
  Obligations E O W L R K /\ DesignRequirements13 W L R K /\ Pinned K /\
  (forall a, ObsClosed12 (k_gamma K a)) /\
  (forall B u, ObsClosed12 (k_occurs K B u)) /\
  (forall key cs, In (key, cs) (k_cache K) -> ObsClosed12 (KeyHolds L R K key)).

(* PASS (2) and (3): one treatment, no contradiction with the oracle's grades on the
   battery, and for each member listed (the simplest member of each witness class): its
   passes reach its statement body start, its twins halt where its passes do, and the
   treatment gives it a verdict. Both member conditions are on the member's own passes,
   where the kernel decides it, not global (review 7, R7C-1, R7C-2, R7F-7). *)
Definition ai0c_pass12_stmt (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible12 /\
  exists K : Kernel L R,
    Treatment12 K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody K d /\ TwinsHalt K d /\
                     is_outside (decide_doc L R K d) = false) members.

(* How the run from c ends. Since version 12 no split reads it (the graded outcome below
   replaced it); Proofs.v's runends_functional and Sentinels.v §H's version-11 split
   (PageSplit11) do. *)
Definition RunEnds (c : conf R) (rc : Z) (pdf : bool) (err : option ErrInfo) : Prop :=
  exists st, HaltsBefore R (fun _ => False) (fun _ => True) c rc st /\
             ob_pdf O st = pdf /\ ob_err O st = err.

(* Version 12 (review 11, R11F-1): the protocol on d runs the loop's pass k (from 0) from
   files fs: the first from d's own files, and the next after a pass of the loop that fails
   while passes remain (LoopRel's lr_retry). *)
Inductive LoopPass (d : Doc) : nat -> fsnap -> Prop :=
| lp_first : LoopPass d 0 (io_fs (w_doc_io W d))
| lp_next : forall k fs rc pdf err fs',
    LoopPass d k fs -> Pass E O W d fs (PO rc pdf err fs') -> rc <> 0 ->
    (S k < max_passes)%nat -> LoopPass d (S k) fs'.

(* The protocol on d runs a pass in role ro from files fs: the loop's pass k, or the
   confirming pass after a pass of the loop with rc 0 (LoopRel's lr_confirm). *)
Definition RunsAs (d : Doc) (ro : PassRole) (fs : fsnap) : Prop :=
  match ro with
  | RLoop k => LoopPass d k fs
  | RConfirm => exists k fs0 pdf err, LoopPass d k fs0 /\ Pass E O W d fs0 (PO 0 pdf err fs)
  end.

(* THE GRADED OUTCOME of the run from c, as a pass in role ro of d (version 12; review 11,
   R11F-1): the run from c halts with (rc, st), and the protocol goes on exactly as
   LoopRel does from there: after the loop's pass k, by LoopAfter (§1) from the files st
   leaves (ob_files): the confirming pass if rc = 0, another pass while passes remain, else
   the verdict VFails rc pdf with this pass's error; as the confirming pass, the run's own
   (rc, pdf) is the verdict and its error the cause. (v, e) is what the oracle grades and
   the cause beside it. The passes after c's are pdfTeX's own (Pass): a twin's run differs
   from c's only up to its halt, and it hands on the files it leaves. On the pass's real run
   it is the protocol's outcome (Proofs.v, graded_from_start). *)
Definition GradedIn (d : Doc) (ro : PassRole) (c : conf R) (v : Verdict) (e : option ErrInfo)
    : Prop :=
  exists rc st, HaltsBefore R (fun _ => False) (fun _ => True) c rc st /\
    match ro with
    | RLoop k => LoopAfter (Pass E O W d) k (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)) v e
    | RConfirm => v = verdict_of rc (ob_pdf O st) /\ e = ob_err O st
    end.

(* d's body-start classes are SPLIT on a pass the protocol runs (version 12: on any such
   pass, in its role; version 11: on the first): every boundary of that pass where a pinned
   kernel's body could start has a twin in Inv, related by [same_obs], and the GRADED
   outcomes of the two differ. The twin need not be reached by any run. *)
Definition BodySplit (d : Doc) : Prop :=
  exists ro fs, RunsAs d ro fs /\
  forall c, NotLate d (pass_io W d fs) c -> AtBoundary L R c ->
    exists c', Inv c' /\ same_obs c c' /\
      exists v e v' e',
        GradedIn d ro c v e /\ GradedIn d ro c' v' e' /\ ~ (v = v' /\ e = e').

(* Version 11 (review 10, R10F-3): d is split at a PAGE BUILDER ENTRY: some configuration
   c_s that a pass reaches after a statement body start c_b (so at or after every pinned
   kernel's body start, Pinned) is at build_page's entry, and has a twin in Inv, related by
   [same_obs], whose outcome differs. BodySplit asks for a split at EVERY boundary from the
   pass's first, where the twins of a real LaTeX document, under version 12's twin, differed
   only in what layout had done before \documentclass (NOTE.md §6); PageSplit asks for one entry. A treatment is
   Outside on such a d (Proofs.v, treatment_outside_if_page_split), through
   page_segments_stmt's second conjunct. Version 12 (review 11, R11F-1): the outcomes
   compared are the GRADED ones (GradedIn), on any pass the protocol runs, in its role;
   version 11 compared the first pass's (rc, pdf, err) (Sentinels.v's PageSplit11). *)
Definition PageSplit (d : Doc) : Prop :=
  exists ro fs c_b c_s, RunsAs d ro fs /\
    Reach R (start R (pass_io W d fs)) c_b /\ BodyStart d c_b /\
    Reach R c_b c_s /\ PageStart R c_s /\
    exists c', Inv c' /\ same_obs c_s c' /\
      exists v e v' e',
        GradedIn d ro c_s v e /\ GradedIn d ro c' v' e' /\ ~ (v = v' /\ e = e').

(* Version 13 (review 12, R12K-2): the VERDICT-ONLY strengths of the two splits, whose graded
   VERDICTS differ, whatever the causes. The oracle grades (rc, PDF written) and reports the
   cause beside it (15c59737:scripts/tools/_oracle.py l.2290-2311, first_error_block: "A
   DIAGNOSTIC, NOT EVIDENCE"); the splits above count a difference in the cause alone, as the
   product's promise of the exact cause asks. Each verdict-only split is a split
   (Proofs.v, body_split_of_v, page_split_of_v). *)
Definition BodySplitV (d : Doc) : Prop :=
  exists ro fs, RunsAs d ro fs /\
  forall c, NotLate d (pass_io W d fs) c -> AtBoundary L R c ->
    exists c', Inv c' /\ same_obs c c' /\
      exists v e v' e',
        GradedIn d ro c v e /\ GradedIn d ro c' v' e' /\ v <> v'.

Definition PageSplitV (d : Doc) : Prop :=
  exists ro fs c_b c_s, RunsAs d ro fs /\
    Reach R (start R (pass_io W d fs)) c_b /\ BodyStart d c_b /\
    Reach R c_b c_s /\ PageStart R c_s /\
    exists c', Inv c' /\ same_obs c_s c' /\
      exists v e v' e',
        GradedIn d ro c_s v e /\ GradedIn d ro c' v' e' /\ v <> v'.

(* KILL: a pinned kernel that may see everything decides d, d's graded outcome is SPLIT by
   layout, and every treatment is Outside. Version 13 (review 12, R12K-1): the split is a
   conjunct, here version 12's BodySplit or PageSplit (two configurations of a pass the
   protocol runs, in Inv and related by same_obs, whose GRADED (verdict, cause) differ; part
   2a replaced them by DecisionSplit in §10c's KILL). The last conjunct is a THEOREM of the others
   (Proofs.v, kill_of_splits, kill_iff_split), kept so that version 12's reading is implied
   (kill_outside). So a KILL never holds without a layout split, whatever the kernel class
   misses: review 12's Rc.v proved version 12's KILL on a document with neither split,
   because version 12's class made every pass of the loop fix its rc bit (Sentinels.v §H
   (c)). *)
Definition ai0c_kill12_stmt (d : Doc) : Prop :=
  ObsAdmissible12 /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (BodySplit d \/ PageSplit d) /\
  (forall K : Kernel L R, Treatment12 K -> is_outside (decide_doc L R K d) = true).

(* Version 13 (review 12, R12K-2): the KILL at the VERDICT-ONLY strength, over the
   verdict-only splits. It implies the KILL (Proofs.v, kill_v_kill); whether a KILL may rest
   on the cause alone is the owner's decision (NOTE.md §6), and every KILL is reported with
   its strength. *)
Definition ai0c_kill12_v_stmt (d : Doc) : Prop :=
  ObsAdmissible12 /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  (BodySplitV d \/ PageSplitV d) /\
  (forall K : Kernel L R, Treatment12 K -> is_outside (decide_doc L R K d) = true).

(* ======================================================================== §10c version 14 *)

(* VERSION 14 (review 13, R13P-1, R13T-2, R13P-2, R13C-2; brief §0, §2). The two meanings keep
   version 13's form (pass_meaning_stmt, DecisionSplit, ai0c_kill_stmt, ai0c_kill_v_stmt), over a
   pdfTeX_L whose decisions are taken at their CALLS (§10b's LStep: the jump from a call to a
   doutD return; LEnds: a pdfTeX_L run also ends where a call it reaches has a DHalt outcome):
   - PASS(d): some treatment decides d, and then EVERY pdfTeX_L run of d's protocol (any legal
     decision at every decision call, whether its span returns or halts, on every pass, with
     LoopRel's continuation) has the graded outcome the treatment gives (pass_meaning_stmt;
     Proofs.v, pass_meaning, ai0c_pass_meaning);
   - KILL(d): the graded outcome of d DEPENDS on a layout decision: at one decision call that a
     pdfTeX_L run of a pass d's pdfTeX_L protocol runs reaches, two outcomes of the call (each
     pdfTeX's own or a doutD one, a return or a halt inside the span) have different graded
     outcomes (DecisionSplit); hence every treatment is Outside (Proofs.v,
     kill_of_decision_split).
   A treatment now COVERS every call (CallsCovered): the case its fold selects at a call is sound
   for every doutD outcome, a return in one continuing branch's γ, a halt in one end branch's
   alternative; so the fold decides every outcome of a call it reaches, and pass_meaning no
   longer needs γ's closure toward twins (Proofs.v; what it uses is measured, NOTE.md §6).
   Version 13's statements are kept below (§10d) under *13 names for the toys and sentinels
   that version 13's part 2b ported to version 13 and that version 14's part 2b does not port
   (Sentinels.v's header lists them). *)

(* Some document's pass reaches c under pdfTeX_L, from any file system. *)
Definition LReached (c : conf R) : Prop :=
  exists d fs, LReach L R lg (start R (pass_io W d fs)) c.

(* Part (3)'s (Inv, same_obs) is ADMISSIBLE under pdfTeX_L at legality lg (version 14): version
   13's eleven fields over version 14's twinD and LReached, with Inv closed under pdfTeX_L's JUMP
   (adm_inv_lower: a doutD return of a reached call). Version 13 closed Inv under twinD from a
   reached return; version 14's jump is from a call, and a call whose own decision halts in its
   span has no reached return to be a twin of (review 13, R13P-1), so the brief's "ObsAdmissible
   unchanged" would leave its outcomes out of Inv [I: deviation, NOTE.md §1.7]. So Inv is
   LReached exactly (Proofs.v, inv_determinedL). Satisfiable for every document wherever the
   stack's height is coherent on pdfTeX_L's configurations: (LReached, the closure of twinD) meets
   every field (Proofs.v, lreached_admissible, keepsD_admissible), and review 11's CatConflict
   premise is unsatisfiable (catD_conflict_unsat). *)
Record ObsAdmissible : Prop := mkAdmissible {
  adm_start : forall d fs, Inv (start R (pass_io W d fs));
  adm_step : forall c c1, Inv c -> step R c = SNext c1 -> Inv c1;
  adm_height : forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1;
  adm_inv_lower : forall c c', LReached c -> doutD L R lg c (DRet c') -> Inv c';
  adm_inv_upper : forall c, Inv c -> LReached c;
  adm_refl : forall c, same_obs c c;
  adm_sym : forall c c', same_obs c c' -> same_obs c' c;
  adm_trans : forall c1 c2 c3, same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3;
  adm_obs_lower : forall c c', Inv c -> Inv c' -> twinD L R lg c c' -> same_obs c c';
  adm_obs_upper : forall c c', Inv c -> Inv c' -> same_obs c c' ->
    clos_refl_sym_trans (conf R) (twinD L R lg) c c';
  adm_keeps : forall c c', same_obs c c' -> Keeps L R c c' }.

(* P is closed toward every twin in Inv, related by same_obs, from which SOME pdfTeX_L run ends
   (version 14's LHalts: R's halt or a DHalt at a call). Version 14's pass_meaning does not use it
   (Proofs.v; NOTE.md §6); it binds toward at least the twins ObsClosed12 binds toward (Proofs.v,
   obs_closed_of_halts). *)
Definition ObsClosed (P : conf R -> Prop) : Prop :=
  forall c c', Inv c -> Inv c' -> same_obs c c' -> LHalts L R lg c' -> P c -> P c'.

(* Version 14 (brief §2): DECISIONS BEFORE A KERNEL'S BODY START CANNOT ESCAPE, at CALLS: on every
   pass its abstract files allow, the kernel's body start comes no later than the pass's first
   decision CALL: no decision call at the pass's start or strictly between it and the body start.
   So every jump of a pdfTeX_L run is at or after the body start, where the fold stops at the call
   (SegEnd), resumes it with no frame open (dec_segments_stmt) and its case covers every outcome
   (CallsCovered); pdfTeX_L's runs then cannot differ from pdfTeX's before the fold begins
   (Proofs.v, lpath_reroot, lpass_exact). Version 13 asked it of decision returns (DecAfterBody13);
   a return before the body start no longer matters, since no jump starts there. It is a
   Treatment condition, like Pinned's: the KILL's K0 need not meet it. *)
Definition DecAfterBody (K : Kernel L R) : Prop :=
  forall d cfg B f fs a c, k_parse K d = Some (cfg, B) -> k_gamma_files K f fs ->
    k_a0 K cfg f = Some a ->
    Until R (k_body_start K cfg B) (fun _ => True) (start R (pass_io W d fs)) c ->
    Until R (k_body_start K cfg B) (fun y => ~ DecCall R y) (start R (pass_io W d fs)) c.

(* Version 14: what ONE BRANCH of a summary case says of an OUTCOME of a call, the case's
   configuration being the call and a describing it: a continuing branch holds a return in its γ
   (the return is that segment's end: call_segments_stmt, §9), an end branch holds a halt in its
   alternative, with its files (AltHolds); a continuing branch says nothing of a halt, nor an end
   branch of a return. *)
Definition OutHolds (K : Kernel L R) (a : kA K) (br : Branch (kWr K) (kA K)) (o : DOut (conf R))
    : Prop :=
  match br, o with
  | BPost w _, DRet c' => k_gamma K (k_apply K a w) c'
  | BEnd al, DHalt rc st =>
      AltHolds L R K (alt_map (fun w => k_files K (k_apply K a w)) al) rc (ob_pdf O st)
               (ob_err O st) (ob_files O st)
  | _, _ => False
  end.

(* Version 14 (review 13, R13P-1; brief §2): A TREATMENT COVERS EVERY CALL. At every decision call
   c of Inv that a γ describes, the case the fold selects there (k_cut, lookup, select, as §8's
   fold does) is sound for EVERY doutD outcome of c: one of its branches (res_branches: Post's one
   continuation, Ends' or EndsRc's one end, EndsAlt's ends, a Branches case's branches) holds it.
   pdfTeX's own outcome is covered by the case's soundness (SoundRes) as every segment is. A Hole
   case covers nothing. Not in K0's Obligations: the KILL's K0 may still see everything. *)
Definition CallsCovered (K : Kernel L R) : Prop :=
  forall B a c u cs r o, Inv c -> k_gamma K a c -> DecCall R c ->
    k_cut K B a = CutSeg u -> lookup L R K (sg_kind u) a = Some cs ->
    select L R K a u cs = SelOk _ r -> doutD L R lg c o ->
    exists br, In br (res_branches r) /\ OutHolds K a br o.

(* A TREATMENT (version 14): version 13's (Obligations, DesignRequirements, which now include
   dec_segments_stmt over calls and call_segments_stmt, Pinned, the closures of γ, the occurrence
   predicate and the cached keys, DecAfterBody, now at calls) and CallsCovered. *)
Definition Treatment (K : Kernel L R) : Prop :=
  Obligations E O W L R K /\ DesignRequirements W L R K /\ Pinned K /\
  (forall a, ObsClosed (k_gamma K a)) /\
  (forall B u, ObsClosed (k_occurs K B u)) /\
  (forall key cs, In (key, cs) (k_cache K) -> ObsClosed (KeyHolds L R K key)) /\
  DecAfterBody K /\ CallsCovered K.

(* d's pdfTeX_L configurations halt: on every pass the protocol may run on d for K, every
   configuration pdfTeX_L reaches halts under pdfTeX's own step. F21's grading precondition per
   member, over every legal layout. VERSION 17 (review 16, R16P-1 MEDIUM; brief §2 (b), option 2):
   and none of them is a call where a legal layout that is not absurd has no outcome (dstuck, §3):
   F21's "a Stuck run is not graded" applied to a dictated run Stuck inside its span, which had
   dropped its layout with the document still decided (review 16's tex/cs/). WEAKENING, this
   conjunct dropped: Sentinels.v §Q, dst_no_pass, is then false (dst_weak). VERSION 18 (review 17,
   R17C-1 = R17K-1 = R17P-5): the conjunct asked of the FIRST pass only, or of the configurations pdfTeX's own steps reach
   only, is refused at Proofs.v's no_pass_of_dstuck, now stated over every pass of every pdfTeX_L protocol run (LRunsAs),
   and at Sentinels.v §R's dsl_no_pass (a dstuck call on the confirming pass only) and dsj_no_pass (one reached only
   through a doutD jump), whose statements those weakenings make false (dsl_weak, dsj_weak;
   ~/.cache/lp-ai0c/v18/coq/probes/). VERSION 19, PART 2 (review 18, R18C-6): and at §R (c)'s dsjl_no_pass (a later pass
   AND a jump: the conjunct asked of the first pass OR of pdfTeX's own path, wunion) and §R (d)'s dsj2_no_pass (two jumps:
   the conjunct asked after at most one, wjump1) [M: ~/.cache/lp-ai0c/v19/coq/probes/]. VERSION 20, PART 2 (review 19,
   R19P-1): and at §R (f)'s dsk_no_pass (a dstuck call of every decision kind: the conjunct asked only off page-builder
   calls, wnoD2, or off vsplit calls, wnoD3) and §R (g)'s dsr_no_pass (a dstuck call reached only on a retry pass, where
   pdfTeX's own decision halts inside the span: wretry, wcompile, wownret) [M: ~/.cache/lp-ai0c/v20/coq/plants/, probes/].
   VERSION 21, PART 2 (review 20, R20P-1, R20P-2): and at §R (i)'s dsjm_no_pass (a dstuck call of every kind reached only
   through a jump at a call of every kind: the conjunct asked only on paths whose jumps are at DLine calls, wjk) and §R
   (j)'s pv_no_pass (a dstuck call on a pass whose files only a pdfTeX_L earlier pass writes: the conjunct asked only on
   passes pdfTeX's own protocol runs, wprov) [M: ~/.cache/lp-ai0c/v21/coq/plants/, probes/]; this conjunct's dimension
   table is Sentinels.v's header, (A), DERIVED from this definition and the headline theorems that use it
   (~/.cache/lp-ai0c/v21/coq/derive/derive.py). VERSION 22 (review 21, R21K-1): rule (iii) applied at every configuration
   a run relation binds (~/.cache/lp-ai0c/v22/coq/derive/derive.py) adds an earlier pass's path (A23, NO SENTINEL: refused
   by arity, as A20). *)
Definition LTwinsHalt (K : Kernel L R) (d : Doc) : Prop :=
  forall fs, KPass K d fs ->
    forall c, LReach L R lg (start R (pass_io W d fs)) c -> Halts c /\ ~ dstuck R lg c.

(* PASS (2) and (3), version 14: one treatment, no contradiction with the oracle's grades on the
   battery, and for each member: its passes reach its statement body start, its pdfTeX_L
   configurations halt, and the treatment gives it a verdict. What that MEANS is
   pass_meaning_stmt, a theorem (Proofs.v, ai0c_pass_meaning). *)
Definition ai0c_pass_stmt (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible /\
  exists K : Kernel L R,
    Treatment K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody K d /\ LTwinsHalt K d /\
                     is_outside (decide_doc L R K d) = false) members.

(* ONE pdfTeX_L PASS of d from files fs (version 14): a pdfTeX_L run from the pass's start that
   ENDS (LEnds: R halts, or a call it reaches has a DHalt outcome), with the outcome Pass reads
   (ob_pdf, ob_err, ob_files) of the halting state. pdfTeX's own pass is one (Proofs.v,
   pass_lpass); a pass may have many. *)
Definition LPass (d : Doc) (fs : fsnap) (po : PassOut fsnap) : Prop :=
  exists c_e rc st, LReach L R lg (start R (pass_io W d fs)) c_e /\ LEnds L R lg c_e rc st /\
    po = PO rc (ob_pdf O st) (ob_err O st) (ob_files O st).

(* THE pdfTeX_L PROTOCOL of d: the oracle's loop (LoopRel) over pdfTeX_L passes, from the
   document's own files. A relation: one (v, e) for each choice of legal decisions. *)
Definition LProtocol (d : Doc) (v : Verdict) (e : option ErrInfo) : Prop :=
  LoopRel (LPass d) 0 (io_fs (w_doc_io W d)) v e.

(* The loop's pass k of a pdfTeX_L protocol run of d starts from files fs, and the pass in role
   ro: LoopPass and RunsAs over pdfTeX_L passes. *)
Inductive LLoopPass (d : Doc) : nat -> fsnap -> Prop :=
| llp_first : LLoopPass d 0 (io_fs (w_doc_io W d))
| llp_next : forall k fs rc pdf err fs',
    LLoopPass d k fs -> LPass d fs (PO rc pdf err fs') -> rc <> 0 ->
    (S k < max_passes)%nat -> LLoopPass d (S k) fs'.

Definition LRunsAs (d : Doc) (ro : PassRole) (fs : fsnap) : Prop :=
  match ro with
  | RLoop k => LLoopPass d k fs
  | RConfirm => exists k fs0 pdf err, LLoopPass d k fs0 /\ LPass d fs0 (PO 0 pdf err fs)
  end.

(* What a kernel verdict says of a graded (verdict, cause): KReady the verdict only (it drops
   the cause), KNotReady both. *)
Definition graded_as (kv : KVerdict) (v : Verdict) (e : option ErrInfo) : Prop :=
  match kv with
  | KReady => v = VCompiles
  | KNotReady rc pdf err => v = VFails rc pdf /\ e = err
  | KOutside _ => False
  end.

(* THE PASS MEANING (version 13's form; brief §0, §2): where K decides d, d's pdfTeX_L protocol has
   an outcome, EVERY pdfTeX_L run of it has the outcome K gives (the verdict, and for KNotReady
   the cause), and all of them have ONE (verdict, cause). Version 14: a run takes any legal
   decision at every decision call, whether its span returns or halts, so layout cannot change
   the verdict or the cause, halting layouts included. Proofs.v proves it of every treatment
   under every admissible (Inv, same_obs), at every legality (pass_meaning), by induction on the
   jumps from the forced folds at calls (SegEnd's DecCall, dec_segments_stmt, DecAfterBody) and
   the case at each call covering every outcome (CallsCovered). *)
Definition pass_meaning_stmt (K : Kernel L R) (d : Doc) : Prop :=
  is_outside (decide_doc L R K d) = false ->
  (exists v e, LProtocol d v e) /\
  (forall v e, LProtocol d v e -> graded_as (decide_doc L R K d) v e) /\
  (forall v e v' e', LProtocol d v e -> LProtocol d v' e' -> v = v' /\ e = e').

(* Version 14 (brief §2): the GRADED OUTCOME of an outcome of a call, as a pass in role ro of d: a
   return's is its GradedIn (pdfTeX's continuation from it, then LoopRel); a halt's is the pass
   ending there, (rc, pdf, err, files) of its halting state, then LoopRel, as GradedIn grades a
   halt. *)
Definition GradedOut (d : Doc) (ro : PassRole) (o : DOut (conf R)) (v : Verdict)
    (e : option ErrInfo) : Prop :=
  match o with
  | DRet c' => GradedIn d ro c' v e
  | DHalt rc st =>
      match ro with
      | RLoop k => LoopAfter (Pass E O W d) k (PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)) v e
      | RConfirm => v = verdict_of rc (ob_pdf O st) /\ e = ob_err O st
      end
  end.

(* THE SPLIT PASS OF AN OUTCOME (version 16, part 2; version 17): the pass that ends where the
   outcome's run halts, its halt's own state for a DHalt, and for a DRet where pdfTeX's own run from
   that return halts, as GradedOut reads it. NoCapOut: THE SPLIT PASS's FIRST ERROR IS NOT A
   CUMULATIVE CAPACITY's (CapErr, §1), whichever halting run of it is taken. Part 1 refused CapErr on
   the graded first error alone, which in a loop role is the LAST pass's (LoopAfter's la_retry and
   la_confirm), so a split pass that overflowed and handed a later pass files that fail differently
   still gave a KILL [M: review 16's mp/, re-run in ~/.cache/lp-ai0c/v16/coq/verify/mp/results_mine.txt:
   pdfTeX's own pass 1 rc 1 at "! TeX capacity exceeded, sorry [main memory size=5000000].", leaving
   half a cache file; passes 2 and 3 rc 1 at "! File ended while scanning definition of
   \cachedht."; the dictated stand-in's pass 1 rc 0 and its confirming pass rc 0: VFails 1 no
   against VCompiles on one layout] (R16S-1 HIGH). VERSION 17 (review 16, R16K-1 MEDIUM): ON THE
   SPLIT PASS ONLY. Version 16 read every pass the protocol runs after the split pass too (its
   GradedPass and LaterPass, dropped), which excluded a genuine layout KILL and bought no
   soundness: a later pass is pdfTeX's OWN fresh run, a new process that reads the files the pass
   before it left and nothing else of it, so no line-break search state reaches it, and its
   overflow is the layout's [M: review 16's ~/.cache/lp-ai0c/review16/killmeaning/tex/lp_results.txt,
   re-run in ~/.cache/lp-ai0c/v17/design/cases.md: layout B's pass 1 rc 0 writes \markpage{2} and
   only its confirming pass, pdfTeX's own from those files, overflows main memory; layout A is
   VCompiles] (Sentinels.v §O (e), lp_kill; a RETRY pass's, §O (f), rty_kill, version 17, part 2,
   review 17's R17SP-2). The files carry search state into a later pass only through the
   disclosed LIMIT channels, the numbering of fonts and strings, the transcript, the instances'
   names and the pool (dout (f), NOTE.md §6; version 17's part 1 also named objects, which no
   search allocates: no pdf_create_obj or obj_ptr in the instance routines, pdftex.web
   l.17390-17630, or in line_break, l.24400-26100, and pdf_init_font, l.16120-16167, makes a
   font's object only at its first use at ship_out, an autoexpand instance sharing its base's;
   review 17's R17SP-4): an overflow on a later pass
   that one of those channels causes is NOT excluded, as their other manifestations were not, and
   rests on that LIMIT. *)
Definition SplitPass (o : DOut (conf R)) (po : PassOut fsnap) : Prop :=
  match o with
  | DRet c' => exists rc st, HaltsBefore R (fun _ => False) (fun _ => True) c' rc st /\
                 po = PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)
  | DHalt rc st => po = PO rc (ob_pdf O st) (ob_err O st) (ob_files O st)
  end.

Definition NoCapOut (o : DOut (conf R)) : Prop :=
  forall po, SplitPass o po -> ~ CapErrO (po_err po).

(* d's graded outcome DEPENDS ON A LAYOUT DECISION (version 14; brief §2): on a pass that d's
   pdfTeX_L protocol runs, in its role, at a decision call c that a pdfTeX_L run of that pass
   reaches, two OUTCOMES of c (COut: pdfTeX's own, from R, or a doutD one; a return or a halt
   inside the span) have different GRADED outcomes (GradedOut). A property of d and pdfTeX_L
   alone: it names no observer equivalence and no body start. Both graded runs are pdfTeX_L
   protocol runs (Proofs.v, split_runs), so a DecisionSplit gives two pdfTeX_L protocol runs with
   different outcomes, parting at that call. THE CONVERSE (version 15, part 2; review 14, R14K-3:
   version 14 said "exactly") is not proved, and holds only where every HYBRID run halts: given
   two protocol runs with different outcomes, compare at their i-th decision call pdfTeX's own
   outcome with the i-th alternative, each continued by pdfTeX's own run, which GradedOut grades
   [I]; that needs every such continuation to halt, as LTwinsHalt asks. Where some hybrid's own
   continuation does not halt (Stuck in R, or diverging) while both runs end, the protocol has two
   outcomes and yet no call may have two graded outcomes: then no DecisionSplit and no KILL hold,
   and every treatment is Outside (stuck_outside_gen's reasoning, Sentinels.v), so the document is
   GRAY, the class the fold's limits list (§8).
   VERSION 16 (review 15, R15K-1 HIGH; brief §1 (b)), VERSION 17 (review 16, R16K-1): THE SPLIT PASS OF NEITHER
   OUTCOME HAS A CUMULATIVE CAPACITY'S OVERFLOW AS ITS FIRST ERROR (NoCapOut o /\ NoCapOut o', above; CapErr:
   §1). pdfTeX's own line-break search leaves state behind that the dictated run of its own decision does not
   (main memory's high-water mark and free list, the expanded font instances with their font memory, strings
   and PDF memory: dout (f)), and later code OF THE SAME RUN reads it through those capacities, so pdfTeX's own
   outcome (OwnOut) and its own decision's dout outcome could be graded differently on ONE layout, through an
   overflow (review 15's own4370/tol200_4370 and ao70/al70). Both directions are refused here: dout (g) still
   trusts out, for the PASS, a decision outcome that overflows where pdfTeX's own does not, and this conjunct
   keeps every KILL off a capacity's overflow ON THE SPLIT PASS, checked in Coq. Part 1's conjunct, ~ CapErrO e
   /\ ~ CapErrO e', read the graded first error alone, the LAST pass's in a loop role, and missed an overflow
   on the split pass whose files a later pass fails on differently (review 16, R16S-1 HIGH: mp/): NoCapOut
   reads the split pass itself, so mp/ and §O (b)'s cap2 stay unsplit. A LATER PASS IS NOT READ (version 17):
   it is pdfTeX's own fresh run, a new process that reads the files the split pass left and none of the
   search's state but what those files carry, which is dout (f)'s (ii) channels (numbers, transcript, names,
   pool) under their disclosed LIMIT; so its overflow is the layout's, as any other later-pass failure is, and
   version 16's every-pass reading (GradedPass, LaterPass) excluded genuine layout KILLs with no soundness
   reason (review 16's lp_own/lp_fire; Sentinels.v §O (e), lp_kill, which that reading refuses; §O (f),
   rty_kill, its twin on a RETRY pass, refuses a reading over the split pass and the retry passes: version 17,
   part 2, review 17's R17SP-2). In a loop role NoCapOut therefore no longer implies part 1's conjunct on the
   graded first error, which is a later pass's (version 16's nocap_graded is restated for the confirming role,
   where the split pass is the graded pass: Proofs.v, nocap_graded_confirm). A document whose only splits carry
   such an error on their split pass is GRAY (Sentinels.v §O; §O (b), cap2_no_split, the two-pass case).
   VERSION 20, PART 2 (review 19, R19K-1): the overflow on the split pass AFTER the span's return (SplitPass's
   DRet case; review 15's ao70) has its sentinel too, Sentinels.v §O (g), ao_no_split, which that case made
   False makes false. VERSION 21, PART 2 (review 20, R20K-1, R20K-2, R20K-3): §O (i), ao3_no_split, an overflow
   after EVERY EVENT KIND between the return and the halt, at a call of every kind (SplitPass read only up to
   some event's next occurrence makes it false), §O (j), dr_no_split, an overflow after a doutD return that is
   not pdfTeX's own (that DIRECTION exempted makes it false), and §O (k), ao_pair_retry, the split on a RETRY
   pass that ao_no_split refuses; this conjunct's dimension table is Sentinels.v's header, (B), DERIVED from
   these definitions and the headline theorems that use them (~/.cache/lp-ai0c/v21/coq/derive/derive.py).
   VERSION 22 (review 21, R21K-1): §O (o), pp_no_split and pq_no_split, an overflow on a split pass whose path
   to the split call and whose earlier passes' paths pass every event (NoCapOut asked only where the path
   passes no page builder entry, review 21's DSP, makes it false), rule (iii) being applied at every
   configuration a run relation binds (~/.cache/lp-ai0c/v22/coq/derive/derive.py: B23, B24, B24b, B25). *)
Definition DecisionSplit (d : Doc) : Prop :=
  exists ro fs c o o', LRunsAs d ro fs /\ LReach L R lg (start R (pass_io W d fs)) c /\
    COut L R lg c o /\ COut L R lg c o' /\
    exists v e v' e',
      GradedOut d ro o v e /\ GradedOut d ro o' v' e' /\ ~ (v = v' /\ e = e') /\
      NoCapOut o /\ NoCapOut o'.

(* The verdict-only strength (R12K-2): the graded VERDICTS differ; neither outcome's split pass has a
   cumulative capacity's overflow as its first error (version 16; version 17, as above). *)
Definition DecisionSplitV (d : Doc) : Prop :=
  exists ro fs c o o', LRunsAs d ro fs /\ LReach L R lg (start R (pass_io W d fs)) c /\
    COut L R lg c o /\ COut L R lg c o' /\
    exists v e v' e', GradedOut d ro o v e /\ GradedOut d ro o' v' e' /\ v <> v' /\
      NoCapOut o /\ NoCapOut o'.

(* KILL (version 14, version 13's form): a pinned kernel that may see everything decides d, d's
   graded outcome depends on a layout decision (DecisionSplit), and every treatment is Outside.
   The last conjunct is a THEOREM of the others (Proofs.v, kill_of_decision_split,
   kill_iff_decision_split). *)
Definition ai0c_kill_stmt (d : Doc) : Prop :=
  ObsAdmissible /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplit d /\
  (forall K : Kernel L R, Treatment K -> is_outside (decide_doc L R K d) = true).

(* The KILL at the verdict-only strength (R12K-2; whether a KILL may rest on the cause alone is
   the owner's decision, NOTE.md §6). It implies the KILL (Proofs.v, kill_v_killL). *)
Definition ai0c_kill_v_stmt (d : Doc) : Prop :=
  ObsAdmissible /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements W L R K0 /\
                           Pinned K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplitV d /\
  (forall K : Kernel L R, Treatment K -> is_outside (decide_doc L R K d) = true).

(* ======================================================================== §10d version 13 *)

(* VERSION 13's statements (review 12; brief §0, §2 of version 13), kept under *13 names for the
   toys and sentinels part 2b ported to version 13 (Split.v, Sentinels.v §C, §D, §F-§K), kept
   beside version 14's part 2b ports, as version 12's are kept under *12 names (§10b). Over
   twinD13 (§10b: twin13 is the returns dout gives at a configuration, which those toys make
   dcall = dret and their version 13 twin), pdfTeX_L13 (LStep13: R's step or the jump to a twinD13
   at a decision return), DecAfterBody13 at returns, and no CallsCovered: version 13's PASS rests
   on γ's closure toward twins (ObsClosed13), its KILL on a DecisionSplit13 at a return. *)
Definition LReached13 (c : conf R) : Prop :=
  exists d fs, LReach13 L R lg (start R (pass_io W d fs)) c.

Record ObsAdmissible13 : Prop := mkAdmissible13 {
  adm13_start : forall d fs, Inv (start R (pass_io W d fs));
  adm13_step : forall c c1, Inv c -> step R c = SNext c1 -> Inv c1;
  adm13_height : forall c c1, Inv c -> step R c = SNext c1 -> HeightStep L R c c1;
  adm13_inv_lower : forall c c', LReached13 c -> twinD13 L R lg c c' -> Inv c';
  adm13_inv_upper : forall c, Inv c -> LReached13 c;
  adm13_refl : forall c, same_obs c c;
  adm13_sym : forall c c', same_obs c c' -> same_obs c' c;
  adm13_trans : forall c1 c2 c3, same_obs c1 c2 -> same_obs c2 c3 -> same_obs c1 c3;
  adm13_obs_lower : forall c c', Inv c -> Inv c' -> twinD13 L R lg c c' -> same_obs c c';
  adm13_obs_upper : forall c c', Inv c -> Inv c' -> same_obs c c' ->
    clos_refl_sym_trans (conf R) (twinD13 L R lg) c c';
  adm13_keeps : forall c c', same_obs c c' -> Keeps L R c c' }.

Definition ObsClosed13 (P : conf R -> Prop) : Prop :=
  forall c c', Inv c -> Inv c' -> same_obs c c' -> LHalts13 L R lg c' -> P c -> P c'.

Definition DecAfterBody13 (K : Kernel L R) : Prop :=
  forall d cfg B f fs a c, k_parse K d = Some (cfg, B) -> k_gamma_files K f fs ->
    k_a0 K cfg f = Some a ->
    Until R (k_body_start K cfg B) (fun _ => True) (start R (pass_io W d fs)) c ->
    Until R (k_body_start K cfg B) (fun y => ~ DecRet R y) (start R (pass_io W d fs)) c.

Definition Treatment13 (K : Kernel L R) : Prop :=
  Obligations E O W L R K /\ DesignRequirements13 W L R K /\ Pinned K /\
  (forall a, ObsClosed13 (k_gamma K a)) /\
  (forall B u, ObsClosed13 (k_occurs K B u)) /\
  (forall key cs, In (key, cs) (k_cache K) -> ObsClosed13 (KeyHolds L R K key)) /\
  DecAfterBody13 K.

Definition LTwinsHalt13 (K : Kernel L R) (d : Doc) : Prop :=
  forall fs, KPass K d fs ->
    forall c, LReach13 L R lg (start R (pass_io W d fs)) c -> Halts c.

Definition ai0c_pass13_stmt (battery : list Witness) (members : list Doc) : Prop :=
  ObsAdmissible13 /\
  exists K : Kernel L R,
    Treatment13 K /\ ai0c_no_contradiction_stmt L R K battery /\
    Forall (fun d => ReachesBody K d /\ LTwinsHalt13 K d /\
                     is_outside (decide_doc L R K d) = false) members.

Definition LPass13 (d : Doc) (fs : fsnap) (po : PassOut fsnap) : Prop :=
  exists c_e rc st, LReach13 L R lg (start R (pass_io W d fs)) c_e /\ step R c_e = SHalted rc st /\
    po = PO rc (ob_pdf O st) (ob_err O st) (ob_files O st).

Definition LProtocol13 (d : Doc) (v : Verdict) (e : option ErrInfo) : Prop :=
  LoopRel (LPass13 d) 0 (io_fs (w_doc_io W d)) v e.

Inductive LLoopPass13 (d : Doc) : nat -> fsnap -> Prop :=
| llp13_first : LLoopPass13 d 0 (io_fs (w_doc_io W d))
| llp13_next : forall k fs rc pdf err fs',
    LLoopPass13 d k fs -> LPass13 d fs (PO rc pdf err fs') -> rc <> 0 ->
    (S k < max_passes)%nat -> LLoopPass13 d (S k) fs'.

Definition LRunsAs13 (d : Doc) (ro : PassRole) (fs : fsnap) : Prop :=
  match ro with
  | RLoop k => LLoopPass13 d k fs
  | RConfirm => exists k fs0 pdf err, LLoopPass13 d k fs0 /\ LPass13 d fs0 (PO 0 pdf err fs)
  end.

Definition pass_meaning13_stmt (K : Kernel L R) (d : Doc) : Prop :=
  is_outside (decide_doc L R K d) = false ->
  (exists v e, LProtocol13 d v e) /\
  (forall v e, LProtocol13 d v e -> graded_as (decide_doc L R K d) v e) /\
  (forall v e v' e', LProtocol13 d v e -> LProtocol13 d v' e' -> v = v' /\ e = e').

Definition DecisionSplit13 (d : Doc) : Prop :=
  exists ro fs c c', LRunsAs13 d ro fs /\ LReach13 L R lg (start R (pass_io W d fs)) c /\
    twinD13 L R lg c c' /\
    exists v e v' e',
      GradedIn d ro c v e /\ GradedIn d ro c' v' e' /\ ~ (v = v' /\ e = e').

Definition DecisionSplitV13 (d : Doc) : Prop :=
  exists ro fs c c', LRunsAs13 d ro fs /\ LReach13 L R lg (start R (pass_io W d fs)) c /\
    twinD13 L R lg c c' /\
    exists v e v' e', GradedIn d ro c v e /\ GradedIn d ro c' v' e' /\ v <> v'.

Definition ai0c_kill13_stmt (d : Doc) : Prop :=
  ObsAdmissible13 /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplit13 d /\
  (forall K : Kernel L R, Treatment13 K -> is_outside (decide_doc L R K d) = true).

Definition ai0c_kill13_v_stmt (d : Doc) : Prop :=
  ObsAdmissible13 /\
  (exists K0 : Kernel L R, Obligations E O W L R K0 /\ DesignRequirements13 W L R K0 /\
                           Pinned K0 /\ is_outside (decide_doc L R K0 d) = false) /\
  DecisionSplitV13 d /\
  (forall K : Kernel L R, Treatment13 K -> is_outside (decide_doc L R K d) = true).

End Treatment.

(* ======================================================================== §10e version 15 *)

(* VERSION 15, PART 2 (brief §1 (i)): THE SUBSET PREMISE. dout's prose (§3, item (e)) makes every
   LegalChosen outcome of a call a LegalAll outcome BY CONSTRUCTION (ChosenDec(c) holds legal
   decisions only, and both legalities use the same dictated runs). ChosenSub is that sentence
   for a Resumable; Coq does not check it of pdfTeX's (dout is trusted, §3), and no Resumable
   field asks it: Proofs.v's monotonicity theorems (§Mono, *_mono) take it as their premise
   Hsub. Every toy's dout ignores the legality, so it holds there (Sentinels.v §N, ct_chosen_sub).
   What it gives, and where a statement does not carry over (ObsAdmissible's two upper bounds,
   the PASS meaning's existence conjunct without the Obligations), is said at each theorem and
   in NOTE.md §1.7 and §6. VERSION 17 (brief §2 (b)): and every call where a LegalChosen layout that
   is not absurd has a dictated run Stuck in R is such a LegalAll call (dstuck, §3), by the same
   sentence, so LTwinsHalt carries down (Proofs.v, ltwins_halt_mono). *)
Definition ChosenSub (R : Resumable) : Prop :=
  (forall c o, dout R LegalChosen c o -> dout R LegalAll c o) /\
  (forall c, dstuck R LegalChosen c -> dstuck R LegalAll c).

(* ======================================================================== §11 tests *)

(* The functional loop on run_to_fixpoint's cases; the abstract file system is a pass
   counter. *)

(* h1-multipass.tex: pass 1 fails (no .aux yet), pass 2 compiles, the confirming pass 3
   compiles: Compiles. The scoping's first version said NOT-READY. *)
Definition toy_h1 (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => PEnded 0 true None (S f) end.
Example h1_retry : protocol_loop toy_h1 O = KReady := eq_refl.

(* rc 0 with no PDF ("No pages of output."): not Compiles. *)
Definition toy_nopages (f : nat) : PassRes nat := PEnded 0 false None (S f).
Example nopages : protocol_loop toy_nopages O = KNotReady 0 false None := eq_refl.

(* Three failures: the THIRD pass's (rc, pdf) and cause. *)
Definition toy_fail (f : nat) : PassRes nat :=
  PEnded (Z.of_nat f + 1) false (Some (mkErr [Z.of_nat f] [] None)) (S f).
Example third_pass : protocol_loop toy_fail O = KNotReady 3 false (Some (mkErr [2] [] None))
  := eq_refl.

(* Compiles on pass 1, then the confirming pass fails (an oscillating .aux). *)
Definition toy_osc (f : nat) : PassRes nat :=
  match f with O => PEnded 0 true None 1%nat | _ => PEnded 1 false None (S f) end.
Example oscillating : protocol_loop toy_osc O = KNotReady 1 false None := eq_refl.

(* An Outside pass anywhere is Outside for the job. *)
Definition toy_out (f : nat) : PassRes nat :=
  match f with O => PEnded 1 false None 1%nat | _ => POutside WNoSummary end.
Example outside_later : protocol_loop toy_out O = KOutside WNoSummary := eq_refl.

(* The FOUR-pass branch: fails, fails, rc 0 on pass 3, confirming pass 4 compiles. Passes
   3 and 4 agree here, so this test does not show that a 4th pass is run; toy_fourth_fails
   does. *)
Definition toy_four (f : nat) : PassRes nat :=
  match f with O | 1%nat => PEnded 1 false None (S f) | _ => PEnded 0 true None (S f) end.
Example four_passes : protocol_loop toy_four O = KReady := eq_refl.

(* A failing third pass that wrote a PDF: the verdict keeps pdf = true, still not READY. *)
Definition toy_fail_pdf (f : nat) : PassRes nat := PEnded 1 true None (S f).
Example fail_with_pdf : protocol_loop toy_fail_pdf O = KNotReady 1 true None := eq_refl.

(* Three wrong loops passed every test above (review 4, A3); each test below refuses one.
   - The loop stops on rc 0, not on "a PDF was written": pass 1 fails WITH a PDF, pass 2
     has rc 0, the confirming pass 3 fails. *)
Definition toy_pdf_then_rc0 (f : nat) : PassRes nat :=
  match f with
  | O => PEnded 1 true None 1%nat | 1%nat => PEnded 0 true None 2%nat
  | _ => PEnded 1 false None (S f) end.
Example rc0_not_pdf : protocol_loop toy_pdf_then_rc0 O = KNotReady 1 false None := eq_refl.

(* - A first rc 0 on pass 3 is confirmed by a 4th pass (_oracle.py l.1686-1699), here
     failing. *)
Definition toy_fourth_fails (f : nat) : PassRes nat :=
  match f with
  | O | 1%nat => PEnded 1 false None (S f) | 2%nat => PEnded 0 true None 3%nat
  | _ => PEnded 1 false None (S f) end.
Example fourth_pass_runs : protocol_loop toy_fourth_fails O = KNotReady 1 false None := eq_refl.

(* - The cause beside a failing confirming pass is the confirming pass's own. *)
Definition toy_confirm_cause (f : nat) : PassRes nat :=
  match f with
  | O => PEnded 0 true None 1%nat | _ => PEnded 1 false (Some (mkErr [9] [] None)) (S f) end.
Example confirming_cause :
  protocol_loop toy_confirm_cause O = KNotReady 1 false (Some (mkErr [9] [] None)) := eq_refl.

(* Version 12 (review 11, R11F-1): passes the kernel ends with PEndedRc, stating only whether
   rc is 0 and the files. Review 11's lo0 shape: pass 1 fails with an error the kernel does
   not state, pass 2 has rc 0, the confirming pass 3 compiles: Compiles. *)
Definition toy_lo (f : nat) : PassRes nat :=
  match f with O => PEndedRc false 1%nat | _ => PEnded 0 true None (S f) end.
Example lo_retry : protocol_loop toy_lo O = KReady := eq_refl.

(* - An ungraded pass with rc 0 is followed by the confirming pass, which is graded. *)
Definition toy_rc0_first (f : nat) : PassRes nat :=
  match f with
  | O => PEndedRc true 1%nat | _ => PEnded 1 false (Some (mkErr [7] [] None)) (S f) end.
Example rc0_ungraded_then_graded :
  protocol_loop toy_rc0_first O = KNotReady 1 false (Some (mkErr [7] [] None)) := eq_refl.

(* - The loop grades the last pass when it fails: an ungraded one there is Outside. *)
Definition toy_rc_last (f : nat) : PassRes nat := PEndedRc false (S f).
Example ungraded_last : protocol_loop toy_rc_last O = KOutside WUngraded := eq_refl.

(* - The loop grades the confirming pass: an ungraded one there is Outside, after an exact
     rc-0 pass and after an ungraded one alike. *)
Definition toy_rc_confirm (f : nat) : PassRes nat :=
  match f with O => PEnded 0 true None 1%nat | _ => PEndedRc true (S f) end.
Example ungraded_confirm : protocol_loop toy_rc_confirm O = KOutside WUngraded := eq_refl.
Definition toy_rc_confirm2 (f : nat) : PassRes nat := PEndedRc true (S f).
Example ungraded_confirm2 : protocol_loop toy_rc_confirm2 O = KOutside WUngraded := eq_refl.

(* - An ungraded failing pass does not end the loop early: fails, fails (both ungraded), rc 0
     on pass 3, confirming pass 4 fails. *)
Definition toy_rc_four (f : nat) : PassRes nat :=
  match f with
  | O | 1%nat => PEndedRc false (S f) | 2%nat => PEnded 0 true None 3%nat
  | _ => PEnded 1 true None (S f) end.
Example ungraded_four : protocol_loop toy_rc_four O = KNotReady 1 true None := eq_refl.

(* Version 13 (review 12, R12K-1): passes the kernel ends with a SET of alternatives
   (PEndedAlt). Review 12's Rc.v shape: pass 1 ends with rc 0 or with rc 1 (two rc-bit
   alternatives, the same files), and from those files every pass compiles; the confirming
   pass after the first and the retry after the second both reach VCompiles with no cause:
   Compiles. *)
Definition toy_alt (f : nat) : PassRes nat :=
  match f with O => PEndedAlt [ARc true 1%nat; ARc false 1%nat] | _ => PEnded 0 true None (S f) end.
Example alt_agree : protocol_loop toy_alt O = KReady := eq_refl.

(* - The same with two exact alternatives. *)
Definition toy_alt_exact (f : nat) : PassRes nat :=
  match f with
  | O => PEndedAlt [AExact 0 true None 1%nat; AExact 1 false (Some (mkErr [1] [] None)) 1%nat]
  | _ => PEnded 0 true None (S f) end.
Example alt_exact_agree : protocol_loop toy_alt_exact O = KReady := eq_refl.

(* - Review 12's rg0/rg1 shape: the first pass's rc AND its files differ between the two
     alternatives (rg1's aborted pass writes no \@abspage@last; review 12's killmeaning/tex/
     proto.out), and both continuations compile: the confirming pass from the first's files,
     the retry and its confirming pass from the second's. Compiles. *)
Definition toy_alt_files (f : nat) : PassRes nat :=
  match f with O => PEndedAlt [ARc true 1%nat; ARc false 2%nat] | _ => PEnded 0 true None (S f) end.
Example alt_files_agree : protocol_loop toy_alt_files O = KReady := eq_refl.

(* - Alternatives whose continuations decide different verdicts: Outside, WAlternatives (the
     confirming pass from the first fails, the retry from the second compiles). *)
Definition toy_alt_split (f : nat) : PassRes nat :=
  match f with
  | O => PEndedAlt [ARc true 1%nat; ARc false 1%nat] | 1%nat => PEnded 1 false None 2%nat
  | _ => PEnded 0 true None (S f) end.
Example alt_split : protocol_loop toy_alt_split O = KOutside WAlternatives := eq_refl.

(* - Alternatives of the confirming pass are graded and must agree, on the cause too: both
     compile, one with no error and one with an error, so the cause is not one: Outside. *)
Definition toy_alt_cause (f : nat) : PassRes nat :=
  match f with
  | O => PEnded 0 true None 1%nat
  | _ => PEndedAlt [AExact 0 true None (S f); AExact 0 true (Some (mkErr [5] [] None)) (S f)] end.
Example alt_cause : protocol_loop toy_alt_cause O = KOutside WAlternatives := eq_refl.

(* - A set with no alternative is Outside. *)
Definition toy_alt_empty (f : nat) : PassRes nat := PEndedAlt [].
Example alt_empty : protocol_loop toy_alt_empty O = KOutside WAlternatives := eq_refl.

(* - An rc-bit alternative the loop would grade (the last pass's, failing) is Outside with its
     own reason, whatever the others decide. *)
Definition toy_alt_last (f : nat) : PassRes nat := PEndedAlt [ARc false (S f); AExact 1 false None (S f)].
Example alt_ungraded_last : protocol_loop toy_alt_last O = KOutside WUngraded := eq_refl.

(* - A set of one exact end decides what the PEnded pass does (toy_fail's third_pass). *)
Definition toy_alt_one (f : nat) : PassRes nat :=
  PEndedAlt [AExact (Z.of_nat f + 1) false (Some (mkErr [Z.of_nat f] [] None)) (S f)].
Example alt_one :
  protocol_loop toy_alt_one O = KNotReady 3 false (Some (mkErr [2] [] None)) := eq_refl.

(* The relational loop over a deterministic pass function. *)
Definition rel_of {Fx : Type} (p : Fx -> PassRes Fx) (s : Fx) (o : PassOut Fx) : Prop :=
  match p s, o with
  | PEnded rc pdf err s', PO rc' pdf' err' s'' => rc = rc' /\ pdf = pdf' /\ err = err' /\ s' = s''
  | _, _ => False
  end.

(* The relation and the function agree for EVERY deterministic pass, so no relational
   test can pass with a wrong LoopRel that the functional tests would catch (review 3,
   F4: two wrong LoopRels passed all of version 3's tests). Proved in Proofs.v. So what
   checks that the loop is run_to_fixpoint's is the functional loop's tests: the named
   ones above, and LoopTable.v's table of all 340 pass sequences of length 1 to 4 (each
   pass compiling or not, with or without a PDF, each with its own rc and error, and
   Outside after the last), whose expected verdicts were generated by running
   _oracle.py's own run_to_fixpoint on mocked passes (gen_loop_table.py). The named tests
   alone let two natural wrong loops through (review 5, R5C-4, A5-2); mutants/mutants.sh
   changes retry eight ways (since version 13, loop_dec's exact-end branch) and checks that
   the table refuses each. Proofs.v also shows,
   from LoopRel's functionality, that no toy has a second verdict. Version 12 (review 11,
   R11F-1): the agreement is for every pass function that states every pass's triple (no
   PEndedRc, which rel_of relates to no outcome: the oracle has no such pass); retry's
   PEndedRc branches are tested by the named tests above, and their soundness against
   LoopRel over the engine's passes is Proofs.v's retry_sound and decider_exact. Version 13
   (review 12, R12K-1): nor a set of alternatives (PEndedAlt), which rel_of relates to no
   outcome either: the premise is StatesTriple; the alternatives' branches are tested above
   (alt_agree to alt_one), loop_one_alt proves that a set of one end decides what version
   12's pass does, and their soundness is again retry_sound and decider_exact. *)
Definition StatesTriple {Fx : Type} (r : PassRes Fx) : Prop :=
  match r with
  | POutside _ => True
  | PEnded _ _ _ _ => True
  | PEndedRc _ _ => False
  | PEndedAlt _ => False
  end.

Definition loop_rel_agrees_stmt : Prop :=
  forall (Fx : Type) (p : Fx -> PassRes Fx) (f0 : Fx),
    (forall f, StatesTriple (p f)) ->
    (protocol_loop p f0 = KReady <-> exists e, LoopRel (rel_of p) 0 f0 VCompiles e) /\
    (forall rc pdf err,
       protocol_loop p f0 = KNotReady rc pdf err <-> LoopRel (rel_of p) 0 f0 (VFails rc pdf) err).

Example h1_rel : LoopRel (rel_of toy_h1) 0 0%nat VCompiles None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - change VCompiles with (verdict_of 0 true).
    eapply lr_confirm with (pdf := true) (err := None) (s' := 2%nat) (s'' := 3%nat);
      repeat split.
Qed.

Example nopages_rel : LoopRel (rel_of toy_nopages) 0 0%nat (VFails 0 false) None.
Proof.
  change (VFails 0 false) with (verdict_of 0 false).
  eapply lr_confirm with (pdf := false) (err := None) (s' := 1%nat) (s'' := 2%nat);
    repeat split.
Qed.

Example third_pass_rel :
  LoopRel (rel_of toy_fail) 0 0%nat (VFails 3 false) (Some (mkErr [2] [] None)).
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := Some (mkErr [0] [] None)) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 2) (pdf := false) (err := Some (mkErr [1] [] None)) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + eapply lr_fail_last with (s' := 3%nat).
      * repeat split.
      * discriminate.
      * reflexivity.
Qed.

(* The oscillating .aux: the confirming pass's verdict, not the first rc-0 pass's. *)
Example oscillating_rel : LoopRel (rel_of toy_osc) 0 0%nat (VFails 1 false) None.
Proof.
  change (VFails 1 false) with (verdict_of 1 false).
  eapply lr_confirm with (pdf := true) (err := None) (s' := 1%nat) (s'' := 2%nat);
    repeat split.
Qed.

Example four_passes_rel : LoopRel (rel_of toy_four) 0 0%nat VCompiles None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + change VCompiles with (verdict_of 0 true).
      eapply lr_confirm with (pdf := true) (err := None) (s' := 3%nat) (s'' := 4%nat);
        repeat split.
Qed.

Example fail_with_pdf_rel : LoopRel (rel_of toy_fail_pdf) 0 0%nat (VFails 1 true) None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := true) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 1) (pdf := true) (err := None) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + eapply lr_fail_last with (s' := 3%nat).
      * repeat split.
      * discriminate.
      * reflexivity.
Qed.

Example rc0_not_pdf_rel : LoopRel (rel_of toy_pdf_then_rc0) 0 0%nat (VFails 1 false) None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := true) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - change (VFails 1 false) with (verdict_of 1 false).
    eapply lr_confirm with (pdf := true) (err := None) (s' := 2%nat) (s'' := 3%nat);
      repeat split.
Qed.

Example fourth_pass_runs_rel : LoopRel (rel_of toy_fourth_fails) 0 0%nat (VFails 1 false) None.
Proof.
  eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 1%nat).
  - repeat split.
  - discriminate.
  - cbv; auto.
  - eapply lr_retry with (rc := 1) (pdf := false) (err := None) (s' := 2%nat).
    + repeat split.
    + discriminate.
    + cbv; auto.
    + change (VFails 1 false) with (verdict_of 1 false).
      eapply lr_confirm with (pdf := true) (err := None) (s' := 3%nat) (s'' := 4%nat);
        repeat split.
Qed.

Example confirming_cause_rel :
  LoopRel (rel_of toy_confirm_cause) 0 0%nat (VFails 1 false) (Some (mkErr [9] [] None)).
Proof.
  change (VFails 1 false) with (verdict_of 1 false).
  eapply lr_confirm with (pdf := true) (err := None) (s' := 1%nat) (s'' := 2%nat);
    repeat split.
Qed.

(* body_pos on review 7's cases (review 7, R7F-1, R7C-2, R7F-6), and on version 7's where
   §10b's (a)-(c) do not apply, whose values are unchanged. hat0.tex and hat1.tex are
   review 7's (review7/fresh/tex/): three preamble lines, then line 4 is
   `\def\foo{\A}\begin{document}` or `\def\foo{\^^41}\begin{document}`, then `x` and
   `\end{document}`. In hat1 TeX's buffer is shifted by three before the literal (its log's
   context line shows `\def\foo{\A}\begin{document}`); both are GRAY by (a), since
   `\foo` has `oo`. hat0x and hat1x write `\x` for `\foo`: (a) then tells them apart by
   hat1x's `^^`. Version 7's values where they differ [M: ~/.cache/lp-ai0c/v8/evals/
   summary.txt, Eval under c5ad1b32's AI0c.v]: hat0 (4, 28), TeX's column [M: review 7,
   hat0.log l.29]; hat1 (4, 31), three past TeX's (4, 28) [M: hat1.log l.29]; hat1x
   (4, 29), past TeX's by the same reduction [I]; the other cases' are in their
   comments. *)
(* \documentclass{article} LF \AddToHook{env/document/before}{\errmessage{BEFORE}} LF
   \AtBeginDocument{\errmessage{HOOK}} LF *)
Definition hat_head : list Z :=
  [92; 100; 111; 99; 117; 109; 101; 110; 116; 99; 108; 97; 115; 115; 123; 97; 114; 116; 105;
   99; 108; 101; 125; 10; 92; 65; 100; 100; 84; 111; 72; 111; 111; 107; 123; 101; 110; 118;
   47; 100; 111; 99; 117; 109; 101; 110; 116; 47; 98; 101; 102; 111; 114; 101; 125; 123; 92;
   101; 114; 114; 109; 101; 115; 115; 97; 103; 101; 123; 66; 69; 70; 79; 82; 69; 125; 125;
   10; 92; 65; 116; 66; 101; 103; 105; 110; 68; 111; 99; 117; 109; 101; 110; 116; 123; 92;
   101; 114; 114; 109; 101; 115; 115; 97; 103; 101; 123; 72; 79; 79; 75; 125; 125; 10].
Definition hat_tail : list Z :=   (* LF x LF \end{document} LF *)
  [10; 120; 10; 92; 101; 110; 100; 123; 100; 111; 99; 117; 109; 101; 110; 116; 125; 10].
Definition def_foo_A : list Z := [92; 100; 101; 102; 92; 102; 111; 111; 123; 92; 65; 125].
Definition def_foo_hat : list Z :=
  [92; 100; 101; 102; 92; 102; 111; 111; 123; 92; 94; 94; 52; 49; 125].
Definition def_x_A : list Z := [92; 100; 101; 102; 92; 120; 123; 92; 65; 125].
Definition def_x_hat : list Z := [92; 100; 101; 102; 92; 120; 123; 92; 94; 94; 52; 49; 125].
Definition hat0_text : list Z := hat_head ++ def_foo_A ++ begin_document ++ hat_tail.
Definition hat1_text : list Z := hat_head ++ def_foo_hat ++ begin_document ++ hat_tail.
Definition hat0x_text : list Z := hat_head ++ def_x_A ++ begin_document ++ hat_tail.
Definition hat1x_text : list Z := hat_head ++ def_x_hat ++ begin_document ++ hat_tail.
Definition begin_sp_doc : list Z := begin_cs ++ [32] ++ env_document.      (* \begin {document} *)
Definition begin_sp_env : list Z :=                                        (* \begin{ document} *)
  [92; 98; 101; 103; 105; 110; 123; 32; 100; 111; 99; 117; 109; 101; 110; 116; 125].
Definition usepackage_hyperref : list Z :=                       (* \usepackage{hyperref} *)
  [92; 117; 115; 101; 112; 97; 99; 107; 97; 103; 101; 123; 104; 121; 112; 101; 114; 114; 101;
   102; 125].
Definition end_document : list Z :=                                        (* \end{document} *)
  [92; 101; 110; 100; 123; 100; 111; 99; 117; 109; 101; 110; 116; 125].

Example begin_document_split : begin_document = begin_cs ++ env_document := eq_refl.

Example bp_hat0 : body_pos hat0_text = None := eq_refl.

Example bp_hat1 : body_pos hat1_text = None := eq_refl.

Example bp_hat0x : body_pos hat0x_text = Some (4, 26) := eq_refl.

Example bp_hat1x : body_pos hat1x_text = None := eq_refl.

(* \begin {document} LF % \begin{document}: GRAY by (c) (and by (b)); version 7 gave
   Some (2, 18), the late literal (review 7, R7C-2) *)
Example bp_space_then_comment :
  body_pos (begin_sp_doc ++ [10; 37; 32] ++ begin_document) = None := eq_refl.

(* \begin% LF {document} LF \begin{document}: GRAY by (c); version 7 gave Some (3, 16) *)
Example bp_comment_split :
  body_pos (begin_cs ++ [37; 10] ++ env_document ++ [10] ++ begin_document) = None := eq_refl.

(* \usepackage{hyperref}\begin{document}: GRAY by (a), `pp` (the cost of (a)); version 7
   gave Some (1, 37) *)
Example bp_usepackage : body_pos (usepackage_hyperref ++ begin_document) = None := eq_refl.

(* x\%\begin{document}: GRAY by (b); version 7 gave Some (1, 19) *)
Example bp_after_percent : body_pos ([120; 92; 37] ++ begin_document) = None := eq_refl.

(* a second literal after \end{document}: GRAY (twice) *)
Example bp_after_end :
  body_pos (begin_document ++ [10] ++ end_document ++ [10] ++ begin_document) = None := eq_refl.

(* \begin{ document} is another environment: not GRAY *)
Example bp_space_inside :
  body_pos (begin_sp_env ++ [10] ++ begin_document) = Some (2, 16) := eq_refl.

(* version 7's cases, unchanged *)
Example bp_unique : body_pos begin_document = Some (1, 16) := eq_refl.

Example bp_z : body_pos ([90] ++ begin_document) = Some (1, 17) := eq_refl.

Example bp_twice : body_pos (begin_document ++ [10] ++ begin_document) = None := eq_refl.

Example bp_empty : body_pos [] = None := eq_refl.

Example bp_crlf : body_pos ([65; 13; 10] ++ begin_document) = Some (2, 16) := eq_refl.

Example bp_cr : body_pos ([65; 13] ++ begin_document) = Some (2, 16) := eq_refl.

Example bp_cr_crlf : body_pos ([65; 13; 13; 10] ++ begin_document) = Some (3, 16) := eq_refl.

Example bp_bom : body_pos ([239; 187; 191] ++ begin_document) = Some (1, 19) := eq_refl.

Example bp_trailing_cr : body_pos (begin_document ++ [13]) = Some (1, 16) := eq_refl.

Example bp_sp_alone : body_pos begin_sp_doc = None := eq_refl.

(* version 9: a first line parse_first_line reads as `%&` (§10b's (d); review 8, R8F-3).
   `%&latex` LF, a bare `%&` LF, and `%&x` ended by CR LF are GRAY; so is `%&x` after a
   NUL byte, which read_line drops. A leading space, a UTF-8 BOM or a first line ended by
   CR before the `%&` leave the line unparsed, and a plain `%` comment line is not one. *)
Example bp_pct_amp :
  body_pos ([37; 38; 108; 97; 116; 101; 120; 10] ++ begin_document) = None := eq_refl.

Example bp_pct_amp_bare : body_pos ([37; 38; 10] ++ begin_document) = None := eq_refl.

Example bp_pct_amp_crlf :
  body_pos ([37; 38; 120; 13; 10] ++ begin_document) = None := eq_refl.

Example bp_nul_pct_amp :
  body_pos ([0; 37; 38; 120; 10] ++ begin_document) = None := eq_refl.

Example bp_sp_pct_amp :
  body_pos ([32; 37; 38; 120; 10] ++ begin_document) = Some (2, 16) := eq_refl.

Example bp_bom_pct_amp :
  body_pos ([239; 187; 191; 37; 38; 120; 10] ++ begin_document) = Some (2, 16) := eq_refl.

Example bp_cr_pct_amp :
  body_pos ([13; 37; 38; 120; 10] ++ begin_document) = Some (3, 16) := eq_refl.

Example bp_pct_lf : body_pos ([37; 10] ++ begin_document) = Some (2, 16) := eq_refl.
