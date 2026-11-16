# AI-0c part 1: the Coq statements, mapped and audited (version 15)

**What this is.** Part (1) of the cheap discriminator AI-0c (OPEN-129). The owner chose
"cheap tests first" (decision E16) and approved the PASS and KILL numbers on 2026-11-07
(item 3), replacing the KILL consequence with ruling R1's response.

Part (1) asks for "the Coq statements (no proofs) of `decide` with the protocol's retry loop
and per-pass start states (§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy`
arguments (§2.2), and output-routine summaries keyed by read set (§2.4, §3.3), over
`Interp.v`'s types with `step*` as a parameter" (`b3828c3b:docs/v27/spike/AI-scoping.md`,
row AI-0c of §8.2).

**What version 15 says, in two sentences** (§1.7). PASS(d): under an admissible (Inv,
`same_obs`), a treatment that contradicts no grade of the battery decides d (and PASS (3) asks that
d's passes reach the body start and that every pdfTeX_L configuration on them halts), and then d's
pdfTeX_L protocol has an outcome and EVERY pdfTeX_L run of it (pdfTeX's own steps on every pass,
but that at a decision CALL it may jump to the return of the DICTATED RUN of a decision legal by
lg, or end at that run's halt, `doutD`, AI0c.v §3; with LoopRel's continuation from the files each
pass leaves) has the treatment's verdict, and its cause where the treatment answers NOT READY, all
of them ONE (verdict, cause): `pass_meaning`, proved for every treatment, under every admissible
(Inv, `same_obs`), at every legality. KILL(d): under an admissible (Inv, `same_obs`), the K0
meeting the Obligations and DesignRequirements, pinned and free to see everything, decides d, and
on a pass d's pdfTeX_L protocol runs, in its role, two OUTCOMES of one decision call a pdfTeX_L run
of that pass reaches (each pdfTeX's own or a `doutD` one, a return or a halt inside the span) have
different graded outcomes (`DecisionSplit`), and then every treatment is Outside, a theorem of the
admissibility and the split (`kill_of_decision_split`). The protocol GRADES (rc, pdf) and reports
the cause beside it, and both strengths of the KILL are stated: `ai0c_kill_stmt` over
`DecisionSplit` (the verdict or the cause differs) and `ai0c_kill_v_stmt` over `DecisionSplitV`
(the verdicts differ).

Tags: [R] read at the cited place, [M] measured (a build, a Coq proof that compiles, a log),
[I] inferred. Line numbers are those of the committed files, except in eight places of §2:
the review-6 table and the two paragraphs after it give version 7's (`c5ad1b32`), the
review-7 table and the two paragraphs after it give version 8's (`7cd9f262`), the
review-8 table and the two paragraphs after it give version 9's (`70f631a3`), the
review-9 table and the two paragraphs after it give version 10's (`1fa19cc3`), the
review-10 table and the two paragraphs after it give version 11's (`ca2b9318`), the
review-11 table and the two paragraphs after it give version 12's (`b9a10b55`), the
review-12 table and the two paragraphs after it give version 13's (`032e05d6`), and the
review-13 table and the two paragraphs after it give version 14's (`341c8617`); §5's block on
version 13's meaning and §7's version 13 blocks also give version 13's, and §7's version 14
block version 14's, as each says. Every other line of this tree's files that this NOTE cites was
refreshed BY ORIGIN COMMIT in version 15, as in version 14: git blame names the commit that wrote
the NOTE line (a line a version 15 part wrote with version 14's numbers is read at `341c8617`
where the identifier before the citation is there and not at the part's commit), the cited line
of the file at that commit is mapped to this commit through `git diff -U0`'s hunks, a citation
of a declaration is set to that declaration's line now, and the rest was resolved by hand, every
identifier citation then checked against the declarations [M:
`~/.cache/lp-ai0c/v15/p5/cites/cites15.py`, `decl15.py`, `apply15.py`, `verify15.py`; every
change, 515, in `applied.log`]. A line number inside a plant's culprit, or in §7's
discrimination and plant tables, is of the planted copy (§7): part 3's candidate `f021708e`,
whose `.v` files' lines are this commit's, since only comments changed in the build's files after
it (Check.v's header in part 3; in this part the headers of Holes.v, Toy.v and Split.v and one
comment line of AI0c.v), each rewritten in as many lines [M: with comments blanked as Coq lexes
them, every `.v` file is `f021708e`'s with its line count, and every other file is `f021708e`'s
byte for byte, `~/.cache/lp-ai0c/v15/p5/cmp/cmpstrip15.txt`]. Every pdftex.web line is of
`~/.cache/lp-spike-h1/src/texk/web2c/pdftexdir/pdftex.web` (sha256 `38537f10...`, as
`twin/G.txt`'s first line and `twin/pdftex.web.sha256` give it) [M: `shasum -a 256`].

**Files.**

| file | what it holds |
|---|---|
| [`AI0c.v`](AI0c.v) | the statements, the named protocol tests (24 functional, eight of them since version 13 for sets of alternatives, and 9 relational), and 29 tests in §11: 28 of `body_pos` and one of the literal's bytes. Every statement is a `Definition` of a `Prop`. Its records have eliminators (Set Nonrecursive Elimination Schemes), which Check.v binds, as Holes.v's and Split.v's do. Version 14: the kernel class is the BRANCHING class (§7 `Branch`, `Res`'s `Branches`; §8 the fold's worklist of `Item`s, `br_items`, `br_leaves`, `pass_of_leaves`; §9 `BrHolds`, `BrCaps`), over version 13's alternative-outcome class (§7 `Alt`, `EndsAlt`; §8 `Decision`, `agree`, `over_alts`, `loop_dec`); decisions are taken at their CALLS: Resumable's trusted fields `dret` and `dcall` mark a decision span's returns and calls and `dout` (replacing version 13's `twin`) gives a call's OUTCOMES, returns and halts (§3, `DOut`, with the parameter `Legality`); the fold is forced at calls (§4 `DecCall`; §9 `SegEnd`, `dec_segments_stmt`, `call_segments_stmt` as `dr_call`); §10b states `KeepsCall`, `doutD`, `OwnOut`, `COut`, `twin` and `twinD` as definitions, and pdfTeX_L (`LStep` from calls, `LEnds`, `LReach`); §10c the two meanings over call outcomes (`CallsCovered`, `Treatment`, `pass_meaning_stmt`, `GradedOut`, `DecisionSplit`, `DecisionSplitV`, `ai0c_kill_stmt`, `ai0c_kill_v_stmt`); §10d version 13's statements as `*13` records (`DesignRequirements13`, `twinD13`, `LStep13`, `Treatment13`, ...), §10b version 12's as `*12` ones. Version 15: `dout` is ONE declarative definition BY DECISION (§3, the prose before the field, items (a)-(h): the decisions as data with their legality, each decision's DICTATED run over `twin/tests.txt`'s tests, the outcomes and their error sites, LegalAll, LegalChosen through ChosenDec, pdfTeX's own outcome, the capacities, the test table), and §10e states `ChosenSub`, the subset premise; no version 14 statement changed |
| [`Proofs.v`](Proofs.v) | §10's theorems, proved from the Obligations for every Engine, Observation, World, Layout, Resumable and Kernel. Version 14: the fold over the worklist (`main`, `main_trace_at`, `main_trace`, `kpass_exact`), version 13's ends as the one-branch cases (`sound_one_branch`, `res_one_branch`, `fold_one_path`, `decide_one_path`), the loop's decision over sets of alternatives (`loop_dec_S`, `over_alts_iff`, `cont_uniform`, `retry_sound`, `decider_exact`, `kernel_loop`, `kernel_role`), and the block "version 14: decision calls": `call_trace`, `call_case`, `res_branch_cover`, `lmain`, `lpass_exact`, `lloop_sound`, `dec_fold_state` at calls, `graded_out_lprotocol`, `split_runs`, THE PASS MEANING THEOREM `pass_meaning` (every treatment, every admissible (Inv, `same_obs`), every legality), the KILL route `kill_of_decision_split` at both strengths and legalities with no Obligation added, `kill_needs_two_outcomes`, `pass_excludes_kill`, ObsAdmissible under the jump satisfiable (`lreached_admissible`, `keepsD_admissible`) with Inv determined (`inv_determinedL`) and review 11's premise unsatisfiable (`catD_conflict_unsat`, `catCall_conflict_unsat`), `nocall_*`, `call_segend`. Version 13's pdfTeX_L block is kept under `*13` names, version 12's theorems about the `*12` statements. Version 15: §Mono, the monotonicity under `ChosenSub` (`doutD_mono` to `lrunsas_mono`, `pass_meaning_mono`, `pass_meaning_mono_runs`, `treatment_mono`, `calls_covered_mono`, `ltwins_halt_mono`, `adm_mono`, `adm_both_reach`, `adm_both_twin`, `decision_split_mono`, `decision_split_v_mono`, `kill_mono`, `kill_v_mono`, `pass_stmt_mono`, `pass_excludes_kill_chosen`); no version 14 proof changed |
| [`Holes.v`](Holes.v) | eight situations: the scoping's holes stated; `\emph` and `\textbf` in the order LaTeX runs them; version 5's None dodge refused; a scan delimited by `\everyeof`'s list (test 7); and `Some n` naming a token-list re-scan (test 8). A trace has no node lists and no decision, so its `dret` and `dcall` are None and its `dout` empty (version 14; version 13's `twin` was equality): its own instance of the abstract fields, not pdfTeX_L's. It states no observer equivalence. Unchanged in version 15 but for its header |
| [`Toy.v`](Toy.v) | a toy on which every Obligation, every DesignRequirement and version 14's Treatment (`DecAfterBody` at calls and `CallsCovered`, both from `nocall_*`, the toy having no decision call) hold together, at either legality, with PASS (`toy_pass`), no KILL and `toy_pass_meaning`: version 14's statements are satisfiable together. Its `dret` and `dcall` are None and its `dout` empty (the toy's own instance), so pdfTeX_L is its step and its one admissible pair is the reached configurations with equality. Unchanged in version 15 but for its header |
| [`Split.v`](Split.v) | a toy whose io keeps the main file's text, as pdfTeX's does, its body start a decision call that is its own return (`dcall` = `dret`, `dout` its `bit_twin` as returns). Under version 14's statements (Split.v l.582-717): d0's graded outcome depends on the decision (`split_decision14`), the KILL fires at either legality without a treatment examined (`split_kill14`) and no PASS lists d0 (`split_no_pass14`); equality and pdfTeX's own reached set are not admissible (`split_eq_not_admissible14`, `split_reached_not_admissible14`); and no version 14 treatment covers a call that is its own return (`k0_not_covered14`). Above that block, version 13's theorems as version 13 records (`*13` statements). Unchanged in version 15 but for its header |
| [`Sentinels.v`](Sentinels.v) | the sentinels, each a Coq theorem bound in Check.v. Version 15's, on the same family: §H (c) ported (review 14's RcPort14.v, R12K-1's one-segment EndsAlt shape under version 14's statements: `rc14_no_split`, `rc14_no_kill`, `krc14_treatment`, `rc14_pass`) and §N (`ChosenSub`'s instance, `ct_chosen_sub`; the kept items, `kc_no_doutD`, `kc_no_split`; a `dout` lacking pdfTeX's own outcome, `oo_split`; vacuous halt coverage, `hv_vacuous`), and `rg2_meaning` with its jumps written out. Version 14's, on a toy family with distinct calls and returns (§L: a halting span in both directions, the forced fold at a call; §M: a cause-only split, GRAY under a verdict-only ruling; §H (d): RG.v and RG2.v, a Branches case deciding d0, the pass meaning sentinel; §A ported: a Stuck return reached by the jump, and the KILL's split conjunct; §K ported: a call before the body start), and §B, §C, §F under version 14's statements (§5). Version 13's sections are kept as version 13 records (`*13` statements; each toy's decision return its own call, `dout` its version 13 twin as returns): C (Kill68's no-layout KILL refuted three ways), D (a PASS over a non-trivial twin and version 13's pass meaning sentinel `reloc_meaning`), F (no weakening of `adm_obs_upper` flips a verdict: `wide_reloc_no_flip`), G (a DecisionSplit at the page builder entry), H (a) lo0's and (c) review 12's Rc.v shape, H (b) a split through the second pass's files, I (cq0's shape), J (review 12's EscapeK.v and cp0/cp1 shape) and K; A, B and E as version 12's. Which weakening each catches is measured (§7's discrimination table) |
| [`LoopTable.v`](LoopTable.v) | the protocol loop on all 340 pass sequences of length 1 to 4. The expected values were generated by [`gen_loop_table.py`](gen_loop_table.py), which runs the oracle's own code, held verbatim in [`oracle_excerpt.py`](oracle_excerpt.py) |
| [`mutants/`](mutants/) | eleven wrong protocol loops, each refused at the expected check; since version 13 j1-j8 change `loop_dec`'s exact-end branch, and the loop table refuses each with the same number of wrong rows as version 12's (`mutants.sh` l.31-36); since version 15 `mutants.sh` takes build.sh's fresh PS directory as its argument (l.37-49) |
| [`Check.v`](Check.v) | every theorem the answers cite, bound to its full statement by its fully qualified name; the record fields the statements use, with their types; the eliminator of every inductive and record the statements reach, with its full type; and a definitional equation for every definition they reach, computational ones and the toys' included, Coq's Print turned into Check.v's form by the generators its header names (version 13's: `~/.cache/lp-ai0c/v13/p1/gen/`, `p2a/`, `p2b/gen/`; version 14's: `~/.cache/lp-ai0c/v14/p1/gen/`, `p2a/gen/`, `p2b/gen/`; version 15's: `~/.cache/lp-ai0c/v15/coq/gen/`). 752 bindings, 61 of them eliminators, and 507 definitional equations: 1259 statements (1240 Props, 19 Types), pinning 568 names (version 14: 691 bindings, 61 eliminators, 489 equations, 1180 statements, 550 pins) [M: `~/.cache/lp-ai0c/v15/build-worktree-35e57b63.out`] |
| [`Check.heads`](Check.heads) | the sorted heads of Check.v's bindings (752; 691 at version 14), one per line, which stage 3 compares exactly |
| [`Check.defs`](Check.defs) | the sorted names Check.v pins, each definition's equation and each inductive's or record's eliminator binding (568; 550 at version 14), one per line, which stage 3 compares exactly. Stage 4a checks they are exactly what the statements reach |
| [`h2.sha256`](h2.sha256) | the sha256 of `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v`, checked before they are compiled; since version 15 copied into a fresh directory, the copies hashed and compiled there, so PS is exactly these three files |
| [`build.sh`](build.sh) | builds everything with Coq's library taken from the opam switch only; compares `twin/G.roots` with `twin/G.txt`'s and `twin/errs.txt`'s headers and, where pdftex.web with the pinned sha256 is found, re-runs `twin/gscan.py` (its recall check), compares `twin/G.txt` byte for byte, runs the precision and completeness checks and compares `twin/errs.txt` with precision_check.py's output; since version 15 checks `twin/tests.txt` (its header, form and pinned key sequence in every copy, each text byte for byte against pdftex.web where it is found) and compiles PS in a fresh directory holding only h2.sha256's three files; prints the LIMIT lines (the scan's two, tests.txt's, `dout`'s capacities clause and its font and string numbers); refuses CoInductive, CoFixpoint and `cofix` anywhere, runs the eliminator-name and Local belts again on the comment-blanked text, and refuses any Global command and any option command `options.allow` does not list; elaborates each Check.v statement alone, reading its comments as Coq lexes them, and refuses a vacuous equation, any cycle in the pin graph and any equation that is an alias of a constant; computes in Coq what the statements reach (a reached PS name only in PS.Syntax, PS.Values or PS.Interp, since version 15) and fails on a reached object without its pin, a pin of an unreached one, a let in a reached inductive's type or a reached field that is not a plain projection; requires every pinned eliminator to be the scheme Coq generates (stage 4c); prints one sha256 over the standard library's files the statements reach; and runs the audit (§7). Its log opens with `coqc -where`, `coqchk -where` and the sha256 of every source file it reads |
| [`twin/gscan.py`](twin/gscan.py) | reads pdftex.web as TANGLE does (control texts blanked before braces, macros expanded) and writes G, the globals and eqtb entries that the decision spans' routines (since version 13 `line_break` and `vert_break`) and every routine they call assign, outside allocation; fails on its own RECALL check; method in its header (§5). G is evidence of what a decision span writes, against which `KeepsCall` is checked, not a definition |
| [`twin/G.txt`](twin/G.txt) | gscan.py's output: 143 routines (124 layout, 19 input side), 223 of 568 globals (208 [L], 15 [I]), 4 eqtb assignment sites, each global with its declaration and assignment lines [M: its header]; build.sh re-runs the scan and compares this file byte for byte where pdftex.web with the pinned sha256 is found, else prints a LIMIT line |
| [`twin/G.roots`](twin/G.roots) | version 13: the committed manifest of the scan's ROOTS, STOP and INPUT sets, which must be G.txt's and (version 14) errs.txt's three header lines in every copy, and from which precision_check.py's completeness check starts |
| [`twin/precision_check.py`](twin/precision_check.py) | a second check, sharing no code with gscan.py, that every entry G.txt prints is an assignment of that global in that routine's body and not a local's, and (version 13) that its own call graph from G.roots reaches exactly the closure G.json lists; build.sh runs it beside the scan; and (version 14, part 3) given a fourth argument, writes twin/errs.txt |
| [`twin/pdftex.web.sha256`](twin/pdftex.web.sha256) | the sha256 of the pdftex.web the scan reads (not in the repository) |
| [`twin/errs.txt`](twin/errs.txt) | version 14, part 3 (brief §3; review 13, R13T-2, R13P-2): the ERROR SITES of the decision spans' closures, mechanical: every routine of the layout closure and the input side (precision_check.py's own call graph from G.roots) that calls error, pdf_error, succumb, overflow, fatal_error, confusion or char_warning, with the pdftex.web lines of each call (28 layout and 8 input-side routines); evidence of which spans can raise an error that halts the run (a DHalt), not a definition; compared with G.roots in every copy, byte for byte with precision_check.py's output where pdftex.web is found |
| [`twin/errs_ch.txt`](twin/errs_ch.txt) | version 14, part 3: the change files' error sites in those routines, BY HAND, each with its .ch lines (tex.ch's halt-on-error branch and jump_out, its 2048pt font check, char-warning-pdftex.ch's \tracinglostchars>2 error, input_ln in C, enctex2.ch's and unbalanced-braces.ch's input-side ones); nothing checks it, the gscan change-file LIMIT line names it |
| [`twin/tests.txt`](twin/tests.txt) | version 15 (brief §1 (h); review 14, R14P-4): the CHOOSING TESTS of the decision spans that `dout`'s dictated runs dictate (AI0c.v §3, item (b)), one line per test, `D<k> l.<n> <the exact text of pdftex.web line n> \| <what the decision dictates>`: 25 lines, 20 dictated and 5 left to pdfTeX's code (`own:`, with why). Its header names pdftex.web's pinned sha256 and the counts; build.sh checks the header, the form and the sequence of the lines' keys in every copy and each text against pdftex.web byte for byte where it is found; what a test dictates is prose (a LIMIT line) |
| [`options.allow`](options.allow) | version 14, part 3 (review 13's trust item 13): the option commands the libraries may hold, exactly the three in use (`Set Nonrecursive Elimination Schemes.` in AI0c.v, Holes.v and Split.v), which stage 1 compares with the option commands on the comment-blanked text |

The branch is `spike/v27165-ai-0c-statements`, cut from `spike/v27165-engine-translation` at
`f4f50725`. Nothing was graded, and no pdflatex was run on any corpus: grading waits for
OPEN-128's fixed clock (owner ruling of 2026-11-07, item 3). Reviews 4 to 12, version
11's part 1 (`ov3`-`ov5`), version 12's parts 1 and 2 (lo0/lo1 and pt0/pt1 by the protocol's
loop, `cqo0`/`cqo1`; §6) and version 13's part 2b (review 12's cp0/cp1 and ka0/ka1 re-run, §6)
ran the local TL2026 pdflatex on tiny test files of their own.

**Status.**
- **Reviews 1 and 2 found versions 1 and 2 MISLEADING.** Each built, in Coq, a kernel that
  meets every obligation and still answers READY on a job that fails. Version 1 did it by
  choosing which jobs its theorem spoke about. Version 2 did it by resuming a hole's
  continuation at a later pop at the same depth.
- **Review 3 found version 3 ACCURATE WITH CORRECTIONS** and PROVED its composition.
- **Review 4 found version 4 ACCURATE WITH CORRECTIONS** (1 HIGH, 9 MEDIUM, 14 LOW).
- **Review 5 found version 5 ACCURATE WITH CORRECTIONS** on all four of its lenses, in
  workflow `wf_c594ca8f-2b2` (10 confirmed findings, 21 LOW); version 6 answered all 31.
- **Review 6 found no wrong verdict** in version 6, in workflow `wf_78cd86ce-11b`, with 32
  agents [R: `~/.cache/lp-ai0c/review6/result.json`, `agentCount`]. It made 14 confirmed
  findings (2 HIGH, 12 MEDIUM) and 13 LOW ones [R: `review6/confirmed.md`,
  `review6/lows.md`]. Version 7 answered all 27.
- **Review 7 found no wrong verdict and no HIGH** in version 7 (`c5ad1b32`), in workflow
  `wf_c6f8c4a0-b37`, with two lenses [R: `~/.cache/lp-ai0c/RESUME.md` l.104;
  `~/.cache/lp-ai0c/v7/wf_result.json`, keys `ai.closure` and `ai.fresh`]. It made 5
  MEDIUM and 6 LOW findings. Version 8 answered all 11 (§2).
- **Review 8 found no wrong verdict and no HIGH** in version 8 (`7cd9f262`), in workflow
  `wf_a778fcee-096` [R: `~/.cache/lp-ai0c/RESUME.md` l.113]. It used two lenses [R:
  `~/.cache/lp-ai0c/v8/review8.redacted.json`, keys `closure` and `fresh`].
  - The closure lens judged version 8 "PARTLY CLOSED": ten of review 7's eleven findings
    were closed, and R7C-3 = R7F-4 only partly.
  - The fresh lens judged it "ACCURATE WITH CORRECTIONS".

  Together they made 7 findings, 3 MEDIUM and 4 LOW [R: the severity fields]. R8C-1 and
  R8F-1 name one gap, and R8C-2 and R8F-4 one class, so there are 2 MEDIUM and 3 LOW
  gaps. Every finding limits what PASS and KILL MEAN, or what the build sees:
  - **Hidden premises** (R8C-1 = R8F-1). A binder written in a Check.v statement without
    its type is a hole, and the Definition fills it from the head's type. So `ready_iff`,
    restated with a hidden `False` premise, was bound, and the build still ended ALL OK.
  - **The upper bounds were prose** (R8F-2). `same_obs`'s upper bound could be stated
    relative to `twin`, but it was not. So Coq admitted review 6's no-layout KILL, and
    Toy.v's `obs_toy`, which relates configurations of different documents.
  - **Body changes were invisible** (R8C-2, R8F-4). A change to a definition's body that
    kept every proof left the log byte for byte the same. Two examples: ReachesBody's
    every-pass clause made `True`, and KPass narrowed to the kernel's initial abstract
    files.
  - **A `%&` first line** (R8F-3) can select a format and a TCX. Then rule (a)'s identity
    xord need not hold, and neither need the pinned format.
  - **Memory wording** (R8F-5). `twin`'s memory clause contradicted Inv's prose upper
    bound.

  A review-8 measurement that read sealed held-out documents was discarded; no number from
  it is used.
- **Version 9 answered all 7** (`147c9d47`; its builds: `~/.cache/lp-ai0c/v9/`, rc=0 in each).
- **Review 9 found no wrong verdict and no HIGH** in version 9, in workflow
  `wf_24e69195-94d` [R: `~/.cache/lp-ai0c/RESUME.md` l.126], with two lenses [R:
  `~/.cache/lp-ai0c/v9/wf_result.json`, keys `closure` and `fresh`].
  - The closure lens judged version 9 "CLOSED": all seven of review 8's findings closed. It
    made two LOW findings (R9C-F1, R9C-F2).
  - The fresh lens judged it "ACCURATE WITH CORRECTIONS". It made two MEDIUM (R9F-1, R9F-2)
    and two LOW (R9F-3, R9F-4) findings.

  Every finding limits what the build PINS or what `twin` MEANS:
  - **Unpinned meaning** (R9F-1, R9F-3, R9C-F1). Check.v pinned neither the field sets of
    records, nor the constructors of inductives, nor computational bodies. An Obligations
    field added in one line turned review 9's relocation toy's proved PASS into a proved
    KILL, and the build still ended ALL OK; one-token changes to `job`, `fs_exact`,
    `warning_issued`, `tt_backed_up` and the fold's `K_cases` did too.
  - **A twin too large** (R9F-2). `twin` kept only whatsits' and marks' token lists, so a
    twin could differ in a deferred `\openout`'s file name, which decides rc at ship_out.
  - **Discrimination** (R9F-4). No sentinel failed when TwinsHalt was narrowed to the first
    pass, and §C's refutation also followed from `kill_needs_twin`.
  - **Slips** (R9C-F2): a section number and "three" for four classes.
- **Version 10 answered all 6** (§2; `1fa19cc3`; its builds: `~/.cache/lp-ai0c/v10/`, rc=0
  in each).
- **Review 10 found no wrong verdict and no HIGH** in version 10, with three lenses [R:
  `~/.cache/lp-ai0c/v10/wf_result.json`, keys `closure`, `fresh` and `trust`, their verdict and
  severity fields].
  - The closure lens judged version 10 "CLOSED": all six of review 9's findings closed, and
    no finding at any severity.
  - The fresh lens judged it "ACCURATE WITH CORRECTIONS": two MEDIUM (R10F-1, R10F-2) and
    four LOW (R10F-3 to R10F-6) findings.
  - The trust lens made one MEDIUM (R10T-1) and two LOW (R10T-2, R10T-3) findings.

  Every finding limits what `twin` MEANS, where a KILL can FIRE, or what the build PINS:
  - **A twin tabulated field by field** (R10F-1, R10F-2, R10F-5, R10F-6). Version 10's
    table kept the node-list observers (page totals, word counts), which layout computes,
    let a `to` width differ, which hpack copies from the input, bounded no may-differ value
    (so a twin at `\maxdimen` overflowed where no layout does), and missed some computed
    values (`\topskip` glue, `cur_mark`, the display parameters, xform dimensions). Each
    field was a separate judgment, and nothing tied a may-differ value to material.
  - **No KILL route on real LaTeX** (R10F-3). BodySplit needs a split at every NotLate
    boundary from a pass's first, and a twin of the first boundary differs only in what
    layout has done before it: before `\documentclass`, one empty box.
  - **Sentinel F changed no verdict** (R10F-4): its d0's KILL also held under the
    admissible `obs_split`.
  - **Unpinned meaning** (R10T-1, R10T-2). A manifest record field's body was pinned by
    nothing: a plant that routed `pass_io` through one stopped it clearing the job's outputs
    with Check.v byte for byte the same. And Coq's standard library could be redirected by
    `COQLIB`.
  - **A dead check** (R10T-3) in stage 4a's log.
- **Version 11 answered all 9** (§2; `ca2b9318`; its builds: `~/.cache/lp-ai0c/v11/`, rc=0
  in each).
- **Review 11 found no wrong verdict in its closure and trust lenses, and judged version 11
  NOT READY in its fresh lens** (`ca2b9318`) [R: `~/.cache/lp-ai0c/v11/wf_result.json`, keys
  `closure`, `fresh` and `trust`, their verdict and severity fields].
  - The closure lens judged version 11 "CLOSED": all nine of review 10's findings closed, no
    regression, and no finding at any severity.
  - The fresh lens judged it "NOT READY": one HIGH (R11F-1) and two MEDIUM (R11F-2, R11F-3)
    findings.
  - The trust lens judged it "READY" with one LOW finding (R11T-1).
  - The coordinator added one MEDIUM, R11X-1, re-checking R11F-2 against NOTE [R:
    `~/.cache/lp-ai0c/v12/BRIEF.md` l.22-27].

  Every finding limits where a KILL FIRES, where PASS and KILL can HOLD, what `twin` HOLDS,
  or what the build SEES:
  - **An ungraded error counted** (R11F-1, HIGH). The protocol grades one pass's (rc, pdf),
    the cause reported beside it, and reads only whether rc is 0, and the files, of every
    other pass. Yet a kernel
    had to state every pass's exact triple, and the splits compared the first pass's. On
    review 11's constructed lo0, whose verdict and cause do not depend on layout, every
    treatment was Outside and the KILL fired.
  - **No admissible pair anywhere** (R11F-2, R11X-1, MEDIUM). `twin` did not say which
    configurations correspond, so two configurations of one run at two input positions were
    twins (review 11's ts3). And `ObsAdmissible` ranges over every document, while
    `adm_keeps` makes the pairs the lower bound relates agree on the kept items. So one twin
    pair that differs in a `\catcode` refuted admissibility everywhere, and PASS and KILL
    could hold for no document (review 11's CatConflict.v). One constructed document
    suffices, so NOTE's "unmeasured" was wrong: it is no question of measurement.
  - **G's scan missed globals** (R11F-3, MEDIUM). Its cleaner blanked code after WEB control
    texts that hold braces, and it did not parse macro left sides. So `str_start`, `hash`
    (font expansion's new fonts), the save stack's group globals and others were missing.
  - **Code hidden from checkv.pl** (R11T-1, LOW). Its comment stripper ignored strings, so
    `(* "(*" *) ... (* "*)" *)` hid an Import and a Definition from Check.v's form check.
- **Version 12 answered all 5** (§2; `b9a10b55`; its builds: `~/.cache/lp-ai0c/v12/`, rc=0 in
  each: the worktree and a `git clone --shared` checkout `ALL OK`, a fresh `git archive` `ALL OK
  EXCEPT` the two provenance items).
- **Review 12 judged version 12 NOT READY in three of its four lenses** (`b9a10b55`) [R:
  `~/.cache/lp-ai0c/v12/wf_result.json`, keys `closure`, `killmeaning`, `twinmeaning` and
  `trust`, their verdict and severity fields; the lenses ran in workflow `wf_70cd1a51-f13`,
  `~/.cache/lp-ai0c/RESUME.md` l.150-156].
  - The closure lens judged it "CLOSED WITH ONE MEDIUM AND TWO LOWS, no wrong verdict": all five
    of review 11's findings closed, no regression, and R12C-1 (MEDIUM), R12C-2 and R12C-3 (LOW).
  - The killmeaning lens judged it "NOT READY": one HIGH (R12K-1), proved in Coq on a toy and
    measured on a constructed LaTeX pair, and two LOW (R12K-2, R12K-3).
  - The twinmeaning lens judged it "NOT READY": two MEDIUM (R12W-1, R12W-2) and four LOW
    (R12W-3 to R12W-6), "no wrong verdict is produced by the committed build". It numbered them
    R12T-1..6, as the trust lens did its own; this NOTE calls them R12W-1..6.
  - The trust lens judged it "NOT READY, with one MEDIUM finding and one LOW (no wrong verdict in
    the committed code)": R12T-1 (MEDIUM), R12T-2 (LOW).

  That is 14 findings: 1 HIGH, 4 MEDIUM and 9 LOW. R12C-1 and R12W-1 name one gap, found by two
  lenses apart, so there are 13 gaps. Every finding limits what PASS or KILL MEAN, or what the
  build PINS:
  - **A KILL without a layout split** (R12K-1, HIGH). Version 12's kernel class still made every
    pass of the loop state WHETHER its rc is 0, while two continuations can reach the same
    (verdict, cause). Review 12's Rc.v proved the KILL on a toy where neither split holds;
    its constructed rg0/rg1 differ only in `\looseness`, rg1's first pass has rc 1 and another
    .aux, and both end VCompiles with no cause.
  - **Abstraction forced only at page builder entries** (R12C-1 = R12W-1, MEDIUM). A
    line_break inside a `\vbox` or `\parbox`, copied (`\count9=\prevgraf`) or setting a kept
    item (a `\catcode` in a display's alignment) before the next page builder entry, escaped
    both ObsClosed and the KILL: review 12's EscapeK.v proved a PASS decided by exact layout,
    and its cp0/cp1 and ka0/ka1 realize the shape.
  - **The copies axis stated two ways** (R12W-2, MEDIUM): AI0c.v put token-list contents
    outside clause (i), G.txt and NOTE inside.
  - **An eliminator pin defeated** (R12T-1, MEDIUM): an `Obligations` declared CoInductive, a
    field added, `Obligations_ind` hand-written after a comment, ended ALL OK with Check.v and
    its manifests byte for byte the same (review 12's pob, pob2).
  - **Low:** a cause-only split counted though the oracle grades (rc, pdf) (R12K-2); no
    discrimination rows for GradedIn and RunsAs (R12K-3); reproducers left unported (R12C-2);
    G.txt's input-state list against (A1) (R12C-3); C-side state (`pdf_char_used`) outside G
    (R12W-3); font and string numbers shifting under (A1) (R12W-4); a tail-recursive loop's
    iterations twins of each other (R12W-5); pdfTeX's own copies classified two ways (R12W-6);
    and G's roots checked only for self-consistency (R12T-2).
- **Version 13 answered all 14** (§2; `032e05d6`; its builds: `~/.cache/lp-ai0c/v13/`, rc=0 in
  each, on the candidate `c6d211b8`: the worktree and a `git clone --shared` checkout `ALL OK`, a
  fresh `git archive` `ALL OK EXCEPT` the two provenance items). It changed approach (brief §0):
  it stated what PASS and KILL are MEANT to say, as definitions and theorems, and fixed the class
  of each gap rather than its instance.
- **Review 13 judged version 13 NOT READY in three of its four lenses** (`032e05d6`) [R:
  `~/.cache/lp-ai0c/v13/wf_result.json`, keys `closure`, `killmeaning`, `passmeaning` and `trust`,
  their verdict and severity fields; its scratch `~/.cache/lp-ai0c/review13/`].
  - The closure lens judged it "CLOSED WITH THREE LOWS. I found no wrong verdict and no HIGH or
    MEDIUM finding": review 12's 14 findings closed or moot, 41 earlier plant rows as wanted on
    `032e05d6`, and R13C-1, R13C-2, R13C-3 (LOW).
  - The killmeaning lens judged it "NOT READY. One MEDIUM (R13K-1) and one LOW (R13K-2). I found
    no wrong verdict."
  - The passmeaning lens judged it "NOT READY": one HIGH (R13P-1), proved in Coq on a toy and
    measured on constructed .tex files in D1, D2 and D3, and two LOW (R13P-2, R13P-3).
  - The trust lens judged it "NOT READY, with two LOW findings. No wrong verdict": R13T-1, R13T-2.

  That is 10 findings: 1 HIGH, 1 MEDIUM and 8 LOW. R13P-1, R13T-2, R13P-2 and R13C-2 are four
  sides of one class, a decision whose span halts the run [I]. Every finding limits what PASS or
  KILL MEAN, or what the build PINS:
  - **A decision that halts inside its span** (R13P-1, HIGH; R13T-2, R13P-2, R13C-2, LOW).
    Version 13's pdfTeX_L jumped only from a decision RETURN its run had reached to a twin of it.
    So where a legal decision HALTS the run inside its span (vert_break's infinite-shrink error,
    in D3 and in D2's insertion split; char-warning-pdftex.ch's error under
    `\tracinglostchars>2` in D1's hyphenation) that outcome was in no pdfTeX_L run, and where
    pdfTeX's own decision halts, neither was any other decision of that call: review 13's
    vs1/vs0, fn1/fn0 and hy1/hy0 (rc 1 against rc 0) and its HaltSpan.v, and the converse, t0/t1
    (pdfTeX's own decision returns and compiles, another halts). PASS's "every legal layout" was
    false there and the KILL could not fire; NOTE's halting-span LIMIT named two causes of the
    class where every error the span raises is one, change-file code included, and it had no
    sentinel and no build LIMIT line.
  - **One segment per summary** (R13K-1, MEDIUM). Every alternative of an `EndsAlt` had to halt
    before the same segment end, and the fold carried one abstract state, so on rg0/rg1's real
    shape (rg1 halts at the `\errmessage` after the paragraph, rg0 ships the page) every treatment
    was Outside with no DecisionSplit (GRAY), and version 12's KILL form without its split
    conjunct held under version 13's class (review 13's RG.v, RG2.v).
  - **Strengths not told apart** (R13K-2, LOW): no sentinel or plant separated the two KILL
    strengths, and NOTE §6 did not say that a cause-only document is GRAY under a verdict-only
    ruling.
  - **Discrimination evidence** (R13C-1, R13C-3, LOW): no sentinel tested `LTwinsHalt` (its
    weakening lt2 was refused at Check.v's pin alone), no row recorded it or `DecAfterBody`, and
    §7's plant table gave rows their group's description.
  - **Twin's "exactly"** (R13P-3, LOW): D1's span includes post_line_break's hpack and
    append_to_vlist, so its returns differ in more than the list said; a citation was one line
    off.
  - **Two equations naming each other** (R13T-1, LOW): the vacuous-pin refusal caught only a
    self-reference, so review 13's P1 (an equation renaming `agrees_with`'s body into another
    pinned name, each equation naming the other) changed PASS clause (2) and ended ALL OK.
- **Version 14 answered all 10** (§2; `341c8617`; its builds: `~/.cache/lp-ai0c/v14/`, rc=0 in
  each, on the candidate `e4643f91`: the worktree and a `git clone --shared` checkout `ALL OK`, a
  fresh `git archive` `ALL OK EXCEPT` the two provenance items). It closed both of review 13's
  classes: a decision is taken at its CALL, a call's outcomes being its returns and the halts its
  span's code makes under a legal decision, so the halting-span LIMIT became part of the semantics;
  and a summary case may BRANCH, the fold carrying a finite set of abstract states.
- **Review 14 found no wrong verdict and no fault in the Coq** in version 14 (`341c8617`), with four
  lenses [R: `~/.cache/lp-ai0c/v14/wf_result.json`, keys `closure`, `killmeaning`, `passmeaning` and
  `trust`, their verdict and severity fields; its scratch `~/.cache/lp-ai0c/review14/`].
  - The closure lens judged it "READY from the closure lens: two LOW findings, no HIGH and no
    MEDIUM": review 13's findings closed (R13C-2 moot), brief §4 partly met, R14C-1 and R14C-2 (LOW).
  - The killmeaning lens: "No HIGH finding", "The Coq side holds"; two MEDIUM findings in `dout`'s
    trusted prose (R14K-1, R14K-2) and five LOW (R14K-3 to R14K-7).
  - The passmeaning lens judged it "NOT READY": two MEDIUM (R14P-1, R14P-2), both in `dout`'s
    prose, and two LOW (R14P-3, R14P-4).
  - The trust lens judged it "NOT READY, on one LOW finding only (R14T-1)", with a second LOW
    (R14T-2) and no wrong verdict.

  That is 15 findings: 4 MEDIUM and 11 LOW, no HIGH. Every MEDIUM is in `dout`'s TRUSTED PROSE,
  which no build check sees: "the span's run under a decision" was defined OPERATIONALLY, and both
  readings were wrong in both directions (brief §0) [R: the findings; I: the class]:
  - **LegalAll's freed tests, too small** (R14P-1, MEDIUM): a test it did not free (try_break's
    overfull deactivation, pdftex.web l.25223) hides legal D1 layouts; review 14's ovneg1 has a
    one-line layout pdfTeX never tries.
  - **LegalAll's freed tests, too large** (R14P-2, R14K-2, MEDIUM): the freed tests can skip every
    assignment of the decision's pointer, so fire_up, vsplit or post_line_break follow a stale or
    unset best_page_break, best_place or best_bet: every page-building document GRAY at LegalAll,
    or a split from garbage.
  - **LegalChosen's restored parameters, too large and not a subset** (R14K-1, MEDIUM; R14P-3,
    LOW): the parameters' own effects inside the span became outcomes (lines packed at another
    `\hsize`, `\lastlinefit` rewriting `\parfillskip`, `\leftskip`'s infinite-shrink error).
  - **Low:** citations of a declaration and a module header for tests (R14P-4); "exactly" in
    DecisionSplit's converse (R14K-3); three weakenings with no sentinel and §L (a)'s header
    (R14K-4); a capacity halt (push_node's hlist_stack) the capacities clause did not name
    (R14K-5); non-halting outcomes missing from the class limits (R14K-6); the two-sentence KILL
    without its ObsAdmissible conjunct (R14K-7); six sentinel sections kept as records and four
    weakenings without a semantic sentinel (R14C-1); R12K-1's shape without a version 14 sentinel
    (R14C-2); PS meaning all of `h2/coq` (R14T-1); and the no-pdftex.web exception not naming
    errs.txt (R14T-2).
- **Version 15 answers all 15** (§2), and the twelve findings of review 15's design checks of its
  part 1 (§2's second table), by one change of class (brief §0): `dout` is ONE DECLARATIVE
  definition, BY DECISION. A decision is DATA, per call kind, with its legality; a call's outcome
  under it is pdfTeX's own span code with the document's own values, each choosing test DICTATED by
  the decision, the tests listed with the exact text of their pdftex.web lines in `twin/tests.txt`,
  which the build checks. LegalChosen becomes a set of such decisions (ChosenDec), so it is a subset
  of LegalAll by construction, and the monotonicity that gives is proved under it as a premise. The
  meaning statements keep their form: no Coq statement of version 14 changed, and no proof but
  `rg2_meaning`'s, whose jumps are now written out [M: the Coq files of `341c8617` and of this
  commit compared with comments blanked, `~/.cache/lp-ai0c/v15/p5/cmp/*.bd.txt`: AI0c.v and Proofs.v
  only add, Sentinels.v adds and changes that one proof]. It is
  machine-checked with the spike's pinned Coq 8.18.0 by `./build.sh` (§7), in three copies of this
  commit's tree but NOTE.md (tree `26a0d964`, the candidate `35e57b63`, not on any branch) [M:
  `~/.cache/lp-ai0c/v15/`, rc=0 in each]:
  - the worktree, where git sees `f4f50725` and `15c59737`: `build-worktree-35e57b63.out`, `ALL OK`, rc=0, 5:04.80 wall, 290.79 s user;
  - a fresh `git archive` of `35e57b63`'s `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-35e57b63/`): `build-fresh-archive-35e57b63.out`, `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here`, rc=0, 4:59.83 wall, 287.14 s user;
  - a `git clone --shared` checkout of `35e57b63`, sparse to those two directories (`clone-35e57b63/`): `build-clone-shared-35e57b63.out`, `ALL OK`, rc=0, 4:31.02 wall, 261.08 s user.

  What the build proves and checks:
  - §10's theorems hold for every instantiation that meets the Obligations. The headline
    corollaries take ADR-015's world premise (`Proofs.v`).
  - **PASS means what it is meant to, halting layouts included** (§1.7). Where a treatment
    decides d with (v, e), under an admissible (Inv, `same_obs`), d's pdfTeX_L protocol has an
    outcome, every pdfTeX_L run of it (at every decision call, pdfTeX's own step or a jump to the
    return of a legal decision's dictated run, or an end at that run's halt, on every pass, with
    LoopRel's continuation) has the graded outcome (v, e), and they all have one (`pass_meaning`,
    for every treatment, every admissible pair and every legality; `ai0c_pass_meaning` for every
    member a PASS lists).
  - **A KILL is a split between two outcomes of a decision call, by definition** (§1.7).
    `ai0c_kill_stmt` holds ObsAdmissible, the K0 conjunct and `DecisionSplit` d: two outcomes of
    one decision call reached on a pass d's pdfTeX_L protocol runs (pdfTeX's own or a `doutD`
    one, a return or a halt inside the span) have different graded outcomes. Its
    every-treatment-Outside conjunct is a theorem of the admissibility and the split
    (`kill_of_decision_split`, `kill_iff_decision_split`), at both strengths (`DecisionSplitV`,
    `ai0c_kill_v_stmt`) and both legalities.
  - **A call's outcomes are defined by decision** (§1.7 "dout by decision", §5). The trusted field
    `dout` is ONE declarative definition (AI0c.v §3, items (a)-(h)): (a) the decisions as data
    (D1 (π, h, B): the pass, whether hyphenate runs, a legal breakpoint sequence with every forced
    break; D2 (rec, fire), the fire forced at a forced penalty and at a too-full page and legal only
    where least_page_cost<awful_bad or rec; D2's insertion whole or split; D3 a split point), (b)
    each decision's DICTATED run (20 choosing tests dictated, 5 left to pdfTeX's code, each at its
    own pdftex.web line), with the argument that every dictated run is well defined and its layout
    is the decision, (c) its outcome, a return or a halt, each error site said to depend on the
    decision or not, (d) LegalAll, (e) LegalChosen through ChosenDec, (f) pdfTeX's own outcome
    (its decision's dictated outcome, up to font and string numbers), (g) the capacities, (h) the
    test table. `twin/tests.txt`'s header, form and key sequence are checked in every copy, its
    texts byte for byte against pdftex.web where it is found [M: the build logs: `ok
    twin/tests.txt's 25 texts, each byte for byte pdftex.web's line`]; what each test dictates is
    prose (a LIMIT line). Every pdftex.web line dout's prose and tests.txt cite was printed and
    checked [M: `~/.cache/lp-ai0c/v15/p5/web/cited_lines.txt`, 224 distinct citations, and `ctx_now.txt`, their 323
    places with the prose before each; the 92 new since part 1 read one by one, none wrong].
  - **Decisions are taken at their calls** (§1.7, §5). The trusted fields `dcall` and `dret` mark
    the calls and returns of D1 (line_break), D2 (the page builder's champion test and one
    insertion's choice) and D3 (vsplit's vert_break). Coq sees `doutD` (a call, a return of its
    kind, `KeepsCall`); `twin` and `twinD` are definitions. pdfTeX_L jumps from a call to a
    `doutD` return, and a run ends where R halts or at a `DHalt` outcome (`LStep`, `LEnds`).
  - **The subset, as a premise, and what it gives** (§1.7, §6). `ChosenSub` (AI0c.v §10e) is
    `dout` (e)'s "LegalChosen is a subset of LegalAll" as a Coq premise; under it every LegalChosen
    pdfTeX_L run, pass and protocol run is a LegalAll one, the PASS meaning, a treatment and
    LTwinsHalt carry down to LegalChosen, DecisionSplit and the KILLs carry up to LegalAll, and a
    LegalAll PASS member is a KILL at no LegalChosen pair (Proofs.v §Mono); where a field does not
    carry (ObsAdmissible's two upper bounds) a theorem says what a pair admissible at both forces
    (`adm_both_reach`, `adm_both_twin`). Nothing checks the premise of pdfTeX's `dout`.
  - **Abstraction is forced at every decision call** (§1.7). Every call is a segment end
    (`SegEnd`'s `DecCall`) with no frame open (`dec_segments_stmt`), so every call a pass reaches
    is a fold state of every kernel run (`call_trace`, `dec_fold_state`); a treatment's case at
    each such call covers every outcome (`CallsCovered`); and no decision call precedes a
    treatment's body start (`DecAfterBody`, at calls).
  - **The kernel class is the branching class** (§1.7). A summary case may be `Branches` of
    continuations and end alternatives, sound where ONE branch describes the run; the fold carries
    a worklist with one shared fuel. What the class still cannot express is stated (§1.7), since
    version 15 with an outcome whose own continuation does not halt (R14K-6).
  - **Inv and the bounds are taken under pdfTeX_L**: Inv is exactly what pdfTeX_L reaches
    (`inv_determinedL`); ObsAdmissible is satisfiable (`lreached_admissible`,
    `keepsD_admissible`); review 11's CatConflict premise is unsatisfiable for twins and for a
    call and its return. The meaning theorems and their monotonicity carries use ObsAdmissible's
    Inv fields only, neither `ObsClosed` nor a `same_obs` field (re-measured on version 15's tree
    by version 14's plants; an owner decision, §6).
  - A treatment's body starts no later than the last boundary before the step that reads
    the `}` of the main file's unique literal `\begin{document}`. That is before `\begin`'s
    body, `\document`, the .aux read and the hooks (§1.7, F9).
  - `body_pos` is GRAY on four classes (§1.7):
    - (a) a doubled byte before the literal on its line, and (b) a `%` before it on its
      line, where TeX's buffer column can differ from the file's byte column or the literal
      is commented;
    - (c) another spelling of the environment's start;
    - (d) a first line that pdfTeX's parse_first_line reads as `%&`, which can load another
      format and TCX.

    28 Coq tests evaluate it.
  - **PASS (3)'s member conditions** are checked on every pass the protocol may run on a
    member for its kernel: the member reaches its body start (`ReachesBody`) and every pdfTeX_L
    configuration of its passes halts (`LTwinsHalt`). A kernel that decides a document runs its
    second pass (`decided_kpass_next`). `LTwinsHalt` is carried twice: on the passes a deciding
    treatment folds, `CallsCovered` refutes what it refutes (version 14, part 2b, [I], §6).
  - **The sentinels discriminate** (Sentinels.v, Split.v; §5, §7). Version 15's: §H (c) ported
    (R12K-1's one-segment shape under version 14's statements: no split, no KILL, a treatment with
    no Branches case and PASS on [d0]); §N (b) the kept items (`kc_no_doutD`, `kc_no_split`), (c) a
    `dout` lacking pdfTeX's own outcome (`oo_split`), (d) vacuous halt coverage (`hv_vacuous`); and
    `rg2_meaning` with its jumps written out. Version 14's: a halting span in both directions (§L
    (a), (b)); the forced fold at a call (§L (c)); a cause-only split, GRAY under a verdict-only
    ruling (§M); RG.v and RG2.v (§H (d)); a Stuck return reached by the jump (§A ported); a call
    before the body start (§K ported); §B, §C, §F and Split.v's toy under version 14's statements.
    Version 13's sections are kept as records. Measured, in §7's discrimination table: doutD without
    its kept items and the legality widened are refused at `kc_no_doutD`, jumps only from returns
    at `rg2_meaning`, COut := doutD at `oo_split`, vacuous halt coverage and CallsCovered dropped at
    `hv_vacuous`, the version 12 class at `krc14_obligations`; DecisionSplit's LReach made Reach,
    ChosenSub made True, `dr_page` back to one conjunct and `dr_call` or `dr_dec` made True reach no
    semantic sentinel (§6).
  - A PASS member is a KILL under NO pair (`pass_excludes_kill`), and a LegalAll PASS member none at
    LegalChosen (`pass_excludes_kill_chosen`, under ChosenSub); neither PASS nor KILL speaks of a
    document the model has no verdict on (`kill_has_verdictL`, `pass_member_has_verdictL`).
    Equality does not exclude a KILL: a split between pdfTeX's own return and another decision's
    halt needs no twin pair (`hl_kill_under_eq`).
  - On a toy whose io keeps the text, the KILL fires exactly because the decision decides the
    outcome, over an outcome no run of pdfTeX reaches, at either legality (`Split.v`).
  - The relational protocol loop agrees with the functional one, for every pass function
    that states every triple. The functional one matches the oracle's own code on 340
    sequences, the confirming pass's Outside reason included. Eleven wrong loops are
    refused, each at the expected check (`mutants/`).
  - The scoping's holes can be stated, in LaTeX's measured order. Version 5's None dodge,
    the `\everyeof` escape and the `Some n` re-scan dodge are refused (`Holes.v` tests 6-8).
  - The Obligations, the DesignRequirements and the Treatment can hold together, with PASS, no
    KILL and the pass meaning, at either legality (`Toy.v`).
  - **What the build pins** [M: `~/.cache/lp-ai0c/v15/build-worktree-35e57b63.out`]:
    - Coq's library is the opam switch's: `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH`
      and `OCAMLFIND_CONF` are unset, and `coqc -where` and `coqchk -where` must be the
      switch's `lib/coq`, which the log prints.
    - `h2/coq`'s three files are pinned by sha256 before they compile, and since version 15 PS
      is EXACTLY those three: they are copied into a fresh directory, the copies hashed and
      compiled there, the directory checked to hold nothing else, and every `-Q ... PS` names it
      (`ok PS is the fresh directory holding only h2.sha256's three files, compiled there`).
      Where git sees `f4f50725`, the pin is checked against that commit. coqchk re-checks every
      library: 126 axioms in their closure, all in Coq's standard library.
    - The belts: no assumption, checker-weakening, search-hiding, locality, file-loading,
      module, notation, hint, class, instance or coercion command in any file, comments
      included; no CoInductive, CoFixpoint or `cofix` either, and the eliminator-name and Local
      belts run again on each file with its comments and strings blanked, across lines (review
      12's pob). No Record, Structure, Class, Inductive, CoInductive or Variant command in any
      library holds a `:=` but its own. No Global command, and the 3 option commands on the
      comment-blanked text are exactly `options.allow`'s.
    - `Check.v` binds 752 heads: cited theorems, tests, sentinels, record fields, and 61
      eliminators. With its 507 definitional equations, each of its 1259 statements (1240
      Props, 19 Types) is first elaborated ALONE, with no head in sight, so no hole, untyped
      binder or unfixed implicit argument can be filled from the head's type. Its comments are
      read as Coq lexes them; an equation whose right side names its own pinned constant is
      refused, and so is any cycle in the pin graph (568 pins, 1772 edges, no cycle) and any
      alias of a constant (14 aliases, each to a constructor or an inductive). The heads must be
      exactly `Check.heads` (752), and the 568 pinned names exactly `Check.defs`.
    - Coq then computes what the statements mean (stage 4a): from Check.v's 691 statements
      but its pins, its search reaches 507 AI0c definitions and fixpoints and 61 inductives
      and records (143 constructors, 93 of the 156 record fields, each a plain projection,
      no let in their types), none opaque, and stops at 117 names of PS and Coq's library.
      Those are exactly the 568 pins. Since version 15 a reached PS name must be in PS.Syntax,
      PS.Values or PS.Interp: `reach: the search stops at 46 PS names, in the PS libraries
      PS.Interp, PS.Syntax, PS.Values; Coq loads 3 PS libraries`.
    - Stage 4c: each of the 61 inductives and records is pinned by its eliminator binding, and
      its `_ind`'s type is `Constr.equal` to the scheme Coq generates (19 Prop: Minimality;
      42 Type: Induction).
    - Stage 4b prints one sha256 over the standard library's files that the 71 Coq names the
      search stops at come from (14 libraries, which load 214 `.vo` files), and the three
      `.v` files the primitive whitelist is read from (`74a7a92b...`, version 14's). Nothing
      compares it: a LIMIT.
    - G: `twin/G.roots` must be `twin/G.txt`'s and `twin/errs.txt`'s three header lines (2
      roots, 19 stop, 13 input); where pdftex.web with the pinned sha256 is found, gscan.py's
      recall check passes (1333 lines checked, floor 1000; 1742 `:=`, 1729 kept and parsed,
      13 blanked), G.txt is its output byte for byte, precision_check.py confirms 926 of 926
      entries and 6 of 6 eqtb site entries, finds from G.roots exactly G.json's closure
      (124 layout and 19 input-side routines, 0 differences), and its error-site list is
      twin/errs.txt byte for byte (28 layout and 8 input-side routines calling an error
      routine). Where it is not found, the last line names G.txt's, errs.txt's and tests.txt's
      provenance (since version 15). The log prints 7 LIMIT lines: the scan and errs.txt read
      pdftex.web alone (not web2c's change files, whose error sites twin/errs_ch.txt lists by
      hand, nor the C library its routines call); G's and errs.txt's co-located files changed
      together pass; tests.txt changed with its pinned counts and keys passes where pdftex.web is
      not found, and what a test dictates is prose; `dout`'s capacities clause; `dout`'s font
      and string numbers; an object changed together with its pin; the standard library's
      sha256.
    - The log opens with the sha256 of every source file it reads (27 lines).
    - The audit runs Print Assumptions on each of the 3438 constants Coq lists in the eight
      libraries and on Check.v's 1488 names, by fully qualified name (4926 blocks, 1369
      closed). Every assumption used is one of the names Coq's three primitive files declare
      with `Primitive` (27 of their 59). The Check library's 1259 constants must be exactly
      the bindings checkv.pl parsed.
  - **514 planted rows ended as wanted** (§7) [M: `~/.cache/lp-ai0c/v15/plants/summary.txt`, of
    part 3's plant candidate `f021708e`, whose build inputs this commit's equal with comments
    blanked, every `.v` file in as many lines, `~/.cache/lp-ai0c/v15/p5/cmp/cmpstrip15.txt`]: its
    last line reads `REV=f021708e tree=5a066243cdacdf07decd3c1e4a2d133af8279981 rows=514 as-wanted=514 WRONG=0: refused=459, controls ALL OK=2, SHA rows ALL OK=11, LIMIT rows ALL OK EXCEPT provenance=19, BARE rows=55 of which ALL OK=22`. Version 14's 457 rows are ported among them, with review 14's plants (PL1 in both forms, PL3, closure's jumpret, killmeaning's strengths_L4), twin/tests.txt's rows, the weakenings of version 15's sentinels and theorems and §3's rows (§7).
- **Not claimed.**
  - That a kernel for pdfTeX meeting the Obligations exists.
  - That a real AI-7 `step*` can meet `ai7_agrees_stmt` and `lev_coherent_stmt`, or define
    scan's flag, `dcall`, `dret` and `dout` as stated.
  - Which `same_obs` the Treatment uses, if any. Inv is determined under pdfTeX_L, and the
    meaning theorems use no `same_obs` field (§6), but part (3) must commit to one before any
    battery is graded unless the owner drops it (§6). That the KILL is about LAYOUT rests on
    `dout` meaning what AI0c.v §3 says: the outcomes of one decision call's dictated runs under
    legal decisions (§1.7, §5).
  - That `dout`'s prose is right: the decision lists, the dictation, the site list, ChosenDec and
    the arguments that every dictated run is well defined, that its layout is the decision and that
    pdfTeX's code under any parameter values decides a legal decision up to ChosenDec's
    intersection, are readings of pdftex.web [R/I]. Coq checks only `doutD`'s filter and, under the
    premise `ChosenSub`, the monotonicity; nothing checks the premise of pdfTeX's `dout`, nor what a
    test of tests.txt dictates.
  - That pdfTeX's own outcome is its decision's dictated outcome in font and string NUMBERS: its
    search can load expanded font instances its decision's run does not (a LIMIT line; §6).
  - That D4's search finds every place a layout routine chooses by cost or badness, and that
    `dcall` and `dret` mark every call and return of D1-D3: readings of pdftex.web, not proofs
    [I]. G and `twin/errs.txt` are evidence for `KeepsCall` and for `dout`'s halts, not
    definitions; their checks bound how they can be wrong, but they read pdftex.web without
    web2c's change files and the C library (LIMITs, §5, §7), whose error sites
    `twin/errs_ch.txt` lists by hand.
  - That the capacities clause holds: overflow outcomes of AI-5's four capacities are trusted out
    by `dout`'s definition and printed as a build LIMIT line; every other capacity halt is an
    ordinary outcome (§6).
  - That every two pdfTeX_L protocol runs with different outcomes give a DecisionSplit (the
    converse of `split_runs`): not proved, and false where a hybrid's own continuation does not
    halt, which is GRAY [I].
  - That every weakening is caught by a semantic sentinel: DecisionSplit's LReach made Reach,
    ChosenSub made True, `dr_page` back to one conjunct, and `dr_call` or `dr_dec` made True reach
    none (§6, §7).
  - How many real documents the GRAY classes take. Rule (a)'s cost on real documents is
    unmeasured (§6).
  - That a change to an object made TOGETHER with its pin is seen: it passes every stage,
    and only Check.v's diff and sha256 show it (rows L_body_with_eq and V10_L_ind_with_elim,
    §6, §7). Nor that two fields of one type in a record in Prop cannot swap unseen; that
    changes no meaning [I] (§6).
  - That pc1 with no Definition, an Import alone between the two comments, is refused once
    checkv.pl's stripper is version 11's: the constants' comparison sees only constants
    (row V12_pc1_import_L2, §7). Stand.v, each statement elaborated without the Import,
    stays what pins the statements.
  - That Sentinels.v §E holds of version 14's statements: it is kept as version 12's record
    (§6); §D, §G, §H (a)-(c) (§H (c) since version 15 also ported), §I and §J are version 13
    records, each with what carries its discrimination now (Sentinels.v's header).
  - Version 15 has not been reviewed yet: review 15's design checks read part 1's `dout` prose
    only (§2).

## 1. The design, in seven points

1. **The world owns the job.** `World.w_doc_io`, `w_next_pass` and `w_clear` define the
   job, and `Pass` and `Protocol` follow `_oracle.run_to_fixpoint` case for case, with
   ∃ fuel per pass. The kernel only parses a document (`k_parse`).
2. **A summary case is relative to its use site.** `Post w d` applies a write set to the
   state where the summary is used, and its capacity increments `d` are a function of that
   state, so they can grow with an argument's size.
   - A cached entry must be sound at every boundary state that meets four conditions: it
     satisfies the entry's read-set key; it starts an occurrence of the segment, by the
     kernel's occurrence predicate; it is in γ of the use-site state; and it is of the
     entry's kind (`SoundEntry`).
   - Because the occurrence predicate and γ are the kernel's own, "keyed by read set" binds
     only with `av_local_stmt` (for reuse) and with the Treatment of point 7 (for AI-0c's
     PASS and KILL).
3. **A hole is the life of a parameter level.** `Hole i j w_h k` says three things:
   - the engine pushes, for the j-th time from the current configuration, a parameter level
     whose token list decodes to argument i's tokens;
   - the hole lasts until the first pop at that level's depth;
   - `k` continues from there.
   - **What j counts.** Every push of a parameter level whose tokens decode equal to the
     argument's: other macros' copies, and unrelated lists that happen to hold equal tokens
     (NFSS's shape names `it`, `sl`, `n`). So j depends on the use-site state as well as on
     the argument's tokens, and a case's constant j must be guarded on that state. In
     upright text `\emph{x}`'s execution is the 6th push (j = 5): pass_text's skip of the
     math branch, `\text@command`'s scan, `\text@command`'s two reads of its copy
     (`\edef`, `\check@nocorr@`'s scan), `\check@nocorr@`'s copy, then the execution
     (`Holes.v` test 1). In italic text `\emph{n}`'s is the 7th, since `\em`'s `\upshape`
     pushes NFSS's `{n}` first; in upright text `\emph{it}`'s is the 6th (review 5, R5F-1).
   - **j is the kernel's choice.** The same hole can be stated for a j that names a copy,
     and two arguments with equal tokens are told apart only by j. So "the hole is the
     execution" is the kernel's admission, not something the statements guarantee. The
     same holds for which scan `arg_scan = Some n` names among scans of equal tokens; since
     version 7 the table no longer depends on that choice (below).
   - **Where the push is counted from.** From the current configuration, so a continuation
     can hole a macro's second argument (test 2). The hole is tied by tokens, not by a
     scan, so a segment that resumes after the page builder can hole an argument scanned
     before it (test 3).
   - **The tokenization-time table** (`args_scanned_stmt`, AI0c.v l.2144). AI-7's `scan`
     carries a flag: TRUE iff some token of this argument was TOKENIZED during this scan,
     that is, get_next made it from a file or terminal line (state ≠ token_list), not from
     a token-list level (AI0c.v l.530-537). The flag is trusted, like `scan` itself (§5). A
     scan in the segment whose flag is true and whose tokens decode to the argument's is a
     `TokScan` (l.1847), and the table is stated there: all 256 catcodes and `\endlinechar`
     are the ones the kernel declared (`env_holds`). It is read at the scan's end, which is
     exact for catcodes, since macro_call scans without expansion.
   - **Arguments scanned in their own segment** (`arg_scan = Some n`): the n-th scan after
     the segment's start stores tokens that decode to the kernel's (`ArgScanned`, l.1834),
     AND every scan in the segment that tokenized these tokens meets the declared table
     (`TokScansHold`, l.1852). Version 6 checked the table only at the scan `Some n` names.
     Naming a later token-list re-scan of equal tokens, which every
     `\DeclareTextFontCommand` command makes through `\text@command`, then left the file
     scan's table unstated (review 6, R6C-4). `Holes.v` test 8 refuses that declaration
     with a wrong table and admits it with the right one (l.671, l.692).
   - **Arguments declared scanned before the segment** (`arg_scan = None`): admissible only
     if no scan in the segment that stores those tokens tokenized any of them (`NoTokScan`,
     AI0c.v l.1860). So a kernel cannot declare None for an argument whose tokens the engine
     tokenizes during a scan in the segment; a token tokenized in the segment BEFORE the
     scan that stores it does not count (exception 1 below; AI0c.v l.2122-2128; review 7,
     R7C-4 (b)). Version 6 asked instead whether a FILE level was on top at the scan's end.
     A scan delimited by a token of `\everyeof`'s list, which next_line pushes above the
     file when it ends (catchfile's `\CatchFileDef` pattern), escaped that test (review 6,
     R6M-5); `Holes.v` test 7 refuses it now (l.617). Version 5's dodge, an earlier push of
     equal tokens, stays refused (test 6).
   - Both rules tie by tokens, so they also refuse a truthful declaration when another
     argument with equal tokens is tokenized in the same segment under another table; the
     kernel then cuts the segment there (completeness only).
   - **What the table rule does not state** (AI0c.v l.2132-2143):
     1. a look-ahead token made by `\futurelet` or `\@ifnextchar` before the scan began and
        scanned from a backed-up list, for `Some` and `None` alike (the scan that stores it
        tokenized nothing);
     2. a line next_line loaded, with its `\endlinechar`, before an assignment to
        `\endlinechar`;
     3. a delimited argument that mixes earlier token-list tokens with file tokens: the
        scan is a TokScan, and its end is the right moment for the file's tokens only;
     4. the table of an argument scanned before the segment, whose tokens are checked where
        a hole pushes them;
     5. an argument the kernel does not list, or lists with tokens no scan stores. It binds
        nothing: no hole and no copy can be stated on it.
   - **A level's life is not its argument's execution.** The level is popped at the first
     get_next, back_input or macro_call that finds it exhausted. That can happen:
     - mid-command: a number, dimen, glue or keyword scan, an optional space,
       `\expandafter`, `\futurelet`'s second token, or a macro whose arguments lie beyond;
     - in main_loop's look-ahead, with a ligature or kern pending (pdftex.web
       l.28952-28965);
     - at back_input's cleanup, for a `\futurelet` peek;
     - in macro_call's conserve-stack-space loop, before a final macro's body is pushed
       (l.9358-9359);
     - at `\end` or `\dump`, where final_cleanup pops every remaining level, exhausted or
       not (l.33520-33521).
     `\aftergroup` and `\afterassignment` tokens that the argument's last command inserts
     act after the pop; ones inserted earlier in the argument act inside it. So an
     argument's last command may finish in the continuation.
4. **The fold resumes a hole exactly at its own pop.**
   - The kernel must report every pop at an open hole's depth (`popped_exact_stmt`), and
     only pops that happened.
   - Every segment's summary stops at such a pop (`SegEnd`).
   - AI-7's stack events must agree with the stack's height on every step of a job
     (`lev_coherent_stmt`, AI0c.v l.2067). The step condition is `HeightStep` (l.1144), which
     part (3)'s invariant must also meet on every step from it (§1.7). With heights
     coherent, the first pop at depth d after a push at depth d is that level's own. The
     exception is a step that hides a matched pop and push, which only lengthens what a
     hole spans.
5. **The page builder is outside every other summary.** Every segment stops at
   `build_page`'s entry, so the page builder and the `\output` tokens it pushes are summarised
   on their own, looked up by read set at the state where they fire. No page-safety
   assumption appears anywhere. A segment may start where its own end condition holds
   (test 4). In LaTeX the only push inside build_page is fire_up's `\output`, read up to its
   brace, so LaTeX's page-builder segments are `Post` or `Ends`.
6. **The verdict is what the oracle grades,** (rc, PDF written). The cause rides beside it:
   exact against the model's log, and against the real log with its own corollary, through
   a trusted mapping to the oracle's extractor (§5; review 6, F6-5).
   - **The installation is a set of labels.** It is the pdfTeX revision, char signedness,
     the tree digest and the work root's file-system semantics, which must be byte-exact.
     `Installed` only compares them, so E, W and d fix the index.
   - **The headline corollaries take ADR-015's world premise** (`FaithfulEngine`,
     `FaithfulCause`), for every installed document, about the oracle on the installation
     the kernel names. Their `*_at` forms take only what the proofs use, agreement at d
     (`OracleAgreesAt`). Document by document, that premise and the conclusion coincide
     whenever the kernel decides d (review 5, R5M-6).
   - **The world premise does not ask the oracle to have run.** Version 6's
     `FaithfulEngine` also asked for SOME outcome (a verdict, a timeout or a refusal) on
     every document the model decides. No theorem used it, and it is false for an oracle
     relation that records only the runs made, such as a battery's grades (review 6,
     R6M-8). Version 7 dropped it (AI0c.v l.372-383), so `FaithfulEngine` is
     `OracleAgreesAt` at every document (`faithful_agrees_at`, Proofs.v l.1519-1521,
     `exact (H d)`), and for such a relation it says nothing about a document nobody ran.
7. **PASS and KILL say what they are meant to.** PASS(d): some treatment decides d, and then
   every legal layout of d gives the graded outcome the treatment gives, so layout cannot
   change the verdict or the cause, a layout whose decision halts the run included. KILL(d):
   d's graded outcome depends on a layout decision, two outcomes of one decision call leading
   to different graded outcomes, and hence every treatment is Outside. Version 13 stated both
   in Coq and proved the rest (brief §0); version 14 keeps the statements' form over a
   pdfTeX_L whose decisions are taken at their CALLS, with a call's halts among its outcomes,
   and over the branching kernel class (review 13, R13P-1, R13K-1; brief §0); version 15 keeps
   them again and defines a call's outcomes BY DECISION, as the dictated runs of legal decisions,
   and proves the monotonicity that LegalChosen's being a subset of LegalAll gives (review 14,
   R14P-1, R14P-2, R14K-1, R14K-2, R14P-3; brief §0, §1). A treatment
   (`Treatment Inv same_obs K`, AI0c.v l.3308) is a kernel that meets the Obligations and the
   DesignRequirements, is pinned, has γ, occurrence predicate and cached keys closed under
   `same_obs` on `Inv` toward every configuration from which some pdfTeX_L run ends
   (`ObsClosed`, l.3260), starts its body before every decision CALL of its passes
   (`DecAfterBody`, l.3272), and whose case at every decision call it can reach covers every
   outcome of the call (`CallsCovered`, l.3299). PASS (3) adds two conditions on each member
   it lists, on the member's own passes (below).
   - **Why version 13 changed approach, and what version 14 fixed** (brief §0). Reviews 10, 11
     and 12 each found the next gap between a hand-made approximation and what PASS and KILL are
     meant to say: the kernel class asked more than the protocol consumes (R11F-1; R12K-1);
     `twin`, defined as what a twin may differ in, was too large or too small in a new way each
     round (R10F-*, R11F-2, R11F-3, R11X-1, R12W-2..6, R12C-3, R12T-2); and abstraction was
     forced only at page builder entries (R12C-1 = R12W-1). Version 13 fixed the class, not the
     next instance: it stated the two meanings and derived the rest, and named what remained as
     LIMITs (the halting-span LIMIT and the capacities clause). Review 13 found the classes those
     still left: a decision whose span HALTS the run was in no pdfTeX_L run (R13P-1, R13T-2,
     R13P-2, R13C-2), and a summary described ONE segment, so layouts halting in different
     segments could not both be summarized (R13K-1). Version 14 makes the halt an outcome of the
     call and lets a case branch; the halting-span LIMIT becomes part of the semantics, and what
     the class still cannot express is stated (below). Review 14 found the class version 14
     left: the span's run under a decision was defined OPERATIONALLY (LegalAll by freed tests,
     LegalChosen by changed and restored parameters), wrong in both directions (R14P-1, R14P-2,
     R14K-1, R14K-2, R14P-3). Version 15 defines it by decision: a decision is data, its run is
     pdfTeX's own span code with each choosing test dictated, the tests a committed table the
     build checks against pdftex.web, so LegalAll's outcomes are the D1-D3 layouts by
     construction and LegalChosen a subset of them. What remains trusted out is the capacities
     clause, and what remains a LIMIT is pdfTeX's own outcome in font and string numbers (§6).
   - **PASS(d), stated and proved.** `pass_meaning_stmt` (AI0c.v l.3377) says it: where K
     decides d, d's pdfTeX_L protocol (`LProtocol`, l.3343: the oracle's loop, LoopRel, over
     `LPass`, l.3337, a pdfTeX_L run of a pass that ENDS, at R's halt or at a `DHalt` outcome of
     a call it reaches, `LEnds`, l.2930) has an outcome, every run of it has K's (the verdict,
     and for KNotReady the cause: `graded_as`, l.3362), and all of them have ONE (verdict,
     cause). `pass_meaning` (Proofs.v l.4522) proves it of every treatment, under every
     admissible (Inv, `same_obs`), at every legality, with nothing admitted and no Obligation
     added; `ai0c_pass_meaning` (l.4544) gives it for every member a PASS lists. pdfTeX's own
     protocol is one of the runs (`pass_lpass`, `protocol_lprotocol`, l.4405, l.4414). A
     pdfTeX_L run takes any legal decision at every decision call, on every pass, its later
     decisions included, and LoopRel's continuation from the files each pass leaves.
   - **KILL(d), stated, and its last conjunct proved.** `DecisionSplit` (AI0c.v l.3413): on a
     pass d's pdfTeX_L protocol runs, in its role (`LRunsAs`, l.3354, over `LLoopPass`,
     l.3348), at a decision call c that a pdfTeX_L run of the pass reaches, two OUTCOMES of c
     (`COut`, l.2900: pdfTeX's own, `OwnOut` l.2892, from R alone, or a `doutD` one; a return or
     a halt inside the span) have different graded outcomes (`GradedOut`, l.3387: a return's is
     its `GradedIn`, l.3119, pdfTeX's continuation from it with the protocol going on by
     `LoopAfter`; a halt's is the pass ending there, its (rc, pdf, err, files), then LoopRel).
     `ai0c_kill_stmt` (l.3429) is `ObsAdmissible` /\ the K0 conjunct /\ `DecisionSplit` d /\
     every treatment Outside, and the last conjunct is a theorem of the others
     (`kill_of_decision_split`, `kill_iff_decision_split`, Proofs.v l.4559, l.4573): a
     DecisionSplit is two pdfTeX_L protocol runs with different outcomes (`graded_out_lprotocol`,
     l.4467; `split_runs`, l.4489), which `pass_meaning` forbids wherever a treatment decides d.
     So a KILL can never hold without a layout split, whatever the kernel class misses. The
     verdict-only strength is `DecisionSplitV` (AI0c.v l.3420) and `ai0c_kill_v_stmt` (l.3438),
     with `decision_split_of_v`, `kill_v_iff_decision_split` and `kill_v_killL` (Proofs.v
     l.4586, l.4594, l.4607): see "Two strengths of the KILL" below.
     - The split names no observer equivalence and no body start, and the pass is one the
       pdfTeX_L protocol runs: it is a property of d and pdfTeX_L alone [R: AI0c.v l.3413].
       Every decision call a pass reaches is at or after a treatment's body start
       (`DecAfterBody`), so the KILL also counts a dependence that shows only after an earlier
       alternative decision.
     - Whether every two pdfTeX_L protocol runs with different outcomes give a DecisionSplit
       (the converse of `split_runs`) is not proved, and it holds only where every hybrid run
       halts [I: by a hybrid of the two runs, jump by jump, each alternative continued by
       pdfTeX's own run as GradedOut grades it; no theorem here needs it]. Version 15, part 2
       (review 14, R14K-3): where a hybrid's own continuation is Stuck or diverges while both
       runs end, no DecisionSplit holds although the protocol has two outcomes; every treatment
       is then Outside and the document is GRAY (AI0c.v's DecisionSplit comment, and the class
       limits at the fold, R14K-6). Version 14's "exactly" there is dropped.
   - **Where the decisions are: dcall, dret and dout** (AI0c.v §3; trusted, §5). `dcall c =
     Some k` (the field, l.598; its prose l.561-597) iff c is at the CALL of a span of D_k, and
     `dret c = Some k` (l.560; prose l.540-559) iff the step that produced c RETURNED from one:
     D1 line_break, D2 the page builder's champion test at a legal page breakpoint and one
     insertion's whole-or-split choice, D3 vsplit's vert_break. The calls are listed under
     "Decision calls" below; the returns [R: pdftex.web, each line printed in this part,
     `~/.cache/lp-ai0c/v14/p4/web/cited_lines.txt`]: D1 after line_break's last statement
     (`pack_begin_line:=0`, l.24204) to end_graf (l.29990) or init_math (l.30616); D2 at
     fire_up(p)'s call (l.28274) where the champion test (l.28253-28278) fires and at the
     statement after its use (l.28155) where it does not, and at the end of the insertion's
     choice (l.28322); D3 into vsplit at l.27742. `dout lg c o`
     (version 15: the field at the end of AI0c.v §3's Resumable, its ONE definition the prose
     before it, items (a)-(h); `DOut`, l.492) holds iff c is at a call of D_k and o is the
     outcome of the DICTATED RUN of a decision δ legal by lg: pdfTeX's own span code with the document's own
     values, each choosing test of `twin/tests.txt` taking the outcome δ dictates; `DRet c'`, the
     first decision return of kind k after the call on that run, or `DHalt rc st`, any error,
     fatal error or overflow it raises, which halts the run under `-halt-on-error`. The decisions
     as data, the dictation and what two returns of one call may differ in are below ("dout by
     decision").
     Coq sees `doutD` (AI0c.v l.2879): `dout`, `dcall c = Some k`, and for `DRet c'`, `dret c' =
     Some k` and `KeepsCall c c'` (l.2865); `twin` (l.2907, two returns of one call) and
     `twinD` (l.2915) are DEFINITIONS. **Legality is a parameter** (`Legality`, AI0c.v §3, whose
     comment cites dout's definition): `LegalAll`, every legal decision (dout (a), (d)), and
     `LegalChosen`, the legal decisions pdfTeX's own code arrives at from the call with the
     owner's listed parameters set to some values, each run with the document's own values
     (dout (e)), a subset of LegalAll's BY CONSTRUCTION (which parameters, is the owner's to
     name, §6). `dout` takes it as its first argument; no proof inspects it, so
     every theorem holds at both, and the instances are written out (`pass_meaning_all`,
     `pass_meaning_chosen`, `kill_of_decision_split_all`, `kill_of_decision_split_chosen`,
     `kill_v_of_decision_split_all`, `kill_v_of_decision_split_chosen`, Proofs.v l.4694-4734).
   - **pdfTeX_L** (AI0c.v §10b). `LStep c c' := step R c = SNext c' \/ (dcall c <> None /\
     doutD lg c (DRet c'))` (l.2924), `LReach` its reflexive and transitive closure (l.2927),
     `LEnds c rc st` (l.2930) R's halt at c or a `DHalt rc st` outcome of a call at c, `LHalts`
     (l.2934) and `LReached` (l.3229). pdfTeX's own run is a pdfTeX_L run through R's steps
     (`pass_lpass`), so no field says that pdfTeX's own decision is among `dout`'s outcomes; the
     prose still does.
   - **Abstraction is forced at every decision call.** `SegEnd` lists `DecCall` (AI0c.v l.1117)
     beside `DecRet` (`SegEnd`, l.1881; `AtBoundary`, l.1121), so no Post, Hole push or end of a
     summary runs past a call, and `dec_segments_stmt` (l.2210, a DesignRequirement, `dr_dec`)
     says no hole is open at a call or a return. So the fold resumes every call a pass reaches
     after its body start at a top-level boundary (`call_trace`, `call_no_frames`, Proofs.v l.947,
     l.4171), and every call a pass reaches is a fold state of every kernel run
     (`dec_fold_state`, l.4381). The segment from a call ends at its return, another call or a
     page builder entry (`call_segend`, l.3992), and a kernel's own segment end there is
     REQUIRED to be a decision return (`call_segments_stmt`, AI0c.v l.2224, `dr_call`), which
     the meaning proofs do not use [M: §6]. `CallsCovered` (AI0c.v l.3299, over `OutHolds`
     l.3283 and `res_branches` l.1342) makes the case the fold selects at a call cover every
     `doutD` outcome: a return in one continuing branch's γ, a halt in one end branch's
     alternative. **Decisions before a kernel's body start cannot escape**: `DecAfterBody`
     (l.3272) puts no decision call at a pass's start or before its body start, so every jump is
     at or after the fold's start (`lpath_reroot`, Proofs.v l.3902); every kernel can meet it by
     starting its body at a boundary before its passes' first call (Toy.v's does, through
     `nocall_after_body`, Proofs.v l.3967); the KILL's K0 need not. Sentinels.v §K, ported, shows
     the clause discriminates: under version 13's form (`DecAfterBody13`, at returns) a kernel
     deciding a call before its body start is a treatment and `pass_meaning` fails for it
     (`k14_weak`, `k14_meaning_fails`, Sentinels.v l.7456, l.7480).
   - **Inv and the bounds are under pdfTeX_L.** `ObsAdmissible` (AI0c.v l.3242) keeps version
     13's eleven fields over version 14's `twinD` and `LReached`, with Inv closed under the JUMP
     (`adm_inv_lower`: a `doutD` return of an LReached call is in Inv):
     - **Inv is an INVARIANT** (`adm_start`, `adm_step`, `adm_height`), closed under the jump
       and holding only LReached configurations (`adm_inv_upper`), so Inv is exactly what
       pdfTeX_L reaches (`inv_determinedL`, Proofs.v l.4026): part (3) chooses only `same_obs`.
     - **`same_obs`** is an equivalence (`adm_refl`, `adm_sym`, `adm_trans`) that relates every
       two `twinD`s in Inv (`adm_obs_lower`), relates two configurations of Inv only if a chain
       of `twinD`s joins them (`adm_obs_upper`), and keeps what the Obligations read and the
       Layout names (`adm_keeps`; `Keeps`, AI0c.v l.2809, with `dcall` and `dret`).
     - It is satisfiable: (LReached, the closure of `twinD`) meets every field wherever the
       stack's height is coherent on pdfTeX_L's configurations (`lreached_admissible`, Proofs.v
       l.4100), and the closure of `twinD` meets them with any Inv that meets its own five
       (`keepsD_admissible`, l.4080).
     - Review 11's CatConflict premise stays unsatisfiable, for twins and for a call and its
       return (`catD_conflict_unsat`, `endlineD_conflict_unsat`, `catCall_conflict_unsat`,
       `endlineCall_conflict_unsat`, l.4114-4126).
     - Every admissible `same_obs` relates a configuration that is no decision return to itself
       alone (`same_obs_off_dec`, l.4045); equality is not admissible wherever an LReached
       configuration has a `twinD` that is another reached configuration, nor pdfTeX's own reached
       set wherever a reached call has a `doutD` return pdfTeX does not reach (`eq_not_admissibleL`,
       `reached_not_admissibleL`, l.4135, l.4144).
     - **What the meaning theorems use** [M: plants, `~/.cache/lp-ai0c/v14/p2a/plants/summary.txt`; re-run on
       version 15's tree with the §Mono carries among the targets, `~/.cache/lp-ai0c/v15/p5/meas/summary.txt`]:
       neither `ObsClosed` nor any `same_obs` field; only the Inv fields. A treatment abstracts
       because its case at every call covers every outcome, not because `same_obs` forgets
       layout; whether to drop `same_obs` and `ObsClosed` is an owner decision (§6).

     `ObsClosed` binds toward configurations from which SOME pdfTeX_L run ends (`LHalts`),
     at least toward those version 12's did (`obs_closed_of_halts`, Proofs.v l.4054). A PASS
     member's pdfTeX_L configurations halt (`LTwinsHalt`, AI0c.v l.3318, in `ai0c_pass_stmt`,
     l.3326).
   - **How pass_meaning is proved** (Proofs.v, the block "version 14: decision calls", l.3821
     on). A pdfTeX_L path is counted by its jumps (`LPath`, l.3845; `lreach_lpath`, l.3864;
     `jump_lreach`, l.3879). With no jump, `main` and pdfTeX's step being a function give the
     fold's end; at a reached call, the fold's first item is there (`call_trace`) with no frame
     (`call_no_frames`), and the case it applies has, for every `doutD` outcome, a branch that
     holds it (`call_case`, l.4243, through `fold_select`, l.4180, and CallsCovered); the fold
     puts that branch where the run goes (`res_branch_cover`, l.4199): a continuing branch's
     item in a later worklist with the same result, the jump's return in its γ, an end branch's
     alternative among the result's ends. THE L-RUN LEMMA `lmain` (l.4270), by induction on the
     jumps: a run ending where R halts ends as `main` says, one ending at a DHalt ends in the
     alternative of an end branch of the case at that call, and at a jump the same fold decides
     the rest. Then one pass from the kernel's body start (`lpass_exact`, l.4305, through
     `lpath_reroot` and DecAfterBody), and the loop by induction on LoopRel over pdfTeX_L passes
     (`lloop_sound`, l.4331). No case failed [M: the build; Print Assumptions on `pass_meaning`,
     `kill_of_decision_split` and the rest: PrimInt63, PrimFloat and PArray only,
     `~/.cache/lp-ai0c/v14/p2a/pa/PA.out`, and the build's audit].
   - **Version 13's design, kept as records** (AI0c.v l.2937-2961, `twin13` to `LHalts13`, and
     §10d, l.3445 on; Proofs.v's version 13 block, renamed `*13`). Version 13's `twin` was a trusted field relating two RETURNS of one
     decision call; Coq saw `twinD13` = `twin13` /\ one kind /\ `Keeps`, and version 13's
     pdfTeX_L (`LStep13`) jumped from a decision RETURN to a `twinD13` of it; SegEnd forced the
     fold at returns only, `DecAfterBody13` was at returns, and there was no `CallsCovered`.
     Version 13's PASS meaning (`pass_meaning13`, Proofs.v l.3448) and KILL route are proved over
     those, and the sentinels of version 13's sections (Split.v's first block, Sentinels.v §C,
     §D, §F-§K) are stated over them, each toy's decision return its own call and `dout` its
     version 13 twin as returns. The paragraphs below that say "version 13" describe them.
   - **The kernel class is the alternative-outcome class** (version 13, part 1; review 12,
     R12K-1, HIGH). The protocol GRADES one pass's (rc, pdf), the cause reported beside it: the
     confirming pass, after a pass with rc 0, or the loop's last pass when it fails
     (LoopRel, AI0c.v l.284-294). From every other pass it reads only whether rc is 0 and the
     files the pass leaves, and with `max_passes` = 3 it never grades the first [R].
     - **Why version 12's class was not enough.** Version 11's class made a kernel state every
       pass's exact triple; version 12 (review 11, R11F-1) let a pass of the loop end with
       `EndsRc rc0 w` / `PEndedRc rc0 files`, the rc bit and the files only. But that still
       fixed, of every pass of the loop, WHETHER its rc is 0, while the graded outcome need not
       depend on that bit: a confirmed pass and a retried one can reach the same (verdict,
       cause). Review 12 proved it in Coq (its Rc.v) and measured it on a constructed pair:
       rg0 and rg1 differ only in `\looseness=0` against `=1`; rg0's first pass has rc 0, rg1's
       rc 1 (`! page total over 40pt before the aux.`) and an aux without
       `\@abspage@last`, and both end VCompiles with no cause [R: review 12's
       `~/.cache/lp-ai0c/review12/killmeaning/tex/proto.out`, which ran the oracle's loop by
       hand]. So the first pass's rc AND its files move with layout, every treatment was
       Outside, and version 12's KILL held where neither split did.
     - **The class** (AI0c.v §7, §8). A summary may end a pass with `EndsAlt alts` (l.1328): a
       finite set of ALTERNATIVES, each an `Alt` (l.1293) that is an exact end `AExact rc pdf
       err w` (what `Ends` states) or an rc-bit end `ARc rc0 w` (what `EndsRc` states), each
       with its own write set. Its `SoundRes` case (l.1929) says the job halts inside the
       segment and its outcome satisfies ONE alternative, with that alternative's files in
       γ (`AltHolds`, l.1894): the real outcome lies in one alternative's γ. The fold ends
       such a pass with `PEndedAlt` (`PassRes`, l.1429; `res`, l.1757). So per alternative a
       kernel states only what LoopRel consumes from the pass in its role: at a pass the
       loop may retry or confirm from, the rc bit and the files (`ARc`); where the loop
       grades it, the exact triple (`AExact`). That triple is exactly what the graded
       (verdict, cause) needs, since `verdict_of` is injective [R: AI0c.v l.270-271:
       `VCompiles` only for (0, true), `VFails rc pdf` otherwise]. An alternative always
       carries files, also at the confirming pass, whose files no pass reads; a kernel
       that states nothing there uses an abstract file value whose `k_gamma_files` holds of
       every file system, since `kF` is its own type [I].
     - **The loop** (`loop_dec`, l.1565; `retry`, l.1598, is its verdict). The loop now
       computes a `Decision` (l.1446): the graded (verdict, cause), or Outside with a reason.
       At each pass it takes every END of the pass result (`over_alts`, l.1527: the one end
       of a `PEnded` or `PEndedRc` pass, each alternative of a `PEndedAlt` set), continues
       from it as version 12 did (an exact end as version 11's `PEnded`, an rc-bit end as
       version 12's `PEndedRc`, Outside `WUngraded` where the loop would grade it), and
       combines the continuations with `agree` (l.1500): their common (verdict, cause) where
       every one is decided and they are equal, else Outside (the first Outside
       alternative's reason, or the new `WAlternatives`, l.1421, where two decided ones
       differ or the set is empty). The confirming pass is read the same way: each of its
       ends is graded, and they must agree. The comparison is on the verdict AND the cause
       (`dec_eqb`, l.1490): `KReady` drops the cause, so the loop's decision carries it, and a
       kernel that decides gives one cause too. `over_alts_iff` and `loop_dec_S` (Proofs.v
       l.1184, l.1150) prove it: a set decides (v, e) iff it is nonempty and every
       alternative's continuation decides (v, e).
     - **Tests** (AI0c.v §11, l.3671-3717): `alt_agree` (review 12's Rc.v shape, two rc-bit
       alternatives, KReady), `alt_exact_agree` (the same, two exact ones), `alt_files_agree`
       (rg0/rg1's shape: the alternatives' files differ too, KReady), `alt_split` (the
       continuations' verdicts differ: Outside `WAlternatives`), `alt_cause` (two compiling
       ends of the confirming pass with different causes: Outside), `alt_empty`,
       `alt_ungraded_last` and `alt_one` (a set of one exact end decides what toy_fail's
       `PEnded` passes do). `loop_rel_agrees_stmt` (l.3754) now quantifies over pass
       functions that state every triple (`StatesTriple`, l.3746), since `rel_of` relates no
       set of alternatives to an outcome either; mutants/RefuteM1-3 discharge it so.
     - **Version 12's ends are the one-alternative cases** (Proofs.v l.2491-2542): rewriting
       every `PEnded` and `PEndedRc` pass as its set of one end (`one_alt`, AI0c.v l.1537)
       changes no decision (`loop_one_alt`); `Ends` and `EndsRc` are sound exactly where
       their one-alternative `EndsAlt` is (`sound_one_alt`); and the fold ends a pass with
       the one-alternative form of version 12's result (`res_one_alt`). Every existing
       kernel, toy and sentinel compiles unchanged but for the KILL's new conjunct (below)
       and version 11's class premise in §H (a) (now `StatesTriple`). The eight loop
       mutants of mutants/mutants.sh were ported to `loop_dec`'s exact-end branch (j8 now
       rewrites the confirming pass's result to Outside `WNoSummary`), and the loop table
       refuses each with the same number of wrong rows as version 12 did (186, 36, 210, 107,
       186, 70, 20, 14 of 340) [M: `~/.cache/lp-ai0c/v13/build-worktree-p1.out` against
       `~/.cache/lp-ai0c/v12/build-worktree-p4.out`].
     - **Re-proved with nothing admitted** (Proofs.v). `main` and `main_trace` (l.573, l.900)
       for every pass the fold ends, through `EndsAs` (l.453: ONE of the pass result's ends
       holds); `kpass_exact_gen` and `kpass_exact` (l.983, l.1007), whose statement
       `kpass_exact_stmt` (AI0c.v l.2256) gains a third conjunct for `PEndedAlt`;
       `cont_uniform` (Proofs.v l.1301), now on the loop's DECISION: one (verdict, cause) is the
       protocol's continuation after every outcome the pass result allows, each alternative
       included, since `agree` decides only where all do (`agree_decided`,
       `over_alts_decided`, `confirm_after`, l.1101, l.1118, l.1278); `retry_uniform`,
       `retry_sound` and `decider_exact` (l.1343, l.1355, l.1478); `kernel_loop` (l.1398: at
       the loop's pass k the kernel is in the files of the end the real run's outcome lies
       in, with the same decision); `kernel_role` (l.1432); `decided_kpass_next` (l.2090).
       `graded_functional`, `graded_from_start` and `graded_protocol` do not read the class
       and compile unchanged. No Obligation was added. Print Assumptions on `rc_summary`,
       `kill_iff_split` and `decider_exact`: primitives only; `loop_one_alt` is closed [M:
       `~/.cache/lp-ai0c/v13/p1/pa/PA.v`].
   - **The kernel class is the branching class** (version 14, part 1; review 13, R13K-1,
     MEDIUM; brief §1).
     - **Why version 13's class was not enough** [R: review 13's killmeaning lens,
       `~/.cache/lp-ai0c/v13/wf_result.json`, R13K-1]. An `EndsAlt` case made EVERY alternative
       halt before the same segment end (its `SoundRes` case is one `HaltsBefore endP`), a
       `Post` made every configuration reach that end, and the fold carried ONE abstract state,
       which at a decision return holds the twins (`dec_fold_state`, `ObsClosed`). So two legal
       layouts whose runs part at a decision return, one halting at once and the other running
       on past later forced segment ends, could not both be summarized, although LoopRel reads
       only the rc bit and the files there. Review 13 re-measured rg0/rg1 (rg1's first pass halts
       at `! page total over 40pt before the aux.` after build_page has contributed the lines;
       rg0's ships `[1`; both protocols end VCompiles with no cause) [R:
       `~/.cache/lp-ai0c/review13/killmeaning/tex/proto.out`] and proved in Coq, on RG.v and RG2.v,
       that every treatment was Outside with no DecisionSplit (GRAY), and that version 12's KILL
       form, without the split conjunct, held under version 13's class [R:
       `~/.cache/lp-ai0c/review13/killmeaning/coq/RG.v`, `RG2.v`]. So the split conjunct was
       load-bearing there, which the paragraph on the split conjunct below said only of version
       12's class.
     - **The class** (AI0c.v §7, §9). `Res` gains `Branches b bs` (AI0c.v l.1329): a NONEMPTY finite
       list `b :: bs` (nonempty by construction) of `Branch`es (l.1310), each a continuation
       `BPost w d` (what `Post` states) or an end alternative `BEnd al` (`AExact` or `ARc`, with
       its own write set). Its `SoundRes` case (l.1955) says: given every continuing branch's
       capacities (`BrCaps`, l.1920), ONE branch describes pdfTeX's run from c (`BrHolds`,
       l.1906): either the run reaches the segment's end in that continuation's γ, with
       `Post`'s `hist_ok`, capacity and admission conjuncts, or it halts before the end and that
       alternative's `AltHolds` holds. Which branch is the run's need not be known. Holes are
       unchanged, and a hole's continuation may itself branch (its `k` returns any `Res`).
     - **The fold** (AI0c.v §8, `fold` l.1723). It carries a WORKLIST of `Item`s (l.1642),
       each a frame stack and an abstract state, and the LEAVES the finished items ended with;
       one fuel, shared by every item, decreases at every step of any of them. It steps the
       first item as version 13's fold stepped its one state; a `Post`, a `Hole` or a popped
       frame's continuation continues it; `Ends`, `EndsRc` and `EndsAlt` end it with a leaf; a
       `Branches` case, once every continuing branch's capacities fit (`br_caps_ok`, l.1646),
       replaces it by one item per continuing branch, first in the worklist (`br_items`,
       l.1651), and a leaf of its end branches' alternatives (`br_leaves`, l.1660). Where
       no item is left the pass ends with the leaves (`pass_of_leaves`, l.1549: one leaf is its
       own result, several are `PEndedAlt` of all their ends); where any item is Outside, or the
       fuel runs out, the pass is Outside with that item's `Why`. `loop_dec` and `retry` are
       unchanged: a pass's alternatives are its leaves' ends, and the loop decides (verdict,
       cause) only where every one of their continuations does (`over_alts_iff`).
     - **Re-proved, with no Obligation and no DesignRequirement added** (Proofs.v). `main`
       (l.573) over the worklist: every item, at every configuration its frames, γ and the
       boundary describe, has its run end as the fold's result says (`Goal`), and a branching
       case's run follows one branch, a continuing branch's item being in the next worklist
       (`br_items_in`) and an end branch's alternative among the leaves (`br_leaves_in`), which
       stay among the result's ends (`acc_incl`, l.500). `main_trace_at`, `main_trace` and
       `dec_trace` (l.743, l.900, l.925) for every item: at c_s the fold's FIRST item has γ there, with the
       rest of a worklist and leaves behind it; `fold_no_frames` (l.967) and `dec_no_frames`
       empty its frames; `kpass_exact_gen` and `kpass_exact` (statement unchanged); `lmain`,
       `lpass_exact` and `dec_fold_state` (since part 2a `*13` records, `dec_fold_state13` l.3335, its statement naming the worklist), and so
       `pass_meaning`, `kill_of_decision_split` and the rest of §10c's theorems, on version 13's
       pdfTeX_L; version 12's `treatment_outside_if_split` and `treatment_outside_if_page_split`
       through `main` and `main_trace` at the worklist's one first item. `decider_exact`,
       `retry_sound`, `cont_uniform`, `kernel_loop`, `kernel_role` and `decided_kpass_next` read a
       pass only through `kpass_exact_gen`'s `EndsAs`, `loop_dec` and `kpass`'s preamble case,
       so they compile unchanged. Nothing is admitted [M: the build; Print
       Assumptions on `main`, `main_trace_at`, `kpass_exact`, `decider_exact`,
       `decided_kpass_next`, `pass_meaning`, `kill_of_decision_split`, `dec_fold_state`,
       `fold_one_path`, `decide_one_path`, `res_one_branch`, `sound_one_branch`,
       `res_one_alt_gen` and `rc_summary`: PrimInt63, PrimFloat and PArray only, `~/.cache/lp-ai0c/v14/p1/pa/`].
     - **Version 13's ends are the one-branch cases** (Proofs.v l.2523-2791). `Post w d` is sound
       exactly where `Branches (BPost w d) []` is, and `EndsAlt (al :: als)` exactly where
       `Branches (BEnd al) (map BEnd als)` is (`sound_one_branch`), and the fold computes the
       same on each pair (`res_one_branch`); `Ends` and `EndsRc` are their one-alternative
       `EndsAlt`'s cases as before (`sound_one_alt`; `res_one_alt` at an item with nothing else
       in the worklist, `res_one_alt_gen` anywhere in it, since the fold reads its leaves only
       through their one-alternative form, `fold_leaves_one_alt`). And on a kernel whose cached
       cases hold no `Branches`, holes' continuations included (`CacheNoBranches`, over
       `NoBranches`), the fold from one item IS version 13's fold, step for step and fuel for
       fuel (`fold_one_path`, with version 13's fold written out as `fold13` and `res13`), so
       every version 13 kernel's `kpass` and verdict are version 13's (`kpass_one_path`,
       `decide_one_path`). Every kernel, toy and sentinel of Toy.v, Split.v, Holes.v and
       Sentinels.v, LoopTable.v and the mutants compile unchanged, and the loop table refuses
       j1-j8 with the same wrong-row counts as version 13 (186, 36, 210, 107, 186, 70, 20, 14 of 340) [M: `~/.cache/lp-ai0c/v14/build-worktree-p1.out` against `~/.cache/lp-ai0c/v13/build-worktree-p4.out`], since
       `loop_dec` did not change.
     - **What the class still cannot express** (AI0c.v l.1682-1722, at the fold), each with
       whether a document whose graded outcome does not depend on layout can still be GRAY
       because of it [I]:
       - *Guards are uniform on γ* (`guard_sound_stmt`). One item selects ONE case for every
         configuration its γ holds, and at a decision return γ holds every twin there
         (`ObsClosed`), so the twins' runs of the next segment must be covered by that one
         case's branches; its segment kind is one (`k_cut` reads the abstract state only), and
         a branch is a continuation or an end, never a hole. GRAY because of it: no, not by
         itself. The case may hold one branch per twin's run, each continuing branch is its own
         item with its own abstract state and guards from that segment's end on, and a hole can
         be replaced by running the argument inline; what is lost is a summary that is a hole
         for one layout and not for another.
       - *A hole spans its level's life* (`SoundRes`'s `Hole`). It lasts from the push of the
         argument's parameter level to that level's own pop, which can be mid-command, and it
         cannot stay open across a decision return or a page builder entry (`dec_segments_stmt`,
         `page_segments_stmt`); its continuation, which may branch, starts at the pop. GRAY
         because of it: no. A kernel may run the argument inline, cutting at the push and at
         the pop (`popped_exact_stmt` asks for the pops of open holes only), so the limit costs
         the reuse of the argument's summary, not a verdict.
       - *Fuel* (`k_fuel`, one number per kernel). One fuel bounds the steps of all items
         together, and the fold never merges two items, even with equal abstract states (it has
         no join), so a pass whose N decisions each branch into m continuations that never
         rejoin needs fuel growing like m^N, and the loop folds the next pass once per
         alternative of each. GRAY because of it: not in principle (a pass's worklist is finite
         and a kernel may pick any `k_fuel`); in practice yes, since a real-time kernel's fuel
         can run out (`WFuel`) on a document with many such decisions.
     - **Its sentinel** (part 2b): RG.v and RG2.v are ported as Sentinels.v §H (d), where a
       `Branches` case at the return decides d0 under version 14's class (`rg_pass`, `rg2_pass`,
       Sentinels.v l.6549, l.6759) and, under version 13's class (no cached `Branches` case,
       `CacheNoBranches`), every treatment is Outside (`rg_outside13`, `rg2_outside13`, l.6561,
       l.6771, through `nb_outside_gen`, l.5955) and the KILL without its split conjunct holds
       where no DecisionSplit does (`rg_kill_without_split13`, `rg_no_split`, l.6575, l.6537);
       its plant row V14_class13 is refused at `main`, then `stuck_outside_gen`, `krg_obligations`,
       `krg2_obligations` and Check.v (§7). The split conjunct is kept.
   - **Decision calls: the jump starts at the call** (version 14, part 2a; review 13, R13P-1
     HIGH, R13T-2, R13P-2, R13P-3, R13C-2 LOW; brief §2).
     - **Why version 13's pdfTeX_L was too small** [R: review 13's passmeaning and trust lenses,
       `~/.cache/lp-ai0c/v13/wf_result.json`, R13P-1, R13T-2]. Version 13's `LStep` was R's step
       or a `twinD` jump, and `twinD` needs `dret` at both ends: a jump could only REPLACE a
       decision return pdfTeX's run had already reached. So where a legal decision HALTS the run
       inside its span, that outcome was in no pdfTeX_L run, and where pdfTeX's own decision
       halts, no other decision of that call was either. Review 13 reproduced it in D1, D2 and D3
       with constructed .tex files (vs1/vs0: `\vsplit` of a box with `\vskip0pt minus1fil` past
       the legal `\penalty0`, rc 1 under `\splitmaxdepth=\maxdimen`, rc 0 under `0pt`; fn1/fn0:
       the same error in build_page's insertion split; hy1/hy0 and t0/t1: char-warning-pdftex.ch's
       "Missing character" error for `\tracinglostchars=3` in line_break's second pass, rc 1
       against rc 0 under `\pretolerance`) and in Coq (HaltSpan.v) [R:
       `~/.cache/lp-ai0c/review13/passmeaning/tex/summary.txt`, `coq/HaltSpan.v`; re-run on a fresh
       build of 032e05d6, `~/.cache/lp-ai0c/v13/verify/`]. pass_meaning's "every legal layout" was
       false there and the KILL could not fire.
     - **dcall, a trusted field** (AI0c.v l.561-598). `dcall c = Some k` iff c is at the CALL of a
       span of D_k: D1 line_break's entry (l.24195, first statement l.24198) from end_graf
       (l.29990) and init_math (l.30616), its only two calls [M: grep]; D2, inside build_page
       (l.28104), the entry of "Check if node p is a new champion breakpoint" (l.28253, used at
       l.28152) where pi<inf_penalty (l.28254), and the entry of one insertion's whole-or-split
       choice (l.28317-28321, reached where its page insertion node is not split_up,
       l.28311-28312); D3 vsplit's call of vert_break (l.27742; vsplit l.27727, called at
       l.29807). The vert_break that build_page's insertion split calls (l.28371) is code of D2's
       span, not a D3 call [M: grep "vert_break(": l.27742 and l.28371 only]. THE SPANS DO NOT
       NEST [R]: line_break's and vert_break's closure (twin/G.txt, 124 routines) has none of
       build_page, fire_up and vsplit, and D2's spans call badness (l.28298, l.28300), x_over_n
       (l.28368, l.28375), the diagnostics of `\tracingpages` (l.28281-28291, l.28383-28391) and,
       in the insertion choice, vert_break (l.28371), no line_break, build_page or vsplit (this
       NOTE part corrects part 2a's "badness, begin_diagnostic and vert_break only", in AI0c.v's
       comment too [R: the printed lines]); so the first decision return of kind k after a call of
       D_k on pdfTeX's run is that call's own return, and no page builder entry, decision call,
       other decision return or input-level pop lies strictly inside a span. Every pdftex.web
       line the dcall, dret and dout comments and KeepsCall's cite was printed and checked by
       eye: 150 citations [M: `~/.cache/lp-ai0c/v14/p2a/web/cited_lines.txt`, from `cites.py`];
       none was wrong.
     - **dout replaces twin** (AI0c.v l.599-1030, `DOut` l.492). `dout lg c o` holds iff c is at a
       call of D_k and o is an OUTCOME of the call's span under a decision legal by lg: `DRet c'`,
       the first decision return of kind k after the call on that run, or `DHalt rc st`, ANY
       error, fatal error or overflow the span's code raises, which under `-halt-on-error`
       halts the run (tex.ch l.879-895). That includes change-file code (char-warning-pdftex.ch
       l.38-39, l.55-57, tied in by pdftex.am l.85; tex.ch's 2048pt check in read_font_info,
       tex.ch l.2461-2470), vert_break's infinite-shrink error (l.27695-27697), finite_shrink's
       (l.24460-24468, a DHalt of every decision of the call), pdf_error's sites in the spans'
       closure, and read_font_info's failure for an expanded font that does not auto-expand
       (load_expand_font l.17541, l.13133-13143). HISTORY, superseded by version 15 (next
       bullet): version 14 defined the span's run under a decision operationally, for LegalChosen
       as pdfTeX's own span code under changed parameters, and for LegalAll as pdfTeX's own span
       code with a list of choosing tests free; review 14 refuted both readings (R14P-1: a test
       left out, l.25223, hides legal layouts; R14P-2, R14K-2: free tests follow stale or unset
       pointers; R14K-1, R14P-3: the parameters' own effects become outcomes), and with them the
       [I] claim that LegalAll's returns were exactly the D1-D3 lists. The capacities clause is
       kept with AI-5's precedent (the tests at l.17418-17419 and l.17445-17446, R13P-3's
       citation corrected), its overflow outcomes
       trusted out with a build LIMIT line ("dout: LIMIT", build.sh). "What two returns of one
       call differ in" is now "including", not "exactly" (R13P-3): D1's span contains
       post_line_break's hpack and append_to_vlist, so D1 returns differ also in prev_depth
       (l.21439), the vertical list's tail, the migrated adjust material (l.26015-26020) and font
       instances and their strings (l.17411-17450); NOTE's R12W-4 row is corrected (§2).
     - **dout by decision** (version 15; review 14, R14P-1, R14P-2, R14K-1, R14K-2, R14P-3,
       R14P-4, R14K-5; brief §1 (a)-(h)). ONE declarative definition, in AI0c.v §3 (the prose
       before Resumable's `dout` field, items (a)-(h)), which `Legality`'s comment, this NOTE and
       build.sh cite: (a) a decision is DATA, per call kind, with its legality: D1 δ = (π, h, B),
       the pass that takes the breaks (P1, P2 or P3, P3 legal only where `\emergencystretch`>0
       since version 15's part 2, R15A-4; named because P3's background moves `\lastlinefit`'s
       last line), whether hyphenate runs (either, whatever the pass), and a
       sequence of legal breakpoints of the list with or without hyphenate's discretionaries,
       every forced one in it, ending with the final break; D2 (a) δ = (record p as the
       champion?, fire?), fire forced at a forced penalty AND at a too-full page (c=awful_bad;
       part 1 forced nothing there, which review 15's R15A-1 and R15CH-1 refuted, §6), and legal
       only where δ records p or least_page_cost<awful_bad, a property of c; D2 (b)
       whole, or a split at a legal point at or before the insertion's first forced one; D3 a legal
       split point at or before the first forced one. (b) The DICTATED RUN of δ is pdfTeX's own
       span code with the document's own values in which each choosing test takes the outcome δ
       dictates: 20 tests since part 2 (19 in part 1; l.25284 is dictated TRUE wherever reached,
       so no demerits are summed, R15CH-2), listed with the exact text of their pdftex.web lines
       in `twin/tests.txt` (and five left to pdfTeX's code, marked `own:` with why), which
       build.sh checks (in every copy its header, count and pinned key sequence, R15A-5, and
       where pdftex.web is found each text byte for byte). Every dictated run is well defined (the pointers it follows are set on the call;
       D1's active list holds one node per element of B and is never empty before the final
       break) and its layout is δ, so LegalAll's outcomes are the D1-D3 layouts with their halts
       BY CONSTRUCTION, but for one exception: a dictated run that R's arithmetic leaves Stuck
       has no outcome, which after part 2 is a line past 2^31 sp of width. (c) The outcomes are its return or its halt, each error site said to
       depend on δ or not. (d) LegalAll takes every legal δ; (e) LegalChosen the legal decisions
       pdfTeX's own code ARRIVES AT under some values of the owner's parameters (a hypothetical run
       that only names δ, its errors recovered as in nonstopmode), each run dictated with the
       document's own values, so LegalChosen is a subset of LegalAll BY CONSTRUCTION; review 14's
       `\hsize`, `\lastlinefit` and `\leftskip` cases and review 13's hy1/hy0 and vs1/vs0 come out as
       the definition says [M: `~/.cache/lp-ai0c/v15/design/cases.md`]. (f) pdfTeX's own outcome
       is the dictated outcome of its own decision (graded at least) up to font and string
       numbers (a LIMIT since part 2, R15A-2), and a halt its search raises before it decides
       (evaluating a candidate, creating a node, at a glue or a word; part 2 widened part 1's
       line evaluations, R15CH-3, R15CH-4) is an outcome under both legalities (resolution: the
       brief's recommendation, made exact). [VERSION 16 (review 15, R15K-1, R15P-1, R15P-2):
       version 15's (f) was false as stated, and (b)'s exception incomplete; `dout` (b), (f) now:
       any int32 sum out of range; the search's persisting state (main memory, the expanded font
       instances, the transcript) moves the outcome through the cumulative capacities, excluded
       from every split in Coq (§6, the capacity exclusion), and through numbers and the
       transcript read back, the LIMIT; the resolution is defined by its halt.] (g) Only AI-5's four capacities are trusted out
       (read_font_info's room check among them since part 2, R15CH-5); every other capacity halt
       (push_node's hlist_stack, review 14's hz0/hz1) is an ordinary outcome. (h)
       `twin/tests.txt`. What Coq checks of this: nothing but doutD's filter (next bullet) and,
       since part 2, the monotonicity the subset premise gives (below); the prose is trusted
       (§5).
     - **Review 15's design checks, answered** (version 15, part 2; R15A-1..5 and R15CH-1..7, all
       twelve confirmed and fixed; each with its verification and fix in
       `~/.cache/lp-ai0c/v15/coq/dcheck_dispositions.md`). In `dout`'s prose: D2's fire is
       FORCED at a too-full page (c=awful_bad) under both legalities and legal only where δ
       records p or least_page_cost<awful_bad, a property of c (R15A-1, R15CH-1; §6's ruling,
       reversed); P3 is legal only where `\emergencystretch`>0 (R15A-4); l.25284 is dictated
       TRUE, so a dictated run sums no demerits (R15CH-2), and a dictated run Stuck in R has no
       outcome ((b)'s one exception, after the fix a line past 2^31 sp); (c) adds the
       font-expansion sites of try_break's evaluation and classes check_expand_pars on a
       post-break text ON δ (R15A-2, R15A-3, R15CH-3, R15CH-6, R15CH-7); (f) says pdfTeX's own
       outcome is its decision's dictated outcome only up to font and string numbers, a LIMIT
       (R15A-2), and widens the resolution to every error a search raises before it decides,
       recovered from or not, so that pdfTeX's own halt is an outcome at both legalities
       (R15CH-3, R15CH-4); (g) trusts read_font_info's room check out with AI-5's capacities
       (R15CH-5); `twin/tests.txt` has 20 dictated tests and 5 own, its key sequence pinned in
       build.sh (R15A-5). [M: the checkers' reproducers re-run,
       `~/.cache/lp-ai0c/v15/coq/dcheck/tex/results.txt`; the tests.txt plants,
       `~/.cache/lp-ai0c/v15/coq/plants_tests/results.txt`: P1 and P3-P5 and P7 refused in
       every copy, P2 where pdftex.web is found, P6, a dictation's prose, passing, as the
       LIMIT line says.]
     - **The monotonicity the subset gives** (version 15, part 2; brief §1 (i)). AI0c.v §10e's
       `ChosenSub R` (every LegalChosen outcome of `dout` is a LegalAll outcome) is `dout` (e)'s
       "by construction" as a Coq premise, Hsub. Coq does not check it of pdfTeX's `dout`
       (trusted, §5); no Resumable field asks it; every toy meets it, its `dout` ignoring the
       legality (Sentinels.v §N, `ct_chosen_sub`). Under it (Proofs.v §Mono, at the end): doutD,
       COut, LStep, LReach, LEnds, LHalts, twin, twinD and its closure, LReached, LPass,
       LProtocol, LLoopPass and LRunsAs at LegalChosen are LegalAll's (`doutD_mono` to
       `lrunsas_mono`). So, each a theorem: the PASS meaning at LegalAll gives it at LegalChosen
       (`pass_meaning_mono`, its existence conjunct from the treatment's Obligations;
       `pass_meaning_mono_runs`, the other two conjuncts, without them); a Treatment at LegalAll
       is one at LegalChosen, under the same pair or a smaller one (`treatment_mono`,
       `treatment_mono_sub`, with `calls_covered_mono` over fewer outcomes and
       `obs_closed_mono`, `obs_closed_mono_sub` toward fewer halting twins), and so is
       `LTwinsHalt` (`ltwins_halt_mono`); of ObsAdmissible's eleven fields the nine that do not
       bound Inv or same_obs FROM ABOVE carry over, and with the two upper bounds given at
       LegalChosen the record does (`adm_mono`); DecisionSplit and DecisionSplitV at
       LegalChosen are splits at LegalAll (`decision_split_mono`, `decision_split_v_mono`);
       the KILL at LegalChosen is the KILL at LegalAll under every pair admissible there
       (`kill_mono`, `kill_v_mono`); a PASS at LegalAll is a PASS at LegalChosen under a pair
       admissible there inside LegalAll's (`pass_stmt_mono`); and a PASS member at LegalAll is
       a KILL at no pair of LegalChosen (`pass_excludes_kill_chosen`). WHERE ONE FAILS, and
       which field breaks it: ObsAdmissible's `adm_inv_upper` and `adm_obs_upper`, wherever
       LegalChosen reaches less: a pair admissible at BOTH legalities makes every
       configuration LegalAll reaches LegalChosen-reached (`adm_both_reach`) and every LegalAll
       twinD pair of reached configurations a LegalChosen chain (`adm_both_twin`), so the KILL
       and PASS statements at the two legalities are about different pairs (a theorem, not a
       toy); and `pass_meaning_stmt`'s existence conjunct without a run at LegalChosen (a
       LegalAll protocol run may end only through a jump outside ChosenDec [I]), which the
       Obligations supply (`decider_exact`, `protocol_lprotocol`). Every one is bound in
       Check.v with its full statement, ChosenSub pinned (31 new heads in Proofs.v).
     - **Version 15, part 2's sentinels** (review 14, R14C-1, R14C-2, R14K-4; brief §2;
       Sentinels.v's header). §H (c) PORTED: review 14's RcPort14.v, R12K-1's one-segment
       EndsAlt shape on the call family, under version 14's statements: no split
       (`rc14_no_split`), no KILL at either strength under every pair and legality
       (`rc14_no_kill`), a Treatment with no Branches case (`krc14_treatment`,
       `krc14_no_branches`) and PASS on [d0] (`rc14_pass`); version 14's "superseded by §H (d)"
       was wrong, §H (d)'s kernels all using a Branches case. `rg2_meaning` writes its jumps
       out as LStep's disjunct (not `jump_lreach`), so the jumps-only-from-returns plant is
       refused at that sentinel. §N (b): Lkc, whose `\catcode` reads the program point, so
       every return differs from its call in KeepsCall's l_cat; `dout`'s clear-bit return,
       which fails, is no doutD outcome, so no split (`kc_no_split`), while that split holds
       with doutD's KeepsCall dropped (`kc_split_without_keeps`): the doutD-without-kept-items
       row's semantic sentinel. §N (c): a `dout` lacking pdfTeX's own outcome
       (`oo_dout_lacks_own`) with a split between pdfTeX's own return and `dout`'s
       (`oo_split`), false under COut := doutD: R14K-4 (b)'s sentinel. §N (d): Khv, §L's Khl with
       a Branches case at the call whose end branch says rc 0, meets every Treatment conjunct
       but CallsCovered and decides d0 READY while a legal halt fails (`hv_vacuous`), false
       under vacuous halt coverage: R14K-4 (c)'s sentinel. §L (a)'s header: hl_pass13 is a
       version 13 RECORD, and LStep13 alone has no semantic sentinel there. R14K-4 (a)
       (DecisionSplit's LReach made Reach) has none: §6 says why. R14K-3: AI0c.v's DecisionSplit comment drops version 14's "exactly"; the
       converse of `split_runs` holds only where every hybrid run halts, the rest GRAY. R14K-6:
       the class limits at the fold (AI0c.v §8) list an outcome whose own continuation does not
       halt, and what can still cause it after version 15's `dout`.
     - **Version 15, part 3: PS is the three pinned files; the plants; the reproducers** (review
       14, R14T-1, R14T-2; brief §3, §4). build.sh stage 0 copies `h2/coq`'s Syntax.v, Values.v
       and Interp.v into a fresh directory under its temporary directory, hashes the COPIES
       against `h2.sha256`, compiles them there, and checks that the directory holds nothing
       else; every `-Q ... PS` of every coqc and coqchk call, at every stage and in every
       generated file (Loc.v, Stand.v, Alias.v, Reach.v, PSLib.v, Scheme.v, the audit's), names
       that directory, and `mutants/mutants.sh` takes it as its argument (R14T-1 (b)). Stage 4a
       accepts a reached PS name only where its library (the longest PS library Coq's Print
       Libraries lists after the statements' libraries are Required that prefixes the name) is
       PS.Syntax, PS.Values or PS.Interp, and prints them (R14T-1 (a)): `reach: the search stops
       at 46 PS names, in the PS libraries PS.Interp, PS.Syntax, PS.Values; Coq loads 3 PS
       libraries` [M: the builds' logs]. Review 14's PL1 (a pin routed through an unpinned
       `h2/coq/Ext.v` and its `.vo`), in a fresh archive and in a `git clone --shared` (Ext.v
       untracked, Ext.vo ignored, which `git diff f4f50725 -- h2/coq` cannot see), is refused at
       stage 0 by (b) (AI0c.v's `From PS Require Ext.` finds no library in the fresh directory),
       at stage 4a by (a) alone with (b) taken out, at stage 0 by (b) alone with (a) taken out,
       and passes only with both out (rows V15_PL1_*); review 14's PL1Probe.v proves the
       meaning change against that last tree and fails against the candidate's [M:
       `~/.cache/lp-ai0c/v15/p3/repro/coq/pl1probe.txt`]. R14T-2: where no pdftex.web is found,
       the last line names `twin/G.txt's, twin/errs.txt's and twin/tests.txt's provenance` (row
       V15_errs_site_noweb, an errs.txt site line edited). The plants, the discrimination table
       and the reproducers are §6's "VERSION 15, PART 3" sub-list and
       `~/.cache/lp-ai0c/v15/plants/` [M: `summary.txt`'s last line, the full builds of the plant candidate f021708e, tree 5a066243, whose build inputs this commit's equal with Check.v's comments blanked: 514 rows, all as wanted, WRONG 0; 459 refused, 2 controls ALL OK, 11 SHA and 19 LIMIT rows ALL OK EXCEPT the provenance, 55 BARE rows, 22 of them ALL OK]: version 14's 457 rows ported (10 moved to version 15's text, the prose rows and the two kernels part 2 adds; K1-K3's coqchk line, V12_web_repinned and the pob rows' scripts; 51 layer rows given the catchers version 15 adds before theirs; 3 base rows whose first catcher is now a §Mono theorem, each with a `_v14` layer for version 14's; 2 rows' counts) and 57 new (§3's 11, `twin/tests.txt`'s 17, the weakening families of part 2's sentinels and theorems, 20, and 9 more layers); each row's own description, stage and culprit in `table15.md`, the discrimination table and the weakenings with no semantic sentinel, each with its reason, in `disctable15.md`; the reproducers
       `~/.cache/lp-ai0c/v15/p3/repro/` (`cases15.md`, `carriers15.txt`).
     - **Version 16, part 2: every pass's first error; CapErr's form; the kept items; two calls**
       (review 16's design checks, R16S-1..5 and R16R-1..5, each disposed of in
       `~/.cache/lp-ai0c/v16/coq/dcheck_dispositions.md`; review 15, R15C-2, R15K-2, R15K-3; brief
       §1 (b), §5, §6). (1) R16S-1 (HIGH): part 1's conjunct `~ CapErrO e /\ ~ CapErrO e'` read
       the GRADED first error, which in a loop role is the LAST pass's, so a split pass that
       overflowed and left files a later pass fails on differently was still a KILL for a memory
       reason [M: review 16's mp/, re-run in `~/.cache/lp-ai0c/v16/coq/verify/mp/results_mine.txt`:
       VFails 1 no with "! File ended while scanning definition of \cachedht." against VCompiles,
       on one layout]. `DecisionSplit` and `DecisionSplitV` now end in `NoCapOut d ro o /\
       NoCapOut d ro o'` (AI0c.v §10c): no pass of either graded continuation, the split pass
       itself (`SplitPass`) or any pass the protocol runs after it (`LaterPass`, §1), has a
       `CapErr` first error, whichever run of each pass is taken. Proofs.v's `nocap_graded` shows
       it implies part 1's conjunct and `nocap_of_obs` decides it on the toys; Sentinels.v §O (b)
       is the two-pass case (`cap2_pair` meets part 1's conjunct, `cap2_own_cap`, `cap2_no_split`,
       `cap2_no_kill`). (2) R16S-2, R16S-4: `CapErr` leaves the prefix free (print_err's "! ", or
       print_file_line's "<file>:<line>: " under the installation's file_line_error_style) and
       compares its fixed bytes after print_char's new-line substitution (`nl_subst`), so
       `cap_prefix` and `cap_room_prefix` are `cap_text` and `cap_room_text`; §O (c) proves the
       three measured lines `CapErr`'s (`cap_nl_caperr`, `cap_nle_caperr`, `cap_fle_caperr`);
       `twin/caps.txt` gains two `form` lines (l.1888, l.1621), 43 lines in all. (3) R16S-3,
       R16S-5 (`dout` (f) and the LIMIT): the search's instances are also read BY NAME (tfm_lookup
       finds one for a later expanded base font of the same name and size, and copy_expand_params
       rebinds it, changing a later paragraph's breaks [M: review 16's share/, re-run in
       `~/.cache/lp-ai0c/v16/coq/verify/share/`]), and their strings bring the pool nearer the
       bound at which print_char and show_token_list drop characters silently. (4) R16R-1..5
       (prose): the existence argument's post-break case and its edges, finite_shrink's error with
       the first error on δ, the count-scaled insertion sums, `\ignoreprimitiveerror` and §6's
       table, two unreachable instance-load checks; build.sh's citation check now also covers
       `twin/errs_ch.txt`'s five layout-closure blocks. (5) Brief §5 (R15C-2): `twin/tests.txt`'s
       first line and build.sh's `tests_h` name the key-sequence check, together. (6) Brief §6:
       Sentinels.v §P (a), one toy per kept item of KeepsCall (the input stack's shape,
       `\endlinechar`, `hist_ok`, the dispatch, lev and pb shapes; `\catcode` is §N (b)'s), each
       `?_no_split` false once that item is dropped (R15K-2); §P (b), two calls of one kind in one
       pass: `tc_split`, a split that only a pdfTeX_L run reaches, false under LReach made Reach
       (`tc_no_split_reach` is the weakened form's refutation), and OwnOut's first return,
       `tc_own_first`, `tc_twin_same_pc` and `tc_adm_same_pc`, false under review 15's W5
       (R15K-3; R14K-4 (a)). Every weakening was measured by a coqc-only plant with a probe that
       proves the sentinel's statement false under it and fails against this tree (§6's
       "VERSION 16, PART 2" sub-list). Check.v: 808 heads, 619 pins, reach exact [M: the
       worktree build's log].
     - **Version 16, part 3: which libraries load; the plants as full builds; CapErr widened; the
       reproducers** (review 15, R15T-1, R15T-2; brief §7, §8's mechanical check, §9). (1) R15T-1:
       stage 4a's LOAD CHECK (build.sh, after PSLib.v's Print Libraries): every library Coq loads
       with the statements' libraries must be one of FILES or Check under AI0c, PS.Syntax,
       PS.Values or PS.Interp, or a Coq.* library that Locate Library, in that same context, finds
       as a .vo under `coqc -where`/theories, and each of the eleven must load; the log prints the
       count and the list (272: the eleven and 261 of Coq's, the baseline measured first, review
       15's PL.v giving the same [M: `~/.cache/lp-ai0c/v16/p3/libs/baseline.txt`,
       `~/.cache/lp-ai0c/v16/p3/repro/r15coq/results_coq16.txt`]). Review 15's T3b (ai0c/Ext.v
       compiled beforehand, Required by Sentinels.v) is refused there in a fresh archive and in a
       git clone, and ends ALL OK only with the check taken out (BARE); its T3 (Required by AI0c.v)
       is refused there too, before stage 5; version 15's PL1 rows with both PS checks out are now
       refused there (PS.Ext loads). §5's sentence on the Global command is reworded: the belts
       read SRCS, the load check covers the rest. (2) Brief §8: parts 1 and 2's errs-citation check
       is measured by plant rows (a citation of pop_node's l.24583 deleted, refused, and ALL OK
       with the check out; errs_ch.txt's char-warning block's citation deleted, refused), and
       `twin/caps.txt` by eleven (a name changed, a site line changed, the Coq string changed, an
       out line deleted, alone and with their co-located pins, where pdftex.web is found and where
       it is not). (3) Brief §9's "CapErr widened to every overflow": Sentinels.v §O (d), the save
       stack's overflow message (`save_msg`, twin/caps.txt's `out l.7100`) is NOT CapErr
       (`save_not_caperr`, decided by computation through `infixb` and `nl_subst_no10`), so §L's
       pair under an Observation whose failing halts carry it is a DecisionSplit and a
       DecisionSplitV (`save_split`); widened, CapErr would exclude that layout split, and the
       widening is refused at `save_not_caperr`, whose statement a probe proves false under the
       plant [M: `~/.cache/lp-ai0c/v16/plants-quick/probes/results16_all.txt`]. Check.v: 815 heads,
       623 pins, reach exact [M: the worktree build's log]. (4) The plants, the reproducers and
       the probes: §6's "VERSION 16, PART 3" sub-list.
     - **What Coq sees: doutD, and twin as a definition** (AI0c.v §10b, l.2809-2956). `doutD lg c o`
       (l.2879) is `dout` /\ `dcall c = Some k` /\ for `DRet c'`, `dret c' = Some k` and
       `KeepsCall c c'` (l.2865: Keeps' layout part, the dispatch, lev and pb shapes, the input
       stack's shape, `hist_ok`, every `\catcode` and `\endlinechar`, without dret and dcall,
       which a call and its return differ in by definition). `OwnOut` (l.2892) is pdfTeX's own
       outcome from R alone (the first return of the call's kind, or a halt before it), `COut`
       (l.2900) an outcome, own or doutD; `twin` (l.2907) is two returns of one call and `twinD`
       (l.2915) keeps version 13's form over it; `Keeps` (l.2809) also keeps dcall. The kept
       items were re-checked: against G's narrowed evidence (history: begin_diagnostic's
       warning_issued, invisible to `hist_ok`; every error halts, so it is a DHalt, never a
       return; the input stack, written only on error's interaction branch; eqtb, line_break's
       `\leftskip`/`\rightskip` and print's and char_warning's save-and-restore of
       `\newlinechar` and `\tracingonline` only) and against the change files: of the @x/@y blocks of the 23 change
       files pdftex.am ties in (its pdftex_ch_srcs, l.69-86, with synctex.am's
       pdftex_ch_synctex), 27 are flagged as writing history, a catcode or `\endlinechar` or the
       input stack, or raising an error [M: `~/.cache/lp-ai0c/v14/p2a/chk/chscan.py`,
       `chscan.out`], one of them (synctex-rec.ch0 l.269) only in prose; those inside the spans are errors
       (char_warning's, read_font_info's 2048pt check, error's halt), which halt; the input-stack
       ones (partoken.ch's `\par` insertions, tex.ch's file-name scan and source specials) and
       the one naming `\endlinechar` (enc\TeX's buffer reading, which reads it) are outside the
       spans [R]. So no legal return writes a kept item, and doutD's kept items exclude no return
       of dout [R/M].
     - **pdfTeX_L** (AI0c.v l.2924-2938). `LStep c c' := step R c = SNext c' \/ (dcall c <> None
       /\ doutD lg c (DRet c'))`; `LEnds c rc st` (l.2930): R halts at c, or c is a call with a
       `DHalt rc st` outcome; `LPass` (l.3337) ends at an `LEnds`. pdfTeX's own run is a pdfTeX_L
       run through R's steps (`pass_lpass`, Proofs.v l.4405), so no field says pdfTeX's own
       decision is in dout; the prose still does. A field `dout_own` was not added: R already
       gives pdfTeX's own outcome (`OwnOut`), and `DecisionSplit` compares it.
     - **Forced folds at calls.** `DecCall` (AI0c.v l.1117) joins `AtBoundary` (l.1121) and `SegEnd`
       (l.1881) beside `DecRet`; `dec_segments_stmt` (l.2210) asks no frame open at a return OR
       a call. The segment from a call ends at its return or a halt: REQUIRED as a new
       DesignRequirement `dr_call : call_segments_stmt` (l.2224: from a call the kernel's own
       segment end is a decision return), and then PROVED as far as Coq sees it (`call_segend`,
       Proofs.v l.3992: the first SegEnd after a call is a decision return, a decision call or a
       page builder entry), the rest being dcall's non-nesting prose. No theorem needs it;
       it makes "the case at a call describes its span" a Coq fact.
     - **CallsCovered, in Treatment** (AI0c.v l.3299, `OutHolds` l.3283, `res_branches` l.1342).
       At every decision call c of Inv that a γ describes, the case the fold selects there
       (`k_cut`, `lookup`, `select`) has, for EVERY `doutD` outcome, one branch that holds it: a
       continuing branch's γ the return, an end branch's `AltHolds` the halt. `res_branches`
       lists Post's one continuation, Ends' and EndsRc's one end, EndsAlt's ends, a Branches
       case's branches, and nothing for a Hole. It is a Treatment conjunct (l.3308), not in K0's
       Obligations. `DecAfterBody` (l.3272) is at calls: no decision CALL at a pass's start or
       before the body start.
     - **ObsAdmissible: Inv closed under the jump** (AI0c.v l.3242; deviation). `adm_inv_lower`
       is now `LReached c -> doutD lg c (DRet c') -> Inv c'`. The brief says ObsAdmissible is
       unchanged over twin and twinD; but a doutD return of a call whose own decision halts has
       no reached return to be a twin of, so version 13's field (Inv closed under twinD from a
       reached return) would leave it out of Inv and `lreached_admissible` would fail [I]. The
       observer fields are unchanged over version 14's twinD.
     - **DecisionSplit over call outcomes** (AI0c.v l.3413, `GradedOut` l.3387). On a pass d's
       pdfTeX_L protocol runs, in its role, at a reached call c, two outcomes of c (`COut`) have
       different graded outcomes: a return's is its GradedIn; a DHalt's is the pass ending
       there, (rc, pdf, err, files) of its state, then LoopRel. `DecisionSplitV` asks the
       verdicts to differ. The KILL strengths (`ai0c_kill_stmt`, `ai0c_kill_v_stmt`) and
       `pass_meaning_stmt` keep their form.
     - **Proved, with no Obligation added** (Proofs.v's version 14 block, l.3821 on). `call_trace`
       (l.947) puts the fold's first item at every call a run reaches; `call_case` (l.4243)
       gives, at a reached call and any doutD outcome, the case applied there and one branch of
       it that holds the outcome (CallsCovered, `fold_select` l.4180); `res_branch_cover`
       (l.4199) says where the fold puts that branch: a continuing branch's item in a later
       worklist with the same result, an end branch's alternative among the result's ends. THE
       L-RUN LEMMA `lmain` (l.4270), by induction on the jumps (`LPath` over doutD; `lpath_reroot`
       l.3902 with DecAfterBody at calls): a run ending where R halts ends as `main` says; one
       ending at a DHalt ends in the alternative of an end branch of the case at that call; at a
       jump the doutD return lies in a continuing branch's γ, its item is in a later worklist,
       and the same fold decides the rest. Then `lpass_exact` (l.4305), `lloop_sound`
       (l.4331), `dec_fold_state` (l.4381, now at calls), `graded_out_lprotocol` (l.4467: an
       outcome of a reached call grades a pdfTeX_L protocol run, a DHalt through the pass ending
       there), `split_runs` (l.4489), THE PASS MEANING THEOREM `pass_meaning` (l.4522: every
       treatment, every admissible (Inv, same_obs), every legality), `ai0c_pass_meaning`,
       `kill_of_decision_split` (l.4559) and its verdict-only form through
       `kill_v_iff_decision_split` (l.4594), each at both legalities (`pass_meaning_all`,
       `_chosen`, `kill_of_decision_split_all`, `_chosen`, `kill_v_of_decision_split_all`,
       `_chosen`, l.4694-4734), `kill_iff_decision_split`, `pass_kill_exclusiveL`,
       `pass_excludes_kill`, `no_split_of_decided`, `no_pass_of_split`, and
       `kill_needs_two_outcomes` (l.4629: where every call has one outcome no KILL holds, version
       13's `kill_needs_twinD`'s form). Admissibility: `inv_lreach`, `inv_determinedL` (Inv is
       LReached exactly), `lreached_admissible` (l.4100) and `keepsD_admissible` (satisfiable
       wherever the stack's height is coherent on pdfTeX_L's steps); review 11's CatConflict
       premise unsatisfiable for twins and for a call and its return (`catD_conflict_unsat`
       l.4114, `catCall_conflict_unsat` l.4122, and their `\endlinechar` forms);
       `eq_not_admissibleL` restated with both configurations reached (a twin of a reached
       return is in Inv only where it is itself reached). Print Assumptions on every one of
       them: PrimInt63, PrimFloat and PArray only [M: the build's audit; `~/.cache/lp-ai0c/v14/p2a/pa/PA.out`].
     - **Not restated: kill_never_under_eqL.** Under version 14, `same_obs := eq` does not exclude a
       KILL: a split between pdfTeX's own return of a call and another decision's halt involves
       no twin pair, so equality can be admissible while DecisionSplit holds (t0/t1's shape) [M:
       Sentinels.v `hl_kill_under_eq`, version 14, part 2b]. Version 13's theorem is kept as
       `kill_never_under_eqL13`.
     - **What the meaning theorems use, measured** (§6's owner item) [M:
       `~/.cache/lp-ai0c/v14/p2a/plants/summary.txt`]: with `ObsClosed`, `adm_obs_upper` or every
       `same_obs` field of `ObsAdmissible` made True, `pass_meaning` and `kill_of_decision_split`
       still build, primitives only; with `ObsAdmissible` made True they fail, through its Inv
       fields (`adm_start`, `adm_step`, `adm_height`, `adm_inv_lower`, `adm_inv_upper`). So a
       treatment now abstracts because its case at every call covers every outcome, not because
       `same_obs` forgets layout.
     - **The toys and sentinels as version 13 records** (AI0c.v §10d, l.3445-3543; Proofs.v's
       version 13 block, l.2829-3820). Toy.v and Holes.v are ported (no decision call: `dcall`
       None, `dout` empty; `nocall_*`, Proofs.v l.3929-3984), and Toy.v's treatment is version
       14's. Split.v and Sentinels.v keep every theorem as a version 13 RECORD: version 13's
       statements under *13 names (`twinD13`, `LStep13`, `LReach13`, `LReached13`,
       `ObsAdmissible13`, `ObsClosed13`, `DecAfterBody13`, `Treatment13`, `LTwinsHalt13`,
       `ai0c_pass13_stmt`, `LPass13`, `LProtocol13`, `LRunsAs13`, `pass_meaning13_stmt`,
       `DecisionSplit13`, `DecisionSplitV13`, `ai0c_kill13_stmt`, `ai0c_kill13_v_stmt`), version
       13's proofs renamed *13, version 12's and 13's DesignRequirements as
       `DesignRequirements13` (AI0c.v l.2241; without `dr_call`, which §G's kernels, whose segment from
       a page builder entry that is also a call ends at the page builder's return, would fail),
       and each toy's Resumable making its decision returns its own calls (`dcall` = `dret`) with
       `dout` its version 13 twin as returns and no halt, so `twin13` (AI0c.v l.2942: the returns dout
       gives at a configuration) is that twin. §B's toy is Toy.v's, whose dout is now empty:
       its `twinK` is empty where it was equality, which no bound of §B reads. Proof steps
       changed only where the new conjuncts ask (Keeps' dcall, SegEnd's and AtBoundary's
       DecCall, dec_segments_stmt's DecCall). LoopTable.v and the mutants compile unchanged, and
       j1-j8 are refused with version 13's wrong-row counts [M: `~/.cache/lp-ai0c/v14/build-worktree-p2a.out`].
     - **Done in parts 2b and 3** (brief §3, §4): the sentinels of this class (Sentinels.v §L:
       HaltSpan.v's shape, pdfTeX's own decision halting and another returning, and t0/t1's,
       the converse; §L (c), the forced fold at a call; §H (d); §A and §K ported; §M, ce0/ce1;
       §5) with their weakenings' plant rows (DecCall out of SegEnd, CallsCovered dropped, DHalt
       dropped from LPass and DecisionSplit, jumps only from returns, doutD without its kept
       items, DecAfterBody on returns only; §7), the mechanical error-site list (twin/errs.txt;
       §5) and the trust holes of brief §3. Split.v and §B, §C, §F are ported to version 14's
       statements; §D, §E, §G, §H (a)-(c), §I and §J stay records (§6).
   - **A KILL means a split, by definition** (version 13, part 1; review 12, R12K-1). Part 1
     made the KILL hold its split as a conjunct, then version 12's `BodySplit` \/ `PageSplit`,
     with the every-treatment-Outside conjunct a theorem of the others (`kill_of_splits`,
     `kill_iff_split`, Proofs.v l.1888, l.1898), so that a KILL can never hold without a
     layout split, whatever the kernel class misses. Since part 2a that KILL is
     `ai0c_kill12_stmt` (AI0c.v l.3187; `kill_of_splits` and its siblings are about it), and
     `ai0c_kill_stmt` holds `DecisionSplit` (above). Under version 13's class every KILL
     sentinel also fails by its Outside conjunct, so the split conjunct guards a class gap
     rather than a toy: measured, its weakening alone is refused only by Proofs.v's KILL
     theorems and Check.v (row V13_split_true, §7), and §H (c) shows the gap it guards
     (`rc_kill12`, version 12's class and KILL together). Review 13 (R13K-1) showed more: under
     version 13's class itself the split conjunct is load-bearing, on rg0/rg1's real shape (its
     RG.v: every treatment Outside, no DecisionSplit, and the KILL without the conjunct holds);
     version 14's branching class (above) is the fix, RG.v is ported as §H (d), and under version
     14 the conjunct's weakening reaches §M's `cm_no_kill_v` (row V13_split_true_L2) and the
     conjunct has a sentinel of its own (§A ported's `sa_kill_without_split`, §5).
   - **Two strengths of the KILL** (version 13; review 12, R12K-2, LOW). The oracle grades
     (rc, PDF written) and reports the cause beside it (`15c59737:scripts/tools/_oracle.py`
     l.2290-2311, first_error_block: "A DIAGNOSTIC, NOT EVIDENCE"), while a split as stated
     counts a difference in the cause alone. Both strengths are stated: `DecisionSplitV`
     (AI0c.v l.3420: the graded VERDICTS differ) and `ai0c_kill_v_stmt` (l.3438), beside
     `DecisionSplit` and `ai0c_kill_stmt`, each with its kill theorem (`kill_v_iff_decision_split`,
     Proofs.v l.4594) and the verdict-only KILL implying the other (`kill_v_killL`, l.4607);
     version 12's `BodySplitV`, `PageSplitV` and `ai0c_kill12_v_stmt` are part 1's. Which
     strength a KILL may rest on is the owner's decision, with a recommendation (§6); every
     KILL is to be reported with its strength. Version 14 keeps both over call outcomes, and
     Sentinels.v §M (ce0/ce1's shape; review 13, R13K-2) tells them apart: the cause-strength
     KILL holds, the verdict-only one fails, every treatment is Outside (`cm_kill`,
     `cm_no_kill_v`, `cm_outside`, `cm_gray`, Sentinels.v l.6284-6304).
   - **Sentinels.v §H (c)** (l.3285-3672) ports review 12's Rc.v. On `out_rc` (l.3309), a
     pass from no files ends rc 0 with a PDF or rc 1 with an error by the bit layout sets,
     writes the aux file either way, and every pass from the aux file compiles.
     - `Krc` (l.3319) ends the first pass with TWO exact alternatives and never reads the bit.
       It is a treatment that decides d0, outside version 12's class (`rc_treatment`,
       l.3576), PASS holds on [d0] (`rc_pass`, l.3610), and d0 has no DecisionSplit and is a
       KILL under no pair (`rc_no_kill`, l.3618).
     - The weakenings: under version 12's class (no set of alternatives, a premise) every
       treatment is Outside on d0, since two pdfTeX_L runs of the first pass differ in whether
       rc is 0 (`rc_v12_outside`, l.3626, through Proofs.v's `outside_if_first_rc_differs`,
       l.3725, since version 14 `outside_if_first_rc_differs13`), so the PASS is lost; with version 12's KILL form too (no split conjunct) the
       KILL holds with `K0rc` (Sentinels.v l.3428), the pinned kernel that reads the bit
       (`rc_kill12`, l.3638). `rc_summary` (l.3656) collects all of it, at either legality.
     - Measured (§7): the class made version 12's is refused, once Proofs.v's ten theorems
       that read it are out of the way, at §H (c)'s `krc_obligations` (row V13_class12_L2),
       then at Check.v's `SoundRes_eq`.
   - **What a decision span writes of a kept item** (brief §2; AI0c.v, twinD's comment,
     l.2484-2531 at version 13; since version 14 KeepsCall's comment, l.2821-2864). Version 13 keeps `Keeps` in `twinD`, version 12's guard against global
     vacuity (R11F-2), and checks against pdftex.web, with G as the evidence of what the spans
     assign: gscan.py with its ROOTS the D1 and D3 spans (`line_break`, whose span includes
     `post_line_break`, and `vert_break`) reaches 143 routines and 223 globals, 4 eqtb
     assignment sites, its recall, precision and completeness checks passing [M: `twin/G.txt`'s
     header; the build logs]; D2's test and insertion choice are code inside build_page, read
     by hand (pdftex.web l.28253-28278, l.28365-28380) [R]. At every return both
     configurations are inside one caller (end_graf or init_math; build_page; vsplit), at no
     dispatch point, with no stack event and `pb` None, and no span pushes or pops an input
     level otherwise: the dispatch shape, lev's shape, `pb`, the stack's shape and `dret`
     agree [R]. Of the other kept items:
     - `history` (`hist_ok`): begin_diagnostic sets `history:=warning_issued` from spotless
       (l.6214), reached from hpack's underfull, overfull, tight and loose reports inside
       post_line_break (l.21178-21211) and from `\tracingparagraphs` and `\tracingpages`
       (l.28263); `hist_ok` compares history <= warning_issued, so it does NOT see it: it
       excludes nothing [R]. line_break's "Infinite glue shrinkage found in a paragraph"
       (finite_shrink, l.24465, through check_shrinkage at l.24481 and l.25605) is raised by
       the breaking scan, which visits every glue of the paragraph whatever is decided, so it
       is common to every decision of the call: it excludes nothing [R/I]. vert_break's
       "Infinite glue shrinkage found in box being split" (l.27695-27697; D3, and D2's
       insertion split through l.28371) is raised by vert_break's scan, whose stop (l.27671)
       moves with `\splitmaxdepth` (its parameter d, l.27588) and, under LegalAll, with a
       split point past pdfTeX's own stop; under the protocol's `-halt-on-error` that error
       HALTS the run inside the span, so the decision that raises it has no return and no
       twin. Part 2a said Keeps excludes such a pair through `hist_ok`; that was wrong, and
       part 2b corrected AI0c.v: it was the halting-span LIMIT (version 13; version 14, part 2a,
       makes such a halt a DHalt outcome of the call, §1.7 below). With
       `\ignoreprimitiveerror` (pdftex.web l.27694; the primitive's name, l.37273: version 16, part 2,
       corrects version 15's `\pdfignoreprimitiveerror`, review 16's R16R-4) the report goes to the
       log only and history is not changed [R].
     - the input stack: written in the narrowed closure only on error's interaction branch
       (l.2030) and by show_context's save and restore, not taken under
       `-interaction=nonstopmode` (`15c59737:scripts/tools/_oracle.py` l.102) [R/I]: it
       excludes nothing.
     - `\catcode`, `\endlinechar`: no site. The scan's eqtb sites are line_break's
       `\leftskip` and `\rightskip` (l.24481, finite_shrink's replacement glue, the same for
       every decision) and `\newlinechar` and `\tracingonline`, which print (l.1674, l.1680)
       and char_warning (l.13543, l.13550) save and restore [M: `twin/G.txt` l.253-257]: they
       exclude nothing.
     - capacities: font expansion's new instances (auto_expand_font, reached from
       post_line_break's hpack) can exhaust font_max (l.17418-17419), font_mem_size
       (l.17445-17446; R13P-3's citation corrected) and the string pool (expand_font_name's make_string, l.17408) depending
       on the decision, which halts the run inside the span: the capacities clause (AI0c.v §3)
       and AI-5's precedent applied to it (§6).

     So Keeps, checked this way, excludes no twin pair that pdfTeX_L's decision spans make;
     the one pair the check found that a decision changes, vert_break's error, has no return
     at all.
   - **What the sentinels show under version 13** (Split.v, Sentinels.v; part 2b; review 12,
     R12C-1 = R12W-1, R12K-3). Every toy marks its decision return with `dret` where its
     layout sets the bit, and every statement is for every legality `lg`. A KILL is proved through
     `kill_iff_decision_split13` (no treatment examined); a PASS through version 13's `Treatment`
     (closures by `obs_closed_of_twinD13`, Proofs.v l.3644; `DecAfterBody13`; `dr_dec`), and its "no
     KILL" through `pass_excludes_kill13` (l.3678: no KILL under ANY pair). Where the old
     discrimination no longer holds, the column says what replaced it. The line numbers in
     the Split.v row are Split.v's, in every other row Sentinels.v's, at this commit: since
     version 14 these are version 13 records (each toy's call its own return), and version 14's
     sentinels are §5's.

     | Section | Version 13 result | Weakening, and what it gives | Replaces |
     |---|---|---|---|
     | Split.v | `split_decision` l.466, `split_kill` l.501 (both strengths), `split_no_pass` l.512 | under `eq`: `no_kill_under_eq` l.552; `split_eq_not_admissible` l.559, `split_reached_not_admissible` l.573 | same discrimination, over twinD and LReached |
     | C (Kill68) | refuted by `adm_obs_upper` (`kill68_refuted` l.848), by `adm_inv_upper` (`kill68_not_admissible` l.852) and by the split conjunct (`kill68_no_split` l.858); `kill68_rest` l.1001 | either upper bound alone made `True` no longer gives the KILL | the split conjunct: a toy with no decision return has no twinD [R: `kill68_no_split`] |
     | D (relocation) | `kr_treatment` l.1347, `reloc_pass` l.1361, `reloc_no_kill` l.1378 (any pair); **the pass meaning sentinel** `reloc_meaning` l.1388: two different pdfTeX_L runs of d0's first pass (pdfTeX's own, and the jump to twin0, which pdfTeX never reaches), `pass_meaning` applied | its weakenings are in §J and §K, where the alternatives disagree | version 12's `reloc_pass12`, `reloc_no_kill12` kept |
     | F (wider equivalence) | Split.v's toy: `wide_refuted` l.1788, `wide_rest` l.1802 (changes no verdict, as in version 11); D's toy: `wide_reloc_refuted` l.1960 and `wide_reloc_no_flip` l.1963 | `adm_obs_upper := True` flips NOTHING: d0 is a PASS member, so it has no DecisionSplit and is a KILL under no pair (`pass_excludes_kill`, whose proof does not use `adm_obs_upper` [M: `~/.cache/lp-ai0c/v13/p2b/plant_obsup/result.txt`]); the version-12 flip needs version 12's split conjunct as well (`wide_reloc_flip12` l.1895) | NOT kept: brief §2 asked that the weakening still flip a verdict; under version 13 it cannot (§6) |
     | G (page split) | `page_first_boundary` l.2407 (the body start has no twinD), `page_split` l.2428 (DecisionSplit at the entry), `page_kill` l.2446 | `page_weak_rest` l.2472, `page_dec_kill_refuted` l.2518: with `dr_page` at version 10's AND `dr_dec` dropped, K1p (a hole open across the entry) decides d0 and `pass_meaning` is false for it | dr_page alone no longer flips: `pass_meaning` rests on `dr_dec` (Proofs.v `lmain`), and here the decision return is the entry, so either catches K1p |
     | H (a) lo0 | `lo_treatment` l.3012, `lo_pass` l.3031, `lo_no_kill` l.3039 | version 11's class: every such treatment Outside (`lo_v11_outside` l.3047, via `outside_if_first_triple_differs`), so the PASS is lost (`lo_v11_no_pass` l.3059); with version 12's KILL form, a KILL (`lo_v11_kill` l.3068) | the flip is now PASS to none (version 13's KILL holds DecisionSplit, which fails) |
     | H (b) second pass | `fw_split` l.3223 (RLoop 0), `fw_kill` l.3254 | version 11's first-pass split misses it (`fw_no_split11` l.3273, over the canonical pair) | same |
     | H (c) Rc.v | `rc_treatment` l.3590, `rc_pass` l.3610, `rc_no_kill` l.3618 | version 12's class: Outside (`rc_v12_outside` l.3626, via `outside_if_first_rc_differs`); both weakenings: the KILL (`rc_kill12` l.3638); `rc_summary` l.3656 | version 12's `rc_kill12` restated over version 13's Treatment with the class as a premise |
     | I (cq0) | `cq_admissible` l.4049, `cq_no_twin_after` l.4052 (no twinD after the \catcode change), `cq_twin_before` l.4055, `cq_page_split` l.4063, `cq_kill` l.4086 (KILL, no PASS) | version 11's bounds: nothing admissible (`cq_no_admissible11`, unchanged); `cat_conflictD_unsat` l.3770 | "abstraction at the last aligned point before the change" is no longer needed: the decision return is a forced fold and the change is downstream of it |
     | J (EscapeK.v, cp0/cp1) | `e_split` l.4322, `e_kill` l.4461, `e_no_pass` l.4478; review 12's Ke fails the Obligations (`ke_not_sound` l.4512: its Post must stop at the decision return) | version 12's fold points (`SegEndW` l.4539 to `ai0c_killW_stmt` l.4589: DecRet out of SegEnd, no `dr_dec`): Ke is a treatment, `e_pass_W` l.4695, `e_no_kill_W` l.4710, and `pass_meaning` is false for it (`e_meaning_fails_W` l.4719); without γ's closure: `e_meaning_needs_closed` l.4733 | new (R12C-1 = R12W-1) |
     | K (decision before the body) | `k_split` l.4975, `k_kill` l.4998 | without `DecAfterBody`: Kk meets everything else and decides d0 (`k_weak_rest` l.5009), and `pass_meaning` is false for it (`k_meaning_fails` l.5047) | new (part 2a's DecAfterBody) |

     The toy of §J realizes both of review 12's shapes: from build_page's entry on the store holds
     a copy of the bit (cp0's `\count9=\prevgraf`) and the kept `\catcode64` shows it (ka0's
     `\global\catcode64` in a display inside the `\vbox`). Re-run with this pdflatex under the
     protocol's flags: cp0 `[prevgraf=4]` rc 0 against cp1 `[prevgraf=5]`,
     `! the box has more than four lines.`, rc 1; ka0 `[catcode64=12]`, no pages, rc 0, against ka1
     `[catcode64=11]`, 1 page, rc 0 [M: `~/.cache/lp-ai0c/v13/p2b/tex/`, as review 12 measured].
     §A, §B and §E stayed on version 12's statements in version 13; version 14, part 2b, ports §A
     and §B to version 14's statements (§1.7 below, §5), and §E stays version 12's record (§6).
   - **The pin** (`Pinned`, AI0c.v l.2989; F9). The statement's body start (`BodyStart`, l.2976)
     holds at any configuration where the main file's level is at or past the END of the
     unique literal `\begin{document}` of `d_main` (`body_pos`, l.2768). The main file's
     level is the file level DIRECTLY over the terminal, under ANY levels above it, and
     "at or past" compares (line, column). A run's first such configuration is the one
     produced by the step that reads the literal's `}`, while `\begin`'s argument is
     scanned. So the latest pinned body start is the last boundary before that step:
     - at the latest, the pop of a backed-up `\begin` level, when a preamble command's
       `\@ifnextchar` peeked it (as `\@fileswith@ptions` does after a package's name,
       latex.ltx l.19421-19424);
     - otherwise, the dispatch point before `\begin` is fetched.

     Either one comes before `\begin`'s body, `env/document/before`, `\document`, the .aux
     read and every `begindocument` hook (scoping §2.4 (i)) [R: AI0c.v l.2404-2415;
     review 6, F6-2; review 7, R7F-5, R7C-4 (c)].
     - **Why the two wordings agree.** AI0c.v l.2410 says "the last boundary up to that
       configuration". That agrees, because the configuration is no boundary [I from R].
       A boundary (`AtBoundary`, AI0c.v l.1121-1123) is a dispatch point (`Bnd`, `BndTok`),
       a configuration whose producing step has a stack event (`lev`), one with a
       page-builder event (`pb`), or (since versions 13 and 14) a decision return or call
       (`DecRet`, `DecCall`, which no step inside a macro's argument scan is [R: dret's and
       dcall's points, AI0c.v §3]). The step that reads the `}` fails the first three:
       - it runs inside macro_call's argument scan, so it is not a dispatch point;
       - it reads a byte of the line the main file's level holds, so it neither pushes
         nor pops a level (the literal has no line end, AI0c.v l.2759-2761);
       - it is neither build_page's entry nor its return.

       Version 8 gave only the first reason; boundaries also include lev and pb events
       (review 8's closure lens, its R7C-4 check).
     - Version 7 named only the dispatch before `\begin` is fetched, which is wrong after
       such a peek (R7F-5).

     A pinned kernel's body start comes no later than that on every pass its abstract
     files allow (`NotLate`, AI0c.v l.2983). It may come earlier, so a document that fails in its
     preamble can still be decided from a preamble boundary.
   - **No page-builder clause.** Version 6 also forbade a page builder entry before the body
     start. Every standard class enters build_page while it loads, so that clause put every
     pinned kernel inside `\documentclass` (review 6, R6C-1, R6M-1, F6-1; F9). It is gone.
     The literal alone stops review 5's late start (R5M-1). Every page builder entry after
     the body start is a segment end (SegEnd), so it passes through a closed γ; since
     version 11 it is also a top-level boundary, with no hole open or resumed there
     (`page_segments_stmt`'s second conjunct; AI0c.v l.2420-2435; "What closure buys"
     below).
   - **The literal's column** (review 7, R7F-1; review 8, R8F-3; AI0c.v l.2436-2491).
     BodyStart compares the main file's column, loc - start in TeX's BUFFER, with
     `body_pos`'s column, which counts FILE BYTES.
     - **How the two can differ.** pdfTeX changes the buffer before the literal on its line
       in one way. An expanded code (`^^A`, `^^41`) in or just after a control-sequence
       name is reduced in place, and the rest of the line shifts left two or three places
       (pdftex.web l.8675-8678, l.8700-8726, and the scan ahead, l.8728-8737) [R].
     - **Review 7's evidence.** On review 7's `hat1.tex`, whose line 4 is
       `\def\foo{\^^41}\begin{document}`, the context line at both hooks reads
       `\def\foo{\A}\begin{document}`: the buffer was reduced [M: review 7,
       `review7/fresh/tex/hat1.log` l.29 and l.60, as `ai.fresh` R7F-1 reports]. So the
       main file never reached the byte column `body_pos` gave, and the first BodyStart came
       only at line 5, after `\document`, the .aux read and the hooks [I: review 7].
     - **The trigger.** The reduction fires on buffer[k] = buffer[k-1] with that byte's
       catcode sup_mark. So it needs two consecutive EQUAL bytes, whatever byte has catcode
       7, and it can create a new pair only from one [R: pdftex.web l.8700-8726].
     - **Nothing else moves positions** before the literal on its line, given the pinned
       format and its identity xord [R: AI0c.v l.2445-2462 cites each of these]:
       - the first line and next_line;
       - input_line's line ends and input_ln's trailing spaces;
       - the xord loop and cp227.tcx;
       - firm_up_the_line;
       - the separate `%&` read;
       - the terminal's `**main.tex` line;
       - the WIN32-only BOM;
       - the normal sup_mark branch.
     - **The format and xord need no `%&` line.** The pinned format and its identity xord
       hold only WITHOUT a `%&` first line, which can load another format and a TCX
       (AI0c.v l.2454-2457; review 8, R8F-3).

     So `body_pos` is None (GRAY) when any of four rules applies:
     - (a) the literal's line, from its start up to and including the literal's first
       byte, holds two consecutive equal bytes. This is exact for the shift and
       conservative otherwise (`has_pair`, AI0c.v l.2711; l.2772).
     - (b) a `%` byte comes before the literal on its line. Then the literal is in a
       comment, or follows `\%`; it is GRAY either way, which is conservative (AI0c.v l.2772).
     - (c) `d_main` also holds another spelling of the environment's start: `\begin`, then
       one or more spaces, tabs, CRs, LFs or `%`-comments to their line's end, then
       `{document}` (`other_begin`, AI0c.v l.2733; review 7, R7C-2, R7F-6). `\begin{ document}` is
       not one: its argument is ` document`, another environment.
     - (d) `d_main`'s first line begins with `%&` (`first_line`, AI0c.v l.2747; `pct_amp_line`,
       l.2757; l.2769; review 8, R8F-3).
       - **When texmfmp.c parses it.** It runs parse_first_line on the main input file
         when texmf.cnf's parse_first_line is set and the command line names no format or
         no TCX (texmfmp.c l.984-987). The local TL2026's texmf.cnf sets it at l.746, and
         unsets it only for tex and initex [R: AI0c.v l.2472-2491, from the texk/web2c
         sources it names]; the pinned image's copy is unchecked.
       - **The test.** The first two bytes of kpathsea's read_line must be `%` and `&`
         (texmfmp.c l.2138). read_line stops at the first LF or CR and drops NUL bytes
         (kpathsea/line.c l.57-61) [R].
       - **What the line can do.** It may name a format, which is loaded instead of the
         pinned one (texmfmp.c l.2155-2171). It may name a TCX with `-translate-file`,
         whose xord replaces the format's (l.2175-2193; tex.ch l.4703-4707) [R]. Then
         neither (a)'s identity xord nor the pinned format holds, so the document is GRAY
         whatever the line names.
       - **Which first lines are parsed.** A leading space, a UTF-8 BOM (on Linux) or a
         line end before the `%&` leaves the line unparsed; a NUL before it does not (F9's
         Examples).
       - **Review 8's case.** Review 8's constructed `t2.tex` has the first line
         `%&-translate-file=cp1250cs`, under which `\x<A5><BC>41` is reduced to `\xA`. It
         had `body_pos` `Some (4, 22)` where TeX's buffer line is 19 bytes long [M: review
         8, `review8/fresh/tcx/`, as `fresh` R8F-3 reports]. Now it is None; with its first
         line replaced by `%no tcx line` it is `Some (4, 22)`, so rule (d) alone makes it
         GRAY [M: `~/.cache/lp-ai0c/v9/repro/results.txt`, `TcxPos9.v`: `t2_none`,
         `t2_alt_pos`].
   - **GRAY by the literal.** `body_pos` is also None when the literal is absent from
     `d_main` or occurs in it twice or more (AI0c.v l.2492-2497). Then no pinned kernel
     decides the document, by Pinned's first conjunct, which `pinned_needs_body_start`
     (Proofs.v l.2023) restates. Without a page-builder clause, that conjunct is what keeps
     such a document from taking a late start: with no BodyStart, Pinned's Until bounds
     nothing [I from R: AI0c.v l.2976-2994].
   - **PASS members reach their body on every pass** (`KPass`, AI0c.v l.2999; `ReachesBody`,
     l.3007).
     - **The definitions.** `KPass K d fs` is Pinned's antecedent without the Until: K
       parses d, some abstract file state of K's describes fs, and K has a start state
       there, so the protocol may run a pass of d from fs. `ReachesBody K d` asks for a
       BodyStart on d's first pass, as version 7 did, AND on every KPass pass. So a later
       pass whose files (written by pass 1) hold the body is no longer outside the pin
       (review 7, R7C-2, R7F-7). Pinned is unchanged. It is written without KPass because
       its Until needs K's configuration and body (l.2990-2994).
     - **The second pass is always covered.** A kernel that decides d runs d's second pass,
       from the abstract files its first pass ends with: after rc 0 a confirming pass,
       otherwise a retry, and a pass without a start state is Outside. So KPass holds on a
       file system that only a NON-initial abstract file state may describe
       (`decided_kpass_next`, Proofs.v l.2090; review 8, R8F-4).
       `pass_members_reach_body` (Proofs.v l.2173) writes the every-pass clause out where
       Check.v binds it (Check.v l.443; review 8, R8C-2's fix).
     - **The clause bites** (Sentinels.v §B, l.491-709). Take a two-pass toy whose first
       pass reaches its body start and whose twins halt. Its second pass, from the one file
       its first pass writes, never reaches a BodyStart.
       - Its PASS is refuted for every Inv, `same_obs` and battery (`two_pass_refuted`,
         Sentinels.v l.671).
       - Its kernel K2 is a treatment that decides it, under an admissible pair, and only
         the every-pass clause fails (`only_every_pass_fails`, l.687).
       - Under review 8's plantK (KPass narrowed to the kernel's initial abstract files),
         `decided_kpass_next` no longer compiles. With it removed, a scratch file proves
         that toy's PASS on Coq's primitives only [M: `~/.cache/lp-ai0c/v9/narrow/`:
         `plantK.out`, `FAIL Proofs.v`; `pass/docs/v27/spike/ai/ai0c/Narrow.v`,
         `pass_under_narrowing`, and `Narrow.out`'s Print Assumptions]. So the refutation
         rests on the every-pass clause.
     - **The residuals.** A body begun before its literal is reached leaves the pin loose.
       That residual is F9's and §6's, and so is the early-literal one.
   - **Why the twins are unreached.** io_fs never changes along a run: Values.v defines no
     setter for it (l.192-204) [R: review 6, F6-3, A6-1].
     - So a reached configuration of pdfTeX's own run that shares c's io lies on c's own
       deterministic run, and ends the same way; a twin, the return of another legal decision
       of the same call, is in general one pdfTeX's own run never reaches.
     - Version 6's split asked for a reached twin, so for pdfTeX it could not hold under any
       io-keeping `same_obs` [M: review 6's `review6/audit/NoSplit.v`, `no_reached_split`,
       under its premises keep_fs, fs_const and io_of_fs]. Its port
       `~/.cache/lp-ai0c/v7/repro/v7/NoSplit7.v` compiled unchanged under version 9 [M:
       `~/.cache/lp-ai0c/v9/repro/asis.txt`].
     - The configurations the closure ranges over are therefore those of Inv, which since
       version 13 are exactly what pdfTeX_L reaches (`inv_determinedL`); Split.v's twin0 and
       §D's relocated twin are reached by pdfTeX_L and by no run of the toy's own step.
   - **Closure toward halting twins, and halting configurations on each PASS member**
     (`ObsClosed`, AI0c.v l.3260; `LHalts`, l.2934; `LTwinsHalt`, l.3318).
     - **KILL side.** A twin from which no pdfTeX_L run halts binds nothing in ObsClosed.
       `DecisionSplit` compares GRADED outcomes, which need both runs to halt (`GradedIn`), so
       a Stuck twin cannot split. In version 6 a Stuck twin satisfied the split's negated
       conjunction trivially, and a KILL followed (review 6, R6M-3) [M:
       `~/.cache/lp-ai0c/v9/repro/v9/R6MStuck9.v`: `st_no_split`, `st_no_kill`].
     - **PASS side** (review 7, R7C-1). That restriction alone let a treatment read forgotten
       state wherever the twins that would tell it apart are Stuck or diverge: review 7 built
       a variant of Split.v's toy in which the run from d0's body-start twin is Stuck, and
       proved PASS (2) and (3) on it with a kernel whose γ reads the bit `same_obs` forgets
       [M: review 7, `review7/closure/repro/r7/R7StuckPass.v`, `stuck_pass`]. So
       `ai0c_pass_stmt` asks `LTwinsHalt K d` of each member: on every KPass pass, every
       configuration pdfTeX_L reaches halts under pdfTeX's own step. Version 12's
       `TwinsHalt` asked it of every Inv twin of a reached configuration from which the model
       halts; under pdfTeX_L, Inv is what pdfTeX_L reaches, so `LTwinsHalt` is its form there.
     - **What it buys.** On a member every Inv configuration halts, so ObsClosed binds toward
       all of them, and `pass_meaning` covers every pdfTeX_L run of its protocol. A kernel that
       decides d runs d's first pass (`decided_kpass`, Proofs.v l.2069) and its second
       (`decided_kpass_next`, l.2090), so LTwinsHalt always covers both.
     - **The sentinels** (Sentinels.v §A, l.198-490, and §E, l.1417-1733) refute a PASS by
       version 12's TwinsHalt on the first pass (§A: `stuck_pass_refuted`, l.463;
       `only_twins_halt_fails`, l.474) and by its every-pass clause (§E: `late_pass_refuted`,
       l.1701; `only_late_twins_fail`, l.1712), as version 12's records (`ai0c_pass12_stmt`,
       `TwinsHalt`): their toys have no decision call, so under later statements their twins
       vanish [I]. Version 14, part 2b, ports §A with a toy whose Stuck return is reached by the
       jump (review 13, R13C-1): every kernel deciding d0 breaks LTwinsHalt
       (`sa_twins_halt_fails`, Sentinels.v l.6965, through `twins_halt_fails_gen`, l.6076;
       `sa_no_pass`, l.6982), every treatment is Outside through CallsCovered too (`sa_outside`,
       l.6973, through `stuck_outside_gen`, l.6038), and only review 13's lt2 with CallsCovered
       dropped admits the PASS (`sa_weak`, l.6993); §B is ported (`two_pass_refuted14`,
       `only_every_pass_fails14`, l.7128, l.7141); §E stays version 12's record (§6).
     - **A PASS over a non-trivial twin** (Sentinels.v §D, l.1010-1416; version 10; review 9,
       R9F-1), under version 13's statements. Split.v's configurations, but the bit is an
       allocation effect that decides nothing; the body start is a decision return, and its
       twin, which no run of the toy's step reaches, halts. Version 13's kernel `Kr` is a
       treatment that decides d0 (`kr_treatment`, Sentinels.v l.1347), PASS holds on d0
       (`reloc_pass`, l.1361), and d0 is a KILL under no pair (`reloc_no_kill`, l.1378).
       Version 13's pass meaning sentinel `reloc_meaning` (l.1388) shows two different version
       13 pdfTeX_L runs of d0's first pass (pdfTeX's own, and the jump to the twin) and applies
       `pass_meaning13` to them; version 14's is §H (d)'s `rg2_meaning` (l.6793). So ObsAdmissible's fields do not make PASS impossible where `twin` is not
       equality, and an Obligations field that would (review 9's obfield) breaks this
       section's `kr_obligations` (§7).
     - **Per member.** LTwinsHalt is per member and on the member's own passes, where the
       kernel decides it; it is not global. A layout-dependent loop in one document forbids no
       other document's PASS. It is F21's grading precondition as a Coq obligation on each
       member, now over every legal layout (§4 F21, §6).
   - **BodySplit and PageSplit are retired from the KILL** (version 13, part 2a). Under version
     13's bounds a PageSplit needs a page builder entry that is also a decision return, and a
     BodySplit needs every boundary of its pass where a body could start to be one
     (`page_split_needs_dec13`, `body_split_needs_dec13`, Proofs.v l.3058, l.3074); pdfTeX's
     `dret` marks neither, since build_page's entry precedes every D2 test and a pass's first
     boundary precedes every decision [R: dret's prose]. Both lose their meaning. Their
     definitions stay (AI0c.v l.3131, l.3148), with version 12's statements that use them, under
     `*12` names (`ObsAdmissible12`, `ObsClosed12`, `Treatment12`, `ai0c_pass12_stmt`,
     `ai0c_kill12_stmt`, `ai0c_kill12_v_stmt`, AI0c.v §10b), and version 12's theorems
     (`kill_of_split`, `kill_of_page_split`, `kill_iff_split`, `graded_functional`,
     `graded_from_start`, `graded_protocol`) are about those. Their sentinels are ported to
     DecisionSplit (below). What version 12's route was, in short:
     - a treatment was Outside on d whenever, on some pass the protocol runs (`RunsAs`), every
       NotLate boundary had a twin related by `same_obs` with another graded outcome
       (`BodySplit`; `treatment_outside_if_split`, Proofs.v l.1758; `kill_of_split`,
       l.1797), or one page builder entry after a statement body start did (`PageSplit`;
       `treatment_outside_if_page_split`, l.1816; `kill_of_page_split`, l.1873), given
       `page_segments_stmt`'s second conjunct (no hole open at an entry);
     - the graded outcome (`GradedIn`, AI0c.v l.3119) is the (verdict, cause) the protocol
       reaches from a configuration's halt, the later passes pdfTeX's own from the files it
       leaves; it is unique and, from a pass's start, the protocol's (`graded_functional`,
       `graded_from_start`, `graded_protocol`, Proofs.v l.1612, l.1625, l.1641). Version 13's
       DecisionSplit compares the same graded outcome;
     - on real LaTeX `BodySplit` fails (review 10, R10F-3) [I from M: review 10's
       constructed `review10/fresh/tex/startstate.tex` and `box27.log` found one non-void box
       before `\documentclass`, box 27, LaTeX's `\@arstrutbox`], which is why version 11 added
       `PageSplit`; version 13 has neither, and a decision return is the split point;
     - a split that shows only through a later pass's `.aux` is counted since version 12, and
       version 13 keeps it (Sentinels.v §H (b): `fw_split`, `fw_kill`, l.3223, l.3254, where
       version 11's first-pass split fails, `fw_no_split11`, l.3273).
   - **What the KILL measures, and the one grading** (review 6, R6C-3, R6M-4; R5M-2; AI0c.v
     §10c). Version 12's KILL was about what `same_obs` forgets, between the bounds `twin`
     set. Since version 13 the KILL is a DecisionSplit, a property of d and pdfTeX_L alone: it
     names no observer equivalence, so `same_obs` decides only which kernels are treatments, and
     the KILL's Outside conjunct follows for every admissible pair. What one pair still buys,
     and what the bounds now say (version 14):
     - a PASS member is a KILL under NO pair, not only under the PASS's own
       (`pass_excludes_kill`, Proofs.v l.4684; `pass_kill_exclusiveL`, l.4615, the one-pair
       form); within one legality only, so the grading fixes `lg` as well as `same_obs` (§5);
     - equality no longer excludes a KILL. Version 13's `kill_never_under_eqL13` (l.3564: under
       equality the KILL's K0 was a treatment) has no version 14 form: a split between pdfTeX's
       own return of a call and another legal decision's halt involves no twin pair, so (LReached,
       eq) can be admissible while the KILL holds (Sentinels.v §L, `hl_kill_under_eq`, l.5812).
       What survives of `kill_needs_twinD13` is `kill_needs_two_outcomes` (Proofs.v l.4629): where
       every call has one outcome no KILL holds, whatever Inv and `same_obs`;
     - equality is not admissible wherever an LReached configuration has a `twinD` that is another
       reached configuration, and pdfTeX's own reached set is not admissible wherever a reached
       call has a `doutD` return pdfTeX does not reach (`eq_not_admissibleL`,
       `reached_not_admissibleL`, Proofs.v l.4135, l.4144; on Split.v's toy
       `split_eq_not_admissible14`, `split_reached_not_admissible14`), so review 7's trivial PASS
       under equality has a false premise wherever two returns of a reached call are reached; what
       stops a trivial PASS under version 14 is CallsCovered and `dout`'s size, not `same_obs`'s
       lower bound (§5);
     - review 6's no-layout KILL (Kill68, Sentinels.v §C) is refuted under version 14's
       statements by `adm_obs_upper` (`kill68_refuted14`, l.7173), by `adm_inv_upper`
       (`kill68_not_admissible14`, l.7176) and by the split conjunct (`kill68_no_split14`, l.7179:
       a toy with no decision call has no DecisionSplit), as version 13's records do
       (`kill68_refuted`, `kill68_not_admissible`, `kill68_no_split`, l.848, l.852, l.858);
     - `adm_obs_upper` decides no verdict: with it made `True`, version 14's `pass_meaning` and
       `kill_of_decision_split` still build [M: `~/.cache/lp-ai0c/v14/p2a/plants/summary.txt`],
       and on §D's relocation toy no weakening of it flips a verdict (`wide_reloc_no_flip`,
       Sentinels.v l.1963, a version 13 record; version 12's flip, which needs version 12's split
       conjunct as well, is `wide_reloc_flip12`, l.1895).

     PASS and KILL are still claims about ONE (Inv, `same_obs`) and one legality, which part (3)
     commits before any battery is graded; Inv is determined (`inv_determinedL`), so what part
     (3) commits is `same_obs` and `lg`, unless the owner drops `same_obs` (§6). The commitment
     is protocol, not Coq.
   - **PASS (2) and (3)** (`ai0c_pass_stmt`, AI0c.v l.3326) are about ONE treatment, all inside
     `exists K`, with `ObsAdmissible` outside. PASS (2) is no contradiction on the battery.
     PASS (3) asks, for each listed member, `ReachesBody K d`, `LTwinsHalt K d` and a
     verdict. What a PASS member MEANS is `pass_meaning` (`ai0c_pass_meaning`, Proofs.v
     l.4544); `pass_member_has_verdictL` (l.4650) restates the verdict.
   - **The KILL** (`ai0c_kill_stmt`, AI0c.v l.3429): ObsAdmissible, a pinned kernel K0 with no
     observer restriction that decides the document, a DecisionSplit, and every treatment
     Outside on it, the last a theorem of the others. So the KILL fires neither because the
     model has no verdict on d (`kill_has_verdictL`, Proofs.v l.4640), nor because of where
     the body starts, nor for a reason other than a legal decision.
   - **GRAY by construction** (R5C-6). These kinds of document are neither PASS members nor
     KILL witnesses:
     - one the model is Stuck on (`pass_member_has_verdictL`, `kill_has_verdictL`);
     - one whose `body_pos` is None (`pinned_needs_body_start`, Proofs.v l.2023);
     - under a verdict-only ruling, one whose only split is in the cause (Sentinels.v §M,
       `cm_gray`; §6).

     Nor is a PASS member a document with a pdfTeX_L configuration, on a pass its kernel may
     run, from which the model does not halt (LTwinsHalt).

Exactness comes from the run semantics alone. Some conjuncts only decide which summaries
are **admissible** (completeness and reuse), and no theorem uses them. `AI0c.v` marks them
`[admission]`, and `Proofs.v` shows which parts it discards. These conjuncts are:
- the hole's push count and tokens;
- `hist_ok` on the way;
- `caps_within` and `caps_end`;
- `Ends`'s "before the segment's end".

Three of `ai7_agrees_stmt`'s four parts are likewise used by no theorem: the start store,
"the engine halts ⇒ R halts", and the Stuck clause. They state what AI-7 must build.
PASS (3)'s member conditions are not admission: version 12's `pass_closed_on_members` uses
TwinsHalt, `pass_members_reach_body` uses ReachesBody, and `ai0c_pass_meaning` (version 13's and
14's) reads a member's PASS through both.

## 2. The reviews, and what changed

**Review 1** (of version 1): `~/.cache/lp-ai0c/review/` (Vac1.v reproduces H1).

| finding | what it said | now |
|---|---|---|
| H1 vacuity | the kernel's own `k_job` could be `False` | the world owns the job; the kernel parses |
| H2 unsatisfiable obligation | every macro_call scan constrained | only the declared scan of each argument (`arg_scan`), and the scans that tokenized its tokens (§1.3) |
| H3 holes never start | no dispatch point sees a whole argument | a hole is the counted push of its argument's tokens |
| H4 constant post-states | `Post a'` discarded the use site | write sets applied by `k_apply`; files in `kA` |
| M1 `with_fs` | per-run `io_kpsefind` | `World.w_next_pass` |
| M2 verdict carries the cause | the oracle grades (rc, pdf) only | cause beside the verdict; `FaithfulCause` |
| M3 decorative read set and table | unused | `SoundEntry` over `KeyHolds`; the table in `args_scanned_stmt`; both admission (§1) |
| M4, M5 depth and identity | stack heights; start pointers reused | heights only; the hole tied by tokens |
| L1-L6 | minor | answered |

**Review 2** (of version 2): `~/.cache/lp-ai0c/rereview/` (three lenses; every HIGH and
MEDIUM finding was confirmed by two refuters).

| finding | what it said | now |
|---|---|---|
| S1 / H-C1 stale hole frame (HIGH) | the cut could skip a hole's own pop and resume at a later pop at the same depth (`Stale.v`) | the fold resumes by `k_popped`, which must report every pop at an open depth |
| S1b / H-C2 / F-4 coherence | nothing tied `lev`'s depths to `l_stack` (`Stale2.v`) | `lev_coherent_stmt`, on heights (review 3 dropped the identities) |
| S2 a0 unsatisfiable | `hist_ok` from the job's start | `hist_ok` at the body start only |
| F-1 the table not stated (HIGH) | `arg_env_honest` outside the composition | in `args_scanned_stmt`; admission; since version 7 at every scan that tokenized the argument (§1.3) |
| F-2 a hole not tied to this argument | any parameter push with equal tokens counted | the push is counted and tied by its tokens; which argument it is, is the kernel's j (§1.3) |
| F-3 the page builder inside ordinary segments | only `\output` tokens were separate | segments stop at `build_page`'s entry; `page_segments_stmt` |
| F-5 `PopsOwnParam` too wide | pops of later levels at low depths | `SegEnd` stops only at the open holes' depths |
| F-6 C-95 incomplete | outputs cleared before every pass | `World.w_clear`, in `pass_io` for every pass |
| F-8 two exits | `pdftex_fail` exits directly | corrected by review 5 (R5C-7): one modelled exit, the others Stuck |
| F-10 untested branches | the 4-pass branch; a failing pass with a PDF | tested; superseded by the 340-row table (review 5) |
| L-C1 unused obligations | three obligations used by no theorem | in `DesignRequirements`; unused conjuncts marked admission |
| L-C3 `FaithfulCause` unused | — | `static_cause_pdflatex_stmt` |
| L1, F-9 read set nominal | locations had no fixed meaning | `av_local_stmt` |

**Review 3** (of version 3): `~/.cache/lp-ai0c/review3/`, workflow `wf_bac027c6-949`, 28
agents; each HIGH and MEDIUM finding went to two verifiers.

| finding | what it said | now |
|---|---|---|
| H1 (HIGH) PASS trivial, KILL cannot fire | a kernel with no hole and an empty key, over a coarse step*, meets all 14 Obligations; an engine-simulating kernel also does | `Treatment` (§1.7); its body start pinned by review 5 (R5M-1), which found that an engine-simulating kernel with a late body start was still a treatment; `Toy.v` shows a coarse step* still passes, so §5 trusts the step*'s granularity; review 7 found it back under equality (R7F-2), now excluded wherever a reached configuration has another twin |
| F1 (HIGH), COMP-1, M1 a hole is the FIRST push | the execution of `\emph`'s `#1` could never be a hole | the push is counted (`Hole i j`); test 1 states the execution as the 6th push |
| PORT-M2, F2, M1 scans counted from the continuation | a macro's second argument, or one scanned before the page builder, could never be a hole | tied by tokens, counted from the current configuration; tests 2 and 3 |
| PORT-M1, COMP-4 coherence forces atomic steps | identities change in place at constant height | heights only, on reachable configurations; test 5 |
| F3 "one level change per step" is false | a step may pop and re-push | restated (§1.4) |
| M2 the AI-0c clauses carry no weight | every theorem closes without them | exactness from the run semantics; those clauses are admission |
| M4, COMP-3, F6, PORT-L2 the trust list | what the verdict and the side claims trust | §5 |
| F4 the relational tests | wrong LoopRels passed every test | `loop_rel_agrees` proved; m1-m3 refused by proof |
| PORT-L1 no hole from the page builder's entry | NthAfter's guard at its own start | guard strictly between; test 4 |
| PORT-L3, F9 the assumption grep | some forms slipped through | coqchk and a qualified audit of every constant (§7; reviews 4 to 7) |
| COMP-2, L2 unused parts | `popped_exact`'s ← used only at open depths; two redundant checks | ← only at open depths; both checks removed |
| COMP-5 nothing is proved | the composition was proved in scratch | `Proofs.v` |
| F10 Δ constant per case | Δ should be affine in an argument's size | `Post w (d : kA -> Delta)` |
| F7, L4 the table's moment | read at the end of the scan | stated so, with three exceptions (F6); the scanner state dropped |
| L1, F5 recycled pointers | a pointer reused by a later argument | tied by tokens |
| L3 the body start | `k_body_start` is the kernel's | pinned by review 5 (R5M-1), restated by reviews 6 and 7 (F9) |
| L5 `hist_ok` | required on the way, not only at boundaries | F14 corrected |
| F8 citations | five wrong lines or claims | corrected |
| M3 (refuted) | — | the LOW wording point answered in §1.2 |

**Review 4** (of version 4): `~/.cache/lp-ai0c/review4/{meaning,faith,audit}/`.

| finding | what it said | now |
|---|---|---|
| M4-1 (HIGH) the KILL fires with no restriction | `ai0c_kill_stmt` held whenever the model has no verdict | the KILL also needs a pinned kernel with no observer restriction that decides d; `kill_has_verdict` |
| M4-2 a treatment can see past `same_obs` | boundaries were not closed | `ObsAdmissible`; review 5 corrected what it keeps (R5C-2), review 6 widened it (R6M-7, R6C-5), version 8 bounds it from below (R7F-2), version 9 from above (R8F-2) |
| M4-3, FA-4 the installation's name semantics | `inst_fs` is only a label; kpathsea's caseless fallback | §1.6, F23; the binding trusted (§5) |
| M4-4 the table avoidable | an argument scanned inside its segment could be declared None | review 5 found version 5's fix dodgeable (R5C-1, R5M-3); review 6 found version 6's `NoFileScan` escaped through `\everyeof` and through a `Some n` re-scan (R6M-5, R6C-4); now `NoTokScan` and `TokScansHold`, by scan's flag (§1.3) |
| M4-5 too strong a premise | the corollaries use only agreement at d | the `*_at` forms; review 5 made the world premise the headline again (R5M-6) |
| M4-6 the admission list | two more unused parts | listed (§1) |
| M4-7, M4-8, M4-9 wording | `same_obs` sentences; "a hole is that argument's level"; two unlisted labels | reworded; §1.3, §5 |
| M4-10 PASS (2) and (3) on different kernels | — | `ai0c_pass_stmt`, one kernel |
| FA-1 `\emph`'s count | the execution is the 6th push (j = 5) | test 1, the measured trace (credited) |
| FA-2 `\textbf`'s order | pass_text pushes before build_page | test 3, the measured trace |
| FA-3 the hole-life caveat | incomplete, and its `\cite` example false | the general rule (§1.3), F7 corrected |
| FA-5 two exits | there are more process exits | corrected by review 5 (R5C-7) |
| FA-6, FA-8, FA-9 | a citation; the push step's label; a third exception to the table | corrected; §5; F6 |
| FA-7 test 4 cannot occur in LaTeX | — | marked hypothetical (§1.5) |
| A1 a module-disguised axiom | `Module PrimInt63. Conjectures cheat …` passed | coqchk; reviews 5 to 7 hardened the audit (A5-1, A6-2, A6-4, R7F-3, R7F-4) |
| A2 the extractor misses declaration forms | `Instance`, `Variant`, … | constants enumerated by Coq; review 5 found five escapes (A5-1) |
| A3 three wrong loops pass every test | stopping on a PDF; no 4th pass; the first pass's cause | review 5 found two more (R5C-4, A5-2); now the 340-row table |
| A4, A5, A6 | the hole's j is a choice; trivially true conjuncts; wording | §1.3; a 256-entry table; reworded |

**Review 5** (of version 5): `~/.cache/lp-ai0c/review5/`, workflow `wf_c594ca8f-2b2`;
confirmed findings with both verifiers' reports in `review5/final/<id>.txt`, LOW ones in
`review5/final/lows.txt`.

| finding | what it said | now |
|---|---|---|
| R5M-1 (HIGH) a late body start | a treatment could start its body after the layout (`LateBody.v`, `SimLate.v`): PASS (3) trivial, no KILL on a document that compiles | `Pinned` (§1.7); version 6 also forbade a page builder entry first, which review 6 found binds inside `\documentclass` (R6C-1); version 7 pins to the end of the unique literal only; version 8 makes the document GRAY where TeX's buffer column can differ from the byte column (R7F-1), and asks the body start on every pass (F9); version 9 makes a `%&` first line GRAY too (R8F-3) |
| R5M-2 `same_obs` unbounded above | the KILL fires because of what `same_obs` forgets, layout or not (`Reg.v`, `Cnt.v`) | the KILL's meaning restated as "what `same_obs` forgets, on `Inv`"; the upper bounds are part (3)'s and trusted (§1.7, §5, §6); since version 8 the lower bounds are in Coq (R7F-2), and since version 9 the upper bounds too, relative to AI-7's twin relation (R8F-2) |
| R5C-2 `ObsAdmissible` too strong | it kept pointers, positions and history, which node-list differences change; the proof uses only boundary closure | it keeps shapes, a pop's depth and `hist_ok`; pointers and positions are free (§1.7); version 7 also keeps pb's value, the dispatch shape, catcodes and `\endlinechar` (R6M-7, R6C-5) |
| R5C-3 closure over unreached states | the KILL fired from a state no run builds (`Kill5.v`, `NodeKill.v`) | the closure ranges over part (3)'s `Inv`; version 7 makes Inv an invariant and trusts its bounds (§1.7, §5; R6C-3); version 8 checks its lower bound against AI-7's twin relation (R7F-2); version 9 its upper bound too, so Inv is the one that relation determines (R8F-2) |
| R5M-7 not an equivalence | one `same_obs` could give the KILL on d0 and not on d1 | `ObsAdmissible` requires an equivalence |
| R5C-1, R5M-3, R5F-1 the None dodge | an earlier push of equal tokens excused an argument's own file scan; j's rule ignored unrelated equal lists | `NoFileScan` (version 7: `NoTokScan`, by scan's flag); test 6; §1.3's j rule |
| R5M-4 tied by tokens | a truthful None refused, a misattributed Some n admitted | stated as the kernel's choice and as completeness only (§1.3); review 6 found the table skipped through it (R6C-4), now closed |
| R5C-4, A5-2 two wrong loops pass every test | stop on a compile; a failing confirming pass loops; a joint change to LoopRel passes the whole build | `LoopTable.v`, generated from `_oracle.py`'s own code; mutants j4-j7 (§7) |
| A5-1, R5C-5 five audit escapes | shadowing, `Add Search Blacklist`, non-ASCII, `#[local]`, `_subproof` names; `Holes.io0` already shadowed | per-file qualified audit, blacklist emptied and checked, every Search entry parsed; the grep refuses `Blacklist`, attributes and `Local` declarations; `Check.v` qualified |
| A5-3 PArray's axioms whitelisted | the filter accepted module prefixes | the whitelist is the `Primitive` names of the installed files |
| A5-4 coqchk's parser fails open | a renamed header passed | a strict grammar, one header, a floor on the count |
| A5-5 any compile error counted as a refusal | a syntax-broken mutant passed | each refusal checked at its expected line and message |
| A5-6 plants made on a pre-final copy | — | re-run on the committed tree, with each review's escapes added (§7) |
| A5-7 `toy_pass` on the empty battery | PASS (2) vacuous there | over every battery the toy's protocol grades |
| R5M-5 `treatment_case_blind` says nothing of verdicts | — | described as per-case; `treatment_outside_if_split` |
| R5M-6 per-document premise ≈ conclusion | — | headline corollaries over `FaithfulEngine`; the `*_at` forms kept (§1.6) |
| R5C-6 Stuck documents | they block PASS as much as the KILL | GRAY by construction; since version 7 a Stuck twin binds nothing on the KILL side (R6M-3), and since version 8 a PASS member must have halting twins (TwinsHalt; R7C-1), F21's precondition as a Coq obligation (§6) |
| R5C-7 the exits | one modelled exit, not two | corrected (AI0c.v §1, F19) |
| R5C-8, R5F-5 F7's `\cite` tag | the cited log has no `\cite` | tagged [R], with review 5's measured `\cite` trace (F7) |
| R5C-9, R5F-2 the traces | `\check@nocorr@`'s scan came after its pop; scans and levels left out silently | order corrected; the copies' scans added to test 3; what is left out is listed in `Holes.v` |
| R5C-10 two overstatements | "a hole is this argument's level"; "a treatment is just a kernel meeting the Obligations" | reworded |
| R5F-3 the hole's life | final_cleanup's pops; `\aftergroup` too broad | added; narrowed (§1.3) |
| R5F-4 the push label | holds for parameter levels only | restated (AI0c.v §3, §5 here) |
| R5F-6 the traces' LaTeX | measured on LaTeX <2026-11-01>, newer than the pinned image's | named in `Holes.v`; re-running in the pinned image is open (§6) |
| R5F-7 kpathsea's retry | per path element, not after the whole path | restated (AI0c.v §1, F23); narrowed by review 6 (F6-6) |

**Review 6** (of version 6, afc62ee1): `~/.cache/lp-ai0c/review6/`, workflow
`wf_78cd86ce-11b`; the 14 confirmed findings with both verifiers' votes in
`review6/confirmed.md`, the 13 LOW ones in `review6/lows.md`, what was confirmed sound in
`review6/sound.md`. The reviewers' Coq files were ported to version 7 and re-run
(`~/.cache/lp-ai0c/v7/repro/`), and again to version 8 (§7). Paths in the table are under
`~/.cache/lp-ai0c/`. The `where` column gives version 7's lines (`git show
c5ad1b32:docs/v27/spike/ai/ai0c/<file>`); review 7 spot-checked 33 of them [R:
`ai.closure`, `checks_passed`].

| finding | what it said | answer in version 7 | where (version 7) |
|---|---|---|---|
| R6C-1 (MEDIUM) the page-builder clause binds in `\documentclass` | `Pinned`'s "no page builder entry before the body start" binds inside class loading, so the pin at `\begin{document}` never applied to an article document [M: `review6/completeness/tex/pre2.log` l.20 `[par l.274, v]` and l.27 `[par l.640, v]`; `pre3.log` l.25-27, the page builder's trace before article.cls closes at l.28] | the clause is removed; Pinned keeps the unique literal and `~ BodyStart` only; every page builder entry after the body start is a segment end (§1.7, F9) | AI0c.v l.1200-1206, l.1379-1380, l.1384-1389 |
| R6C-2 (MEDIUM) a reached twin is needed | `BodySplit` asked for a REACHED twin, which NOTE's own argument rules out for pdfTeX; the KILL could fire only through unreached Inv twins, for which no lemma existed [M: `review6/completeness/m/Kill6.v`] | Inv is an invariant (starts, step closure, height coherence); Section Compose's run lemmas hold on it; `BodySplit` is over Inv twins; `treatment_outside_if_split` and `kill_of_split` re-proved over them | AI0c.v l.1401-1404, l.1458-1463; Proofs.v l.134-136, l.751, l.788 |
| R6C-3 (MEDIUM) Inv := True, and §5's vacuous bound | Inv := True stays admissible, R5C-3's no-layout KILL still fires under it, and §5 trusted only the lower bound Coq checks; nothing tied PASS and KILL to one pair [M: Kill6.v; the verifiers' `review6/verify/completeness-R6C-3-repro/S/docs/v27/spike/ai/ai0c/Node6.v`, `review6/verify/completeness-R6C-3-matter/m/Both6.v` and `SplitR.v`] | §5 trusts Inv's lower bound beyond the reached configurations, its upper bound on the configurations it adds, and `same_obs`'s upper bound; PASS and KILL are claims about one committed pair (`pass_kill_exclusive`); Toy.v's header lists Inv. Kept by design: the no-layout KILL under Inv := True still fires [M: `v7/repro/v7/Kill67.v`, `kill_fires_loose`] | AI0c.v l.1262-1285; Proofs.v l.800; Toy.v l.14-17; §5 |
| R6C-4 (MEDIUM) `Some n` skips the table | `NoFileScan` constrained only None; `Some n` naming a later token-list re-scan of equal tokens left the file scan's table unstated [M: `review6/completeness/m/ArgNone6.v`, `c_some1_wrong_table_admitted`] | the table is owed at every scan that tokenized the argument's tokens, whichever scan `Some n` names (`TokScansHold`; the R6C-4 verifier's fix 2); Holes.v test 8 [M: `v7/repro/v7/ArgNone67.v`, `c_some1_wrong_table_refused`] | AI0c.v l.822-823, l.1040-1047; Holes.v l.654, l.675 |
| R6M-1 (HIGH) as R6C-1 | the same clause binds inside `\documentclass{article}` [M: `review6/meaning/tex1/bp.log`]; k_a0 can run only to article.cls l.274; a PASS (3) judgement applied by hand from `\begin{document}` is not a Treatment | as R6C-1; a kernel whose a0 is the snapshot before the .aux read, as scoping §2.4 (i) and §5.1 propose, is no longer excluded by the pin [I from R: AI0c.v l.1187-1199] | as R6C-1; AI0c.v l.1183-1199 |
| R6M-2 (MEDIUM) BodySplit empty for pdfTeX | `BodySplit` needs reached twins at every boundary from the job's start; Split.v gets its split only because its step* erases the text; RunEnds compares only the first pass; Split.v's header misplaced the bit [M: `review6/meaning/S/docs/v27/spike/ai/ai0c/R6MKeep.v`, `keep_no_split`] | `BodySplit` over Inv twins, said to cover the first pass's outcome only; Split.v rebuilt: the io keeps the text, the bit is the preamble's first byte, the twin is unreached; BodySplit now holds on review 6's io-keeping toy [M: `v7/repro/v7/R6MKeep7.v`, `keep_split_v7`] | AI0c.v l.1258-1259, l.1458; Split.v l.1-27, l.39, l.290, l.324, l.340 |
| R6M-3 (MEDIUM) a Stuck twin | the KILL could fire because the model is STUCK on the twin that splits d [M: `review6/meaning/S/docs/v27/spike/ai/ai0c/R6MStuck.v`, `st_kill`] | `ObsClosed` binds only toward twins from which the model halts; `BodySplit` asks both runs to halt with different outcomes; `kill_has_verdict` said to cover d only; the KILL there is refuted [M: `v7/repro/v7/R6MStuck7.v`, `k0s_treatment`, `st_no_kill`]. Review 7 found the PASS side open (R7C-1), now closed by TwinsHalt | AI0c.v l.1419-1425, l.1460-1463; Proofs.v l.711, l.841-843 |
| R6M-4 (MEDIUM) admissible pairs decide the KILL | `eq` or `Inv := Reached` keep the KILL from firing, Inv := well-formed states lets it fire for memory or deferred-`\write` reasons; §5's Inv condition was vacuous [M: `review6/meaning/S/docs/v27/spike/ai/ai0c/R6MEq.v` and `R6MInv.v`] | `kill_never_under_eq` proved in Proofs.v; the one grading; §5 trusts both bounds on Inv and `same_obs`'s upper bound with R6M-4's constraints (whatsit and mark token lists, §3.1's node-list observers, the memory margin; since version 8 "whether memory use is within AI-5's proved bound", R7C-4 (a)). Weaker than asked: only `eq` is proved; for `Inv := Reached` the proved route is closed and the toy has no KILL [M: `v7/repro/v7/R6MInv7.v`], "never by any route" is [I] | AI0c.v l.1262-1285; Proofs.v l.812 |
| R6M-5 (MEDIUM) `\everyeof` | `NoFileScan` and `ArgScanned` tested FileTop at the scan's END, so an argument tokenized from a file whose scan ends on `\everyeof`'s list escaped both [M: `review6/meaning/tex2/eof.log` l.29 `<everyeof> \@nil`] | scan's flag (some token tokenized during the scan) and `TokScan`; FileTop removed; Holes.v test 7 refuses None | AI0c.v l.341-348, l.817-819, l.830-831; Holes.v l.595, l.601 |
| F6-1 (HIGH) as R6C-1, in every common class | NotLate's page-builder bound is reached inside `\documentclass` [M: `review6/faith/tex/t1.log`, `t2.log`, and `c_<class>.log` for article, report, book, amsart, IEEEtran, revtex4-2, elsarticle and llncs]; a treatment had to summarise class and package loading, unlike the scoping's P ++ B | as R6C-1 | as R6C-1 |
| F6-2 (MEDIUM) no boundary between `\begin`'s fetch and `\ignorespaces` | version 6's body start came after the .aux read and every begindocument hook [M: `review6/faith/tex/t3.log`, `t4.log`] | `BodyStart` reads the main file's level under ANY levels above it, at or past the literal's END, at any configuration: the finding's fix | AI0c.v l.1183-1199, l.1372-1375 |
| F6-3 (MEDIUM) the Inv argument also rules out BodySplit | the argument is right, and "never", not "rarely"; it empties `kill_of_split` for pdfTeX; Split.v reached its twin only by erasing the document from the io | as R6C-2 and R6M-2; §1.7 says "never" | AI0c.v l.1241-1250; Split.v l.1-27 |
| A6-1 (MEDIUM) as F6-3, with a general proof | `no_reached_split`: under keep_fs, fs_const and io_of_fs, BodySplit is false on every document a pinned kernel decides [M: `review6/audit/NoSplit.v`] | as R6C-2; the port proves `no_reached_split` for `Inv := Reached` and shows why the split is over unreached Inv twins [M: `v7/repro/v7/NoSplit7.v`] | as R6C-2 |
| A6-2 (MEDIUM) a Notation as a headline | a Notation could stand in for a headline theorem; Check.v's header said build.sh ran Print Assumptions on its names, which it did not [M: `review6/audit/plants/V1_notation_headline.out`]; its verifiers added an implicit `False` premise (plant B) and a type-class premise filled by a hint (V1b) | each cited theorem is bound, `Definition <File>_<name> : <statement> := @AI0c.<File>.<name>.` (a bare `Check (X : T)` accepts unresolved holes in Coq 8.18); stage 3 parses Check.v and Locates every name; Check.v's names join Print Assumptions; the grep refuses Notation and the declaration words of §7 [M: plants V1, V1_nogrep, PB_implicit_false, V1b, V1b_nogrep, §7] | Check.v l.1-23; build.sh l.68-69, l.105-177 |
| R6C-5 (LOW) part of the upper bound can be stated | the part over cells the Layout names can be stated, and Reg.v's no-layout KILL still fired [M: `review6/completeness/m/Reg6.v`] | `adm_keeps` keeps every `l_cat` byte and `l_endlinechar` (and pb's value, `disp_shape`); only the node-list and allocation part is left to part (3) [M: `v7/repro/v7/Reg67.v`, `noelc_not_admissible_v7`] | AI0c.v l.1408-1416 |
| R6C-6 (LOW) cited tests can be weakened | theorems Check.v named without a type could be restated as `True` or take a `False` section hypothesis [M: `review6/completeness/plants/`, P10weak, P11weak, P12b] | every Check.v entry is a binding to its full statement; all three are refused at Check.v [M: §7] | Check.v; §7 |
| R6M-6 (LOW) the literal conjunct | `pinned_needs_body_start` restates Pinned, and `body_pos ≠ None` marks compiling documents GRAY for no soundness gain [M: `review6/meaning/tex1/sp.log` l.66, `\begin {document}` compiles] | the comment says it restates the conjunct; the conjunct is KEPT, since without the page-builder clause it is what keeps a document with no literal from a late start [I]; not extended to `\begin {document}`; the GRAY classes, uniqueness's among them, are listed and recorded in §6 | AI0c.v l.1207-1212, l.1336-1344; Proofs.v l.823-826 |
| R6M-7 (LOW) pb's presence only | an entry and a just-returned configuration could be related | `same_obs` keeps pb's value, and the dispatch shape with the reswitch's cmd | AI0c.v l.1358-1362, l.1409, l.1411 |
| R6M-8 (LOW) FaithfulEngine's totality | unused, and false for an oracle relation that records only runs made | dropped; `faithful_agrees_at` is `exact (H d)` (§1.6) | AI0c.v l.218-229; Proofs.v l.584-586 |
| F6-4 (LOW) `d_main` | undocumented and not tied to the engine's main file; the argv comment said `main` | `d_main` is the bytes of the file the engine opens for the toplevel name, a trusted binding (§5); argv `... main.tex`, as `_oracle.py` l.1666 passes it; Toy.v's stdin binding is the toy's only | AI0c.v l.84-89, l.95-98; Toy.v l.21-24 |
| F6-5 (LOW) the first error | the model's first error is not what `first_error_block` reads [M: `review6/faith/tex/sh.log`, `fk.log`] | `FaithfulCause` relates ErrInfo to `first_error_block`'s text by a trusted mapping that differs on `\show`-family halts and on '!' lines a document writes (§5) | AI0c.v l.231-238 |
| F6-6 (LOW) the case-folded retry | "for each path element" is too broad | "each disk-searched path element (the work root among them)"; ls-R elements are case-folded only in kpathsea's second, must_exist search (F23) | AI0c.v l.185-199 |
| A6-3 (LOW) 16 untyped Check.v entries | Holes.v's claims, `toy_pass`, `toy_no_kill`, `toy_protocol` and `treatment_case_blind` could be weakened to True [M: `review6/audit/plants/V3_untyped_check.out`] | all 51 bindings carry a full statement; V3 is refused at Check.v [M: §7] | Check.v |
| A6-4 (LOW) Load | Load was not forbidden; a loaded nested module escaped the audit behind a top-level namesake [M: `review6/audit/plants/V2_load_nested_decoy.out`] | the grep refuses Load, Include and Declare; the audit Requires the libraries without Importing them, so Search prints `<File>.<name>` and a nested name fails instead of being truncated [M: plants V2, V2_nogrep, §7] | build.sh l.68, l.179-215 |
| A6-5 (LOW) the confirming pass's Outside reason | no semantic check pinned it; a mutant failed only on text matching [M: `review6/audit/plants/V13_why_confirm.out`] | `toy_seq` returns `POutside WUndecided` past the sequence and EOut rows expect `KOutside WUndecided`; mutant j8 is refused at `loop_table_ok`; V13 now fails at LoopTable.v [M: §7] | gen_loop_table.py l.6-11, l.166, l.174; mutants/mutants.sh l.25-26, l.79 |
| A6-6 (LOW) PROTOCOL_CLOCK stubbed | `gen_loop_table.py` stubbed it as "protocol"; the oracle's value is "real" | extracted into the excerpt like MAX_PASSES, the stub gone, and every mocked pass must receive it; the excerpt re-extracted from 15c59737 | gen_loop_table.py l.18-24, l.58, l.85-106; oracle_excerpt.py l.2-4 |
| A6-7 (LOW) the plant count | "23 planted violations" was 22 plants and the control | version 6 had 22 planted violations and a control; versions 7 and 8 count the same way (§7) | §7 |

**Where version 7 departs from a finding's own fix.**
- R6M-1 and F6-1 proposed keeping a narrowed page-builder clause (entries that do work,
  or no ship_out first). Version 7 drops the clause. The price is the late-literal residual
  (F9, §6). Review 6 judged "a misplaced literal after the real body cannot be exploited"
  sound, because version 6's page-builder bound came first [R: `review6/sound.md`, meaning
  lens]; that no longer holds.
- R6M-6 proposed dropping the literal conjunct or matching `\begin {document}`. Version 7
  keeps the conjunct and adds uniqueness, so more documents are GRAY (F9, §6). Version 8
  makes a document that also holds `\begin {document}` GRAY (rule (c)).
- R6C-4: the verifier's fix 2 (every tokenizing scan under the table), not fix 1
  (`file_scans_declared`), which vote 1 showed a decoy argument defeats.
- R6M-5 proposed testing provenance by file positions. Version 7 adds a trusted flag to
  `scan` instead (§5).
- R6C-3 proposed "one definition that states both". As its vote 1 says, one definition
  can still be instantiated twice. Version 7 makes the single pair a protocol commitment,
  and proves what it buys (`pass_kill_exclusive`).
- R6M-4 asked to say that `eq` or `Inv := Reached` make the KILL never fire. Only `eq` is
  proved (§1.7).

**Other changes in version 7** (version 7's lines). `NoFileScan` is now `NoTokScan`,
`TokScan` and `TokScansHold` are new, `FileTop` is gone, and `ObsAdmissible` is a Record.
Toy.v's store now marks every configuration after the job's start (Toy.v l.48-55), since
BodyStart is read at any configuration and version 6's toy store looked the same at the
start. `deep_lev` takes a fixed-height stack hypothesis (Toy.v l.162). Split.v's bit is the
main file's first byte only (Split.v l.39). `Check.v` also binds `body_pos_line`,
`faithful_cause_at`, `toy_admissible`, `split_admissible`, `k0_decides`, `split_body` and
`twin_unreached`.

**Review 7** (of version 7, `c5ad1b32`): workflow `wf_c6f8c4a0-b37`, two lenses, a
closure lens (`~/.cache/lp-ai0c/review7/closure/`) and a fresh lens
(`~/.cache/lp-ai0c/review7/fresh/`); the findings, with evidence and proposed fixes, are
`~/.cache/lp-ai0c/v7/wf_result.json`, keys `ai.closure.findings` and `ai.fresh.findings`
[R]. Paths in the table are under `~/.cache/lp-ai0c/`; the `where` column gives version 8's
lines.

| finding | what it said | answer in version 8 | where |
|---|---|---|---|
| R7C-1 (MEDIUM) PASS through a Stuck twin | R6M-3 was closed on the KILL side only: closure toward halting twins lets a kernel that reads what `same_obs` forgets be a treatment wherever the distinguishing twins are Stuck; PASS on d0 under the (Inv, same_obs) of Split.v's KILL on d0; undisclosed; F21's precondition covered only the battery [M: `review7/closure/repro/r7/R7StuckPass.v`, `stuck_pass`, `pass_here_kill_there`] | `KPass`; `TwinsHalt` and `ReachesBody` per member inside `exists K`; `closed_on_member`, `obs_closed_weaker`, `pass_closed_on_members`, `decided_kpass`; `pass_kill_exclusive` and `pass_member_has_verdict` re-proved; F21's precondition is TwinsHalt per member; the PASS on [d0] refuted [M: `v8/repro/R7StuckPass8.v`, `stuck_pass_refuted`] | AI0c.v l.1330-1346, l.1536-1538, l.1592-1595, l.1608-1613; Proofs.v l.806, l.864, l.880, l.896, l.911, l.920 |
| R7C-2 (LOW) the late literal; ReachesBody on pass 1 | review 6's "a misplaced literal after the body cannot be exploited" no longer holds (disclosed): `\begin {document}` LF `%` and the literal gave `Some (2, 17)` [M: `review7/closure/probe/BodyPosProbe.v`]; ReachesBody checked the first pass only, Pinned every pass | rule (c), and (b), make that document GRAY [M: `v8/repro/results.txt`, BodyPosProbe now None; AI0c.v `bp_space_then_comment`]; ReachesBody on every KPass pass; the residual narrowed (F9, §6) | AI0c.v l.1268-1271, l.1278-1291, l.1544-1546, l.1891 |
| R7C-3 (LOW) Check.v's holes and dropped bindings | checkv.pl accepted a statement `_` and required only `@heads >= 40`: `Toy_toy_no_kill : _` and a deleted binding both built ALL OK with `toy_no_kill` restated as True [M: `review7/closure/plants/R7_C3_hole_binding`, `R7_C4_dropped_binding`] | a standalone `_` and every `?` refused in a statement; the sorted heads compared byte for byte with the committed `Check.heads`, the missing, extra or doubled head named; both sha256 printed; SelOk's type argument written out (this row also said every binder's type was, which was false: review 8, R8C-1); both plants refused at stage 3 [M: version 8's §7] | build.sh l.169-174, l.197-198, l.215-225, l.251; Check.v l.21-26, l.119, l.240-318; Check.heads |
| R7C-4 (LOW) three wording slips | (a) "forgets memory statistics" next to "keeps the memory margin"; (b) "cannot declare None for an argument whose tokens the engine tokenizes inside the segment" against exception (1); (c) "the last boundary at or before it is the dispatch point before `\begin` is fetched", false after a `\@ifnextchar` peek | (a) "whether memory use is within AI-5's proved bound"; (b) "tokenizes during a scan in the segment", with exception (1) named; (c) as R7F-5 | AI0c.v l.364, l.1366, l.1044-1050, l.1221-1226; here §1.3, §1.7, §5, F9 |
| R7F-1 (MEDIUM) a `^^` shift on the literal's line | an expanded code in or after a control-sequence name shifts TeX's buffer, so on review 7's `hat1.tex` the first BodyStart came after `\document`, the .aux read and the hooks, and ReachesBody held [M: `review7/fresh/tex/hat0.log`, `hat1.log` l.29, l.60; `review7/fresh/coq/R7Fresh.v`: version 7's `body_pos` (4, 28) and (4, 31)] | `body_pos` GRAY on (a) a doubled byte on the literal's line up to its first byte, (b) a `%` before it, (c) another `\begin <separators> {document}`; the citations for what else could move a column; 21 Coq tests; `hat0_text` and `hat1_text` are review 7's files byte for byte [M: `v8/evals/hatcheck.txt`] | AI0c.v l.1238-1271, l.1398-1485, l.1838-1932 |
| R7F-2 (MEDIUM) no lower bound on `same_obs` | `same_obs := eq` is admissible and meets every bound §5 listed; under it PASS (3) is review 1's trivial PASS; `(Reached, eq)` admissible for every coherent step* [M: `review7/fresh/coq/R7Fresh.v`, `pass_under_eq`, `eq_reached_admissible`] | AI-7's trusted `twin` on `Resumable`; `adm_inv_lower` and `adm_obs_lower`; `eq_not_admissible`, `reached_not_admissible`; Split.v's `bit_twin` and three theorems; Toy.v's and Holes.v's twin is equality; `pass_under_eq` holds as an implication with a premise false at Split, and `eq_reached_admissible` is false [M: `v8/repro/R7Fresh8.v`] | AI0c.v l.360-374, l.1555-1571; Proofs.v l.947-965; Split.v l.93-94, l.380-405; Toy.v l.21-25, l.67; Holes.v l.59-60, l.104 |
| R7F-3 (MEDIUM) h2/coq not pinned | build.sh neither pinned nor grepped `h2/coq`; a `skipn` helper in Interp.v shadowed List.skipn inside `locate`, removing "twice means GRAY" for long texts, and the build stayed ALL OK with the same counts [M: `review7/fresh/plants/N1_h2_skipn.out`, `.probe.out`] | stage 0 pins the three files by sha256 against `h2.sha256` before compiling them and prints the hashes; where git sees `f4f50725`, `h2.sha256` must be that commit's blobs and, in the repository's own checkout, `git diff f4f50725 -- h2/coq` empty; N1 and N3 refused at the pin [M: §7] | build.sh l.29-82; h2.sha256 |
| R7F-4 (MEDIUM) Check.v's holes | as R7C-3, also with a partial hole `forall E O W L R K, _` [M: `review7/fresh/plants/N2_check_hole.out`, `N2b_check_partial_hole.out`, `N5_check_drop.out`] | as R7C-3; N2, N2b and N5 refused at stage 3 [M: §7] | as R7C-3 |
| R7F-5 (LOW) the latest body start | after `\usepackage{p}` on the line before, `\@fileswith@ptions`'s `\@ifnextchar` backs `\begin` up before p.sty loads, so the last boundary is later than the dispatch before `\begin`'s fetch (latex.ltx l.19421-19424) | "the latest pinned body start is the last boundary before the step that reads the literal's `}`: at the latest the pop of a backed-up `\begin`, otherwise the dispatch before `\begin` is fetched; in either case before `\begin`'s body ..." | AI0c.v l.1215-1226; §1.7, F9 |
| R7F-6 (LOW) an early literal | a unique literal in a comment, `\iffalse`, a macro body or `\typeout` before a real begin the pin does not see lands the pin in the preamble; a second literal after `\end{document}` makes a document GRAY, unlisted | the early-literal residual named, its KILL side not conservative; part (3) keeps such documents out of KILL witnesses and PASS members; the `\end{document}` class listed; rule (b) makes a literal after a `%` on its line GRAY, wider than the finding's optional fix (a line that begins with `%`) | AI0c.v l.1272-1277, l.1292-1302; F9; §6 |
| R7F-7 (LOW) ReachesBody on pass 1 only | a later pass that never passes the literal is outside the pin | as R7C-2: ReachesBody asks every KPass pass | AI0c.v l.1536-1546 |

**Where version 8 departs from a finding's own fix.**
- R7C-1 proposed extending F21's grading precondition from the battery's reach to the
  twin classes' reach, or making Stuck twins GRAY on both sides. Version 8 makes it a Coq
  condition on each PASS member, on the passes its kernel may run on it (TwinsHalt), and
  keeps the KILL side's restriction, which only adds treatments (`obs_closed_weaker`). A
  global condition would let one document with a layout-dependent loop forbid every PASS.
- R7F-1 proposed GRAY on any `^` before the literal on its line. Version 8 tests for two
  consecutive equal bytes (rule (a)), which, like the finding's test, needs no catcode
  knowledge and also covers a byte other than `^` given catcode 7. Under (a) review 7's
  hat0 line, which has no `^`, is GRAY as well, by `\foo`'s `oo`; `hat0x_text` and
  `hat1x_text` (`\x` for `\foo`) show (a) separating the two lines by the `^^` alone:
  `Some (4, 26)` and `None` [M: AI0c.v `bp_hat0x`, `bp_hat1x`;
  `~/.cache/lp-ai0c/v8/evals/summary.txt`]. Rule (c) is R7C-2's optional fix; rule (b) is
  wider than R7F-6's optional one (a line that begins with `%`).
- R7F-2 proposed a trusted lower bound on `same_obs` in prose. Version 8 states both lower
  bounds in Coq, relative to one trusted relation `twin`. A twin differs only in node
  lists and their allocation effects, and also keeps whatsit and mark token lists, §3.1's
  node-list observers and whether memory use is within AI-5's bound: otherwise
  `adm_obs_lower` would contradict `same_obs`'s upper bound, and no admissible pair could
  exist [I]. Version 10 (review 9, R9F-2) widens what a twin keeps from those token lists
  to every field the layout routines copy but do not compute (§1.7, version 10's
  node-field table). Version 11 (review 10) generates `twin` from layout's decisions
  instead, and a twin may then differ in an observer's value, which layout computes
  (R10F-1; §5's lists D, G and O_L).
- R7F-3 also proposed running the grep belt over `h2/coq`, or Locating every unqualified
  name. Version 8 pins the three files by hash instead; the belt still reads only the ai0c
  files, since any change in `h2/coq` fails at the pin first. The `git diff` runs only in
  the repository's own checkout of `docs/v27/spike/ai/ai0c`: from another copy its
  pathspec could match nothing and pass vacuously [I], and the blob comparison, which runs
  wherever git sees `f4f50725`, is what catches a pin rewritten to match a changed file
  (plant G1, §7).
- R7F-4 / R7C-3 asked to refuse `_` or `?` tokens. Version 8 refuses every `?`, not only
  `?name`, and also refuses `fun _` binders, since they are standalone `_` tokens. It also said that
  Check.v now wrote each binder's type; 44 of its 85 bindings did not [M: review 8, `closure`
  R8C-1's count], and version 9 elaborates each statement alone instead (R8C-1).

**Other changes in version 8.** `locate` also returns the bytes of the literal's line
before it, and it and `other_begin` write `List.skipn` in full, where version 7's `locate`
wrote `skipn` (AI0c.v l.1418-1432, l.1462). `mkRes` takes the twin relation as one more
argument, `ObsAdmissible` has two more fields, and `ReachesBody` takes the kernel, so
reproducers written for version 7 need porting (§7). Split.v's twin configuration is
renamed `twin` → `twin0` (Split.v l.288), so it does not clash with the new field.
`Halts` moved before `ObsAdmissible` (AI0c.v l.1552). Toy.v gains `toy_reaches_body` and `toy_twins_halt` (Toy.v l.447, l.461), which
`toy_pass` uses. Check.v gains 34 bindings, 85 in all. build.sh's last line names each
provenance its copy cannot check (`exc`, build.sh l.28, l.322).

**Review 8** (of version 8, `7cd9f262`): workflow `wf_a778fcee-096` [R:
`~/.cache/lp-ai0c/RESUME.md` l.113]. It had two lenses:
- a closure lens, `~/.cache/lp-ai0c/review8/closure/`;
- a fresh lens, `~/.cache/lp-ai0c/review8/fresh/`.

The findings, with their evidence and proposed fixes, are in
`~/.cache/lp-ai0c/v8/review8.redacted.json`, keys `closure.findings` and `fresh.findings`
[R]. A review-8 measurement that read sealed held-out documents was discarded; no number
from it is used. Paths in the table are under `~/.cache/lp-ai0c/`; the `where` column gives
version 9's lines.

| finding | what it said | answer in version 9 | where |
|---|---|---|---|
| R8C-1 (MEDIUM) = R8F-1 (MEDIUM) untyped binders hide premises | R7C-3 = R7F-4 was partly closed. checkv.pl's `_` and `?` refusals are lexical, but a binder written without a type is a hole too, and the Definition filled it from the head's type. Three plants built ALL OK with Check.heads and every count unchanged: `ready_iff` given a `False` premise and bound as `forall h E O W L R K, ...`; `toy_no_kill` likewise; and `pass_kill_exclusive` with its two premises as the untyped binders `hp hin` [M: `review8/closure/plants8/`, R8_binder_hole and R8_binder_hole_headline; `review8/fresh/plantC/build.out`]. Check.v l.24-25 and this NOTE said every binder's type was written out | stage 3 writes Stand.v, which holds for each of Check.v's 183 statements `Definition S_<b> := <statement>.` and then `Definition <b> : S_<b> := @<head>.`, and compiles it. A statement that does not elaborate alone fails, and the message names its binding. Coq's sort of each statement is printed: 168 Props and 15 Types, the latter being the field bindings. The lexical refusals and Check.heads are kept, and the sentences are corrected (Check.v l.21-35; here §5, §7). All three plants are refused at stage 3, the binding named [M: §7]. Review 8's `Alone.v`, the same check on version 8's 85 statements, compiles against `7cd9f262` [M: `v9/repro/ported.txt`] | build.sh l.200-210, l.290-302, l.332-356; Check.v l.21-35 |
| R8C-2 (LOW) ReachesBody's every-pass clause has no sentinel | weakened to `forall fs, KPass K d fs -> True`, the clause left the build's log byte for byte the control's [M: `review8/closure/plants_extra/R8_reach_every_pass.out`] | `pass_members_reach_body`, R8C-2's own fix, writes the clause out where Check.v binds it. Sentinels.v §B adds a two-pass toy whose PASS only the every-pass clause refutes (`two_pass_refuted`, `only_every_pass_fails`), using `decided_kpass_next`. ReachesBody also has a definitional equation. The plant now fails at Proofs.v; with that theorem removed, at Sentinels.v; with the sentinels removed too, at Check.v's `ReachesBody_eq` [M: §7, R8_reach_every_pass, _L2, _L3] | Proofs.v l.947, l.1019; Sentinels.v l.338-555; Check.v l.237, l.759-815, l.1038 |
| R8F-2 (MEDIUM) the upper bounds can be stated relative to `twin` | `twin`'s trusted meaning is what `same_obs`'s prose upper bound said, yet that bound stayed prose. So Coq admitted Kill68's (Iloose, same_obs_b), whose KILL has nothing to do with layout, and Toy.v's `obs_toy`, which relates configurations of different documents [M: `review8/fresh/upper/Upper.v`: `kill_never_under_upper`, `kill68_admissible_not_upper`, `toy_obs_not_upper`, `split_kill_with_upper`] | two new fields of ObsAdmissible: `adm_obs_upper` (`same_obs` on Inv lies within `twin`'s reflexive-symmetric-transitive closure) and `adm_inv_upper` (Inv holds only the runs from reached configurations and their twins). New theorems: `inv_determined`; `kill_needs_twin` (fresh's `kill_never_under_upper`) with `rst_eq`. Toy.v is restated under (Reached, eq), with `toy_obs_not_admissible`. Split.v gets its minimal `Isplit`, `obs_split_twin` and `split_kill_with_upper`. Kill68's KILL is refuted in the build by either bound (Sentinels.v §C). §10b, §5 and §6 are reworded. Plants that drop either field, or weaken the closure to `True`, fail at Proofs.v [M: §7]. Review 8's four results are ported [M: `v9/repro/review8/fresh_upper/Upper9.v`] | AI0c.v l.1650-1671, l.1372-1386, l.1420-1445; Proofs.v l.630, l.661, l.865; Toy.v l.396-438; Split.v l.327-368, l.396; Sentinels.v l.556-830 |
| R8F-3 (LOW) a `%&` first line | texmfmp.c parses a `%&` first line for pdflatex. That line can pick a format and a TCX, discarding the pinned format's xord, so rule (a)'s identity premise fails. On a constructed `t2.tex`, `\x<A5><BC>41` was reduced under cp1250cs.tcx, and `body_pos` gave `Some (4, 22)` where TeX's buffer line has 19 bytes [M: `review8/fresh/tcx/`, `TcxPos.v`, `t2.log` l.30-31, as `fresh` R8F-3 reports]. The oracle's argv allow-list does not see this in-file route | rule (d): `body_pos` is None when the first line, as kpathsea's read_line returns it (NUL bytes dropped, up to the first LF or CR), begins `%&`; texmfmp.c's test is cited. 8 Examples: `%&latex`, a bare `%&`, `%&x` CR LF, and a NUL before `%&x` give None; a leading space, a BOM or a CR before `%&x`, and `%` LF, do not. §10b's xord sentence is corrected. `t2` is now None, and with its first line replaced it is `Some (4, 22)` [M: `v9/repro/results.txt`, `TcxPos9.v`]. The in-file selector is noted for the oracle and World owners (§6) | AI0c.v l.1282-1285, l.1300-1319, l.1535-1566, l.2025-2049; Check.v l.319-347 |
| R8F-4 (LOW) a one-token KPass weakening; nothing in the build discriminates the member conditions | KPass narrowed to the kernel's initial abstract files reverts R7C-2 on later passes, and the log was byte for byte the control's [M: `review8/fresh/plantK/build.out`]. The refutations of version 7's PASS lived outside the build | `decided_kpass_next`. Sentinels.v §A (review 7's Stuck-twin PASS, ported) and §B (the two-pass toy) are in the build, each refuted statement written out in Check.v. KPass has a definitional equation. The log opens with the sha256 of every source. plantK fails at Proofs.v; then at Sentinels.v's `k2_second_pass_files`; then at Check.v's `KPass_eq` [M: §7]. Three new LIMIT rows, beside H2_both and C3_both_dropped, measure what still slips (§7) | Proofs.v l.947; Sentinels.v l.48-555; Check.v l.684-862, l.972; build.sh l.52-61 |
| R8F-5 (LOW) memory wording [I] | `twin` kept only "whether memory use is within AI-5's proved bound", and Inv's prose upper bound kept added configurations within it. A twin at the bound has a successor past it, which `adm_inv_lower` and `adm_step` force into Inv | `twin` now holds only when no run from c' exceeds AI-5's proved bound on main memory, with AI-5 cited. That bound is not shown to lie below main memory's size, so memory-exhaustion splits are trusted out by `twin`'s definition (§5). Inv's prose upper bound is gone, replaced by `adm_inv_upper` | AI0c.v l.373-400 (the clause l.379-390); here §1.7, §5 |

**Where version 9 departs from a finding's own fix, or from its brief.**
- **`: Prop` in Stand.v** (R8C-1, R8F-1). The fix wrote `Definition S_<b> : Prop := ...`.
  Version 9 writes no `: Prop`, because 15 statements are Types: the field bindings `conf`,
  `store`, `start`, `step`, `scan` and `twin`, and nine Kernel fields. `: Prop` would refuse
  them. A hole fails either way [M: the three plants, §7], and Coq's sort of each statement
  is printed instead. The brief also said to compile Stand.v "instead of" Check.v's own
  text. Check.v still compiles at stage 0 and Stand.v in addition. That is stricter, and
  coqchk and the audit still cover Check.v's bindings.
- **Where the plants fail** (R8C-2, R8F-4). Review 8's two body plants now fail first at
  Proofs.v (`pass_members_reach_body`, `decided_kpass_next`). That is earlier than the
  brief's "at Check.v's equation or a sentinel". The _L2 and _L3 rows remove each catcher in
  turn and show that the sentinel and the equation bite too.
- **The reach search's start** (R8C-2, R8F-4). The brief asked for a search from the PASS,
  KILL and ready_iff statements. Version 9 also starts it from every name in Check.defs, so
  Check.defs must contain what its own entries reach. A reached record field is accepted
  when Check.v binds it with its type. Check.defs also lists four computational names
  (`decide`, `decide_doc`, `is_outside`, `pass_io`), which their equations alone pin.
- **What stays unpinned** (R8C-2, R8F-4). The 41 Prop-valued constants reached only through
  records or inductive predicates are not pinned: the §9 components of Obligations and
  DesignRequirements, `SoundRes`, `k_gmean` and the like. `SoundRes` is a Fixpoint, and its
  equation would put a `:=` in a statement, which checkv.pl refuses. That is a LIMIT, and
  the log prints the names (§7).
- **Toy.v's `same_obs`** (R8F-2). The fix said to restate Toy.v's point 2 under
  `same_obs := eq`. Equality is Toy.v's only admissible `same_obs` on Inv; outside Inv the
  upper bound does not constrain it.
- **NUL bytes and the oracle citation** (R8F-3). Rule (d) follows kpathsea's read_line, which
  drops NUL bytes, so a NUL before `%&` is GRAY too. That is wider than the brief's "first
  two bytes". The brief cited the oracle's allow-list at `_oracle.py` l.551-575, but on
  `15c59737` that range is `host_tex_overrides`. The allow-list is l.629-652 and
  `check_engine_argv` l.677-700 [R]. AI0c.v's older parse_first_line citation is corrected
  to texmfmp.c l.2128-2196.
- **The computational LIMIT row** (R8F-4). A change to `body_pos` itself is caught by
  `Proofs.body_pos_line`, so that row changes `pct_amp_line` instead (§7).

**Other changes in version 9.**
- **AI0c.v.** It imports Relation_Operators (l.72). `ObsAdmissible` has eleven fields, so
  every reproducer that builds one needs porting (§7). `body_pos` tests `pct_amp_line`
  first (l.1557).
- **The toys.** Toy.v's Inv is `Reached` and its `same_obs` is equality (Toy.v l.396,
  l.406); `obs_toy` stays only as the refuted example (l.402, l.429). Split.v's Inv is
  `Isplit` (l.327), the one `bit_twin` determines, and `twin0_inv` (l.330) puts the
  unreached twin in it.
- **Check.v and its manifests.** Check.v gains 57 bindings, 142 in all, and 41 equations.
  Four of its bindings end in `_eq` without being equations: `Proofs_kill_never_under_eq`,
  `Proofs_rst_eq`, `Split_no_kill_under_eq` and `Split_split_no_pass_under_eq`. checkv.pl
  tells them apart by form, not by name, and it refuses any `:=` inside a statement.
- **build.sh.** It compiles Sentinels.v (`FILES`, l.28). It writes Stand.v and Reach.v in a
  temporary directory. Its log opens with 18 sha256 lines [M: build log].

**Review 9** (of version 9, `147c9d47`): workflow `wf_24e69195-94d` [R:
`~/.cache/lp-ai0c/RESUME.md` l.126]. It had two lenses:
- a closure lens, `~/.cache/lp-ai0c/review9/closure/`;
- a fresh lens, `~/.cache/lp-ai0c/review9/fresh/`.

The findings, with their evidence and proposed fixes, are in
`~/.cache/lp-ai0c/v9/wf_result.json`, keys `closure.findings` and `fresh.findings` [R]. The
closure lens judged version 9 "CLOSED": all seven of review 8's findings closed, two LOW
slips. The fresh lens judged it "ACCURATE WITH CORRECTIONS": two MEDIUM and two LOW
findings. Neither found a wrong verdict or a HIGH [R: the verdict and severity fields].
Every finding limits what the build PINS or what `twin` MEANS:
- **Unpinned meaning** (R9F-1, R9F-3, R9C-F1). Record field sets, inductives' constructors
  and computational bodies were in no Check.v statement. An added Obligations field turned a
  proved PASS into a proved KILL with the log's LIMIT line unchanged.
- **A twin too large** (R9F-2). `twin` kept only whatsits' and marks' token lists, so a
  twin could differ in a deferred `\openout`'s file name, which decides rc.
- **Discrimination** (R9F-4). No sentinel failed when TwinsHalt was narrowed to the first
  pass, and §C's KILL also fell to `kill_needs_twin`.

Paths in the table are under `~/.cache/lp-ai0c/`; the `where` column gives version 10's
lines.

| finding | what it said | answer in version 10 | where |
|---|---|---|---|
| R9F-1 (MEDIUM) the field sets of records are unpinned | an Obligations field added (`ob_twinfree`, one bullet in each Obligations proof) ended ALL OK, the reach LIMIT line unchanged, and on review 9's relocation toy turned a proved PASS into a proved KILL (`reloc_kill_under_plant`); an added ObsAdmissible field (`adm_no_events`) also ended ALL OK; Check.v bound the record projections but no constructor, and stage 4a did not enter inductives [M: `review9/fresh/plants/obfield.out`, `obsfield.out`; `review9/fresh/reloc/`] | AI0c.v, Holes.v and Split.v set Nonrecursive Elimination Schemes, so records have eliminators. Check.v binds the eliminator `<I>_ind` of every reached inductive and record (44) with its full type, which Coq computes from the declaration: an added, dropped or reordered field or constructor changes it. The belt refuses a hand-written declaration of an eliminator's name and any `Scheme`. Stage 4a searches from every Check.v statement through bodies, types, constructors and fields, and fails on a reached inductive or record without its eliminator binding. Sentinels.v §D proves a PASS (`reloc_pass`) and no KILL (`reloc_no_kill`) where a distinct twin of the reached body start, in Inv, halts (`r_nontrivial_twin`). obfield is refused at Sentinels.v's `kr_obligations`, and with sections D's and E's obligations out of the way at Check.v's `AI0c_Obligations_ind`; obsfield at `AI0c_ObsAdmissible_ind` [M: §7]. Review 9's `RelocKill.v` still proves its KILL against the obfield plant's tree [M: §7, the reproducers] | AI0c.v l.90; Holes.v l.82; Split.v l.50; Check.v l.48-84, l.900-917, l.1422-1957 (l.1679, l.1699); Sentinels.v l.857-1104; build.sh l.145-151, l.417-564 |
| R9F-2 (MEDIUM) `twin` keeps only whatsits' and marks' token lists | a twin could differ in a deferred `\openout`'s file name, area or extension, a `\write`'s or `\closeout`'s stream, a mark's class or pdfTeX's whatsit data; on review 9's constructed `w1.tex` and `w2.tex`, which differ only in `\openout5=okname.txt` and `=/okname.txt`, pdflatex ends rc 0 and rc 1 [M: `review9/fresh/tex/w1.log`, `w2.log`], so a KILL could fire for a reason other than layout | version 10: `twin c c'` held iff c' differed from c only in what pdfTeX's layout routines compute or rearrange, each cited with its pdftex.web line, and in allocation effects; every field those routines copy but do not compute was c's (a field-by-field wording that version 11 replaces by §5's lists D, G and O_L: review 10, R10F-1, R10F-2). Version 10's §5 node-field table classified every node type and whatsit subtype pdfTeX allocates, field by field, "kept" with where it reaches rc, the log or an output file, or "may differ" with the routine that computes it, each with pdftex.web lines [R]. The `\openout` name is a "too large" example, with w1 and w2 [M]. The wording is copied into §1.7, §5 and AI0c.v §10b; F21 points to the table | AI0c.v l.388-440, l.1460-1476; here §1.7, §4 (F21), §5 |
| R9F-3 (LOW) four computational dependencies of the headlines are untested | `job`, `fs_exact`, `warning_issued` and `tt_backed_up`, each changed by one token, ended ALL OK with only AI0c.v's sha256 changed; NOTE said computational definitions were pinned by the Examples, LoopTable.v and the mutants [M: `review9/fresh/plants/{fs_exact,warn,ttb,job}.out`; `review9/fresh/reach/Reach2.v`] | every definition the statements reach, computational ones included, has a definitional equation, and stage 4a fails on a reached one without it. All four plants are refused at their equations [M: §7]. The L_computational sentence is corrected (§6, §7) | Check.v l.2426 (`fs_exact_eq`), l.2553 (`job_eq`), l.2830 (`tt_backed_up_eq`), l.2847 (`warning_issued_eq`); build.sh l.417-564 |
| R9F-4 (LOW) no sentinel discriminates TwinsHalt's every-pass clause; §C only where `twin` is equality | `TwinsHalt1.v` narrows TwinsHalt to the first pass and re-proves §A's refutation unchanged; §C's Rb has `twin` equality, so `kill68_refuted` follows from `kill_needs_twin` too; Sentinels.v's header claimed more [M: `review9/fresh/sent/th1.out`] | Sentinels.v §E: a toy whose Stuck twin appears only on the second pass, from §B's written file; the first-pass TwinsHalt holds, the every-pass one fails (`late_fails_twins_halt`, `late_pass_refuted`, `only_late_twins_fail`). §F: a KILL that only `adm_obs_upper` refutes, where `twin` is `bit_twin`, not equality (`split_twin_nontrivial`, `wide_obs_upper_fails`, `wide_refuted`), everything else holding (`wide_rest`). The discrimination table (§7) is measured, and the header claims what it shows | Sentinels.v l.1-26, l.1106-1418, l.1420-1513; Check.v l.919-1012 |
| R9C-F1 (LOW) decide's fold is pinned by nothing that runs it | Check.v's header said the fold, the protocol loop and body_pos's helpers were pinned by AI0c.v's Examples, LoopTable.v and the mutants; none runs kpass, fold, res, select or K_cases, and X_kcases (`K_cases` 64 made 65) ended ALL OK with only AI0c.v's sha256 changed [M: `review9/closure/plants/X_kcases.out`] | as R9F-3: K_cases, kpass, fold and select have equations, and the header's sentence is replaced by what the build now computes. X_kcases is refused at `K_cases_eq` [M: §7] | Check.v l.48-84, l.2002, l.2363, l.2566, l.2777 |
| R9C-F2 (LOW) two slips | "§8.2's row AI-5" is in §8.3 of `b3828c3b:docs/v27/spike/AI-scoping.md`; AI0c.v said "three lexical classes" before listing (a) to (d) | "§8.3's row AI-5"; "§10b's four classes, three lexical ... and one since version 9" | AI0c.v l.416, l.1592; here §1.7, §5 |

**Where version 10 departs from a finding's own fix, or from its brief.**
- **Eliminators, not constructors, pin records** (R9F-1; brief §1). The fix said to bind
  each record's constructor (`mkObligations`, ...). Version 10 binds each eliminator `<I>_ind`
  instead. Its type fixes the field set, order and types, and also the number of
  constructors, which a constructor binding misses if a record becomes a two-constructor
  inductive [I]. The heads stay Constants, so checkv.pl's Locate check is unchanged. A
  hand-written eliminator is refused by the belt (build.sh l.145-151), and a declaration
  of the same name clashes with the generated one [I].
- **Two fields of one type in a record in Prop** could swap unseen: its eliminator is not
  dependent and lists the fields' types, not their names. That changes no meaning, its
  fields being a conjunction [I]. In a record in Type the eliminator names each field at
  its position, and a swap fails [M: V10_field_reorder, §7].
- **No equations for record projections.** A reached projection is pinned by its record's
  eliminator, whose type fixes it [I from R: build.sh l.417-440]. Corrected in version 11
  (review 10, R10T-1): only for a plain projection, with no let in its record's constructor;
  a manifest field's body is pinned by nothing, and stage 4a now checks both (§5).
- **How stage 4a reads a body** (part 2). One delta step on that constant alone, not Coq's
  `unfold`, which reduces the body first and dropped a name in dead code [M: §7,
  V10_opaque_reached].
- **Reloc.v is a section, not a file** (R9F-1's fix said to add it to `FILES`). Section D of
  Sentinels.v ports it, so FILES is unchanged.
- **Where the plants fail** (brief §1 asked "at the Check.v stage"). obfield fails first at
  Sentinels.v's `kr_obligations` (section D, the new positive sentinel), and its `_L2` layer
  at Check.v's `AI0c_Obligations_ind`. `V10_field_reorder_Split` fails at Split.v's compile,
  whose proofs read the fields by position [M: §7].
- **R9C-F1's two options.** The finding offered an L_computational row or a new Example
  running kpass. Version 10 does neither: K_cases is pinned by its equation.
- **The node-field table** (R9F-2; brief §2). Part 3 checked part 1's table against
  pdftex.web and corrected it in seven places, added four rows and added app_display to
  the layout routines (version 10's §5, "Version 10's corrections"; version 11 replaces the
  table by §5's lists D, G and O_L). The table covered `mem`'s nodes;
  the eqtb values layout writes (`\outputpenalty`, `\predisplaysize`) are kept by `twin`'s
  eqtb clause [I] (§5).
- **The plant table.** Version 9's per-row table is replaced by version 10's 166 rows, which
  include version 9's 98; version 9's table stays in `147c9d47:docs/v27/spike/ai/ai0c/NOTE.md`
  §7.

**Other changes in version 10.**
- **AI0c.v.** The twin comment (l.388-440); §8.3 (l.416); "four classes" (l.1592); Set
  Nonrecursive Elimination Schemes (l.90).
- **The toys.** Sentinels.v gains sections D, E and F and a new header. Holes.v and Split.v
  set Nonrecursive Elimination Schemes too. Proofs.v and Toy.v change only in their first
  lines, which now say version 10.
- **Check.v and its manifests** [M: build log]. 199 bindings (142 in version 9), 44 of them
  eliminators; 265 definitional equations (41); 464 statements elaborated alone (183), 447
  Props and 17 Types; 309 pinned names in Check.defs; 199 heads in Check.heads. The
  preamble imports Uint63, a `_` is accepted in a match branch's flat pattern, and a `?` is
  refused only where it begins an existential (build.sh l.222-235).
- **build.sh.** Stage 4a is the search above (l.417-564); checkv.pl labels each binding a
  statement (`T`) or a pin (`P`); the belt has two more lines (l.145-151).

**Review 10** (of version 10, `1fa19cc3`): three lenses [R: `~/.cache/lp-ai0c/v11/BRIEF.md`
l.1-16; `~/.cache/lp-ai0c/v10/wf_result.json`, keys `closure`, `fresh` and `trust`]:
- a closure lens, `~/.cache/lp-ai0c/review10/closure/`;
- a fresh lens, `~/.cache/lp-ai0c/review10/fresh/`;
- a trust lens, `~/.cache/lp-ai0c/review10/trust/`.

The closure lens judged version 10 "CLOSED", with no finding: all six of review 9's
findings closed, each shown by a plant or a reproducer (its 46 plant rows, and the one it
excluded for its own script's typo, are re-run in version 11's plant table as the 47 `R10C_`
rows, §7). The fresh lens judged it "ACCURATE WITH
CORRECTIONS". The trust lens made one MEDIUM and two LOW findings and listed what is
trusted. None found a wrong verdict or a HIGH [R: the verdict and severity fields]. Paths
in the table are under `~/.cache/lp-ai0c/`; the `where` column gives version 11's lines
(`f50969f5` and `ca2b9318`, whose `.v` files differ only in comments that keep every line).

| finding | what it said | answer in version 11 | where |
|---|---|---|---|
| R10F-1 (MEDIUM) `twin` keeps the node-list observers | version 10's twin kept the values of §3.1's node-list observers (page and contribution-list totals, word counts), which layout computes (`\pagetotal` is `page_so_far[1]`, build_page sums it, pdftex.web l.28220), so a treatment could read the exact page total and the KILL could not measure page fill; `pt0.tex` and `pt1.tex`, differing only in `\looseness`, end `[pagetotal=34.0pt]` rc 0 and `[pagetotal=46.0pt]` rc 1 [M: `review10/fresh/tex/`] | `twin` is GENERATED by layout's decisions in pdfTeX_L (D1 line_break's breakpoints, D2 build_page's page break and insertion splits, D3 vsplit's split point, D4 none other), every value downstream computed by pdfTeX's code; a twin differs from c only in node lists and allocation, in G (`twin/gscan.py`'s list of what those routines assign) and in O_L. The observers are layout's, so twins may differ in them; "an observer's value" is gone from the too-large lists. Version 10's node-field table is replaced by §5's lists, with an [I] illustration table | AI0c.v l.400-509 (l.441-443), l.1580-1587; Holes.v l.61-63; Toy.v l.11-14; Split.v l.19-22; twin/gscan.py; twin/G.txt; here §1.7, §5, §6, F21 |
| R10F-2 (MEDIUM) a `to` width may differ in the table | hpack copies a `to` width from the spec (`if m=additional then w:=x+w; width(r):=w`, pdftex.web l.21135-21136), yet the table let it differ; `to10pt.tex` ends `[wd0=10.0pt]` with an overfull box and rc 0, `to11pt.tex` rc 1 [M: `review10/fresh/tex/`] | under D, a box packed `to 10pt` is 10pt wide on the same material, since hpack's code computes it from the spec: no field is judged on its own | AI0c.v l.441, l.504-505; here §1.7, §5 (the illustration table) |
| R10F-3 (LOW) BodySplit cannot fire on real LaTeX | a twin of a pass's first boundary differs only in what layout has done before it, which before `\documentclass` is box 27, LaTeX's empty `\@arstrutbox` [M: `review10/fresh/tex/startstate.log`, `box27.log`], so BodySplit and `kill_of_split`, the only proved KILL route, fail there; NOTE's "differ ... in node lists the document has not built yet" was stale | AI0c.v's claim that every page builder entry after the body start is a segment end, checked: it rests on SegEnd, not on `page_segments_stmt`, which is strengthened by a second conjunct (no hole open or resumed at an entry). `PageSplit`: one page builder entry of the first pass, after a statement body start, with a halting twin related by `same_obs` that ends otherwise. `main_trace`, `treatment_outside_if_page_split` and `kill_of_page_split` are proved, nothing admitted. Sentinels.v §G: BodySplit fails at the first boundary, PageSplit and the KILL hold, and under version 10's `page_segments_stmt` a kernel holding a hole open across the entry is a treatment (the KILL lost). The real-LaTeX candidate pt0 is §6's | AI0c.v l.1238-1240, l.1385-1400, l.1892; Proofs.v l.147-168, l.477, l.991, l.1049; Sentinels.v l.1620-2129; Check.v l.156-169, l.1067-1146; here §1.7, §6 |
| R10F-4 (LOW) sentinel F changes no verdict | F's d0 KILL also holds under the admissible `obs_split` (`split_kill`), so weakening `adm_obs_upper` left the d0 verdict a KILL [M: `review10/fresh/frepro/FSame.v`]; `review10/fresh/weak/repro/WeakReloc.v` showed the shape that would discriminate | F rebuilt on §D's relocation toy: d0 is a PASS under (`Ir`, `obs_split`); `obs_wide` relates d0's body start to d1's, which no chain of twins joins (`wide_reloc_upper_fails`); with the upper bound as a premise the KILL fires on that d0 under (`Ir`, `obs_wide`) through `kill_of_split` (`wide_reloc_flip`), and in the build `adm_obs_upper` refutes it (`wide_reloc_refuted`). F's old lemmas are kept, reworded. D_OU's fifth layer now fails at `wide_reloc_refuted`; a v11 reproducer proves the flip under the plant [M: §7] | Sentinels.v l.1-30, l.1432-1618 (l.1556, l.1565, l.1588); Check.v l.1035-1066; here §1.7, §7 |
| R10F-5 (LOW) TwinsHalt can fail on extreme twin values | a "may differ" bounded no value, so a twin with a box at `\maxdimen` sends the model's int32 sums Stuck where no layout does (hpack's unchecked `x:=x+width(p)`, pdftex.web l.21050) [M: `review10/fresh/tex/ovf.tex`] | a twin's values are computed by pdfTeX's code on the same material, so TwinsHalt fails on overflow only where some pdfTeX_L layout of that material overflows; stated next to F21's Stuck sites | AI0c.v l.489-491; here §6 (TwinsHalt, Overflow) |
| R10F-6 (LOW) the table misses computed values | `\topskip`, `\splittopskip`, `\lastlinefit`'s `\parfillskip` and display cancel glue, `cur_mark` and e-TeX's mark classes, `\predisplaydirection`, `\displaywidth`, `\displayindent`, and `\pdfrefxform`'s dimensions are computed by layout, yet the table or the twin wording kept them | each is downstream of a decision, so a twin's is pdfTeX's on the twin's layout; `cur_mark`, the mark classes and init_math's four display parameters are in G, the last by name; the illustration table cites each | AI0c.v l.442-443, l.459-468; twin/G.txt; here §5 |
| R10T-1 (MEDIUM) a manifest record field is pinned by nothing | `Search is:Field` lists a manifest field `f : T := t`, so stage 4a exempted it from an equation, but the eliminator does not pin `t`: a let in the constructor's type is erased where unused. mfB routed `pass_io` through such a field and dropped `w_clear`; Check.v stayed byte for byte mfA's and a git-visible clone ended plain ALL OK; `Probe.v` proved `pass_io` no longer clears [M: `review10/trust/mfA`, `mfB`, `build-clone-mfB.out`, `probe/`; `mini/G.v`, `H.v`] | the belt refuses a `:=` other than its own in any Record, Structure, Class, Inductive, CoInductive or Variant command of every library; stage 4a fails on a let in a reached inductive's or constructor's type, and exempts a field only when its body is a plain match projection (otherwise it needs its own equation). The four claims are corrected. mfA, mfB, mfB in a clone and the manifest-only record are refused at the belt, then at the let check, then at the projection check, and end ALL OK only with all three out [M: §7] | build.sh l.180-214, l.499-516, l.562-586, l.608-676; Check.v l.61-72; here §5 (stage 4a, Checked), §2's version 10 paragraph on projections |
| R10T-2 (LOW) Coq's standard library is unpinned | build.sh checked only the version strings; `COQLIB` redirects the library, and the definitions the statements reach in it (`List.In`, `clos_refl_sym_trans`, `PArray`, ...) are trusted unnamed [M: review 10, `coqc -where` under `COQLIB=/tmp/nonexistent-coqlib`] | `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF` unset, the XDG data directories empty, `coqc -where` and `coqchk -where` checked against the opam switch and printed; stage 4b prints one sha256 over the reached Coq names' libraries, what they load and the whitelist's three `.v` files, with its LIMIT line; NOTE §5 names the library's reached definitions as trusted. Rows R10T2_coqlib_env, its BARE layer and two LIMIT rows [M: §7] | build.sh l.36-61, l.693-737; here §5 (The checker) |
| R10T-3 (LOW) a dead check | stage 4a's `VarRef` branch and its "the search met a section variable" check could not fire: `refs` never collects a Var | the log check is removed; Ltac2 requires the arm, which now stops the search with an error, and build.sh's comment says why it cannot be reached | build.sh l.510-516, l.631 |

**Where version 11 departs from a finding's own fix, or from its brief.**
- **Strengthened, not a new field** (R10F-3; brief §2). The brief allowed a new
  DesignRequirements field. Version 11 strengthens `page_segments_stmt` with a second
  conjunct, the hole clause; the clause "no segment passes a PageStart strictly inside it"
  is not added, because SegEnd's second disjunct already stops every Post, Hole push and Ends
  at the first entry (`strict_split`, `hb_strict`). What version 10 lacked was a hole held
  open across the entry [R: part 1's check of AI0c.v's comment].
- **O_L includes the transcript** (R10F-1, R10F-2; brief §1). The brief's O_L listed the PDF
  bytes and the deferred writes. Version 11 adds the transcript layout prints (box
  warnings, tracing, ship_out's page markers) and what the output routine's run writes: a
  twin that kept them would be too small, since layout writes the log [I from R].
- **The output routine's run, as a class** (brief §1). Its assignments are the document's
  own TeX code and cannot be listed by name, so G contains them as a class. That is the
  route by which a twin may differ in a `\catcode` (§6) [I].
- **Named entries of G** (brief §1). `twin/gscan.py`'s scan misses four things, added by
  name: the output routine's run, e-TeX's mark classes (mem-resident), and init_math's
  display parameters, which init_math (not a layout routine) computes from line_break's last
  line [R].
- **D1 keeps every forced break** (brief §1): "any sequence of the legal breakpoints"
  would admit one that skips a forced penalty.
- **The belt covers more** (R10T-1). The fix asked for Record and Structure field lists.
  Version 11 also covers Class, Inductive, CoInductive and Variant, and refuses any second
  `:=` (a let parameter, a `where` notation, a mutual `with`); it fails closed.
- **The stdlib hash covers more** (R10T-2). The fix hashed the `.vo` files of the libraries
  the reached names come from. Version 11 also hashes what those libraries load, since the
  search does not follow their bodies [I], and the whitelist's `.v` sources. The `-where`
  value is checked, not only printed. The LIMIT row cannot differ in the hash line alone:
  the planted library copy lives at another path, so the two `-where` lines differ too.
- **R10T-3.** The fix offered removing the branch. Ltac2 refuses a non-exhaustive match
  [M: part 2], so the arm stays and throws.
- **R10F-4's alternative.** The fix offered a rewording or a rebuild; version 11 does both.
- **The pt0 candidate** (R10F-3; brief §2) is an illustration, tagged [I] where inferred,
  not a Coq theorem: pdfTeX's model is not built here.

**Other changes in version 11.**
- **AI0c.v.** The twin comment (l.400-509); §10b's paragraphs on the page builder (l.1385-1400),
  what closure buys (l.1544-1561) and what is trusted (l.1569-1600); `page_segments_stmt`'s second conjunct
  (l.1238-1240); `PageSplit` (l.1892); the header (l.47-58).
- **Proofs.v.** `reach_last`, `strict_split`, `hb_strict` (l.147-168), `main_trace` (l.477),
  `treatment_outside_if_page_split` (l.991), `kill_of_page_split` (l.1049).
- **The toys.** Toy.v's, Split.v's and Sentinels.v's design proofs prove
  `page_segments_stmt`'s second conjunct; each toy's header says its twin is its own
  instance. Sentinels.v gains §F's rebuilt part and §G.
- **Check.v and its manifests** [M: build log]. 210 bindings (199 in version 10), 44 of them
  eliminators; 272 definitional equations (265); 482 statements elaborated alone (464), 465
  Props and 17 Types; 316 pinned names in Check.defs (309); 210 heads in Check.heads. The new
  equations were generated by `~/.cache/lp-ai0c/v11/tools/gen11.py`.
- **build.sh.** The environment (l.36-61), the belt's declaration scan (l.180-214), stage
  4a's let and projection checks (l.562-586, l.608-676), stage 4b (l.693-737); `twin/gscan.py`
  and `twin/G.txt` in the source hash list.
- **twin/.** `gscan.py` and its output `G.txt` are new.

**Review 11** (of version 11, `ca2b9318`): three lenses [R: `~/.cache/lp-ai0c/v12/BRIEF.md`
l.10-34; `~/.cache/lp-ai0c/v11/wf_result.json`, keys `closure`, `fresh` and `trust`]:
- a closure lens, `~/.cache/lp-ai0c/review11/closure/`;
- a fresh lens, `~/.cache/lp-ai0c/review11/fresh/`;
- a trust lens, `~/.cache/lp-ai0c/review11/trust/`.

The closure lens judged version 11 "CLOSED", with no finding: all nine of review 10's
findings closed, each shown by its plants and reproducers, no closed finding regressed (its
plants are re-run in version 12's plant table as the `R11C_` rows, §7). The fresh lens judged
it "NOT READY": its proofs rest only on what they claim, but the meaning fails on constructed
pdfTeX documents (one HIGH, two MEDIUM). The trust lens judged it "READY" with one LOW finding
and listed what is trusted. The coordinator re-checked each finding against the code and the
logs and added R11X-1 [R: the verdict and severity fields; BRIEF l.10-34]. Paths in the table
are under `~/.cache/lp-ai0c/`; the `where` column gives version 12's lines (`b9a10b55`).

| finding | what it said | answer in version 12 | where |
|---|---|---|---|
| R11F-1 (HIGH) the KILL counts an error the protocol discards | PageSplit (version 11's AI0c.v l.1892) and BodySplit (l.1877) compared the FIRST pass's (rc, pdf, err), and `Res`'s `Ends`, `PassRes`'s `PEnded` and `kpass_exact_stmt` made a kernel state every pass's exact triple, while LoopRel and `retry` read only whether rc is 0, and the files, of every pass but the graded one, and with three passes never grade the first; review 11's constructed lo0 and lo1, which differ only in `\looseness=0` against `=1`, both stop pass 1 at `! no aux yet.`, with contexts `l.17 T` and `l.15 S`, and both end VCompiles with no cause, so every treatment was Outside on lo0 and the KILL fired on a document whose verdict and cause do not depend on layout [M: `review11/fresh/tex/e1/lo0/pass1.log`, `lo1/pass1.log`] | the kernel class states only what the protocol consumes: `Res` gets `EndsRc rc0 w` and `PassRes` `PEndedRc rc0 files` (the job halts, rc is 0 iff rc0, the files in γ; nothing said of rc's value, the PDF or the error); `retry` reads such a pass as LoopRel reads a pass it may retry, and is Outside with the new `WUngraded` only where it would grade it; `kpass_exact_stmt` asks the triple exact only where it is stated. The splits compare the GRADED outcome (`GradedIn`: the (verdict, cause) LoopRel reaches from the configuration's halt, the later passes pdfTeX's own from the files the run leaves), on any pass the protocol runs, in its role (`PassRole`, `LoopPass`, `RunsAs`). `main`, `main_trace`, `retry_sound`, `decider_exact`, the corollaries and the four split and KILL theorems are re-proved with no Obligation added (`EndsAs`, `cont_uniform`, `retry_uniform`, `kernel_loop`, `kernel_role`, `graded_functional`). Sentinels.v §H (a): on lo0's shape a treatment that ends the first pass with `EndsRc` decides d0, so no KILL, where version 11's class, stated as a weakening, gives the KILL; §H (b): a split shown only through the second pass's files, which the graded PageSplit counts and version 11's first-pass split misses. lo0/lo1 and pt0/pt1 re-run by the protocol's loop: lo0 has no split in the graded outcome on any pass, pt0 has one on its confirming pass [M: §6] | AI0c.v l.223 (LoopAfter), l.764-792 (Res), l.861-915 (Why, PassRes, retry), l.1002, l.1108 (SoundRes), l.1362 (kpass_exact_stmt), l.1898 (PassRole), l.2036-2059 (LoopPass, RunsAs, GradedIn), l.2071 (BodySplit), l.2088 (PageSplit), l.2169-2196 (six tests), l.2220 (loop_rel_agrees_stmt); Proofs.v l.393-512, l.622-661, l.762-911, l.1096-1125, l.1233-1353, l.1480; Split.v l.395; Sentinels.v l.870, l.2188-2959; Check.v l.194-223, l.1258-1325; mutants/mutants.sh l.27-30; here §1.7, §6 |
| R11F-2 (MEDIUM) twins at two input positions, and so no admissible pair anywhere | AI0c.v anchored a twin only by "the same pass start, at the same program point", and G held the input state and all of eqtb, so the 2nd and 3rd `\par` entries of review 11's ts3 (`x\par x\par\catcode64=11 x\par`) were twins whose `\catcode64` differ [M: `review11/fresh/tex/ts3.tex`, `ts3t.log`]; CatConflict.v proved that one reached twin pair with different `l_cat` refutes ObsAdmissible for every (Inv, same_obs), so PASS and KILL were false for every battery and document [M: `review11/fresh/coq/CatConflict.v`, primitives only]; NOTE's "over-approximation, harmless" and "twins of a boundary differ only in what layout has done BEFORE it", and Sentinels.v §G's header, assumed an alignment the definition did not state | `twin` is ALIGNED on the input, in its definition: c' has consumed the same input as c, (A1) the same files open, (A2) in each the same line and read position, (A3) the same `\openin` and `\read` positions, each with pdftex.web's variables; the input state is out of G's may-differ set (the 16 globals G.txt marks <A> and its two file variables; part 4 compares a file level's `name` as the string it numbers, §5). The bounds use `twinK := twin /\ Keeps`, `Keeps` the conjunction `adm_keeps` states, in Coq: all four bounds, and `adm_keeps` is `same_obs c c' -> Keeps`. Proved: `keeps_chain`, `keeps_admissible` (the bounds can always be met together), `cat_conflict_unsat`, `endline_conflict_unsat`; `inv_determined`, `eq_not_admissible`, `reached_not_admissible` and `kill_needs_twin` restated on `twinK`. Sentinels.v §I ports CatConflict.v (`cat_conflict11`, one reached configuration enough) and proves its premise unsatisfiable over `twinK` (`cat_conflict12_unsat`). The arguments that rested on the alignment cite the definition. G's eqtb part is stated once: the layout routines' runs' sites and the output routine's run as a class, not the document's own copies (§5) | AI0c.v l.471-492, l.495-531, l.1604-1624, l.1683-1686, l.1882-1893, l.1970-1983, l.2081-2083; Proofs.v l.1608-1740; Split.v l.341-356; Sentinels.v l.1661-1667, l.2960-3406; Check.v l.6030-6157; twin/G.txt l.8-15, l.536-554; here §1.7, §5, §6 |
| R11X-1 (MEDIUM, the coordinator's) NOTE called the `adm_keeps` conflict a question of measurement | NOTE §6 said of it "whether any document does this is unmeasured", but ObsAdmissible quantifies over EVERY document, so one constructed document refutes it everywhere: an output routine assigning a `\catcode` by page parity, or review 11's cq0/cq1 (`\ifdim\pagetotal>40pt \catcode64=11 \fi`); an input-aligned twin with eqtb free keeps the problem [R: BRIEF l.22-27] | NOTE §6 no longer calls it a measurement question, and the keeps clause above answers it in Coq. What it means: where layout changes a kept item, the configurations after the change have no twin the bounds use that differs in it, and the abstraction is forced at the last aligned point before the change. Sentinels.v §I builds cq0's shape: no admissible pair under version 11's bounds (`cq_no_admissible11`), and under version 12's no twin but itself after the output routine's assignment (`cq_no_twin_after`), a twin at the page builder entry before it (`cq_twin_before`), and the KILL from there (`cq_kill`). Constructed `cqo0`/`cqo1`, whose output routine sets `\catcode64` on one layout only, measure the route [M: `~/.cache/lp-ai0c/v12/p2/tex/`]. cq0's own `\catcode` change is the document's copy of a layout value, outside G (§5) | Sentinels.v l.3291-3406; here §6 (the keeps clause and its meaning), §5 (G's eqtb part) |
| R11F-3 (MEDIUM) the scan misses globals | gscan.py matched braces before blanking WEB control texts, so an index entry such as `@:TeX capacity exceeded number of strings}{...@>` opened a comment that never closed and blanked make_string's `str_start[str_ptr]:=pool_ptr` (pdftex.web l.1335) and fin_align's `unsave` (l.23889), 453 lines with `:=` in all; macro left sides (`font_id_text(k) := ...`, l.17422, which writes `hash`) were not parsed; review 11's fixed scan added 18 globals [M: `review11/fresh/gscan_fixed/G.names`, `tools/lvalue_check.py`]; NOTE's check measured precision, not recall | `twin/gscan.py` reads pdftex.web as TANGLE does (control texts and module names blanked first, TANGLE's comment rule, both string forms, dead debug code), expands `@d` macros at every use, parses left sides over nested brackets and tells locals from globals; a RECALL check fails the scan on a `:=` it blanks without cause or leaves unparsed, with a floor of 1000 lines; `twin/precision_check.py`, sharing no code with it, confirms every entry; `twin/pdftex.web.sha256` pins the input, and build.sh re-runs both and compares G.txt byte for byte where that file is found, else prints a LIMIT line, and always prints the change-file LIMIT. G is 453 of 568 globals (410 [L], 43 [I]), 16 of them input state, and 38 eqtb sites; the 47 globals added include all 18 of review 11's [M: `~/.cache/lp-ai0c/v12/gscan/gdiff.txt`]; font expansion's instances are under G, not (i) | twin/gscan.py, twin/G.txt l.1-24, twin/precision_check.py, twin/pdftex.web.sha256; build.sh l.156-189; AI0c.v l.495-531; here §5 (G: the method, the recall check, the count, font expansion), §7 |
| R11T-1 (LOW) code hidden from checkv.pl inside comments | checkv.pl's comment stripper did not track strings, so `(* "(*" *)`, then `Import AI0c.AI0c.` and `Definition hidden_extra : nat := 0.`, then `(* "*)" *)` in Check.v ended ALL OK: coqc compiled the Definition while checkv.pl, Stand.v and the manifests saw a comment [M: `review11/trust/pc1.diff`, `build-pc1.out`] | checkv.pl strips comments as Coq lexes them, a string inside a comment lexed as outside one (decl.pl's rule), and fails on an unclosed string; stage 4's audit compares the Check library's constants with the bindings checkv.pl parsed, both ways, naming a constant only one side has, with a guard on the count compared. pc1 is refused at Check.v's form with its culprit, and each later layer with the checks before it out of build.sh (rows V12_pc1, _L2, _L3, _L4) [M: §7]; the stripper sees what coqc sees on 1300 random files Coq accepts [M: `~/.cache/lp-ai0c/v12/p3/lex/RESULTS.txt`] | build.sh l.340-367, l.797-852; Check.v l.104-108; here §7 |

**Where version 12 departs from a finding's own fix, or from its brief.**
- **The splits on any pass, in its role** (R11F-1; brief §1, which kept them on the first
  pass). Where no pass writes a file, a first-pass twin is followed by passes that behave as
  the document's own, so it gets the document's graded outcome: with the first pass alone
  Split.v, Sentinels.v §C, §F and §G had no split and their KILLs could not be re-proved.
  The confirming pass is graded, and it has twins like every pass [I from R].
- **A third constructor, not an optional triple** (R11F-1; brief §1). `EndsRc` and `PEndedRc`
  sit beside `Ends` and `PEnded`, so every existing kernel, the loop table and the mutants
  stay valid, and no rc0 sits beside a stated rc that could disagree with it [I].
- **`Keeps` is a Coq definition, not a field of `Resumable`** (R11F-2; brief §2): it reads
  the Layout, which `Resumable` does not have [R]. The toys' Inv definitions stay written
  over the raw twin; there `twinK` is the twin, and `admissible_of_so` bridges the two.
- **`param_stack` and `param_ptr` are not input state** (brief §2; the scratch scan marked
  them). Token-list levels are not input: `Keeps` fixes their kind and token type, and
  their contents can come from G.
- **The recall check accepts a blanked `:=` that a second lexer also calls non-code**
  (R11F-3; brief §3 asked to fail on any). TANGLE drops those 20 itself; G.txt's header
  counts them and gscan.py's `recall.txt` lists them.
- **Choices the scan makes, for the owner to confirm** (§6): debug code is dead (web2c does
  not define TEXMF_DEBUG; splitup.c defines STAT and INITEX), which drops `panicking`,
  `debug_help` and `print_word`; `mem` is out of G's list, its 1168 writes being clause (i);
  file variables are listed apart; the allocator's and the termination macros' own bodies
  are not G (only `avail` and `dyn_used` drop out by this).
- **The scan reads pdftex.web alone** (R11F-3; brief §3): a LIMIT every build prints. On the
  program pdfTeX is built from, pdftex.web tied with the 23 change files `pdftex.am` and
  `synctex.am` list, gscan.py's recall check fails, 949 `:=` kept but unparsed [M:
  `~/.cache/lp-ai0c/v12/p3/tied/gscan.log`]. Three tex.ch names are taken by hand, cited.
- **Font expansion's instances are G** (brief §3 offered (i) or G): they are values scaled
  by a line's ratio, never freed (§5).
- **The reproducers are partly ported** (brief §5). J9t7 and Reloc compile; Kill69, Late69,
  R6MKeep9 and RelocKill stop at a statement about version 11's BodySplit, or at an
  argument over the plain twin, whose port would be a new proof; Adm69, R6MEq9, NoSplit7,
  R6MStuck9, review 8's Stand and Alone, and WeakReloc (whose flip FlipUnderPlant12 covers)
  are not ported. What those files showed is carried by Sentinels.v and the plant chains
  (§7).
- **Review 11 trust's v4.v** is refused by Coq before decl.pl runs (its notation is not
  reserved), and closure's weak tree W_OU is not a plant row: the D_OU_L6 tree serves.
- **The alignment's `name`** (part 4, §5): (A1) as part 2 wrote it compared a file level's
  `name` as a number, which G's strings shift; it compares the string now.

**Other changes in version 12.**
- **AI0c.v.** The header (l.8-20); §1's `LoopAfter`; §3's twin comment (l.471-531); §7's
  `Res` and its comment; §8's `Why`, `PassRes`, `retry` and the fold; §9's `SoundRes`; §10's
  `kpass_exact_stmt`; §10b's paragraphs on `same_obs`, closure and trust (l.1604-1732),
  `Keeps`, `twinK`, `PassRole`, the bounds over `twinK`, `LoopPass`, `RunsAs`, `GradedIn`,
  `BodySplit` and `PageSplit`; §11's six tests and `loop_rel_agrees_stmt`'s premise.
- **Proofs.v.** The header (l.1-25); the run lemmas over `EndsAs`; §Keeping (l.1608-1740).
- **The toys.** Split.v and Sentinels.v §C, §F and §G split on the confirming pass; Split.v,
  Toy.v and Sentinels.v state their bounds over `twinK`; Sentinels.v gains §H and §I; Toy.v's
  and Holes.v's headers say version 12 (comments only, line counts kept).
- **Check.v and its manifests** [M: build log]. 240 bindings (210 in version 11), 47 of them
  eliminators (44); 303 definitional equations (272); 543 statements elaborated alone (482),
  526 Props and 17 Types; 350 pinned names in Check.defs (316); 240 heads in Check.heads.
  The new and reprinted equations were generated by `~/.cache/lp-ai0c/v12/p1/gen/gen12.py`
  (with `spec12.txt`, and part 2's `spec_changed.txt` and `spec_new.txt`).
- **build.sh.** The G check (l.156-189), checkv.pl's lexer (l.340-367), the constants'
  comparison (l.797-852), the header (l.17-34).
- **twin/.** `gscan.py` rewritten and `G.txt` regenerated; `precision_check.py` and
  `pdftex.web.sha256` are new.
- **mutants/.** j2's pattern and RefuteM1-3's premise (l.27-30 of `mutants.sh`).

**Review 12** (of version 12, `b9a10b55`): four lenses [R: `~/.cache/lp-ai0c/v13/BRIEF.md`
l.1-9; `~/.cache/lp-ai0c/v12/wf_result.json`, keys `closure`, `killmeaning`, `twinmeaning` and
`trust`]:
- a closure lens, `~/.cache/lp-ai0c/review12/closure/`;
- a killmeaning lens, `~/.cache/lp-ai0c/review12/killmeaning/`;
- a twinmeaning lens, `~/.cache/lp-ai0c/review12/twinmeaning/`;
- a trust lens, `~/.cache/lp-ai0c/review12/trust/`.

The closure lens judged version 12 "CLOSED WITH ONE MEDIUM AND TWO LOWS, no wrong verdict": all
five of review 11's findings closed, no regression, 30 plant rows of reviews 6-11 as wanted
against version 12. The killmeaning lens judged it "NOT READY" (one HIGH, two LOW), the
twinmeaning lens "NOT READY" (two MEDIUM, four LOW, no wrong verdict from the committed build),
and the trust lens "NOT READY" (one MEDIUM, one LOW, no wrong verdict in the committed code) [R:
the verdict and severity fields]. The twinmeaning and trust lenses both numbered their findings
`R12T-`; here twinmeaning's are R12W-1..6 and trust's stay R12T-1..2 (brief, ID NOTE). R12C-1 and
R12W-1 are one gap found twice, so the table's 13 finding rows hold all 14 findings, and a last
row answers the trust lens's inventory item 8. Paths in the table are under `~/.cache/lp-ai0c/`; the `where`
column gives version 13's lines (`032e05d6`).

| finding | what it said | answer in version 13 | where |
|---|---|---|---|
| R12K-1 (HIGH) a KILL where the graded outcome does not depend on layout | version 12's class still made every loop pass state WHETHER its rc is 0 (`EndsRc rc0 w`, `PEndedRc`, `kpass_exact_stmt`'s second conjunct), while the confirming and the retry branch can reach the same (verdict, cause); review 12's Rc.v proved `ai0c_kill_stmt` on a toy where neither PageSplit nor BodySplit holds (`rc_summary`, primitives only), and its constructed rg0/rg1, which differ only in `\looseness`, show pass 1's rc AND .aux moving with layout while both end VCompiles with no cause [M: `review12/killmeaning/coq/Rc.v`, `tex/proto.out`] | the class is fixed, not the instance: a pass may end with a finite set of alternatives, each stating only what LoopRel consumes of the pass in its role, and the loop decides only where every alternative's continuation decides the same (verdict, cause); version 12's ends are the one-alternative cases; and the KILL holds its split as a conjunct, so it can never hold without one (§1.7). Rc.v is ported as Sentinels.v §H (c): no DecisionSplit, no KILL, a treatment with two alternatives decides d0 and PASS holds; under version 12's class and KILL, the KILL holds | AI0c.v `Alt` l.840, `Res`'s `EndsAlt` l.857, `AltHolds` l.1299, `SoundRes` l.1309, `Decision` l.957, `agree` l.1011, `over_alts` l.1038, `loop_dec` l.1066, `retry` l.1099, `kpass_exact_stmt` l.1594, `ai0c_kill_stmt` l.2643; Proofs.v `loop_dec_S` l.853, `over_alts_iff` l.887, `loop_one_alt` l.2197, `kill_of_decision_split` l.2923; Sentinels.v §H (c) l.3213-3600 (`rc_treatment` l.3518, `rc_pass` l.3538, `rc_no_kill` l.3546, `rc_kill12` l.3566, `rc_summary` l.3584) |
| R12K-2 (LOW) the splits count a cause-only difference | `_oracle.py`'s first_error_block is "A DIAGNOSTIC, NOT EVIDENCE" and the oracle grades (rc, PDF), yet GradedIn's (v, e) and the splits count a difference in e alone, and NOTE said "the protocol GRADES (rc, pdf, err)"; review 12's ce0/ce1 keep the verdict and move the cause's context line with the page break [M: `review12/killmeaning/tex/ce.out`] | both strengths are stated, `DecisionSplitV` (the verdicts differ) under `ai0c_kill_v_stmt` and `DecisionSplit` (verdict or cause) under `ai0c_kill_stmt`, each with its kill theorem; NOTE now says the protocol grades (rc, pdf), the cause reported beside it; the owner decides which strength a KILL may rest on, with the brief's recommendation (§6) | AI0c.v `DecisionSplit` l.2627, `DecisionSplitV` l.2634, `ai0c_kill_v_stmt` l.2652; Proofs.v `decision_split_of_v` l.2950, `kill_v_iff_decision_split` l.2957, `kill_v_killL` l.2970; NOTE §1.7, §6 |
| R12K-3 (LOW) no discrimination rows for the graded split | the table had rows for the kernel class and the keeps clause but none weakening GradedIn or RunsAs; review 12's plant_own (GradedIn's loop case the pass's own comparison) is refused by Proofs.v and then §G, §H (a), §H (b) [M: `review12/killmeaning/plant_own/plant_own.out`] | rows V13_graded_own (four layers: Proofs.v's `graded_functional`, §H (b)'s `fw_split`, §H (c)'s `rc_twins_grade_alike`, Check.v's `GradedIn_eq`) and V13_runsas_rloop0 (RunsAs narrowed to RLoop 0, five layers down to Check.v's `RunsAs_eq`), and §H (c)'s rows V13_class12_L2 and V13_split_true | §7's discrimination table; `~/.cache/lp-ai0c/v13/plants/rows13.zsh` |
| R12C-1 (MEDIUM, closure) = R12W-1 (MEDIUM, twinmeaning), one gap, two findings: abstraction forced only at page builder entries | ObsClosed binds only at fold states, and the only forced ones were the start, PageStart, the segment's end and HoleEnd; a paragraph broken inside a `\vbox` whose `\prevgraf` is copied (cp0/cp1), or which sets a kept `\catcode` through a display's alignment (ka0/ka1), before the next page builder entry, lets a kernel decide by exact layout; review 12's EscapeK.v proved such a PASS with the KILL refuted [M: `review12/closure/tex/cp0`, `cp1`, `ph0`, `ph1`; `review12/twinmeaning/coq/EscapeK.v`, `tex/ka0.tex`, `ka1.tex`] | the brief's option (a), and the class: `twin` relates only returns of one decision call, every decision return is a forced fold (SegEnd's `DecRet`) with no hole open (`dec_segments_stmt`), a treatment's body start precedes every decision return (`DecAfterBody`), and the bounds are under pdfTeX_L, so `pass_meaning` holds for every treatment; EscapeK.v's shape is Sentinels.v §J, where version 13's KILL holds and, under version 12's fold points, a PASS holds that `pass_meaning` refutes; the claims R12C-1 cited are corrected (AI0c.v §3 and §10b's comment, Sentinels.v §I's comment, NOTE) | AI0c.v `dret` l.492, `twin` l.603, `DecRet` l.684, `SegEnd` l.1286, `dec_segments_stmt` l.1576, `twinD` l.2211, `DecAfterBody` l.2535, `pass_meaning_stmt` l.2611; Proofs.v `dec_fold_state` l.2772, `lpath_reroot` l.2375, `pass_meaning` l.2884; Sentinels.v §J l.4035-4698 (`e_split` l.4248, `e_kill` l.4387, `e_pass_W` l.4621, `e_meaning_fails_W` l.4645), §K l.4699-4978 |
| R12C-2 (LOW) reproducers only partly ported | nine of version 11's reproducers that compiled failed at API changes, so the closures they carried were not re-shown; review 12's ports of Adm69 and Kill69 compiled [M: `review12/closure/r11repro/run-v12.txt`, `repro/ports/`] | the brief's second option, per file: every file of version 12's `repro/` and review 12's compiled as it is (21 of 113 compile), three ported (J9t7 with version 8's values 14 and 0, CatConflict13, CatConflictK13), review 12's PobProbe compiled against the BARE pob tree, and for every file not ported the finding its closure carried and the sentinel or plant row that carries it now | §7, "The reproducers under version 13"; `~/.cache/lp-ai0c/v13/repro/asis13.txt`, `ports13.txt`, `carriers13.txt` |
| R12C-3 (LOW) G.txt's input-state list against (A1) | G.txt said the alignment fixes all of cur_input and input_stack, AI0c.v's (A1) only their file levels | moot: version 13's `twin` has no alignment and G defines nothing; gscan.py's header says G is evidence and the `<A>` marks are version 12's alignment's; G.txt regenerated, its last "clause (i)" wording removed in this part | twin/gscan.py l.1-3, l.51-52, l.772-777, l.808-820; twin/G.txt l.1-24 |
| R12W-2 (MEDIUM) the copies axis stated two ways | AI0c.v's (i) was node-list contents only, while G.txt and NOTE put token-list contents in (i), so an `\edef` of `\the\pagetotal` was a twin by one reading and not by the other | moot: `twin` lists no state, and an `\edef` of a layout value after a return is the twin's own run, downstream of a forced fold; the copies axis is gone (§6) | AI0c.v `twin` l.493-603; NOTE §5, §6 |
| R12W-3 (LOW) C-side state outside G | `pdf_char_used` is written from C (`pdf_mark_char`, pdftex.h) from `pdf_print_char` (pdftex.web l.15708), not a WEB `:=`, and no LIMIT named the C library | G is evidence only; `pdf_print_char` is ship_out's, downstream of every decision return and outside the narrowed closure, so it is the twin's own run's; the LIMIT line names C-side state | build.sh l.211-218 |
| R12W-4 (LOW) font and string numbers shift | after twins expand fonts differently the next `\font` gets another number (l.13435, l.32378), and `name` is a string only for name > 19 | moot: no definition compares font or string numbers across outcomes (`Keeps` and `KeepsCall` keep none), and every later font and string number is each outcome's own run's; font_max, font_mem_size and the string pool are in the capacities clause, with AI-5's precedent applied (§6). Version 14, part 2a, corrects the reason (review 13, R13P-3): for D1 the new instances and their strings already exist AT the return, since post_line_break's hpack, and so font expansion, is inside D1's span; two D1 returns may differ in them | AI0c.v l.562-583 (version 13); version 14: dout's prose, AI0c.v §3 |
| R12W-5 (LOW) a tail-recursive loop's iterations are twins | macro_call pops exhausted levels before it pushes (l.9358-9359), so the iterations of review 12's loop0 have identical input stacks and differ only in node lists and G | moot: two iterations are two calls from two configurations, never two returns of one call | AI0c.v `twin` l.526-534 |
| R12W-6 (LOW) pdfTeX's own copies classified two ways | init_math's four display parameters were in G by name, `\pdfobj`'s numbers out | moot: both are downstream computation in the twin's own run, and G defines nothing | AI0c.v `twin` l.538-547 |
| R12T-1 (MEDIUM) an eliminator pin defeated | review 12's pob: `Obligations` made CoInductive (no generated `_ind`), a field added, `Obligations_ind` hand-written after a comment with the old type; ALL OK with Check.v, Check.heads and Check.defs byte for byte the same, and PobProbe proved the meaning change; pob2 evaded every sentinel [M: `review12/trust/pob.diff`, `build-pob.out`, `probe/`] | stage 4c: the inductives the eliminator bindings pin must be the 55 the statements reach, and each `_ind`'s type `Constr.equal` to the scheme Coq generates (Minimality for a Prop inductive, Induction otherwise); CoInductive, CoFixpoint and `cofix` refused in every file; the eliminator-name and Local belts run again on the comment-blanked text; pob and pob2 are plant rows, each refused with its culprit | build.sh l.254-258, l.268-319, l.864-914; §7 rows V13_pob..V13_pob2_L3 |
| R12T-2 (LOW) G's roots are self-consistency only | review 12's pg (fire_up moved into STOP, G.txt regenerated) passed recall, precision and the build; the precision check refuses wrong additions, not omissions | twin/G.roots, a committed manifest compared with G.txt's header in every copy, and precision_check.py's completeness check from it (its own call graph must reach exactly G.json's closure); pg is a plant row, refused at the manifest comparison; a LIMIT line for the co-located three; NOTE's precision-check sentence corrected | twin/G.roots; build.sh l.170-205, l.218-219; twin/precision_check.py l.227-314; §7 rows V13_pg.. |
| trust inventory item 8 (no finding id) a vacuous pin | checkv.pl accepted `X = (X)` | refused: an equation whose right side names its own pinned constant | build.sh l.473-478; §7 rows V13_vacuous.. |

**Where version 13 departs from a finding's own fix, or from its brief.**
- **The class, not the instance** (brief §0). R12K-1's fix offered `PEndedAny files`; version 13
  takes the brief's alternative-outcome class, of which an rc-unstated end is the case of two
  alternatives that agree. R12C-1's options were a forced boundary at each D1-D3 return or G
  closed under copies; version 13 takes the first, and changes `twin` itself so that no copy can
  come between a decision and a fold.
- **Old ends kept as constructors** (part 1): `Ends`, `EndsRc`, `PEnded`, `PEndedRc` stay
  beside `EndsAlt` and `PEndedAlt`, proved to be their one-alternative cases, so every kernel,
  toy and the loop table stay valid.
- **The loop compares causes** (part 1): `KReady` drops the cause, so the loop's decision
  carries it; otherwise a split in the cause alone would not make a treatment Outside.
- **DecisionSplit names no same_obs and no body start** (part 2a; brief §2's form "in Inv,
  related by same_obs" is a special case, and the pass is a pdfTeX_L pass, `LRunsAs`).
- **`dec_segments_stmt` is a DesignRequirement**, `dr_dec`, like `dr_page`; the property that
  every decision return is a fold state is the theorem `dec_fold_state` (part 2a).
- **ObsClosed binds toward twins from which some pdfTeX_L run halts** (`LHalts`; part 2a): at a
  jump of an alternative run the twin's own pdfTeX run may not halt.
- **D2's return is inside build_page** (part 2a): at the breakpoint test and the insertion
  choice, so the page-builder segment rule stands unchanged.
- **Version 12's statements kept under `*12` names** (part 2a), for §A, §B, §E and the records
  of a weakening.
- **The adm_obs_upper weakening flips no verdict** (part 2b; brief §2 asked that it still flip
  one): DecisionSplit names no observer equivalence, so a PASS member has no split under any pair;
  §F proves that instead (`wide_reloc_no_flip`), and §6 recommends keeping the bound as the
  statement of what `same_obs` may be.
- **The canonical pair** (part 2b): §G-§K use (LReached, the closure of `twinD`), since version
  12's toy-specific `same_obs` are not below `twinD`'s closure.
- **Part 2a's hist_ok sentence corrected** (part 2b): vert_break's infinite-shrink error halts
  the run under `-halt-on-error`, so that decision has no return: version 13's halting-span
  LIMIT, not a Keeps exclusion (version 14, part 2a: a DHalt outcome, §1.7).
- **Plants** (part 3): most discrimination weakenings keep the shape (a conjunct made True or
  False; structural versions in scratch chains); "legality widened to any relation" is
  `twinD`'s `twin` conjunct made True, since every theorem already holds for any Legality; the
  Scheme check compares types (`Constr.equal`), not bodies; completeness is equality with
  G.json both ways; and the vacuous-pin refusal refuses any self-reference on the right side.
- **This part** (brief §5): only comments changed in the build's files (each rewritten in as
  many lines), plus G.txt's one header line that still said "clause (i)", regenerated from
  gscan.py; dret's pdftex.web citations corrected (§1.7). belt0's output defect (it prints
  `file:line:` without the matched text) is left, so the plant evidence stays on part 3's
  build.sh (§7).

**Other changes in version 13.**
- **AI0c.v.** The header (l.8-41); §3's `DKind`, `Legality`, `dret` and `twin` (l.407-603);
  §4's `DecRet` and `AtBoundary`; §7's `Alt`, `alt_map`, `EndsAlt`; §8's `Why`'s
  `WAlternatives`, `PassRes`'s `PEndedAlt`, `Decision`, the equalities, `agree`, `alts_of`,
  `over_alts`, `one_alt`, `loop_dec`, `retry`, the fold's `res`; §9's `SegEnd`, `AltHolds`,
  `SoundRes`, `dec_segments_stmt` and `dr_dec`; §10's `kpass_exact_stmt`; §10b's `Keeps` (with
  `dret`), `twinD`, `LStep`, `LReach`, `LHalts` and version 12's statements renamed `*12`;
  §10c (new); §11's eight alternative tests and `StatesTriple`.
- **Proofs.v.** The header (l.1-37); the loop's decision over sets of alternatives; the forced
  folds; §"version 13: pdfTeX_L" with `pass_meaning` and the KILL route; part 2b's helpers.
- **The toys.** Toy.v and Split.v under version 13's statements at either legality; Sentinels.v
  §C, §D, §F-§I ported, §J and §K new, §A, §B, §E on version 12's; Holes.v's header.
- **Check.v and its manifests** [M: build log]. 388 bindings (240 in version 12), 55 of them
  eliminators (47); 378 definitional equations (303); 766 statements elaborated alone (543), 748
  Props and 18 Types; 433 pinned names in Check.defs (350); 388 heads in Check.heads. The
  generators are named in Check.v's header (l.100-108).
- **build.sh.** Stage 4c (l.864-914); the coinductive belt and belt0 (l.254-258, l.268-319);
  the vacuous-pin refusal (l.473-478); G.roots' comparison and the completeness check
  (l.170-205); the LIMIT lines (l.209-219); the header (l.1-46).
- **twin/.** `gscan.py`'s ROOTS narrowed to `line_break` and `vert_break`, its header saying G
  is evidence; `G.txt` regenerated (143 routines, 223 globals); `G.roots` new;
  `precision_check.py`'s completeness check.
- **mutants/.** j1-j8 on `loop_dec`'s exact-end branch, j8 on the confirming pass's Outside
  reason; RefuteM1-3 discharge `StatesTriple` (`mutants.sh` l.31-36).

**Review 13** (of version 13, `032e05d6`): four lenses [R: `~/.cache/lp-ai0c/v14/BRIEF.md`
l.1-10; `~/.cache/lp-ai0c/v13/wf_result.json`, keys `closure`, `killmeaning`, `passmeaning` and
`trust`]:
- a closure lens, `~/.cache/lp-ai0c/review13/closure/`;
- a killmeaning lens, `~/.cache/lp-ai0c/review13/killmeaning/`;
- a passmeaning lens, `~/.cache/lp-ai0c/review13/passmeaning/`;
- a trust lens, `~/.cache/lp-ai0c/review13/trust/`.

The closure lens judged version 13 "CLOSED WITH THREE LOWS. I found no wrong verdict and no HIGH
or MEDIUM finding": review 12's 14 findings closed or moot, and 41 earlier rows as wanted against
`032e05d6`. The killmeaning lens judged it "NOT READY" (one MEDIUM, one LOW, no wrong verdict),
the passmeaning lens "NOT READY" (one HIGH, two LOW), and the trust lens "NOT READY, with two LOW
findings. No wrong verdict" [R: the verdict and severity fields]. The brief re-ran the HIGH's and
the MEDIUM's evidence on a fresh build of `032e05d6` (vs1 rc 1 against vs0 rc 0, fn1 against fn0,
hy1 against hy0; HaltSpan.v, RG.v and RG2.v compile with primitives only) [R: BRIEF l.8-10,
`~/.cache/lp-ai0c/v13/verify/`]. The table's 10 rows hold all 10 findings, and two last rows
answer the trust lens's inventory items 3 and 13. Paths in the table are under
`~/.cache/lp-ai0c/`; the `where` column gives this commit's lines.

| finding | what it said | answer in version 14 | where |
|---|---|---|---|
| R13P-1 (HIGH) no alternative at a decision call whose current decision halts inside its span | version 13's `LStep` was R's step or a `twinD` jump, and `twinD` needs `dret`, so a jump could only REPLACE a return the run had already reached; where the current decision halts inside the span, no other legal decision of that call was in any pdfTeX_L run; review 13 reproduced it in D3 (vs1/vs1d against vs0/vs0b: `\vsplit` of a box with `\vskip0pt minus1fil` past the legal `\penalty0`, "Infinite glue shrinkage found in box being split", rc 1, against `\splitmaxdepth=0pt`, rc 0), D2 (fn1/fn0: the same error in build_page's insertion split) and D1 (hy1/hy0: "Missing character" under `\tracinglostchars=3` in line_break's second pass), and in Coq (HaltSpan.v: no DecisionSplit, every LPass outcome VFails 1, `pass_meaning_stmt` for every kernel giving KNotReady 1); PASS's stated meaning was false there, NOTE's weakened form too, and the KILL could not fire [M: `review13/passmeaning/tex/summary.txt`, `coq/HaltSpan.v`] | the brief's preferred fix, as a class: the jump starts at the decision CALL. The trusted field `dcall` marks the calls (D1 line_break's entry from end_graf and init_math; D2 the champion test's entry at each legal page breakpoint and one insertion's whole-or-split choice; D3 vsplit's call of vert_break; the spans do not nest), and `dout` REPLACES `twin`: a call's outcomes under a legal decision are its returns (`DRet`) and its halts inside the span (`DHalt`, any error, fatal error or overflow, change files included). Coq sees `doutD`; `twin` and `twinD` are definitions; pdfTeX_L jumps from a call to a `doutD` return and a run ends at a `DHalt` too (`LEnds`). The fold is forced at calls (`DecCall` in `SegEnd`, `dec_segments_stmt` over calls, `call_segments_stmt` as `dr_call`, `call_segend`), a treatment's case at every call covers every outcome (`CallsCovered`), `DecAfterBody` is at calls, Inv is closed under the jump, and `DecisionSplit` compares two outcomes of a reached call (`GradedOut`: a halt's graded outcome is the pass ending there). `pass_meaning` and `kill_of_decision_split` (both strengths, both legalities) are re-proved with no Obligation added, Print Assumptions primitives only. Sentinels.v §L (a) is HaltSpan.v's shape: pdfTeX's own decision halts, another returns and compiles, DecisionSplit and the KILL with a K0, no PASS; under version 13's pdfTeX_L, or with CallsCovered dropped, a kernel folding inside the span exactly to the halt decides it (`hl_pass13`, `hl_weak`); §L (c): a kernel folding across a call is unsound only through `DecCall`. HaltSpan.v is ported (HaltSpan14: the split, two protocol outcomes, `pass_meaning` false for every kernel that decides d) | AI0c.v `DOut` l.469, `dret` l.517-537, `dcall` l.538-575, `dout` l.576-725, `DecCall` l.812, `AtBoundary` l.816, `SegEnd` l.1560, `dec_segments_stmt` l.1889, `call_segments_stmt` l.1903, `dr_call` l.1913, `KeepsCall` l.2544, `doutD` l.2558, `OwnOut` l.2571, `COut` l.2579, `twin` l.2586, `twinD` l.2594, `LStep` l.2603, `LEnds` l.2609, `ObsAdmissible` l.2921, `DecAfterBody` l.2951, `CallsCovered` l.2978, `Treatment` l.2987, `pass_meaning_stmt` l.3056, `GradedOut` l.3066, `DecisionSplit` l.3084; Proofs.v `call_trace` l.940, `call_segend` l.3985, `call_case` l.4236, `lmain` l.4263, `pass_meaning` l.4515, `kill_of_decision_split` l.4552, l.4687-4727; Sentinels.v §L l.5041-6075 (`hl_split_a` l.5725, `hl_kill` l.5757, `hl_no_pass` l.5819, `hl_weak` l.5830, `hl_pass13` l.5864, `hl_cross_not_sound` l.5909); `v14/repro/ports/HaltSpan14.v`; §7 rows V14_lstep13.., V14_dhalt_.., V14_callscov_true.., V14_deccall_out.. |
| R13K-1 (MEDIUM) the alternative-outcome class works per segment | every alternative of `EndsAlt` must halt before the same segment end (`HaltsBefore endP`), `Post` needs every configuration to reach it, the fold keeps one abstract state and guards are uniform on γ; so on rg0/rg1's real shape (rg1's pass 1 halts at `! page total over 40pt before the aux.` after build_page has contributed the lines, rg0 ships `[1`, both protocols VCompiles with no cause) every treatment was Outside with no DecisionSplit (GRAY), and version 12's KILL form without its split conjunct held under version 13's own class; NOTE called the class "only what LoopRel consumes" and "fixed, not the instance" [M: `review13/killmeaning/tex/proto.out`; `coq/RG.v`, `RG2.v`, primitives only] | the class, by the finding's first route: a summary case may BRANCH (`Res`'s `Branches`: a nonempty list of `BPost` continuations and `BEnd` alternatives, sound where ONE branch describes the run, `BrHolds`), a hole's continuation may branch, and the fold carries a worklist of (frames, abstract state) items with one shared fuel and ends a pass with every leaf's alternatives (`pass_of_leaves`). `main`, the traces, `kpass_exact` and everything downstream are re-proved with no Obligation added; version 13's ends are the one-branch cases, and a kernel with no cached `Branches` folds as version 13's did (`fold_one_path`, `decide_one_path`). What the class still cannot express (guards uniform on γ, a hole spanning its level's life, fuel) is stated with whether each can leave a layout-independent document GRAY (§1.7). RG.v and RG2.v are Sentinels.v §H (d): a `Branches` case at the return decides d0 (PASS on [d0]), under version 13's class every treatment is Outside and the KILL without its split conjunct holds, and RG2.v gives the pass meaning sentinel. The claims R13K-1 cited are corrected (NOTE §1.7, §6; AI0c.v's header) | AI0c.v `Branch` l.1005, `Res` l.1019 (`Branches` l.1024), `pass_of_leaves` l.1244, `Item` l.1337, `br_caps_ok` l.1341, `br_items` l.1346, `br_leaves` l.1355, the class's limits l.1377-1401, `fold` l.1402, `res` l.1436, `BrHolds` l.1585, `BrCaps` l.1599, `SoundRes`'s case l.1634; Proofs.v `acc_incl` l.493, `br_items_in` l.534, `br_leaves_in` l.550, `main` l.566, `main_trace_at` l.736, `sound_one_branch` l.2598, `res_one_branch` l.2637, `fold_one_path` l.2732, `decide_one_path` l.2769; Sentinels.v §H (d) l.6294-6787 (`rg_no_split` l.6519, `rg_pass` l.6531, `rg_outside13` l.6543, `rg_kill_without_split13` l.6557, `rg2_pass` l.6741, `rg2_outside13` l.6753, `rg2_meaning` l.6771); §7 rows V14_class13.. |
| R13K-2 (LOW) the two KILL strengths not told apart; the GRAY consequence unstated | every KILL sentinel split in the verdict, so no toy had a cause-only split where `ai0c_kill_stmt` holds and `ai0c_kill_v_stmt` fails (ce0/ce1, review 12's pair, had no toy), no plant conflated the strengths, and NOTE §6 did not say that under a verdict-only ruling a cause-only document is GRAY | Sentinels.v §M, ce0/ce1's shape: a call whose two legal decisions fail alike (rc 1, no PDF) with different first errors; the cause-strength KILL holds, the verdict-only KILL fails under every pair, every treatment is Outside, and `cm_gray` states the GRAY sentence as a theorem; NOTE §6 records it with the recommendation; row V14_strengths (DecisionSplitV's `v <> v'` replaced by DecisionSplit's disjunction) is refused down to §M's `cm_no_split_v` and Check.v | Sentinels.v §M l.6076-6293 (`cm_no_split_v` l.6254, `cm_kill` l.6266, `cm_no_kill_v` l.6276, `cm_outside` l.6279, `cm_gray` l.6286); here §6; §7 rows V14_strengths.. |
| R13C-1 (LOW) no sentinel tests LTwinsHalt; no row for LTwinsHalt or DecAfterBody; NOTE and carriers13.txt overclaim | review 13's lt2 (LTwinsHalt over pdfTeX's own reached configurations) was refused only at Check.v's `LTwinsHalt_eq`; lt0 and lt1 only by proof shape; its dab (DecAfterBody made vacuous) was refused at Proofs.v, §K and Check.v but no row recorded it; carriers13.txt's R7StuckPass line and NOTE l.302-305 (version 13's) claimed a discrimination that did not exist [M: `review13/closure/plants/lt2.layers`, `dab.layers`] | §A ported: d0's first pass reaches by the jump a return whose run is Stuck; every kernel deciding d0 breaks LTwinsHalt, and every treatment is Outside through CallsCovered too; only lt2 WITH CallsCovered dropped admits the PASS (a deviation: lt2 alone does not, below). §K ported: a call before the body start; under `DecAfterBody13` a treatment decides d0 and `pass_meaning` fails for it. Rows V14_lt2, V14_lt0, V14_lt1, V14_dab and V14_dab_ret with their layers; carriers14.txt's R7StuckPass line corrected; NOTE's status corrected | Sentinels.v §A ported l.6788-7060 (`sa_twins_halt_fails` l.6941, `sa_outside` l.6949, `sa_no_pass` l.6958, `sa_weak` l.6969), `twins_halt_fails_gen` l.6058, `stuck_outside_gen` l.6020; §K ported l.7226-7472 (`kk14_not_after` l.7402, `k14_weak` l.7432, `k14_meaning_fails` l.7456); `v14/repro/carriers14.txt`; here §6; §7 rows V14_lt2.., V14_dab.. |
| R13C-2 (LOW) the halting-span LIMIT has no sentinel and no LIMIT line; the two-sentence statement and pass_meaning_stmt's comment claim any legal layout | the brief asked for a sentinel for every named LIMIT; NOTE §6 had none and said a toy could not state a decision without a return; no build LIMIT line named the class; NOTE l.13-16 and AI0c.v's pass_meaning_stmt comment (version 13's) said any legal layout | moot as a LIMIT: a halt inside a span is a `DHalt` outcome (R13P-1's row), so `pass_meaning` covers it and the two-sentence statement and `pass_meaning_stmt`'s comment are now true as written ("whether its span returns or halts"). Its sentinels are §L (a) and (b); the build's LIMIT line is now the capacities clause's (`dout: LIMIT`), the one class `dout` trusts out | AI0c.v `pass_meaning_stmt`'s comment l.3048-3055; Sentinels.v `hl_split_a` l.5725, `hl_split_b` l.5693; build.sh l.256-258; here the two-sentence statement, §6 |
| R13C-3 (LOW) §7's plant table gives rows their group's description | NOTE l.3748-3755 (version 13's) described all eight R12C_ rows by one list, and the V13_pg* rows likewise | `plants/planttable14.py` takes each row's own description: its plant script's header, the catchers a layer takes out, or the checks a BARE row takes out; §7's table is regenerated from the summary | `v14/plants/planttable14.py`, `table14.md`; §7 |
| R13P-2 (LOW) the halting-span LIMIT's two cases miss change-file errors | AI0c.v's history bullet and NOTE named only vert_break's error and font capacity, and called finite_shrink's common to every decision; char-warning-pdftex.ch (tied in by pdftex.am l.85) makes char_warning an error under `\tracinglostchars>2`, which G, reading pdftex.web alone, cannot see; hy1/hy0 halt inside D1's span or not by the decision [M: `review13/passmeaning/tex/summary.txt`] | `dout`'s DHalt prose states the class by its cause: any error, fatal error or overflow the span raises, change-file code included, citing char-warning-pdftex.ch's error (its l.38-39, l.55-57), tex.ch's halt-on-error branch (l.879-895) and 2048pt check (l.2461-2470), and finite_shrink's as a DHalt of every decision of the call; the change-file LIMIT line names `twin/errs_ch.txt`, the change files' sites by hand | AI0c.v `dout`'s prose l.613-631; KeepsCall's comment l.2500-2543; `twin/errs_ch.txt`; build.sh l.252-254 |
| R13P-3 (LOW) twin's "exactly" list leaves things out for D1 | post_line_break is inside D1's span, so its append_to_vlist sets prev_depth (pdftex.web l.21439) and its hpack makes font instances and strings; AI0c.v put both downstream of every return; NOTE's R12W-4 row rested on that; the capacity tests were cited one line off (l.17419-17420, l.17446-17447) | "differ in, including", not "exactly"; the list names prev_depth, the vertical list's tail, migrated adjust and pre-adjust material, prev_graf, the box warnings and font expansion's instances and strings, and says hpack and append_to_vlist inside post_line_break are in D1's span; the capacities cite the tests at l.17418-17419 and l.17445-17446 (AI0c.v, build.sh's LIMIT line, NOTE §1.7); R12W-4's row gives the corrected reason | AI0c.v `dout`'s prose l.659-670, capacities l.685-705; build.sh l.258; here §2's R12W-4 row, §1.7 |
| R13T-1 (LOW) two equations naming each other pin nothing | the vacuous-pin refusal caught only a right side naming its own constant; review 13's P1 moved `agrees_with`'s body into `agrees_with_def` with KNotReady's case True, `agrees_with_eq` naming `agrees_with_def` and `agrees_with_def_eq` naming `agrees_with`; ALL OK, PASS clause (2) changed (P1Probe proved it against the planted tree) [M: `review13/trust/p1.diff`, `build-p1.out`, `probe/P1Probe.v`] | the finding's options 2 and 3, together: checkv.pl builds the pin graph ("the statement of pin X names pin Y": an equation's right side, an eliminator binding's statement) and refuses any CYCLE, naming its members, and the shell has Coq classify every ALIAS (a right side that is one name applied to the fun's own variables only), refusing any whose name is a constant; the build prints the graph's counts. P1 is refused at the cycle check (V14_P1), with that check out at the alias check (V14_P1_L2), and with both out it ends ALL OK (V14_P1_L3), where review 13's P1Probe compiles against the planted tree and not against the control's [M: `v14/p3/p1probe/run.out`]; NOTE §5's Checked item says what stage 3 refuses | build.sh l.553-583 (the graph and its cycles), l.640-641 (the G and A lines), l.695-724 (the classification and refusal); here §5 "Checked"; §7 rows V14_P1.., V14_cycle_fun.., V14_alias_honest.. |
| R13T-2 (LOW) a cost-parameter-only change makes line_break's own span raise an error; the analysis of the spans' errors is incomplete | t0/t1 differ only in `\pretolerance`: t0 rc 0 with a PDF, t1 rc 1 at `! Missing character` (char-warning-pdftex.ch), so t0's line_break call has a legal decision with no return, which neither KILL nor `pass_meaning` covered; AI0c.v and NOTE named two errors in the spans; review 13 listed the closure's error callers by precision_check.py's own call graph and asked for that list mechanically [M: `review13/trust/tex/t0.tex`, `t1.tex`, `t1.log`; `tools/pc/pcx.py`] | the halt is an outcome (R13P-1's row), so t0/t1's shape is Sentinels.v §L (b): pdfTeX's own decision returns and compiles, another halts in the span; version 14 gives the KILL, and under version 13's pdfTeX_L a kernel deciding d0 READY makes version 13's PASS hold although a legal layout fails (`hl_pass13`). `twin/errs.txt`, mechanical: every routine of the spans' closures calling error, pdf_error, succumb, overflow, fatal_error, confusion or char_warning, with the lines of each call (28 layout, 8 input side), compared with G.roots in every copy and byte for byte where pdftex.web is found; `twin/errs_ch.txt` by hand; `KeepsCall` re-checked against the 23 change files pdftex.am ties in. The tier condition the finding suggested (`\tracinglostchars<=2` as an admission check) is not needed: such a halt is an outcome the meaning covers [I] | Sentinels.v `hl_split_b` l.5693, `hl_pass13` l.5864; `twin/errs.txt`, `twin/errs_ch.txt`; twin/precision_check.py l.325-374; build.sh l.210-240, l.254; AI0c.v KeepsCall's comment l.2500-2543 |
| trust inventory item 3 (no finding id) the grading must fix lg | `pass_excludes_kill` holds within one legality, so a PASS at LegalChosen and a KILL at LegalAll can both hold on one document; NOTE §5's "One grading" named only `same_obs` | the "One grading" paragraph names `lg` beside `same_obs` | here §5 "One grading"; §1.7 "What the KILL measures" |
| trust inventory item 13 (no finding id) option flags cross a Require-only boundary | `Global Set`, `Global Unset`, `#[global]` and `Export Set` in a library reach Check.v, Stand.v, Reach.v and Scheme.v; the belts refused Unset only | stage 1 refuses any Global command and requires the option commands on the comment-blanked text to be exactly `options.allow` (the three in use); rows V14_opt_* end as wanted. One measurement contradicts the lens's reading [R] of it: `Global Set Asymmetric Patterns.` in Sentinels.v does reach Check.v, whose compile then fails at stage 0 (`fold_eq`) [M: rows V14_opt_asym, V14_opt_attr] | build.sh l.359-379; `options.allow`; §7 rows V14_opt_.. |

**Where version 14 departs from a finding's own fix, or from its brief.**
- **One leaf keeps its own result** (part 1; brief §1 said a pass ends `PEndedAlt` with every
  leaf's alternative): with exactly one leaf the pass ends with that leaf's own result
  (`PEnded`, `PEndedRc` or `PEndedAlt`), so every version 13 kernel's result is version 13's term
  for term (`fold_one_path`); with several leaves it is `PEndedAlt` of all their ends.
- **Nonempty by construction, new items first** (part 1): `Branches b bs` makes the list
  nonempty structurally, and a branching case's items go first in the worklist (depth first),
  so the one-path fuel accounting is version 13's.
- **`adm_inv_lower` changed** (part 2a; brief §2 said ObsAdmissible unchanged): it closes Inv
  under the `doutD` jump from a reached call, not under `twinD` from a reached return; a call
  whose own decision halts has no reached return for the other outcomes to be twins of, so
  `lreached_admissible` would fail otherwise [I].
- **No `dout_own` field** (part 2a; the brief offered it): R already gives pdfTeX's own outcome
  (`OwnOut`), which `DecisionSplit` compares; the prose says pdfTeX's own decision is in `dout`.
- **`DesignRequirements13`** (part 2a): version 13's six-field record, for the version 12 and 13
  records; Sentinels.v §G's kernels, whose segment from a page builder entry that is also a call
  ends at the page builder's return, would fail `dr_call`.
- **`kill_never_under_eqL` is not restated** (part 2a): false under version 14 (a split between
  a return and a halt involves no twin pair; `hl_kill_under_eq`); `kill_needs_twinD` becomes
  `kill_needs_two_outcomes`, and `eq_not_admissibleL` asks both configurations reached.
- **`CallsCovered` carries an `Inv c` premise** (part 2a): at every call the fold can reach.
- **A toy family with distinct calls and returns** (part 2b; brief §4 asked to port every toy):
  version 13's toys make a call its own return, which no version 14 treatment can cover
  (`k0_not_covered14`), so the new sentinels use one family (§L's `CToys`); §D, §E, §G, §H
  (a)-(c), §I and §J stay records (§6).
- **lt2 alone does not bring back §A's PASS** (part 2b; brief §4 said "under lt2 PASS holds"):
  CallsCovered puts the Stuck return in a continuing branch's γ and `main` forces its run to
  halt, so the PASS holds only with lt2 and CallsCovered dropped (`sa_weak`); §6.
- **§A's Stuck return is on the first pass** (part 2b): the passes where LTwinsHalt alone would
  matter are passes the loop never folds, and those cannot refute a PASS for every kernel.
- **§K's toy reuses §L's**, the other decision halting rather than returning (part 2b): with a
  returning twin, γ's ObsClosed would already catch the weakening.
- **No bindings for `fold13`, `res13` and part 1's other new definitions** (part 1): they are
  pinned by their equations, the lemmas citing them bound.
- **The cycle message** (part 3) joins a cycle's members with " -> ", which reads as an ordered
  path but is not one; left, so that the tree stays the plant candidate's.
- **The alias rule is wider, and honest aliases are refused too** (part 3; R13T-1's option 2 said
  "in order"): a head applied to the fun's variables in any order or number is an alias, a
  constructor or an inductive may be one, a definition that really is an alias must be pinned by
  its unfolded body (row V14_alias_honest), and eliminator bindings' statements are edges of the
  cycle graph too.
- **Global is never whitelistable** (part 3), and the belt rows use `Printing Width`, since a
  flag like Asymmetric Patterns fails closed at stage 0 before the belt can run.
- **This part** (brief §5): only comments changed in the build's files: AI0c.v's (dcall's D2
  callee list, corrected: x_over_n and the diagnostics too; §10b's version comment; a lemma name
  in DecAfterBody's comment, `lpath_reroot`; the header's version 13 paragraph's `LReach13`) and
  Check.v's header (a version 14 paragraph), each block rewritten in as many lines; NOTE's line
  citations refreshed by origin commit.

**Other changes in version 14.**
- **AI0c.v.** The header (l.8-43); §3's `DOut`, `dret`'s prose, `dcall` and `dout` (l.469,
  l.517-725); §4's `DecCall` and `AtBoundary`; §7's `Branch` and `Branches`; §8's `Item`, the
  worklist fold and `pass_of_leaves`; §9's `BrHolds`, `BrCaps`, `SoundRes`'s `Branches` case,
  `SegEnd`'s `DecCall`, `dec_segments_stmt` over calls, `call_segments_stmt` and `dr_call`,
  `DesignRequirements13`; §10b's `Keeps` (with `dcall`), `KeepsCall`, `doutD`, `OwnOut`, `COut`,
  `twin`, `twinD`, `LStep`, `LEnds`; §10c (version 14's statements); §10d (version 13's as
  records).
- **Proofs.v.** The header; the worklist fold's proofs (`main` and the traces, `kpass_exact_gen`)
  and the one-branch cases; the block "version 14: decision calls" (l.3814 on); version 13's
  pdfTeX_L block renamed `*13`.
- **The toys.** Toy.v and Holes.v ported (no decision call); Split.v's version 14 block;
  Sentinels.v §L, §M, §H (d), §A and §K ported, §B, §C, §F under version 14, the version 13
  sections as records.
- **Check.v and its manifests** [M: build log]: 691 bindings (388 in version 13), 61 of them eliminators (55); 489 definitional equations (378); 1180 statements elaborated alone (766), 1161 Props and 19 Types; 550 pinned names in Check.defs (433); 691 heads in Check.heads; the pin graph 550 pins, 1698 edges, no cycle, 11 aliases. The new and reprinted
  bindings were generated by `~/.cache/lp-ai0c/v14/p1/gen/`, `p2a/gen/` and `p2b/gen/` (version
  13's gen12.py), named in Check.v's header.
- **build.sh.** The pin graph's cycle and alias refusals (l.553-583, l.640-641, l.695-724); the
  option belt (l.359-379); twin/errs.txt's comparisons (l.210-240); the LIMIT lines (l.254-258);
  the source list and file comments (l.1-59, l.112-121).
- **twin/.** `precision_check.py`'s error sites (l.325-374), `errs.txt` and `errs_ch.txt` new.
- **options.allow** new (the option belt's whitelist).
- **mutants/.** Unchanged; j1-j8 are refused with version 13's wrong-row counts.

**Review 14** (of version 14, `341c8617`): four lenses [R: `~/.cache/lp-ai0c/v15/BRIEF.md`
l.1-10; `~/.cache/lp-ai0c/v14/wf_result.json`, keys `closure`, `killmeaning`, `passmeaning` and
`trust`]:
- a closure lens, `~/.cache/lp-ai0c/review14/closure/`;
- a killmeaning lens, `~/.cache/lp-ai0c/review14/killmeaning/`;
- a passmeaning lens, `~/.cache/lp-ai0c/review14/passmeaning/`;
- a trust lens, `~/.cache/lp-ai0c/review14/trust/`.

The closure lens judged version 14 "READY from the closure lens: two LOW findings, no HIGH and no
MEDIUM": review 13's findings closed (R13C-2 moot), brief §4 partly met (R14C-1, R14C-2), its own
fresh-archive build `ALL OK EXCEPT` the two provenance items with version 14's counts, and the 122
reproducers as `asis14.txt` gives them. The killmeaning lens found "No HIGH finding" and "The Coq
side holds": two MEDIUM findings in `dout`'s trusted prose (R14K-1, R14K-2) and five LOW (R14K-3 to
R14K-7). The passmeaning lens judged it "NOT READY" (two MEDIUM, R14P-1 and R14P-2, both in the
trusted prose, and two LOW), and the trust lens "NOT READY, on one LOW finding only (R14T-1)", with
a second LOW (R14T-2) and no wrong verdict [R: the verdict and severity fields]. That is 15
findings: 4 MEDIUM and 11 LOW, no HIGH. Every MEDIUM is in `dout`'s prose, which no build check
sees, and no lens found a fault in the Coq [R]. R14P-1, R14P-2, R14K-1, R14K-2, R14P-3 and R14P-4
are sides of one class, the span's run under a decision defined OPERATIONALLY (brief §0) [I]. The
brief re-checked R14P-1 under local pdftex (ovneg1: one-line natural width 91.94446pt in a 100pt
`\hsize`, `[prevgraf=2]`, rc 0, the one-line layout never tried), the pointer assignments behind
R14P-2 and R14K-2, the two LegalChosen texts behind R14K-1 and R14P-3, and R14T-1's `-Q $H2 PS`
[R: BRIEF l.12-27, `~/.cache/lp-ai0c/v14/verify/`]. The table's 15 rows hold all 15 findings;
the table after it holds review 15's design checks of version 15's part 1, all twelve confirmed and
fixed in part 2. Paths in the tables are under `~/.cache/lp-ai0c/`; the `where` column gives this
commit's lines.

| finding | what it said | answer in version 15 | where |
|---|---|---|---|
| R14P-1 (MEDIUM) LegalAll's free-test run misses D1-list layouts | try_break deactivates r at an overfull candidate on every path (pdftex.web l.25223, l.25283-25289), a test version 14's LegalAll did not free, so no line from r ending after an overfull candidate was ever recorded, though such a line fits where negative-width material follows; review 14's ovneg1 (`\hsize=100pt`, `\hbox to 110pt{}\ \kern-30pt\hbox{}\ x`, the cost parameters pushed toward fewer lines) gives `[prevgraf=2]`, rc 0, and its one-line layout, which `\ifnum\prevgraf=1` would fail, is never tried; so version 14's [I] "as sets of layouts, yes" was false [M: `review14/passmeaning/tex/ovneg1.tex`] | `dout` BY DECISION (brief §1, the finding's first route), for every call kind: a decision is DATA (D1: δ = (π, h, B)), and its run is pdfTeX's own span code with the document's own values, each choosing test DICTATED by δ; l.25223 is TRUE iff cur_p is the successor in B of r's break, so r stays active past an overfull candidate that is not its successor and a forced break, always in B, still deactivates; LegalAll's outcomes are the D1-D3 layouts with their halts BY CONSTRUCTION, but for one exception, a dictated run R's arithmetic leaves Stuck ((b)); version 14's two [I] arguments are removed. ovneg1's one-line layout is the dictated run of (P2, h, (final)), rc 1: a LegalAll split [M: `v15/design/cases.md`, `ovneg1_d1.tex`; `v15/p3/repro/cases15.md`]; §6 records the shape with ov3-ov5 | AI0c.v `dout`'s prose l.599-1029: (a) l.616-692, (b) l.693-763 (l.25223 at l.703-706; the one exception l.753-763), (d) l.821-822; `twin/tests.txt` l.7; here §1.7 "dout by decision", §6 "A split only an unchosen layout gives" |
| R14P-2 (MEDIUM) LegalAll's freed tests admit outcomes that are no legal decision | vert_break's best_place is a local (l.27597) assigned only inside the freed least-cost test (l.27667-27668), so the freed too-full test taken TRUE first returns it unset to vsplit (l.27742) and to build_page's insertion split (l.28371); best_page_break is assigned only inside the freed champion test (l.28264-28265), so a fire at a fresh page's first breakpoint follows an earlier page's freed node (fire_up, l.28443, l.28462); D1's best_bet likewise | the same definition: every pointer a dictated run follows is SET ON THE CALL before it is read (D1: each element of B recorded from its predecessor, l.25307-25309, and the final and looseness selections dictated to B's final node, l.25730, l.25746, l.25751; D2: a fire LEGAL only where δ records p or least_page_cost<awful_bad at the call, a champion recorded on the current page; D3 and D2 (b): best_place set at q before vert_break returns it), and D1's active list holds one node and is never empty before the final break; review 15's R15A-1 and R15CH-1 then made the D2 legality a predicate on c and forced the fire at a too-full page (next table) | AI0c.v `dout` (a) D2 l.651-676, D3 l.677-681; (b) l.697-727 (test by test), l.728-752 (every dictated run well defined, its layout δ); `twin/tests.txt` l.5-16, l.21-22, l.24-26 |
| R14K-1 (MEDIUM) LegalChosen's parameters' own effects become outcomes; not a subset of LegalAll | version 14's LegalChosen ran the span with the parameters it reads set to SOME values, "restored at the return" (AI0c.v l.633-637 then), while Legality's comment and NOTE said only the decision varies; inside D1's span the parameters do more than choose: post_line_break packs at cur_width from `\hsize`/`\parshape` (l.26028-26043), e-TeX's `\lastlinefit` rewrites the last line's `\parfillskip` (l.40162-40167), check_shrinkage of `\leftskip` raises l.24481's error [M: review 14's w0-w3, lfa-lfd, ls0/ls1] | the finding's first route, as a definition: LegalChosen takes the dictated runs, with the DOCUMENT'S OWN values, of the decisions in ChosenDec(c), the legal decisions pdfTeX's own code ARRIVES AT from c with the owner's listed parameters set to some values P'; that hypothetical run only names δ (its errors recovered as nonstopmode recovers them, touching nothing else), so LegalChosen is a subset of LegalAll BY CONSTRUCTION; DEVIATION: ChosenDec is intersected with the legal decisions, since `\hyphenpenalty` and `\exhyphenpenalty` (and, after review 15, page_goal and `\emergencystretch`) can make pdfTeX's code decide a δ the document's own values make illegal; `\hsize'` chooses breaks packed at the document's `\hsize`, `\lastlinefit'` changes the choice only, `\leftskip'` raises no error the document does not [M: `v15/design/cases.md`: w0/w1, lfa/lfb, ls0/ls1, no spurious LegalChosen outcome]; Legality's comment names this one definition; Coq: `ChosenSub`, the subset as a premise, and the monotonicity it gives | AI0c.v Legality's comment l.468-486, `dout` (e) l.823-869, §10e `ChosenSub` l.3550-3562; Proofs.v §Mono l.4736-5047; here §1.7 "dout by decision" and "The monotonicity the subset gives", §6 Axis 1 |
| R14K-2 (MEDIUM) LegalAll's per-test freedom admits D2 and D3 decisions with no chosen break | under LegalAll "every test that chooses ... may take either outcome": at a page's first legal breakpoint pdfTeX always records a champion (least_page_cost reset to awful_bad, l.28010, and c<=awful_bad), so "not a champion" there and then "fire" runs fire_up with the previous page's freed best_page_break (assigned only at l.28265 and l.28455), walking off the page list (l.28443, l.28462); vert_break's best_place likewise; so every page-building document was GRAY at LegalAll (through `stuck_outside_gen` and `twins_halt_fails_gen`), or split from garbage | as R14P-2: the finding's "constrain LegalAll's tests" and "define LegalAll by the layouts" together, since a decision is data with its legality and the tests are dictated by it; a D2 fire is legal only with a champion recorded on the current page, expressed after review 15 as least_page_cost<awful_bad or rec, a property of c, and FORCED at a forced penalty or a too-full page; vert_break records q; no outcome follows a stale or unset best_bet, best_page_break or best_place | AI0c.v `dout` (a) l.651-676, (b) l.721-752; `twin/tests.txt` l.21-22, l.25-26; here §6 "A too-full page" |
| R14P-3 (LOW) LegalChosen with dimension parameters is not inside LegalAll | "restored at the return" does not undo what the span packed: post_line_break packs every line to cur_width (l.25124-25144, l.26030-26043) and the champion test records best_size:=page_goal (l.28265), which fire_up packs box 255 to (l.28520); so with `\hsize`, `\parshape` or `\vsize` among the parameters a LegalChosen return has widths or a page height no LegalAll decision gives | answered with R14K-1: a parameter value in P' only names the decision, and the dictated run packs with the document's own `\hsize`, `\parshape` and page_goal, so LegalChosen is inside LegalAll for EVERY parameter list; §6's list says which effects are no outcome (the widths `\hsize` packs, the `\parfillskip` `\lastlinefit` sets, `\leftskip`'s error, the extent `\splitmaxdepth` gives vert_break's scan) | AI0c.v `dout` (e) l.823-869; here §6 Axis 1, the LegalChosen bullet |
| R14P-4 (LOW) the freed-test citations name a declaration and leave out the final selection | AI0c.v and NOTE cited l.24786 (best_place's declaration) as a test and l.25742 (a module header) for the looseness selection, and left out the fewest-demerits selection (l.25729-25731) that "the final choice may take any recorded chain" needs | every test is cited at ITS OWN line, and mechanically: `twin/tests.txt`, one line per choosing test ("D<k> l.<n> <the exact text of pdftex.web line n> \| <what δ dictates>"; 20 dictated, 5 `own:` with why), whose header (pdftex.web's sha256 and the counts), form and key sequence build.sh checks in every copy and whose texts it compares with pdftex.web byte for byte where pdftex.web is found; the selection tests l.25730, l.25746, l.25751 are dictated; the D4 list cites the tests (l.24809, l.24831, l.25307, l.25730, ...) and names version 14's two wrong citations; DEVIATION: the hyphenation guard is cited at l.25544, the `if` line itself, not the brief's l.25545, and l.25457 is dictated too; every pdftex.web line the prose and tests.txt cite was printed and checked [M: `v15/design/web/cited_lines.txt`; this part's `v15/p5/web/ctx_now.txt`, 224 citations, 323 occurrences, none wrong] | `twin/tests.txt` l.1-26; build.sh l.246-306 and l.322-327 (tests.pl, its key check l.261-262 since review 15's R15A-5); AI0c.v `dout` (D4) l.682-692, (b) l.697-727, (h) l.975-982; §7 rows V15_tests_* |
| R14K-3 (LOW) "a DecisionSplit is exactly two pdfTeX_L protocol runs with different outcomes" overclaims | the converse fails where a hybrid run's own continuation never halts: pass 1's alternative leaves files from which pdfTeX's own pass 2 is Stuck or diverges, while an alternative halt at pass 2's call ends it; the protocol then has two outcomes and no call two graded outcomes: GRAY, not KILL [I] | "exactly" dropped; DecisionSplit's comment says the converse of `split_runs` holds only where every hybrid run halts, as LTwinsHalt asks, and records the rest as GRAY | AI0c.v DecisionSplit's comment l.3398-3412; here §1.7 "KILL(d), stated" |
| R14K-4 (LOW) some weakenings have no sentinel whose statement fails; §L (a)'s header pairs jumps-only-from-returns with `hl_pass13` | `hl_pass13` is stated over version 13's whole statement set, so the plant V14_lstep13 ended at helpers and Check.v; and (a) DecisionSplit's LReach made Reach, (b) COut := doutD (a dout without pdfTeX's own outcome) and (c) vacuous halt coverage (OutHolds' halt case True) falsified no sentinel | §L (a)'s header: `hl_pass13` is a version 13 RECORD and LStep13 alone has no semantic sentinel there; (b): §N (c), a `dout` lacking pdfTeX's own outcome with a split between pdfTeX's own return and `dout`'s, false under COut := doutD (`oo_dout_lacks_own`, `oo_split`); (c): §N (d), Khv meets every Treatment conjunct but CallsCovered and decides READY a document a legal halt fails, false under vacuous halt coverage (`hv_vacuous`; that CallsCovered then holds for Khv is [I]); (a): NO sentinel, since it needs a split call reached only after an earlier alternative decision in the same pass, two calls in one pass, which the call family has not; listed in §6 with the other gaps; measured in part 3 (V15_cout_doutD at `oo_split`, V15_halt_vacuous at `hv_vacuous`, V15_split_reach by proof shape only) | Sentinels.v §L (a)'s header l.5077-5085; §N (c) l.7855-7907 (`oo_dout_lacks_own` l.7865, `oo_split` l.7877); §N (d) l.7908-8054 (`hv_vacuous` l.8023); here §6 "Not shown by a sentinel"; §7's discrimination table |
| R14K-5 (LOW) a layout-dependent capacity halt (push_node's hlist_stack, 512) is an outcome while the capacities clause trusts out only AI-5's four | max_hlist_stack=512 (l.3796), push_node's pdf_error (l.24574) is a DHalt site, but the clause named only main memory, font_max, font_mem_size and the pool; review 14's hz0 (a 300-deep nested `\hbox`, mid-line) compiles and hz1 (a break right after the box) fails "pdfTeX error (push_node): stack overflow" [M: `review14/killmeaning/tex/run_hz*`] | the finding's second route: only AI-5's capacities are trusted out (read_font_info's room check, l.13215-13216, joined them after review 15's R15CH-5), and every OTHER capacity halt is an ordinary outcome, counted as layout: push_node's hlist_stack, the one fixed-size stack the spans reach on the protocol's path, and pdf_mem (l.15326-15327); trie_size and the input stack are off that path; hz0/hz1 is such a split [M: `v15/design/cases.md`]; build.sh's capacities comment and LIMIT line say so | AI0c.v `dout` (g) l.934-974 (the other capacities l.958-966); build.sh l.340-344; here §5 "Trusted: capacities", §6 |
| R14K-6 (LOW) the class-limits list at the fold leaves out non-halting outcomes | §A ported is a layout-independent document (every pdfTeX_L protocol run VCompiles, `sa_lprotocol`) that is GRAY (`sa_outside`, `sa_no_pass`, `sa_no_split`), through one doutD return whose own run is Stuck; the list said only fuel can make such a document GRAY | the bullet: any reached call with an outcome whose own continuation does not halt (Stuck or diverging) makes every treatment Outside while the protocol's halting runs may agree: GRAY; after version 15's `dout` no outcome follows a stale or unset pointer, and what can still cause it is named there (a Stuck run inside a span is no outcome at all, (b)'s exception) | AI0c.v the class limits l.1682-1722 (the bullet l.1707-1722); Sentinels.v `sa_outside` l.6973, `sa_lprotocol` l.7050 |
| R14K-7 (LOW) NOTE's two-sentence KILL leaves out the ObsAdmissible conjunct | `ai0c_kill_stmt` also requires ObsAdmissible for the graded (Inv, `same_obs`), and `kill_of_decision_split` needs its Inv fields through `pass_meaning` | the KILL sentence names it, in the finding's words ("under an admissible (Inv, `same_obs`), the K0 meeting the Obligations and DesignRequirements"), and says the last conjunct is a theorem of the admissibility and the split; both sentences checked against the statements (`pass_meaning_stmt`, `ai0c_pass_stmt`, `ai0c_kill_stmt`, `pass_meaning`, `kill_of_decision_split`) [R] | here the two-sentence statement; AI0c.v `ai0c_kill_stmt` l.3429, `ai0c_kill_v_stmt` l.3438; Proofs.v `kill_of_decision_split` l.4559 |
| R14C-1 (LOW) brief §4 only partly met: version 13/12 records stay, four discrimination rows reach no semantic sentinel | §D, §E, §G, §H (a)-(c), §I and §J stay records, §G not ported; jumps only from returns, doutD without KeepsCall, the legality widened and `dr_call`/`dr_dec` made True reach no semantic sentinel; its jumpret plant (the jump also requiring dret R c <> None) was refused only at lemmas, `ct_cr_lreach` and Check.v [M: `review14/closure/plants/jumpret.layers`] | `rg2_meaning` writes its jumps out (LStep's disjunct, not `jump_lreach`), so jumps only from returns and review 14's jumpret are refused there (measured in part 3: V14_lstep13*, V15_jumpret*); §N (b): Lkc, whose returns differ from their call in KeepsCall's l_cat, gives doutD's kept items a semantic sentinel (`kc_no_doutD`, measured as the catch, with `kc_no_split` and `kc_split_without_keeps` resting on it), which also catches the legality widened (V14_legal_any_L3); §G recorded, not ported: with `dr_page`'s second conjunct made True, Proofs.v compiles once six version 12 theorems are peeled, `pass_meaning` and `kill_of_decision_split` among the rest [M: `v15/coq/plants/G_drpage2/peel.txt`]; STILL NONE, each with its reason (§6): DecisionSplit's LReach made Reach, ChosenSub made True, `dr_page` back to one conjunct, `dr_call` and `dr_dec` made True | Sentinels.v `rg2_meaning` l.6793; §N (b) l.7774-7854 (`kc_no_doutD` l.7792, `kc_no_split` l.7816, `kc_split_without_keeps` l.7828); here §6 "Not shown by a sentinel"; §7's discrimination table |
| R14C-2 (LOW) R12K-1's one-segment EndsAlt shape has no version 14 sentinel in the build | carriers14.txt said "A GAP" and Sentinels.v's header called §H (c) superseded by §H (d), but every version 14 kernel on the call family uses a Branches case; review 14's RcPort14.v rebuilt review 12's Rc.v shape and proved, under version 14, no split, no KILL, a treatment with no Branches case and PASS on [d0] [M: `review14/closure/repro/RcPort14.v`, `RcPort14.out`] | ported as Sentinels.v §H (c), ported: its kernel Krc14 and `rc14_no_split`, `rc14_no_kill`, `krc14_treatment`, `krc14_no_branches`, `rc14_pass`, each bound in Check.v with its pins and a Check.heads line; the header's "superseded" corrected; carriers14.txt lives in version 14's scratch, which this version does not edit, so the corrected copy is `v15/p3/repro/carriers15.txt`; Krc14 also catches the version 12 class (V13_class12*, V12_class11* at `krc14_obligations`) | Sentinels.v §H (c) ported l.7498-7739 (`krc14_no_branches` l.7557, `krc14_obligations` l.7564, `krc14_treatment` l.7656, `rc14_no_split` l.7705, `rc14_no_kill` l.7714, `rc14_pass` l.7727); Sentinels.v's header l.4-6, l.56; `v15/p3/repro/carriers15.txt` |
| R14T-1 (LOW) stage 4a treats every PS.* name as pinned, but h2.sha256 pins three files | build.sh accepted any PS.* out-name and mapped all of h2/coq with `-Q $H2 PS`, while stage 0's git check cannot see untracked or ignored files; review 14's PL1 (`h2/coq/Ext.v` and its `.vo`, `agrees_with` routed through `PS.Ext.always`, Check.v's equation to match, a proof-only change in Toy.v) ended ALL OK with PASS clause (2) changed [M: `review14/trust/pl1/`] | the finding's (b) and (a), both: stage 0 copies Syntax.v, Values.v and Interp.v into a fresh directory under $tmpd, hashes the COPIES against h2.sha256, compiles them there and checks the directory holds nothing else, and every `-Q ... PS` of every coqc and coqchk call, at every stage and in every generated file, names it (mutants.sh takes it as its argument); stage 4a accepts a PS name only in PS.Syntax, PS.Values or PS.Interp (the longest PS library Print Libraries lists that prefixes the name: a DEVIATION from a name-prefix test, which would accept PS.Interp.Ext), and prints them; PL1 in an archive and in a `git clone --shared` (Ext.v untracked, Ext.vo ignored) refused by (b), by (a) with (b) out, ALL OK only with both out, where review 14's PL1Probe.v proves the meaning change [M: rows V15_PL1_*, `v15/p3/repro/coq/pl1probe.txt`]; build.sh's stage 4a comment, Check.v's header and NOTE reworded | build.sh l.104-113 (comment), l.112 (`PSD`), l.137-141 (the copies hashed), l.173-180 (compiled there, nothing else), l.1008-1031 (stage 4a by library); mutants/mutants.sh l.37-49; Check.v's header l.55, l.83; here §7 "What `build.sh` checks", rows V15_PL1_* |
| R14T-2 (LOW) where pdftex.web is not found, errs.txt's body is unchecked but the last line names only G.txt | the byte-for-byte comparison of twin/errs.txt runs only where pdftex.web is found, and the else branch named only "twin/G.txt's provenance" | the else branch names "twin/G.txt's, twin/errs.txt's and twin/tests.txt's provenance" (tests.txt's texts too, §1 (h)); row V15_errs_site_noweb (an archive copy, no pdftex.web, one errs.txt site line edited) ends ALL OK EXCEPT with that item [M: `v15/plants/summary.txt`] | build.sh l.322-327; §7 rows V15_errs_site* |

**Review 15's design checks** (of version 15's part 1, `46351277`; two checkers, R15A-1..5 and
R15CH-1..7) [R: `~/.cache/lp-ai0c/v15/coq/dcheck_dispositions.md`, each finding's verification and
fix; the checkers' reproducers re-run under local pdftex, `~/.cache/lp-ai0c/v15/coq/dcheck/tex/results.txt`
[M]]. All twelve are CONFIRMED and fixed in part 2 (`d08eaff8`); three pairs are one fault seen
twice (R15A-3 with R15CH-3's site, R15A-4 with R15CH-7's P3 item, R15A-2 with R15CH-6), and R15A-1
and R15CH-1 share one fix. The `where` column gives this commit's lines.

| finding | what it said | answer | where |
|---|---|---|---|
| R15A-1 (MEDIUM) D2's fire legality was not a property of c | least_page_cost is set only at freeze_page_specs (l.28010) and at a record (l.28266), so with part 1's ruling (c=awful_bad forcing no fire under LegalAll) a record at c=awful_bad left it at awful_bad without a fire, and "a champion on the current page" read through best_page_break let a fire break at a node the output routine had put back from the previous page [M: stale2.tex, `out1` packs `\ht255=80.0pt`] | the fire is FORCED at c=awful_bad under both legalities and LEGAL only where δ records p or least_page_cost<awful_bad at the call, a predicate on c (DEVIATION from the checker's primary suggestion, which kept part 1's ruling: NOTE §6's recorded alternative); what is given up: a page broken after its first too-full breakpoint at the document's own page_goal | AI0c.v `dout` (a) D2 l.651-673; `twin/tests.txt` l.22; here §6 "A too-full page" |
| R15CH-1 (MEDIUM) unbounded LegalAll pages overflow int32 | with fire never forced at a too-full page, a pdfTeX_L run declining every fire sums every contribution up to the next forced penalty in build_page's unchecked int32 sums (l.28220, l.28251), Stuck in R (h2/coq Values.v l.337-346): long documents GRAY at LegalAll [M: f4_sum.tex, 2700 lines `\ht0=32392.30554pt`, 2800 `\ht2=-31943.69446pt`] | R15A-1's fix: a LegalAll page ends at the first legal breakpoint past its too-full point, as pdfTeX's own does | as R15A-1 |
| R15A-2 (MEDIUM) the search's expanded font instances persist | try_break's "Calculate variations of marginal kerns" (l.25192-25198, l.20632-20642) loads expanded font instances for candidate lines pdfTeX never chooses (do_subst_font, expand_font, get_expand_font, load_expand_font), which the dictated run of its own decision does not, so later font numbers differ [M: fz_own rc 0 `pdffontname=57`, fz_sim rc 1 `pdffontname=55`] | the checker's first option: (c) lists the evaluation's font-expansion sites as ON δ; (f) says pdfTeX's own outcome is its decision's dictated outcome only up to font and string NUMBERS; a split on one layout for a document that reads such a number is NOT EXCLUDED: a LIMIT, printed by every build (DEVIATION: a stated LIMIT, not an exclusion) | AI0c.v `dout` (c) l.780-793, (f) l.884-896, "what two returns differ in" l.991-992; build.sh l.345-348; here §6 "Font and string numbers" |
| R15CH-6 (LOW) the same, its strings | as R15A-2 | as R15A-2 | as R15A-2 |
| R15A-3 (LOW) check_expand_pars on post-break fonts | post-break characters reach check_expand_pars only in break_width at node creation (l.24994, l.25004, from l.24825 in l.24809's TRUE branch), so its error depends on δ [M: pb_own_nobrk rc 0, pb_forced rc 1] | (c) classes check_expand_pars on a post-break text ON δ, and (f)'s resolution covers node creation | AI0c.v `dout` (c) l.794-803; (f) l.897-933 |
| R15CH-3 (MEDIUM) the same site, and (f)'s claim | as R15A-3; and pdfTeX's own halt at such a site was no outcome of the resolution as part 1 stated it [M: f2_own rc 0, f2_tol rc 1, f2_forced rc 1] | (f)'s resolution widened from line evaluations to every error a search raises before it decides, node creation included | AI0c.v `dout` (c) l.794-803; (f) l.897-933 |
| R15CH-4 (LOW) pdfTeX's own halt in a pass its decision skips | f1's own run halts in P1 at finite_shrink's error, while its recovering run decides (P2, true, B) whose dictated run skips P1 (l.25447 dictated FALSE) [M: f1_own rc 1, f1_trace, f1_p2 rc 1 "Missing character"] | (f)'s resolution covers every error a hypothetical search raises before its decision, recovered from or not, so with P' = c's own values pdfTeX's own halt is a LegalChosen outcome and (f)'s claim holds at both legalities (DEVIATION: neither of the checker's options; prepending pdfTeX's own P1 to every P2 and P3 run is not well defined for h = true, whose B names hyphenation discretionaries P1's list lacks, l.25457, l.25544) | AI0c.v `dout` (f) l.897-933 |
| R15CH-2 (MEDIUM) demerits summed past 2^31-1 in a dictated run | l.25307 dictated TRUE at every element of B with d:=d+total_demerits(r) unchecked (l.25305), so a legal B of 22 or more very bad lines summed past 2^31-1, Stuck in R, where pdfTeX's own search never sums past awful_bad [M: f3_dem] | the checker's fix: l.25284 dictated TRUE wherever reached (at r's successor in B), so artificial_demerits makes d:=0 at every record (l.25300) and l.25288 is never reached; "wrap" dropped; (b)'s ONE EXCEPTION added: a dictated run Stuck in R has no outcome, after the fix a line past 2^31 sp of width [I] | AI0c.v `dout` (b) l.707-716, l.753-763; `twin/tests.txt` l.9-10; build.sh l.261 (tests_d=20) |
| R15A-4 (LOW) P3 where `\emergencystretch`<=0 | final_pass:=(emergency_stretch<=0) (l.25453, l.25480), so pdfTeX's code reaches P3 only where it is positive; at 0 P3 is P2 again, below 0 its background[2] (l.25484) gives a last line no pass computes | P3 is legal only where `\emergencystretch`>0; (e) lists `\emergencystretch` among the parameters whose P' decisions the intersection removes | AI0c.v `dout` (a) l.618-630, (e) l.858-860 |
| R15CH-7 (LOW) wording | glue breakpoints are guarded by auto_breaking (l.25599), as kern_break is (l.25530); `\hyphenpenalty` and `\exhyphenpenalty` act in both directions; P3 (R15A-4); check_expand_pars is called in try_break only from break_width | each corrected: (a)'s breakpoint list with auto_breaking, (e) (1) both directions, (a)'s π, (c)'s check_expand_pars bullet | AI0c.v `dout` (a) l.636-650, (e) l.852-857, (c) l.794 |
| R15A-5 (LOW) the tests.txt check passed swaps, substitutions and tag changes | build.sh checked tests.txt's header and counts only, so an own/dictated swap, a test replaced by another pdftex.web line with its exact text, or a D tag changed passed even where pdftex.web is found [M: the checker's P3-P5 with build.sh's own tests.pl] | build.sh pins the SEQUENCE of the lines' keys (`D<k>:<n>:dict` or `:own`) as tests_keys, compared in every copy; the plants: a wrong line number, an own/dictated swap, a substituted line, a D tag and two lines swapped refused in every copy, a wrong text where pdftex.web is found, a dictation's prose edited passing, as the LIMIT line says [M: `v15/coq/plants_tests/results.txt`; part 3's rows V15_tests_*] | build.sh l.246-262 (comment, tests_n, tests_d, tests_keys), l.290 (the key check), l.339 (the tests LIMIT line); AI0c.v `dout` (h) l.975-982 |
| R15CH-5 (LOW) read_font_info's room check | load_expand_font reads a font expanded without autoexpand as a TFM (l.17541), whose room check (l.13215-13216) errs at l.13236 | (g) trusts that check out with AI-5's other capacities, its per-instance bound the TFM's lf words; pdf_mem reworded (a base font's arrays at its first instance, l.17469-17474) | AI0c.v `dout` (g) l.934-974; build.sh l.344 |

**Where version 15 departs from a finding's own fix, or from its brief.**
- **The hyphenation guard** (part 1; brief §1 (a) said l.25545): cited at l.25544, the `if` line,
  R14P-4's rule (l.25545 is the module's use); l.25457, the guard that initializes hyphenation, is
  dictated too.
- **ChosenDec is intersected with the legal decisions** (part 1; brief §1 (e) premised that
  pdfTeX's code under any P' decides legal δ only): `\hyphenpenalty` and `\exhyphenpenalty` can
  make it break at a discretionary the document's own values forbid, and (part 2) skip one they
  force; a larger page_goal can decline a fire the document's page forces; a positive
  `\emergencystretch` can decide P3 where it is illegal. The intersection keeps the subset by
  construction.
- **(f)'s resolution** (part 1, the brief's recommendation made exact; widened in part 2, R15CH-3,
  R15CH-4): every error pdfTeX's own search raises BEFORE it decides (at a glue, a word, a line's
  evaluation, a node's creation; recovered from or not) adds, at both legalities, the decision for
  that point wherever its dictated run with c's own values halts there with that error. Part 1's
  "the layouts containing that line" was slightly narrower than "every decision whose dictated run
  evaluates that line".
- **vs0 has no LegalChosen halt under `\splitmaxdepth`** (part 1; version 14 counted one): every
  value of it decides the same split point, and its effect on the scan is no outcome [M:
  `v15/design/cases.md`].
- **A too-full page FORCES the fire** (part 2, reversing part 1's ruling; R15A-1, R15CH-1): the
  checker's primary suggestion kept part 1's ruling with a "no layout is lost" argument; version 15
  takes NOTE §6's recorded alternative, which makes the fire's legality a predicate on c and also
  ends LegalAll pages where pdfTeX's do.
- **The font-number LIMIT** (part 2; R15A-2): stated and printed, not excluded.
- **Monotonicity where it fails, by theorems** (part 2; brief §1 (i) said "with a toy if cheap"):
  ObsAdmissible's `adm_inv_upper` and `adm_obs_upper` do not carry from LegalAll to LegalChosen,
  and `adm_both_reach` and `adm_both_twin` prove what a pair admissible at both legalities forces;
  `pass_meaning_mono`'s existence conjunct needs the treatment's Obligations
  (`pass_meaning_mono_runs` gives the other two without them).
- **R14K-4 (a) has no sentinel** (part 2): it needs two calls in one pass; listed in §6. R14K-4
  (c)'s "CallsCovered then holds for Khv" is [I].
- **§G is recorded, not ported** (part 2; brief §2 allowed either): `dr_page`'s second conjunct
  measured unused by the meaning theorems.
- **carriers15.txt** (part 2, R14C-2): version 14's scratch is not edited; the corrected carrier
  file is version 15's.
- **Stage 4a by library, not by name prefix** (part 3; R14T-1 (a)): a name-prefix test would accept
  a subdirectory library such as PS.Interp.Ext [I].
- **Check.v's header reworded too** (part 3): it made the same "h2/coq, which h2.sha256 pins" claim
  (l.55, l.83).
- **The plant candidate** (part 3; brief §4): the plants ran on `f021708e`, whose build inputs equal
  this commit's with comments blanked (Check.v's in part 3; this part's four comment changes,
  below) [M: `v15/p3/cmpstrip.txt`, `v15/p5/cmp/cmpstrip15.txt`]; local refs
  `refs/lp-ai0c/v15p3-cand`, `v15p3-final-cand` and `v15p5-cand` keep the candidates, never pushed.
- **The kept-items sentinel** (part 3): the measured catch is `kc_no_doutD`; `kc_no_split`, which
  part 2 named, rests on it.
- **strengths_L4** (part 3): review 14's killmeaning row is version 14's V14_strengths_L4 with the
  same plant, kept once (refused at `cm_no_split_v`).
- **The pdftex.web re-pin** (part 3): tests.txt's header pins pdftex.web's sha256, so version 14's
  re-pin plant is refused (row V15_web_repinned_tests); V12_web_repinned stays a LIMIT row by
  re-pinning that header too.
- **This part** (brief §5): comments only in the build's files, each in as many lines: the headers of
  Holes.v, Toy.v and Split.v say version 15 (each unchanged in version 15 but for that), and
  Legality's comment names dout's items (a)-(h), not (a)-(g). The review-13 table and its two
  paragraphs now give version 14's lines, as every earlier review's table gives its version's. §7's
  version 14 per-row plant table is replaced by its file (every row is ported in version 15's
  table, below it). The same_obs measurement was re-run on version 15's tree (§6).

**Other changes in version 15.**
- **AI0c.v.** The header (l.8-27); Legality's comment (l.468-486); §3's `dout` prose, ONE definition
  by decision with items (a)-(h) and what two returns differ in (l.599-1029); the class limits at
  the fold (R14K-6, l.1707-1722); DecisionSplit's comment (R14K-3, l.3398-3412); §10e, `ChosenSub`
  (l.3550-3562). No statement of version 14 changed.
- **Proofs.v.** The header; §Mono, the monotonicity under ChosenSub (l.4736-5047: `doutD_mono` to
  `lrunsas_mono`, `pass_meaning_mono_runs`, `pass_meaning_mono`, `obs_closed_mono_sub`,
  `obs_closed_mono`, `calls_covered_mono`, `treatment_mono_sub`, `treatment_mono`,
  `ltwins_halt_mono`, `adm_mono`, `adm_both_reach`, `adm_both_twin`, `decision_split_mono`,
  `decision_split_v_mono`, `kill_mono`, `kill_v_mono`, `pass_stmt_mono`,
  `pass_excludes_kill_chosen`). No proof of version 14 changed.
- **Sentinels.v.** The header; §L (a)'s header (l.5077-5085); `rg2_meaning`'s proof, its jumps written out
  (l.6793), the one version 14 proof that changed; §H (c) ported (l.7498-7739); §N (l.7740-8054: `ct_chosen_sub`, Lkc and `kc_no_doutD`,
  `kc_no_split`, `kc_split_without_keeps`, `oo_dout_lacks_own`, `oo_split`, Khv and `hv_vacuous`).
- **Check.v and its manifests** [M: `~/.cache/lp-ai0c/v15/build-worktree-35e57b63.out`]: 752
  bindings (691 in version 14), 61 of them eliminators (61); 507 definitional equations (489); 1259
  statements elaborated alone (1180), 1240 Props and 19 Types; 568 pinned names in Check.defs
  (550); 752 heads in Check.heads, 61 new (31 of Proofs.v, 30 of Sentinels.v) and none dropped; 18
  new pins (ChosenSub and 17 of Sentinels.v's new toys); the pin graph 568 pins, 1772 edges, no
  cycle, 14 aliases. Generated by `~/.cache/lp-ai0c/v15/coq/gen/`; the header's version 15
  paragraph (l.109-112) and its PS wording (l.55, l.83).
- **build.sh.** twin/tests.txt's checks (l.246-306) and LIMIT line (l.339); PS as the fresh
  directory (l.104-113, l.137-180) and every `-Q ... PS` naming it; stage 4a's PS libraries
  (l.1008-1031); the no-pdftex.web exception (l.322-327); the capacities comment and the
  font-number LIMIT line (l.340-348); the source list (l.129-132).
- **twin/tests.txt** new (25 tests, 20 dictated, 5 own).
- **mutants/mutants.sh.** PS is the directory build.sh passes (l.37-49); j1-j8 are refused with
  version 13's wrong-row counts.
- **Holes.v, Toy.v, Split.v.** The header only (this part).

## 3. Map: each definition to its section of AI-scoping.md

| `AI0c.v` (§) | definitions | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 ∃ fuel and fuel monotonicity |
| §1 | `Doc`, `World`, `pass_io`, `Pass`, `Verdict`, `LoopRel`, `LoopAfter` (version 12), `Protocol`, `protocol_functional_stmt` | §2.3 protocol; §2.4 passes |
| §1 | `OracleOut`, `FsSem`, `Installation`, `Installed`, `FaithfulEngine`, `FaithfulCause`, `OracleAgreesAt`, `CauseAgreesAt` | §2.1 world premise; ADR-014 §4.2; ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1; §3.1; §3.5 |
| §3 | `DKind`, `Legality` (version 13), `DOut` (version 14), `LevelEvent`, `Resumable` (`step*`, `dispatch`, `lev`, `scan` with its tokenized flag, `pb`, `dret` (version 13), `dcall` and `dout` (version 14, `dout` replacing version 13's `twin`)), `Reach`, `Until`, `NthAfter`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7; §4.3 I_heap (the decisions' outcomes) |
| §4 | `Bnd`, `BndTok`, `DecRet` (version 13), `DecCall` (version 14), `AtBoundary`, `PageStart`, `PageEnd`, `HoleEnd`, `HeightStep` | §2.1 boundaries; §2.4, §3.3 |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2); §2.2 (three uses; Copy) |
| §6 | `obsloc`, `obs_agree`, `Key` | §4.1 (M3) |
| §7 | `Delta`, `Alt`, `alt_map` (version 13), `Branch`, `br_ends` (version 14), `Res` (`EndsRc` since version 12, `EndsAlt` since version 13, `Branches` since version 14), `res_branches` (version 14), `Seg`, `Summary`, `K_cases`, `CutRes` | §2.2; §8 K = 64 |
| §8 | `Kernel`, `Why` (`WUngraded`, version 12; `WAlternatives`, version 13), `PassRes` (`PEndedRc`, version 12; `PEndedAlt`, version 13), `Decision`, `agree`, `alts_of`, `over_alts`, `one_alt`, `loop_dec` (version 13), `retry`, `protocol_loop`, `lookup`, `select`, `Item`, `br_caps_ok`, `br_items`, `br_leaves`, `pass_of_leaves` (version 14), `fold`/`res` (over a worklist since version 14), `kpass`, `decide`, `decide_doc` | §2.3; §2.4 |
| §9 | `env_holds`, `ArgScanned`, `TokScan`, `TokScansHold`, `NoTokScan`, `SegEnd` (`DecRet` since version 13, `DecCall` since version 14), `PushOf`, `AltHolds` (version 13), `BrHolds`, `BrCaps` (version 14), `SoundRes`, `SoundEntry`, the 14 `Obligations`, `dec_segments_stmt` (version 13; over calls since version 14), `call_segments_stmt` (version 14), the 7 `DesignRequirements` (`dr_call` since version 14) and version 13's 6 as `DesignRequirements13` | §2.1-§2.4; §3.3; §4.1, §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt`, the three pdflatex corollaries and their `*_at` forms, `ai0c_no_contradiction_stmt` | §2.3; §8.2 AI-0c PASS (2) |
| §10b | `begin_document`, `begin_cs`, `env_document`, `is_prefix`, `locate`, `has_pair`, `is_blank`, `seps_then_document`, `other_begin`, `first_line`, `pct_amp_line`, `body_pos`, `disp_shape`, `Keeps` (with `dret` since version 13, `dcall` since version 14), `twinK`, `KeepsCall`, `doutD`, `OwnOut`, `COut`, `twin` and `twinD` (definitions since version 14), `LStep` (from calls since version 14), `LEnds` (version 14), `LReach`, `LHalts`, and version 13's `twin13`, `twinD13`, `LStep13`, `LReach13`, `LHalts13`, `PassRole`, `BodyStart`, `NotLate`, `Pinned`, `KPass`, `ReachesBody`, `Reached`, `Halts`, `RunEnds`, `LoopPass`, `RunsAs`, `GradedIn` (version 12); version 12's statements as `ObsAdmissible12`, `ObsClosed12`, `TwinsHalt`, `Treatment12`, `ai0c_pass12_stmt`, `BodySplit`, `PageSplit`, `BodySplitV`, `PageSplitV`, `ai0c_kill12_stmt`, `ai0c_kill12_v_stmt` | §8.2 AI-0c PASS (2), (3) and KILL; §2.4 (i) the body start; §3.1 observers; §4.3 I_heap |
| §10c (version 14) | `LReached`, `ObsAdmissible` (Inv closed under the jump), `ObsClosed`, `DecAfterBody` (at calls), `OutHolds`, `CallsCovered`, `Treatment`, `LTwinsHalt`, `ai0c_pass_stmt`, `LPass` (ending at `LEnds`), `LProtocol`, `LLoopPass`, `LRunsAs`, `graded_as`, `pass_meaning_stmt`, `GradedOut`, `DecisionSplit`, `DecisionSplitV` (over call outcomes), `ai0c_kill_stmt`, `ai0c_kill_v_stmt` | §8.2 AI-0c PASS (2), (3) and KILL, as meanings; §4.3 I_heap under pdfTeX_L |
| §10d (version 13, records) | `LReached13`, `ObsAdmissible13`, `ObsClosed13`, `DecAfterBody13`, `Treatment13`, `LTwinsHalt13`, `ai0c_pass13_stmt`, `LPass13`, `LProtocol13`, `LLoopPass13`, `LRunsAs13`, `pass_meaning13_stmt`, `DecisionSplit13`, `DecisionSplitV13`, `ai0c_kill13_stmt`, `ai0c_kill13_v_stmt` | the same, version 13's form, for the version 13 records |
| §11 | 24 functional (six since version 12, eight since version 13) and 9 relational named tests; `rel_of`, `StatesTriple`, `loop_rel_agrees_stmt`; 28 tests of `body_pos` and one of its literal's bytes; `LoopTable.v`'s 340 rows | §2.4 witness h1; run_to_fixpoint's branches; §2.4 (i) |
## 4. What the report leaves undefined, contradictory or wrong

- **F1. No `step*` and no `run s`.** **Done:** `Resumable` and `HaltsBefore`.
- **F2. `decide` loses the PDF clause.** The grade is `rc == 0 and pdf` (`_oracle.py`
  l.1500) [R]. **Done:** tests `nopages`, `fail_with_pdf`, `rc0_not_pdf`, and the table.
- **F3. `Bnd` misses every boundary after a run of characters.** The character loop exits by
  `goto reswitch` (l.28922; the module name at l.28770-28771) [R]. **Done:** dispatch points
  with a pending token.
- **F4. A "byte offset p" is not what the engine holds.** It holds (line, column);
  `input_ln` strips trailing spaces and `next_line`'s file branch appends `\endlinechar`
  (pdftex.web l.8862-8863; l.8811 is the terminal branch) [R]. **Done.** Since version 8,
  the one case where TeX's column before a literal differs from the file's byte column, a
  `^^` reduction, makes `body_pos` GRAY (F9). Since version 9 so does a `%&` first line,
  which can replace the identity xord those columns rest on (rule (d), F9).
- **F5. Catcodes alone do not fix the tokens.** **Done:** `TokEnv`, and tokens by name.
- **F6. "The table when the scanner read it" is not defined for arguments read from token
  lists** [I from R]. **Done:** the table is stated at every scan in the segment that
  TOKENIZED the argument's tokens (`TokScan`, by scan's flag; §1.3), whichever scan the
  kernel's `arg_scan` names. It is read at the scan's end, which is exact for catcodes,
  since macro_call scans without expansion. Version 6 stated it only at the named scan,
  and only if a file level was on top at its end (review 6, R6C-4, R6M-5). Three exceptions
  are not stated:
  - a look-ahead tokenized before the scan;
  - a line loaded before an `\endlinechar` assignment;
  - a delimited argument that mixes earlier token-list tokens with file tokens.
- **F7. A hole's start and end are undefined** [R].
  - **Done:** a hole runs from the counted push of its argument's tokens to the first pop
    at its depth.
  - **Consequence:** the pop comes at the first get_next, back_input or macro_call that
    finds the level exhausted, which can be before the argument's last command has
    finished (§1.3). The expansion of the argument's last macro starts inside the hole;
    only the body of the macro whose scan consumed the argument's last token runs after
    the pop. For `\emph{see \cite{x}}`, `\cite`'s `\@ifnextchar` peek and
    `\@citex@checkblank`'s scan both run inside the hole [R: latex.ltx l.18464-18471,
    by the rule measured in review4/faith/tex/finalmacro.log; M: review 5's
    review5/faith/tex/cite.log, where the `<argument>` line is gone at
    `\@citex@checkblank`'s body]. Continuations therefore depend on the argument's last
    command.
- **F8. A failed pass's aux output is taken from the wrong state** [I from R]. **Done:**
  `Ends` applies a write set to the use-site state.
- **F9. Where the body starts contradicts itself** (§2.1 against §2.4 (i)-(iii)) [R].
  **Done (reviews 5 to 8):**
  - **The body start is at the latest the last boundary before `\begin{document}`'s `}`
    is read.** The statement fixes it (`BodyStart`, AI0c.v l.2976). It is any
    configuration at which the main file's level is at or past the END of the unique
    literal `\begin{document}` in `d_main` (`body_pos`, l.2768). The main file's level is
    the file level directly over the terminal, under any levels above it.
    - **Its first occurrence in a run** is the configuration produced by the step that
      reads the literal's `}`, inside `\begin`'s argument scan. `\begin` is
      `\protected\def\begin#1` (latex.ltx l.15951), and get_x_token calls macro_call before
      it returns (pdftex.web l.9192-9205) [R: review 6, F6-2; AI0c.v l.2406-2410].
    - **So the latest pinned body start is the last boundary before that step.** That is
      the pop of a backed-up `\begin` level, when a preamble command's `\@ifnextchar`
      peeked it (`\@fileswith@ptions` after a package's name, latex.ltx l.19421-19424 [R:
      review 7, R7F-5]); otherwise it is the dispatch point before `\begin` is fetched.
    - Either comes before `\begin`'s body, `env/document/before`, `\document`, the .aux read
      and every begindocument hook [R: review 6, F6-2, latex.ltx l.9990-10047; review 7,
      R7F-5]: §2.4 (i)'s point. The step that reads the `}` is itself no boundary (§1.7).
    - A treatment's body start may not come later; it may come earlier.
  - **Version 6's body start came after the .aux read.** It asked for a Bnd at or past the
    literal's first byte. Bnd allows only backed-up lists above the main file, and from
    `\begin`'s fetch to `\document`'s `\ignorespaces` the main file is under macro levels.
    So that body start first held after the .aux read and every hook [M: review 6,
    `review6/faith/tex/t3.log`, `t4.log`].
  - **Why there is no page-builder clause.** Version 6 also forbade a page builder entry
    before the body start. But every standard class enters build_page while it loads.
    - In article.cls, a top-level blank line (l.274) and `\onecolumn`'s `\clearpage`
      (l.640), which fires `\output`, both do so [M: review 6,
      `review6/completeness/tex/pre2.log` l.20 `[par l.274, v]` and l.27 `[par l.640, v]`;
      `pre3.log` l.25-27, `%% goal height` and `p=-10001`, printed before article.cls
      closes at l.28].
    - Review 6's faith lens found a vertical-mode `\par` inside `\documentclass` for
      article, report, book, amsart, IEEEtran, revtex4-2, elsarticle and llncs [M:
      `review6/faith/tex/c_<class>.log`, as `review6/confirmed.md` F6-1 reports].
    - So that clause forced every pinned kernel to start during class loading (R6C-1,
      R6M-1, F6-1). The literal alone stops R5M-1's late start, and every page builder entry
      after the body start is a segment end.
    - These logs come from the local TL2026 (LaTeX2e <2026-11-01>, article.cls 2026-06-04
      v1.4n [M: `pre3.log` l.7, l.10]); the statements no longer depend on them.
  - **The unique literal.** `body_pos` is the END (the line, and the column after the
    closing brace) of the literal's unique occurrence. It is None if the literal is absent
    or occurs twice or more.
    - Lines end at LF, CR or CR LF, and columns count bytes from the line's start, as
      texmfmp.c's input_line reads them (a BOM is skipped only on Windows) [R].
    - Uniqueness is checked on the text after the first occurrence's end. That is exact,
      since the literal's backslash is only its first byte, so two occurrences cannot
      overlap (AI0c.v l.2674-2676) [I from R].
  - **The literal's column** (review 7, R7F-1; review 8, R8F-3).
    - **Where it can differ.** The column `body_pos` counts in bytes is the column
      BodyStart reads in TeX's buffer, with one exception. On the literal's line, an
      expanded code in or just after a control-sequence name is reduced in place and shifts
      the rest of the line (pdftex.web l.8675-8678, l.8700-8726, l.8728-8737) [R]. Review
      7's `hat1.tex` showed it [M: review 7, `review7/fresh/tex/hat1.log` l.29, l.60]. The
      reduction needs two consecutive equal bytes of catcode 7.
    - **What holds otherwise.** Nothing else moves a position before the literal on its
      line, given the pinned format and its identity xord [R: AI0c.v l.2445-2462]. Those
      hold only without a `%&` first line, which can load another format and a TCX [R:
      AI0c.v l.2454-2457, l.2472-2491].
    - **So `body_pos` is None** on:
      - (a) two consecutive equal bytes on the literal's line, up to and including its
        first byte;
      - (b) a `%` before it on its line;
      - (c) another spelling `\begin`, separators, `{document}` anywhere in `d_main`;
      - (d) a first line that parse_first_line reads as `%&` (§1.7).
  - **Evaluated in Coq** [M: AI0c.v l.3910-3989: 29 `Example`s, 28 of `body_pos`, checked
    by `eq_refl` in every build]. Version 7's values beside version 8's are in
    `~/.cache/lp-ai0c/v8/evals/summary.txt`, made by `evals/run.sh` from c5ad1b32's and
    version 8's AI0c.v. Version 8's 21 Examples are unchanged in version 9 and keep their
    values.
    - Review 7's `hat0.tex` and `hat1.tex` [M: byte for byte, `evals/hatcheck.txt`]:
      version 7 gave `Some (4, 28)` and `Some (4, 31)`. Since version 8 both are `None`,
      hat0 by `\foo`'s `oo` and hat1 by its `^^`.
    - The same lines with `\x` for `\foo`: version 7 gave `Some (4, 26)` and
      `Some (4, 29)`; since version 8 they give `Some (4, 26)` and `None`.
    - `\begin {document}` LF `% \begin{document}`: version 7 gave `Some (2, 18)`; now
      `None` (by (c), and by (b)).
    - `\begin%` LF `{document}` LF `\begin{document}`: version 7 gave `Some (3, 16)`; now
      `None` (by (c)).
    - `\usepackage{hyperref}\begin{document}` on one line: version 7 gave `Some (1, 37)`;
      now `None` (by (a), its `pp`: the cost of (a)).
    - `x\%\begin{document}`: version 7 gave `Some (1, 19)`; now `None` (by (b)).
    - The literal, LF, `\end{document}`, LF, the literal: `None` in every version (twice).
    - `\begin{ document}` LF the literal: `Some (2, 16)` in every version (not another
      spelling).
    - Unchanged from version 7:
      - the literal alone, `Some (1, 16)`;
      - `Z` then the literal, `Some (1, 17)`;
      - the literal twice, `None`;
      - the empty text, `None`;
      - `A` CR LF then the literal, `Some (2, 16)`;
      - `A` CR, `Some (2, 16)`;
      - `A` CR CR LF, `Some (3, 16)`;
      - a BOM then the literal, `Some (1, 19)`;
      - the literal then CR, `Some (1, 16)`;
      - `\begin {document}` alone, `None`.
    - New in version 9 (rule (d), l.2025-2049), each followed by LF and the literal:
      - `None` for `%&latex`, a bare `%&`, and a NUL byte then `%&x`;
      - `None` for `%&x` ended by CR LF instead of LF;
      - `Some (2, 16)` for a space then `%&x`, and for a UTF-8 BOM then `%&x`;
      - `Some (3, 16)` for a CR then `%&x`;
      - `Some (2, 16)` for `%`, a plain comment line.
  - **The GRAY classes.** A document is GRAY by the literal when its main file:
    - has no literal: the real begin written `\begin {document}` or `\begin%` and a line
      end before `{document}`, the literal only in an `\input` file, or built by `\csname`;
    - has it twice or more: a commented copy on another line, filecontents, verbatim
      examples of it, or a second literal in leftover text after `\end{document}` (review
      7, R7F-6);
    - or falls under (a), (b), (c) or (d) (AI0c.v l.2462-2497).

    `\begin {document}` compiles [M: review 6, `review6/meaning/tex1/sp.log` l.66, `Output
    written on sp.pdf (1 page`]. How often real documents fall in these classes is
    unmeasured (§6).
  - **The late-literal residual** (AI0c.v l.2498-2514). A body begun before its literal is
    reached leaves the pin loose on that document, since no configuration before the body
    is a BodyStart. Examples: a body begun by `\csname document\endcsname`, or by a
    `\begin{document}` in an `\input` file, with the unique literal later in `d_main`,
    after `\end{document}`, never executed.
    - **KILL side: conservative.** A loose pin only admits more treatments, so it makes the
      KILL, which quantifies over every treatment, harder to fire [I from R: AI0c.v
      l.3434].
    - **PASS side.** `ai0c_pass_stmt` asks `ReachesBody` of every listed member: a
      BodyStart on its first pass and on every pass its kernel may run (l.3007). A kernel
      that decides the member runs its second pass (`decided_kpass_next`), and Sentinels.v
      §B shows the clause refuting a PASS whose second pass misses the body.
    - **What ReachesBody misses.** It does not exclude a literal the run passes only AFTER
      the real body began: one skipped inside `\iffalse`, after a body begun by `\csname`
      [I]. There the pin is loose up to that literal, and part (3) must keep such documents
      out of PASS (3)'s members (§6).
    - Version 7's other example, the real begin written `\begin {document}` with the unique
      literal in a later comment (review 7, R7C-2), is GRAY by (c) since version 8.
  - **The early-literal residual** (AI0c.v l.2515-2525; review 7, R7F-6). A unique literal
    the run passes BEFORE the real body starts, without executing it.
    - **Where the literal can be:** skipped inside `\iffalse`; in a macro body
      (`\newcommand`, `\typeout`'s text); or in a comment made by a catcode-14 byte other
      than `%`.
    - **Where the real begin is:** in an `\input` file; or `\csname document\endcsname`; or
      spelled with bytes (c) does not list (a catcode-9 byte, a `^^` notation, an active
      character).
    - A comment is skipped by loc := limit + 1 (pdftex.web l.8596, l.8625-8627) [R], so the
      main file passes the literal's end at once. There the pin lands too EARLY: a
      treatment must start its body in the preamble.
    - **KILL side.** Version 12's KILL was NOT conservative there (fewer kernels Pinned,
      fewer treatments to be Outside, the KILL graded over preamble twins). Since version 13 the KILL
      is a DecisionSplit with a pinned K0 (`kill_iff_decision_split`), and the split names no
      body start, so an early pin changes only which K0 is Pinned [I].
    - **PASS side:** harder.
    - Part (3) must keep such documents out of KILL witnesses as well as out of PASS members
      (§6).
- **F10. Capacity is a conclusion where it must be a premise** [I]. **Done for `Post`,**
  with increments that are a function of the use-site state. **Open:** there is no Δ on
  the way to a hole.
- **F11. The hole's end needed relational information.** **Resolved:** it is a per-state
  fact about the engine's pop (`HoleEnd`), with `k_popped` exact at open depths and the
  stack's height coherent. §3.1's `Sym x` still needs γ with a valuation when AI-1 designs
  the domain.
- **F12. ADR-014 §4.2's `FaithfulEngine` is refuted by its own oracle** [R]. **Done:** where
  the model has a verdict, the oracle has no other one.
- **F13. `Forked` is never produced** [R]. **Done:** an undecided guard is
  `Outside WUndecided`.
- **F14. "No error between s and s′" is redundant under `-halt-on-error`** [R: tex.ch
  l.858-865, l.879-895]. `hist_ok` is required at the body start and at every
  configuration a `Post` or a hole's pre-region passes through. That is redundant and
  harmless, and no theorem uses it. History is `fatal_error_stop` during initialization
  (pdftex.web l.33384-33402).
- **F15. The output routine's extent is undefined** (new_graf calls build_page at
  pdftex.web l.29937; l.28645-28666 resumes the page builder after `\output`) [R].
  **Done:** the page builder is its own segment, from `build_page`'s entry to its return;
  the `\output` tokens are cut like any token list.
- **F16. AI-0c's PASS (3) and KILL could not be stated so as to discriminate.** Any kernel
  meeting the Obligations is exact, an engine-simulating one included. **Done:**
  - both are stated over a `Treatment`: pinned to the statement's body start, its body start
    before every decision call of its passes (`DecAfterBody`), closed under `same_obs` on part
    (3)'s invariant `Inv` toward configurations from which some pdfTeX_L run ends, and (version
    14) its case at every decision call covering every outcome of the call (`CallsCovered`)
    (`ai0c_pass_stmt`, `ai0c_kill_stmt`);
  - since version 13 both are stated as MEANINGS (§1.7): PASS means every pdfTeX_L run of a
    member's protocol grades as the treatment says (`pass_meaning`), and the KILL holds a
    `DecisionSplit`, since version 14 two outcomes of one decision call (a return or a halt
    inside the span) graded differently, with its every-treatment-Outside conjunct a theorem
    (`kill_of_decision_split`);
  - PASS (3) asks of each member that its passes reach its body start and that its pdfTeX_L
    configurations halt (`ReachesBody`, `LTwinsHalt`);
  - a PASS member is a KILL under no pair (`pass_excludes_kill`), within one legality; equality
    and pdfTeX's own reached set are not admissible wherever two returns of a reached call are
    reached, resp. a reached call has a return pdfTeX does not reach (`eq_not_admissibleL`,
    `reached_not_admissibleL`); under version 14 equality no longer excludes a KILL
    (`hl_kill_under_eq`), and where every call has one outcome no KILL holds
    (`kill_needs_two_outcomes`);
  - `ObsAdmissible` bounds Inv and `same_obs` from below AND from above under pdfTeX_L, so Inv is
    determined (`inv_determinedL`) and the bounds can always be met together
    (`keepsD_admissible`, `lreached_admissible`); the meaning theorems use only its Inv fields
    (§6); and the sentinels prove in the build that the member conditions, the forced folds,
    `CallsCovered` and the kernel class refute what they were added to refute (§1.7, §7).
    Version 12's route (BodySplit, PageSplit, `kill_of_split`, `kill_of_page_split`) is kept
    under `*12` names, version 13's under `*13` names.
  **Open:**
  - one `same_obs` must be fixed from §3.1 and committed before grading (Inv is fixed under
    pdfTeX_L), though no verdict depends on it, unless the owner drops it (§6); and one
    legality;
  - AI-7's `dcall`, `dret` and `dout` must mean what AI0c.v §3 says, or PASS and KILL mean
    other than meant (§5);
  - AI-7's step* must be fine-grained (`Toy.v`);
  - a kernel keyed on one document's text must be excluded by protocol, by freezing the
    kernel before the sealed witnesses are drawn.
- **F17. `Copy(Arg i, C_i)` is wrong for `\label`.** `\protected@write` holds the
  `\edef`-expansion of the argument, keeping protected and unexpandable tokens (`\thepage`
  stays a token) [R: latex.ltx]. **Done:** `CArgCopy` is valid only where guards make the
  expansion equal the tokens. A kernel that records no copy loses only what a copy would
  have let it summarise.
- **F18. "Same job on every pass except the files" is false on f4f50725** [R]. **Done:**
  `World.w_next_pass`.
- **F19. A pass's end has ONE modelled exit:** uexit from `do_final_end` (tex.ch
  l.858-865; Boundary.v l.909-910) [R]. pdfTeX's `pdftex_fail` is called only from C, and
  its one modelled site (maketexstring's pool overflow) is Stuck (Boundary.v l.284-294); the
  process's other exits (texmfmp.c's buffer and pool overflows, a failed format dump,
  kpathsea's FATAL) are Stuck where the model reaches them; a failed write is outside the
  environment class (Boundary.v l.522-523) [R: review 5, R5C-7].
- **F20. Layout blocks part (3) in general.** `pdf_ship_out` walks node lists and calls
  `write_out` inside the walk (l.18756 ff., l.36149-36183) [R], and §3.3's M5 already makes
  every paragraph end Stuck. **Consequence:** part (3) must state that it assumes AI-9's
  abstraction.
- **F21 (step-back check, 2026-11-07). The translator's order check adds Stuck sites the
  report does not count.** The manifest lists 25 entries in 16 procedures
  (`h2/evidence/manifest.json`, `unsequenced_conflicts`) [R]. Among them:
  - `makeover` (`\overline`);
  - `trybreak` ×4, `totalpw`, `charstretch`, `charshrink`, `kernstretch` and `kernshrink`
    (microtype);
  - `initmath`, `pdfshipout` and `doextension` ×3.
  Which ones ordinary papers reach is unmeasured. A document the model gets Stuck on has
  no verdict, so it is neither a PASS member nor a KILL witness: AI-0c is GRAY on it.
  - **KILL side** (since version 7): a Stuck TWIN binds no treatment and cannot split
    (`ObsClosed`; `DecisionSplit` compares graded outcomes, which need both runs to halt;
    review 6, R6M-3).
  - **PASS side** (since version 8; review 7, R7C-1): twins, the returns of other legal
    decisions, are unreached by pdfTeX's own run, so running the battery cannot measure
    whether they reach these sites, and pdfTeX_L runs can reach `pdfshipout`, `makeover` or
    `doextension` [I: review 6, R6M-3 vote 0, as `ai.closure` R7C-1 reports]. The grading
    precondition is therefore a Coq obligation on each member, `LTwinsHalt` (AI0c.v
    l.3318): every configuration pdfTeX_L reaches on a pass its kernel may run on the
    member halts. Part (3) must discharge it for every member it lists (§6). Review 7's
    PASS through a Stuck twin is refuted in the build (Sentinels.v §A, as version 12's record,
    and since version 14, part 2b, ported: a Stuck return reached by the jump refutes every PASS
    through `LTwinsHalt` and through `CallsCovered`, §1.7).
- **F22 (review 2, F-6). The scoping's `aux#_empty` is not the oracle's pass 1.** The oracle
  clears only `<job>.{pdf,log,fls,fmt}`, so a stale `.aux` in the document's directory is
  read on pass 1 [R: `_oracle.run_pdflatex`, C-95]. **Done:** `Protocol` starts from the
  job's own files.
- **F23 (reviews 3 to 6). A work root's file-system semantics are part of the
  installation.** The model's file-system operations compare names byte for byte
  (Boundary.v l.386-395, the output-name check) [R]. Name lookup is a separate layer:
  kpathsea retries an exact miss case-insensitively in each disk-searched path element
  (the work root among them) before it tries the next element, and an absolute name's too
  (`texmf_casefold_search = 1`; pathsearch.c l.397-409, l.466-485), so a caseless match in
  the work root shadows an exact one later in the path [R: review 5, R5F-7]. An
  ls-R-covered element is case-folded only in kpathsea's second, must_exist search, after
  the whole path missed (tex-file.c l.1102-1124) [R: review 6, F6-6]. That is engine
  behaviour, modelled per element in `Kpse.v` on spike/v27165-boundary. On f4f50725
  `kpse_find_file` is the measured table `io_kpsefind`. The oracle's container work root on
  the Mac folds case and Unicode normalisation in the file system itself (`_oracle.py`
  l.906-921, measured). CI's Linux root is asserted case-sensitive there, not measured.
  **Done:** `Installation.inst_fs` must be `fs_exact`. This is a label: that an oracle's
  runs were made on the installation it is indexed by is trusted (§5).

## 5. What is trusted, and for what

**The verdict.** §10's theorems are proved for every Engine, Observation, World, Layout,
Resumable and Kernel that meet the Obligations (`Proofs.v`). So the verdict trusts no
Layout reader and no AI-7 observation: a bad one can only make an Obligation unsatisfiable,
never a verdict wrong. It does trust three definitions:
- the translated engine `E`, its external `e_ext` included;
- the `Observation` (what a pass's PDF, first error and files are);
- the `World` (the job's io, argv and environment; what is cleared before each pass;
  `w_next_pass`).

Only the world premises (`FaithfulEngine`, `FaithfulCause`) and their per-document forms
connect those definitions to the oracle. Their installation labels are trusted as names:
- `e_rev` and `w_tree_digest`, which `Installed` compares;
- `inst_fs`, which nothing reads.

The corollaries are also trusted to be applied to the oracle whose runs were made on the
installation it is indexed by. `w_clear`'s file set and the argv appear only in comments.
The argv is `-interaction=nonstopmode -halt-on-error main.tex` (AI0c.v l.234-237), as
`_oracle.py` l.1666 passes it. A wrong one makes the world premise false, which only AI-0c
part (2)'s differential can detect. The argv names no format, so a `%&` first line can
still select one (§6).

**The cause.** `FaithfulCause` relates the model's `ErrInfo` to the oracle's
`first_error_block` by a TRUSTED mapping, which is not the identity (AI0c.v l.385-392;
review 6, F6-5). `ErrInfo` is the bytes print_err printed, show_context's lines and the
l.N. `first_error_block` (`_oracle.py` l.2290-2311) is the first log line beginning with
'!', with up to three more lines. The two differ in two cases:
- on `\show`-family halts, where the shown meaning starts with '>' and the first '!' line
  is the fatal-error line [M: review 6, `review6/faith/tex/sh.log`];
- on '!' lines a document writes itself [M: review 6, `review6/faith/tex/fk.log`].

**The protocol loop.** `LoopRel` (the relation) and `retry` (the function) are proved to
agree for every deterministic pass. That `retry` is `run_to_fixpoint` is checked by
`LoopTable.v`, on 340 sequences.
- **Where the expected verdicts come from.** They come from running the oracle's own
  `OracleRun` and `run_to_fixpoint`, verbatim, with the oracle's own `MAX_PASSES` and
  `PROTOCOL_CLOCK`, on mocked passes (gen_loop_table.py l.18-24; review 6, A6-6).
- **The confirming pass.** A pass past the sequence is Outside with the reason
  `WUndecided`, which every EOut row expects. So the confirming pass's Outside reason is
  checked too (review 6, A6-5; mutant j8).
- **The rows.** There are 250 ENot, 20 EOut and 70 EReady rows [R: LoopTable.v l.9; M: 250
  `], ENot`, 20 `], EOut` and 70 `], EReady)` counted].
- **The vendored code.** It is in `oracle_excerpt.py`, so the table can be regenerated
  without git. `build.sh` re-extracts it from `15c59737:scripts/tools/_oracle.py` and
  compares, wherever git can see that revision; its last line says when it could not.
- **What this trusts:** the generator's mock (a pass returns its outcome or is Outside) and
  its extraction.
- **What is not in the table:** sequences longer than 4 passes, since the loop never runs a
  5th pass; and timeouts, since the model has none.

`LoopTable.v`, `gen_loop_table.py` and `oracle_excerpt.py` have not changed since version 8
[M: `git diff --quiet 7cd9f262 HEAD -- LoopTable.v gen_loop_table.py oracle_excerpt.py`, rc
0]. `mutants/` changed in version 12 only for the new constructor and premise: j2's pattern
holds `retry`'s `PEndedRc` case, and RefuteM1-3 give `loop_rel_agrees_stmt` its premise that
the toy's passes state every triple (`mutants.sh` l.27-30) [M: `git diff ca2b9318 HEAD --
mutants`, four files]. The mutants are refused as before (§7).

**What the side claims mean.** These claims are:
- a hole is a level holding this argument's tokens (the one the kernel's j names);
- the table is the scanner's;
- the page builder is its own segment;
- the body start is pinned;
- AI-0c's PASS and KILL discriminate.

Their meaning trusts the following:
- **AI-7's `dispatch`, `scan`, `pb` and `lev`'s level labels,** defined against the program
  text.
  - For a parameter level, the only kind `PushOf` reads, the label comes from
    begin_token_list's arguments (get_next's call, pdftex.web l.8782, which sets
    loc := p, l.8239).
  - For back_input's, begin_file_reading's and macro levels, it comes from those
    procedures' own assignments (l.8282-8283, l.8324-8328, l.9360).
- **scan's flag** (AI0c.v l.530-537). It is TRUE iff get_next produced some token of this
  argument from a file or terminal line during this scan (state ≠ token_list), not from a
  token-list level. Like `scan`, it is trusted until AI-7 defines it against the program
  text. A flag that is false where a token was tokenized lets a `None` declaration and a
  wrong table through. It cannot make a verdict wrong, since the table is admission.
- **AI-7's `dcall`, `dret` and `dout`** (AI0c.v l.540-1030), below: where the calls and returns
  of the decisions D1-D3 are, and a call's outcomes under legal decisions, its returns and its
  halts.
- **`d_main`'s binding** (AI0c.v l.223-228; review 6, F6-4). `d_main` is the bytes of the
  file the engine opens for the toplevel name the World's argv gives.
  - Only `body_pos` reads it, so it affects the pin, not the verdict.
  - Nothing in the statements ties it to what kpathsea's lookup of the toplevel name
    opens, which may be a case-folded match (F23).
  - The toys bind it to the engine's stdin, which pdfTeX never reads for its main file
    (Toy.v l.42-46).
- **The Layout's readers,** among them the main file's level and position, which
  `BodyStart` reads.
- **R's `step` and `store` between a job's start and its outcome.** `ai7_agrees_stmt` pins
  only the start state and the outcome. A step* with no intermediate states meets it for
  every engine, and under it every configuration looks alike (`Toy.v`). So the meaning of
  these claims rests on AI-7's step* being pdfTeX's program, statement by statement.

**What PASS and KILL mean, and what that trusts** (version 15, over version 14's; review 14,
R14P-1, R14P-2, R14K-1, R14K-2, R14P-3, R14P-4, R14K-5; review 13, R13P-1, R13T-2, R13P-2, R13P-3,
R13K-1; brief §1, §2). Since version 15 `dout` is defined by decision, and what is trusted of it is
four pieces of its prose (below); `twin` is no longer trusted (a definition); `dcall` and `dout`
are, beside `dret`. The block after the sentinels' one is version 13's, kept for the
record.
- **Trusted: where the calls and returns are** (`dcall`, AI0c.v l.561-598; `dret`, l.540-560;
  each beside `pb`): D1 line_break's entry from end_graf and init_math, returning after its last
  statement; D2, inside build_page, the champion test's entry at each legal page breakpoint and
  one insertion's whole-or-split choice, returning at fire_up's call or the statement after the
  test, and at the choice's end; D3 vsplit's call of vert_break and its return into vsplit. The
  spans do not nest and hold no page builder entry, decision call, other decision return or
  input-level pop (§1.7). Every pdftex.web line cited for these points was printed and checked
  in this part [M: `~/.cache/lp-ai0c/v14/p4/web/cited_lines.txt`: none wrong; the D2 callee list
  completed, §1.7]. AI-7 defines both against the program text; nothing here checks them, as
  for `pb`.
- **Trusted: what an outcome is** (`dout`, AI0c.v §3, replacing `twin`; version 15: ONE
  declarative definition, the prose before the field, items (a)-(h), §1.7 "dout by decision").
  What is trusted is now four pieces of it: (a) THE DECISIONS as data per call kind with their
  legality (D1 (π, h, B), D2 (rec, fire) and whole-or-split, D3 q; D4 none other, the search of
  every `badness` call and every "least" or "best" test, each cited in pdftex.web [R]); (b) THE
  DICTATION, which choosing tests a decision dictates and how (the tests' lines and texts are
  `twin/tests.txt`'s, which build.sh checks against pdftex.web; what each dictates is prose),
  with the argument that every dictated run is well defined and its layout is the decision;
  (c) THE OUTCOMES and the list of error sites, each said to depend on δ or not; (e) CHOSENDEC,
  the decisions pdfTeX's own code arrives at under the owner's parameter values, and the
  argument that they are legal. (d) and the subset LegalChosen of LegalAll then hold by
  construction, and (f) argues that pdfTeX's own outcome is one. Version 14's operational
  readings (LegalAll's freed tests, LegalChosen's restored parameters) are history (review 14,
  §2). What two returns of one call differ in is listed as "including", not "exactly"
  (R13P-3). VERSION 15, PART 2 (review 15's design checks, §1.7): in (a) the forced fire at a
  too-full page and the fire's legality as a predicate on c (least_page_cost<awful_bad), P3 only
  where `\emergencystretch`>0; in (b) l.25284 dictated, no demerits summed, and ONE EXCEPTION
  to "every legal δ has an outcome", a dictated run R's arithmetic leaves Stuck, after the fix a
  line past 2^31 sp of width [I]; in (c) the evaluation's font-expansion sites and
  check_expand_pars' post-break case, both ON δ; in (e) and (f) the resolution widened to every
  error a search raises before it decides. What (f) no longer claims: that pdfTeX's own outcome
  is its decision's dictated outcome in FONT AND STRING NUMBERS, which the search's
  margin-kern evaluation can change (R15A-2) [M: review 15's fz_own and fz_sim, re-run]: a
  DecisionSplit on one layout is then possible for a document that reads such a number, not
  excluded by any check (`dout: LIMIT`, build.sh; §6). [VERSION 16 (review 15, R15K-1 HIGH): the
  same holds through the cumulative capacities, now refused by `DecisionSplit`'s `CapErr`
  conjunct, checked in Coq, and through the transcript read back, added to the LIMIT; `dout` (f),
  §6. Part 2 (review 16): on EVERY pass of each graded continuation (`NoCapOut`, R16S-1), with
  `CapErr` up to the prefix and the new-line character (R16S-2, R16S-4); the instances' NAMES and
  the pool's silent bounds added to the LIMIT (R16S-3, R16S-5).]
- **Checked by Coq since version 16: the capacity exclusion; trusted: what CapErr reads** (AI0c.v
  §1 `CapErr`, `nl_subst`, `po_err`, `LaterPass`; §10c `SplitPass`, `GradedPass`, `NoCapOut`;
  Proofs.v `nocap_graded`, `nocap_of_obs`; Sentinels.v §O, §O (b), §O (c); version 16, part 2,
  review 16's R16S-1, R16S-2, R16S-4). CHECKED: no `DecisionSplit` or `DecisionSplitV`, so no
  KILL, rests on a pair either of whose graded continuations has a pass (the split pass, or any
  pass `LaterPass` lists after it, whichever run of each is taken) whose first error is
  `CapErr`'s; the measured message lines under a `\newlinechar` and under
  file_line_error_style are `CapErr`'s (§O (c)); and on the toys, part 1's last-pass conjunct
  would leave §O (b)'s two-pass split a KILL (`cap2_pair`) where `NoCapOut` refuses it
  (`cap2_no_split`). TRUSTED: that `er_msg` is the message line its comment says, from print_err's
  start to error's ".", with print_char's line breaks and without max_print_line's wrap (the
  Observation is a definition: §5, "The cause"); that the cumulative capacities are exactly
  `cap_names`' seven and read_font_info's room error (`twin/caps.txt`'s reading of the 37
  overflow sites, prose; its texts and completeness are checked against pdftex.web by build.sh);
  and that a free prefix and print_char's substitution are all that printing does to those
  bytes (`caps.txt`'s two `form` lines, l.1888 and l.1621, prose; print_file_line is tex.ch's,
  l.4655-4668). Wider is conservative: a message holding the bytes after any prefix is excluded,
  GRAY, never a wrong KILL.
- **Checked by build.sh since version 16, part 2: every change-file site of the spans is cited**
  (review 16, R16R-5): build.sh's citation check (`errcite.pl`) reads `twin/errs_ch.txt` too, and
  each of its five layout-closure blocks must be cited in `dout`'s prose by its file and a line
  inside its @x..@z lines [M: `~/.cache/lp-ai0c/v16/coq/errcite/results.txt`: the tex.ch jump_out
  citation or the char-warning one deleted, each refused]. What a site's classification says is
  prose, which nothing checks.
- **Checked by Coq since version 15, part 2: the monotonicity, under a premise** (Proofs.v
  §Mono; AI0c.v §10e). What is checked is that IF `ChosenSub R` (every LegalChosen outcome is a
  LegalAll outcome) THEN every pdfTeX_L run, pass and protocol run at LegalChosen is one at
  LegalAll, a LegalChosen split or KILL is a LegalAll one, and a LegalAll PASS, treatment or
  meaning carries to LegalChosen as §1.7 lists, with the two fields of ObsAdmissible that do not
  carry named by theorems (`adm_both_reach`, `adm_both_twin`). Nothing checks the premise of
  pdfTeX's `dout`: it is `dout` (e)'s "by construction", prose, as trusted as `dout` itself;
  the toys meet it (`ct_chosen_sub`). Nothing checks the prose of `dout` either.
- **Trusted: capacities** (in `dout`'s prose, item (g)): no outcome, and no run from a return,
  exceeds AI-5's main-memory bound, font_max (pdftex.web l.17418-17419; since version 15's part
  2 also read_font_info's room check, l.13215-13216, for an instance of a font expanded without
  autoexpand, R15CH-5), font_mem_size (l.17445-17446) or the string pool (l.17408) where
  pdfTeX's own outcome of the call does not.
  Such splits are trusted OUT, not excluded by a Coq check; every build prints it as a LIMIT line
  (`dout: LIMIT`, build.sh). Since version 15 (R14K-5) every OTHER capacity halt is an ordinary
  outcome, counted as layout: push_node's hlist_stack (max 512, l.3796, l.24574), the one
  fixed-size internal stack the spans reach on the protocol's path, and pdf_mem (l.15326-15327);
  trie_size and the input stack are off that path. §6 gives the bound no decision moves.
- **Evidence: which spans can raise an error** (part 3; brief §3; review 13, R13T-2, R13P-2).
  Not a definition: what `dout`'s DHalt prose is read against, as G is for `KeepsCall`.
  - `twin/errs.txt`, MECHANICAL: precision_check.py, given a fourth argument (l.325-374), writes
    every routine of the spans' closures (its own call graph from G.roots: 124 layout and 19
    input-side routines) that calls error, pdf_error, succumb, overflow, fatal_error, confusion
    or char_warning in its body or a module it splices, with the pdftex.web lines of each call
    (succumb, a macro, read before expansion, the procedures after; dead `debug...gubed` code
    left out): 28 layout and 8 input-side routines [M: twin/errs.txt; the build's `ok errors:`
    line]. In every copy its first line must name pdftex.web's pinned sha256 and its three set
    lines must be G.roots'; where pdftex.web is found it must be precision_check.py's output byte
    for byte (build.sh l.230-245, l.303-327). Among them: vert_break (error l.27703, the infinite-shrink
    error), finite_shrink (l.24472), new_character (char_warning, l.13566), read_font_info (error
    l.13143, l.13236; pdf_error l.13353), pdf_error (succumb, l.15637), auto_expand_font
    (overflow l.17419, l.17446), and the pdf_error sites review 13 listed.
  - `twin/errs_ch.txt`, BY HAND: the change files' sites in those routines, each with its .ch
    lines: tex.ch's halt-on-error branch of `error` (@x l.875; history:=fatal_error_stop and
    jump_out, l.893-894) and jump_out's uexit (@x l.834), read_font_info's 2048pt check (@x
    l.2461), char-warning-pdftex.ch's `\tracinglostchars>2` error (@x l.17; print_err l.39, error
    l.57), input_ln in C (@x l.474), and the input side's enctex2.ch overflow (@x l.225) and
    unbalanced-braces.ch fatal errors (@x l.38, l.75). Found by mapping every change-file block
    that adds such a call to the closure's lines (scratch `~/.cache/lp-ai0c/v14/p3/errs/chmap.py`),
    then read: three candidates were not sites. Nothing checks it; the gscan change-file LIMIT
    line names it (build.sh l.337), and its sha256 line shows a change (plant row V14_errs_ch,
    SHA).
- **Checked by Coq** (AI0c.v §4, §7-§9, §10b, §10c; Proofs.v):
  - the branching class: a `Branches` case is sound where ONE branch describes the run
    (`SoundRes`, `BrHolds`, `BrCaps`, AI0c.v l.1906-1955), and the fold over the worklist ends a
    pass as `main` says (Proofs.v l.573); version 13's ends are its one-branch cases;
  - `doutD` (AI0c.v l.2879): `dout`, the call is a call, a return is a return of the call's kind
    and keeps what no span writes (`KeepsCall`, l.2865), re-checked against G and the change files
    (§1.7); `twin` (l.2907) and `twinD` (l.2915) are definitions from outcomes (`COut`, `OwnOut`);
  - pdfTeX_L jumps only at calls and ends at R's halts and at DHalt outcomes (`LStep`, `LEnds`,
    l.2924-2933), and Inv is exactly what it reaches (`inv_determinedL`);
  - every call a pass reaches after the body start is a fold state of every kernel run with no
    frame open (`SegEnd`'s and `AtBoundary`'s DecCall, `dec_segments_stmt`, `call_trace`,
    `dec_fold_state`), no decision call precedes a treatment's body start (`DecAfterBody`), and
    the segment from a call ends at a decision return, call or page builder entry (`dr_call`,
    `call_segend`);
  - a treatment's case at every reached call covers every doutD outcome (`CallsCovered`), so
    PASS means every pdfTeX_L run of a member's protocol grades as the treatment says, halting
    layouts included (`pass_meaning`), and the KILL's last conjunct follows from a
    DecisionSplit over call outcomes (`kill_of_decision_split`, both strengths and legalities);
  - neither uses `ObsClosed` or a `same_obs` field (measured by plants, §6); nor
    DesignRequirements' `dr_call` [M: with `dr_call : True`, AI0c.v and Proofs.v compile, and the
    first refusal is Toy.v's `toy_design`, a proof of the field: rows V13_drcall_true*, §7]: the
    meaning proofs read a call's segment end through SegEnd's DecCall and `dec_segments_stmt`,
    not through `call_segments_stmt`.

  So what PASS and KILL mean now rests on `dcall`, `dret`, `dout` (version 15: the decision
  lists, the dictation with `twin/tests.txt`, the site list, ChosenDec and the capacities
  clause), and on what it rested on before (scan's flag, the
  step's granularity, the Layout's readers). Too small (`dout` with fewer outcomes than the legal
  decisions, the halts among them) brings back a PASS where layout matters; too large (an outcome
  no legal decision of the call produces) lets a KILL fire for a reason other than layout.
  `kill_never_under_eqL` no longer holds (§1.7): under version 14, what stops a trivial PASS is
  `CallsCovered` and `dout`'s size, not `same_obs`'s lower bound. The version 13 records keep
  version 13's trust, with each toy's `dout` its version 13 twin as returns.

**What the sentinels show, and what that trusts** (version 14, part 2b; review 13, R13P-1,
R13T-2, R13K-1, R13K-2, R13C-1; brief §4). The sentinels of version 14's classes are Coq
theorems on toys, each bound in Check.v with its pins, Print Assumptions primitives only [M:
`~/.cache/lp-ai0c/v14/p2b/pa/PA.out` and the build's audit]. What they rest on is the toys' own
instances of the trusted fields, never pdfTeX's: each toy's `dcall`, `dret` and `dout` are
definitions for its own step* (AI0c.v §3: "The toys' outcomes are instances of the abstract
relation for their own step*"), so a sentinel shows that a STATEMENT discriminates, not that
pdfTeX has such a document; that pdfTeX does is the constructed .tex evidence review 13 measured
(vs1/vs0, fn1/fn0, hy1/hy0, t0/t1, rg0/rg1, ce0/ce1).
- **One toy family with distinct calls and returns** (Sentinels.v §L, `CToys`, l.5098): the
  body start (pc 1, a dispatch point), a decision CALL (pc 2, `dcall` DLine) whose own decision
  returns or halts inside the span, its RETURN (pc 3, `dret` DLine), build_page's entry (pc 4);
  `dout` at the call gives the returns and halts the toy's parameters allow; the call and its
  return keep every item `KeepsCall` reads (`ct_doutD_ret`); the engine ends with pdfTeX's own
  run's outcome (`Ec`, `ct_ai7`). Version 13's toys (Split.v, §A-§K) made a call its own return
  (part 2a), which version 14's KILL accepts (Split.v's version 14 block) but no version 14
  treatment can cover: CallsCovered asks a continuing branch's γ to hold every return, and a
  return that is the call itself holds no segment end (`k0_not_covered14`, Split.v l.710).
- **What each sentinel refuses, with its weakening** (Sentinels.v; the plant rows that refuse
  each weakening at its sentinel are in §7's discrimination table):
  - §L (a), HaltSpan.v's shape (R13P-1): pdfTeX's own decision halts in the span, another legal
    one returns and compiles: `hl_split_a` (l.5743), `hl_kill` (l.5775), `hl_no_pass` (l.5837).
    Weakening, jumps only from returns (version 13's `LStep13`): `hl_pass13` (l.5882), version
    13's PASS over the kernel that folds inside the span exactly to the halt. Weakening,
    CallsCovered dropped: `hl_weak` (l.5848).
  - §L (b), t0/t1's shape (R13T-2): pdfTeX's own decision returns and compiles, another halts:
    `hl_split_b` (l.5711) and the same KILL; weakening, DHalt dropped (and version 13's pdfTeX_L):
    the same kernel decides d0 READY and `hl_pass13` holds although a legal layout fails. There
    (LReached, eq) is admissible and the KILL still fires (`hl_kill_under_eq`, l.5812): version
    13's `kill_never_under_eqL` has no version 14 form (§1.7).
  - §L (c), the forced fold at a call: `hl_cross_not_sound` (l.5927); weakening, DecCall out of
    SegEnd.
  - The generic refutations (l.5947-6093), for every World, Layout and Resumable: under version
    13's class a call with one return that halts at once and one that reaches a page builder
    entry makes every treatment Outside (`nb_outside_gen`, l.5955); a jump-reached return whose
    run never halts makes every treatment Outside (`stuck_outside_gen`, l.6038) and breaks
    LTwinsHalt for every kernel that decides the document (`twins_halt_fails_gen`, l.6076).
  - §M (R13K-2), ce0/ce1's shape: `cm_kill` (l.6284), `cm_no_kill_v` (l.6294), `cm_outside`
    (l.6297), `cm_gray` (l.6304), `cm_no_split_v` (l.6272); weakening, the strengths conflated.
  - §H (d) (R13K-1), RG.v and RG2.v ported: version 14's class decides (`rg_pass` l.6549,
    `rg2_pass` l.6759, a Branches case at the return); weakening, the class back to one-segment
    ends (`CacheNoBranches`): every treatment Outside (`rg_outside13` l.6561, `rg2_outside13`
    l.6771, through `nb_outside_gen`) and the KILL without its split conjunct holds
    (`rg_kill_without_split13` l.6575) where no DecisionSplit does (`rg_no_split` l.6537); and
    the pass meaning sentinel (`rg2_meaning` l.6793, §D's `reloc_meaning` ported).
  - §A, ported (R13C-1): a Stuck return reached by the jump on d0's first pass refutes every PASS
    through LTwinsHalt (`sa_twins_halt_fails` l.6965, `sa_no_pass` l.6982) and through
    CallsCovered (`sa_outside` l.6973); weakening, review 13's lt2 with CallsCovered dropped:
    `sa_weak` (l.6993). On the same d0 the KILL without its split conjunct holds while no
    DecisionSplit does (`sa_kill_without_split` l.7068, `sa_no_split` l.7060): the split
    conjunct's sentinel under version 14's own class.
  - §K, ported (`DecAfterBody` at calls, review 13's dab): a call before the body start, under
    version 13's `DecAfterBody13` a treatment deciding d0 for which `pass_meaning` fails
    (`k14_weak` l.7456, `k14_meaning_fails` l.7480, `k14_split` l.7439, `k14_kill` l.7488).
  - §B, §C and §F under version 14's statements (l.7085-7249: `two_pass_refuted14`,
    `only_every_pass_fails14`, `kill68_refuted14`, `kill68_not_admissible14`, `kill68_no_split14`,
    `wide_refuted14`, `wide_rest14`) and Split.v's toy (Split.v l.582-717).
- **Version 15's sentinels** (part 2; review 14, R14C-1, R14C-2, R14K-4; Sentinels.v §H (c)
  ported, l.7498-7739, §N, l.7740-8054), on the same call family and resting on the same kind of
  instances: §H (c) ported is R12K-1's one-segment EndsAlt shape under version 14's statements
  (Krc14: `rc14_no_split`, `rc14_no_kill`, `krc14_treatment`, `rc14_pass`); §N (a) `ChosenSub`'s
  instance (`ct_chosen_sub`, every toy's `dout` ignoring the legality); (b) Lkc, whose returns
  differ from their call in KeepsCall's `\catcode`, so a return that does not keep it is no doutD
  outcome (`kc_no_doutD`, `kc_no_split`) while its split holds with KeepsCall dropped
  (`kc_split_without_keeps`); (c) a `dout` lacking pdfTeX's own outcome, with a split between
  pdfTeX's own return and `dout`'s (`oo_dout_lacks_own`, `oo_split`); (d) Khv, meeting every
  Treatment conjunct but CallsCovered and deciding READY a document a legal halt fails
  (`hv_vacuous`). They show that a STATEMENT discriminates (each weakening's measured catch, §7);
  what pdfTeX's `dout` holds is the prose's.
- **What Coq does NOT check here.** That pdfTeX's `dout` has outcomes of these shapes is the
  trusted prose (AI0c.v §3) and reviews 13's and 14's measurements; the toys' dispatch, lev, scan
  and pb readers are their own.

**What PASS and KILL meant, and what that trusted, in version 13** (review 12, R12C-1 = R12W-1,
R12W-2..6, R12C-3, R12T-2; brief §2), kept for the record with VERSION 13's line numbers
(`032e05d6`); version 14's `dout` replaces this `twin`, and the bullets from "G is evidence" on
are this commit's. Version 12's definitions (`twinK`, its alignment on the
input, G as the list of what a twin may differ in) are kept only under `*12` names for the
sentinels that record a weakening; they no longer define `twin`, and this section no longer
describes them (§2's review tables and `b9a10b55:docs/v27/spike/ai/ai0c/NOTE.md` §5 do).
- **Trusted: what `twin` is** (AI0c.v l.526-561, the `twin` field l.603). `twin lg c c'`
  holds iff c and c' are returns of THE SAME CALL of the same D_i FROM ONE CONFIGURATION under
  two decisions legal by lg. Everything downstream of a return is the twin's own run, computed
  by pdfTeX's code: hpack (pdftex.web l.20909), vpackage (l.21274), append_to_vlist (l.21428),
  font expansion and protrusion (`do_subst_font` l.20808, `char_pw` l.20862,
  `new_margin_kern` l.20894), mlist_to_hlist (l.22398), app_display (l.38380), fin_align
  (l.23880), fire_up (l.28410), the output routine's run (from `output_active:=true`,
  l.28633, to "Resume the page builder", l.28645-28650) and ship_out (l.19817), and every copy
  the document makes of a layout value. So a box packed `to 10pt` is 10pt wide on the same
  material, since hpack copies the spec (l.21135-21136; R10F-2); page totals, marks,
  `\prevgraf`, `\topskip` glue and the display parameters are what pdfTeX computes on the
  twin's layout (R10F-1, R10F-6), never free values (R10F-5); and a deferred `\openout`'s file
  name, a `\write`'s stream and tokens, and a mark's tokens and class are no decision's, so no
  twin differs in them (R9F-2's w1 and w2, which differ only in that name, end rc 0 and rc 1
  [M: review 9, `~/.cache/lp-ai0c/review9/fresh/tex/`]). AI-7 defines `twin` against the
  program text; nothing here checks it.
- **Trusted: D, the decisions** (AI0c.v l.493-525) [R].
  - **(D1) line_break's breakpoints** (pdftex.web l.24195; "Find optimal breakpoints",
    l.25445-25490): any sequence of the legal breakpoints of the list it is given (a glue
    after a non-discardable node, a kern or a math node followed by glue, a penalty below
    inf_penalty, a discretionary: l.25530-25568, l.25603-25608; `try_break` l.24705), every
    forced one (a penalty at or below eject_penalty, l.24753, l.25223) among them, through to
    the paragraph's final break (l.25718-25719), with or without the discretionaries
    hyphenate (l.26189) inserts, which only line_break's second pass tries ("Initialize for
    hyphenating" l.26142, "Try to hyphenate the following word" l.25545).
  - **(D2) build_page's page break** (l.28104): at which legal page breakpoint of the
    contributions fire_up runs (a glue after a non-discardable node, a kern followed by
    glue, a penalty below inf_penalty: l.28196-28203; the test and the call,
    l.28273-28274) and at which legal breakpoint of the current page it breaks
    (`best_page_break`, l.28264-28265), every forced break firing (l.28258, l.28273); and for
    each insertion whether it is split and where ("Find the best way to split the
    insertion", l.28365-28380), any split `vert_break` (l.27588; its breakpoints,
    l.27622-27652) can make there.
  - **(D3) vsplit's split point** (l.27727, l.27742): any legal breakpoint of the box's
    list (`vert_break`'s).
  - **(D4) none other.** The search: every call of `badness` (l.21175, l.21257, l.21364,
    l.21417, l.25257, l.25270, l.27678, l.27680, l.28298, l.28300, l.40113, l.40123) and
    every "least" or "best" choice (l.24786, l.25307-25309, l.25742, l.27667-27669,
    l.28264-28266). hpack's and vpackage's badness only reports (`\badness`, the box
    warnings); e-TeX's `\lastlinefit` (l.40083-40167) is part of D1's cost. The other places
    a layout routine picks among alternatives pick by rule from the material and are
    computed: append_to_vlist's `\baselineskip` or `\lineskip` by `\lineskiplimit`
    (l.21428), var_delimiter's first variant large enough (l.22025), where after_math puts a
    display's equation number (l.31396-31446), hyphenate's positions (its patterns'). That
    this search finds every such choice is [I]; version 12's part 4 checked every line cited
    here [M: `~/.cache/lp-ai0c/v12/p4/webcheck.txt`].
- **Trusted: where the returns are** (`dret`, AI0c.v l.472-492, beside `pb`): each call and
  return point of D1-D3, listed in §1.7 and re-read against pdftex.web in this part [M: every
  cited line printed, `~/.cache/lp-ai0c/v13/p4/web/dret_lines.txt`; the D list's,
  `~/.cache/lp-ai0c/v13/p4/web/dlist_lines.txt`]. Four citations were corrected here (§1.7).
  The span of D2 is the test and the choice, not fire_up or the output routine, which are
  downstream: so a twin pair at a D2 return differs in what is on the page and on the
  contributions, not yet in box255 or `\outputpenalty`.
- **Trusted: the two legalities** (`Legality`, AI0c.v l.411-428; version 13's reading, HISTORY:
  version 15 defines both in `dout`'s prose, AI0c.v §3, items (d) and (e), §1.7 "dout by
  decision"). LegalAll was the D list; LegalChosen a decision pdfTeX's own code takes at that
  call for some values of the layout parameters it reads, the rest of the configuration the
  call's. That every LegalChosen twin is a LegalAll twin was prose, not a Coq check. Which
  instance PASS and KILL are graded at is the owner's decision (§6); every theorem holds at both (`pass_meaning_all`,
  `pass_meaning_chosen`, `kill_of_decision_split_all`, `kill_of_decision_split_chosen`,
  Proofs.v l.3039-3055).
- **Trusted: capacities** (AI0c.v l.562-583; AI-5's precedent, applied, §6). A twin is not
  one where its decision makes some run from it exceed AI-5's proved bound on main memory, or
  font_max (auto_expand_font's overflow, pdftex.web l.17419-17420), or font_mem_size
  (l.17446-17447), or the string pool (expand_font_name, l.17399-17408), where the run from c
  does not. Font expansion makes a new font instance per new ratio inside hpack, which
  post_line_break calls inside D1's span, so a decision can exhaust font_max. As for memory,
  nothing puts a proved bound below the capacity with a margin, so such splits are trusted
  OUT by the definition; §6 gives the bound no decision moves.
- **Checked by Coq** (AI0c.v §10b, §10c; Proofs.v, "version 13: pdfTeX_L"):
  - `twinD` (AI0c.v l.2211) = `twin` /\ both configurations decision returns of one kind /\
    `Keeps` (AI0c.v l.2146, which keeps `dret`'s value too); the bounds of `ObsAdmissible` (l.2502)
    are over `twinD` under pdfTeX_L (`LReached`, l.2492; `LReach`, l.2221), so Inv is exactly
    what pdfTeX_L reaches (`inv_determinedL`, Proofs.v l.2463) and `same_obs` lies between
    `twinD` and its closure; every admissible `same_obs` relates a configuration that is no
    decision return to itself alone (`same_obs_off_dec`, l.2483);
  - ObsAdmissible is satisfiable (`lreached_admissible`, l.2578; `keepsD_admissible`,
    l.2558) and review 11's CatConflict premise unsatisfiable (`catD_conflict_unsat`,
    l.2592);
  - every decision return a pass reaches after the body start is a fold state of every
    kernel run (`SegEnd`'s DecRet, AI0c.v l.1286; `dec_segments_stmt`, l.1576;
    `dec_fold_state`, Proofs.v l.2772), and a treatment's body start precedes every decision
    return of its passes (`DecAfterBody`, AI0c.v l.2535);
  - PASS means every pdfTeX_L run of a member's protocol grades as the treatment says
    (`pass_meaning`, Proofs.v l.2884), and the KILL's last conjunct follows from DecisionSplit
    (`kill_of_decision_split`, l.2923).

  So what PASS and KILL mean now rests on four trusted pieces, `twin` (one prose definition,
  per legality), `dret`, the D list's completeness and the capacities clause, and on what it
  rested on before (scan's flag, the step's granularity, the Layout's readers).
- **Where the trust now lies: too small, too large.** The bounds bind exactly as far as
  `twinD` relates.
  - Too small (fewer twins than legal decisions): the bounds bind less. Where `twinD` is
    contained in equality, `same_obs := eq` is admissible and the KILL impossible
    (`kill_never_under_eqL`, `kill_needs_twinD`), and review 7's trivial PASS returns where
    layout matters. Toy.v and Holes.v take `twin := eq` with `dret` None, because they have no
    node lists and no decision; review 6's no-layout toy (§C) has no decision return either.
  - Too large (relating two returns that no legal decision of the call produces, or two
    configurations that are not returns of one call): `adm_obs_lower` forces `same_obs` to
    relate them, and the KILL could fire for a reason other than layout. Version 13's form
    makes this a question of D's and `dret`'s faithfulness to pdftex.web, which §1.7 and the
    lists above cite line by line, not of a list of what may differ.

**G, review 12's twin findings, the one grading** (this commit's lines).
- **G is evidence, not a definition** (`twin/gscan.py`, its output `twin/G.txt`, the manifest
  `twin/G.roots`, the second check `twin/precision_check.py`).
  - **What it is for.** It lists what the decision spans' code may assign, so that `Keeps`
    (since version 14 `KeepsCall`) can be checked against pdftex.web: no span assigns a `\catcode` or `\endlinechar`, and
    which spans can change `hist_ok` (§1.7, "What a decision span writes of a kept item").
    Nothing in Coq reads it.
  - **The method,** so that a reader can redo it (`gscan.py`'s header, l.1-64, says it in
    full). pdftex.web is read as TANGLE reads it: WEB's control texts and module names are
    blanked BEFORE braces are matched (R11F-3), `{...}` comments follow TANGLE's skip rule,
    strings are numbers, `@{...@}` and `debug...gubed` are dead code (web2c does not define
    TEXMF_DEBUG), and `stat...tats` and `init...tini` are kept (splitup.c defines STAT and
    INITEX). Every `@d` macro is expanded at its uses, so `link(p):=`, `font_id_text(k):=` and
    `incr(x)` are assignments; left sides are parsed over nested `[...]`, `.field` and `^`, and
    a routine's locals, parameters and function result are not globals of the same name. Since
    version 13 the ROOTS are the decision spans' routines, `line_break` (whose span includes
    `post_line_break`) and `vert_break` (gscan.py l.507-516); D2's choice is code inside
    build_page, read by hand. The closure adds every routine a body names, but the allocator's
    (STOP) and the scanner's and expander's, reached only on error's interaction branch: their
    closure, the INPUT SIDE, is reported apart.
  - **Its numbers** [M: `twin/G.txt` l.1-27]: 568 globals declared; 223 assigned in the
    closure, 208 [L] and 15 [I], 15 of them input state `<A>` (a mark version 12's alignment
    read, which no clause reads now); 4 eqtb assignment sites; 124 layout routines and 19 on
    the input side; the recall check over 1333 body lines with `:=` (floor 1000), 1742 `:=`,
    1729 kept and parsed, 13 blanked (3 in comments, 2 meta, 8 in module names), the two
    lexers agreeing on all 8012 `:=` of the file. Version 12's scan, rooted at every layout
    routine and what runs downstream (19 roots), listed 453 of 568 globals; under version 13
    what runs after a return is the twin's own run, so it is no longer scanned.
  - **The checks in the build** (§7). `twin/G.roots` must be G.txt's three header lines (`roots:
    line_break vert_break`, 19 STOP, 13 INPUT routines) in every copy; where pdftex.web with
    the pinned sha256 is found, gscan.py's recall check must pass, G.txt must be its output byte
    for byte, and precision_check.py, sharing no code with gscan.py, must confirm every entry
    (926 of 926, and 6 of 6 eqtb site entries) and find, with its own call graph from G.roots,
    exactly G.json's closure (124 layout and 19 input-side routines, 0 differences) [M: the
    build logs]. The precision check refuses wrong additions; omissions are refused by the
    G.roots comparison (a routine moved into STOP or out of ROOTS) and by the completeness
    check (a callee dropped any other way).
  - **LIMITs**, printed by every build (build.sh l.328-338): the scan reads pdftex.web alone,
    not web2c's change files tied into the built pdfTeX (three tex.ch names taken by hand,
    cited in gscan.py) nor the C library its routines call (`pdf_char_used`, written by
    pdftex.h's `pdfmarkchar` from `pdf_print_char`, pdftex.web l.15708, which is ship_out's and
    outside the narrowed closure; `vf_packet_length`: C-side state G does not list), and since
    version 14, part 3 the line names twin/errs_ch.txt, the change files' error sites listed by
    hand, which nothing checks; and G.roots, gscan.py and G.txt changed together pass, and so do
    twin/errs.txt and precision_check.py (co-located pins, their sha256 lines show it).
- **Review 12's twin findings under version 13**, one line each (§2's table has the rest):
  - R12C-1 = R12W-1 (a decision copied before the next page builder entry escapes): closed in
    Coq by DecRet in SegEnd, `dec_segments_stmt`, `DecAfterBody` and `pass_meaning`; its
    sentinel is Sentinels.v §J.
  - R12C-3 (G.txt's input-state list against (A1)): moot for the definition, since there is no
    alignment; gscan.py's header and G.txt say G is evidence.
  - R12W-2 (token-list contents, the copies axis): moot; `twin` lists no state, and an `\edef`
    of a layout value after a return is the twin's own run.
  - R12W-3 (`pdf_char_used` written from C): applies to G as evidence only; the LIMIT line
    names C-side state.
  - R12W-4 (font and string numbers shift): moot; no definition compares font or string numbers
    across outcomes, and later ones are each outcome's own run's; font_max is in the capacities
    clause. Version 14, part 2a (R13P-3): for D1 the new instances exist already at the return
    (font expansion is inside D1's span), so two D1 returns may differ in them.
  - R12W-5 (iterations of a tail-recursive loop are twins): moot; two iterations are two calls
    from two configurations, never two returns of one call.
  - R12W-6 (init_math's copies in G by name, `\pdfobj`'s out): moot; both are downstream
    computation in the twin's own run, and G defines nothing.
  - R12T-2 (the scan's roots are self-consistency only): applies to G as evidence; closed by
    twin/G.roots and the completeness check, and review 12's pg is a plant row (§7).
- **One grading, by protocol.** PASS and KILL are claims about ONE `same_obs` AND ONE legality
  `lg`, both committed before any battery is graded; Inv follows (`inv_determinedL`).
  Coq cannot force one `same_obs`, but since version 13 nothing a grader could gain by choosing
  two: a PASS member is a KILL under no pair (`pass_excludes_kill`), and the KILL's split names no
  `same_obs`. It cannot force one `lg` either, and there choosing two DOES matter (version 14,
  part 3; review 13's trust item 3): `pass_excludes_kill` holds within one `lg` only, and
  LegalChosen's decisions are among LegalAll's (by construction since version 15: ChosenDec holds
  legal decisions only and both use the same dictated run, AI0c.v §3, `dout` (e); prose, not a
  Coq check), so a document can be a
  PASS member at LegalChosen and a KILL at LegalAll (a split only LegalAll's decisions make). The
  other way it cannot, given the subset as a premise: a LegalAll PASS member is a KILL at no
  LegalChosen pair (`pass_excludes_kill_chosen`, Proofs.v §Mono, under `ChosenSub`). The grading
  protocol fixes `lg` with `same_obs`.
  - **The old route is closed.** Review 6's verifier proved both statements on one document,
    on version 6, with one `same_obs`: PASS under Inv := Reached and the KILL under Inv :=
    True [M: `review6/verify/completeness-R6C-3-matter/m/Both6.v`, `pass_and_kill_at_once`, as
    `review6/confirmed.md` R6C-3 vote 1 reports]. Two different invariants cannot both be
    admissible (`inv_determinedL`).

AI-7's criteria should therefore say, as a definition the size of `Interp.v`, that R's
stores are a subsequence of an instrumented exec's trace, at labelled program points.
Every `push_input`/`pop_input` must be its own event, and every argument scan's
tokenization must be recorded. With those labels, `dispatch`, `scan` (its flag included),
`pb`, `lev`, `dcall`, `dret` and `dout` could be defined rather than trusted. Review 4's faithfulness lens
checked that a statement-level step* can meet `lev_coherent_stmt`:
- `input_ptr` changes only by one, in push_input and pop_input;
- every cleanup loop pops one level per iteration;
- only call statements both pop and push [R].

**The checker.** These are trusted: Coq's kernel and coqchk, at 8.18.0, and the
implementations of the `Primitive` integers, floats and arrays (the 27 assumptions the
audit finds [M: §7]).
- **Coq's standard library definitions that the statements reach** (version 11; review 10,
  R10T-2). Stage 4a stops at the `Coq.*` names the statements reach (`List.In`, `Forall`,
  `clos_refl_sym_trans`, the `Z` operations, `PArray`, ...), so their definitions are part
  of what the statements mean, and nothing pins them [R: build.sh l.1058-1069].
  - build.sh unsets `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF`,
    points the XDG data directories (which coqc adds to its load path) at an empty
    directory, and fails unless `coqc -where` and `coqchk -where` are the opam switch's
    `lib/coq`, which it prints (build.sh l.69-93) [R].
  - Stage 4b prints one sha256 over the sorted (path, sha256) of every `.vo` file of the
    libraries the reached `Coq.*` names come from and of every library they load, and of the
    three `.v` files the primitive whitelist is read from (build.sh l.1058-1102) [R]. Nothing
    compares it: a changed library file shows only in that line (a LIMIT, §7). Where a
    reached library's definitions name another library's, the search does not follow them,
    so the line covers what those libraries load, not only the libraries themselves [I].
  - The primitive whitelist (stage 4) is read from the library's `.v` sources, which
    nothing ties to the `.vo` files Coq loads: a line `Primitive array_ext` added to a copy
    of `PArray.v`, even inside a comment, lets an AI0c constant that uses the axiom
    `PArray.array_ext` end ALL OK, the audit counting 28 assumptions among 60 Primitive
    declarations, and only stage 4b's sha256 line (with the two `-where` lines, which name the
    copy) shows it [M: plant L_stdlib_whitelist, `~/.cache/lp-ai0c/v11/plants/summary.txt`].
- **h2/coq.** Its `Syntax.v`, `Values.v` and `Interp.v` are part of what AI0c.v's statements
  mean, since AI0c.v Imports them after Coq's List (review 7, R7F-3).
  - They are pinned by their sha256 in `h2.sha256` before they compile.
  - Wherever git sees `f4f50725`, `h2.sha256` must be that commit's blobs. In the
    repository's own checkout, `git diff f4f50725 -- h2/coq` must also be empty (build.sh
    l.95-118, l.137-176).
  - A copy where git cannot see `f4f50725` trusts `h2.sha256` itself, and its last line
    says so (plant H2_both, §7).
  - Since version 15 (review 14, R14T-1), PS is exactly those three files: they compile alone
    in a fresh directory, which every `-Q ... PS` names, and stage 4a refuses a reached PS
    name whose library is not PS.Syntax, PS.Values or PS.Interp. Version 14 mapped all of
    `h2/coq` as PS, so an unpinned library there (untracked, or an ignored `.vo`) carried a
    pin's meaning with the build ALL OK (review 14's PL1; rows V15_PL1_archive and
    V15_PL1_clone, each with BARE layers showing which check catches it).
  - The grep belt reads only the ai0c files: a change in `h2/coq`'s three files fails at the
    pin first, and no other `h2/coq` file is read.
- **Stage 4a.** The search trusts Ltac2's `Constr.Unsafe.kind` to list the constants,
  inductives and constructors an elaborated term names, `Std.eval_cbv` with one constant to
  unfold and every other reduction off to give that constant's body, `Ind.data` to list an
  inductive's constructors, and Coq's `Search is:Field` to tell record fields from other
  constants (build.sh l.816-1056) [I]. A field `Search is:Field` lists is exempt from an
  equation only when its body is a plain projection, `fun <params> r => match r with <ctor>
  x1 .. xn => xj end`, and the search fails on a let in any reached inductive's or
  constructor's type (version 11; review 10, R10T-1). Version 10 exempted every field, and a
  manifest field `w_pass_io : ... := fun d fs => w_next_pass (w_doc_io d) fs`, through which
  pass_io no longer cleared the job's outputs, ended ALL OK with Check.v byte for byte the
  same, in a git-visible clone too (review10/trust/mfB) [M: review 10]: its body is a let
  in the constructor's type, which conversion erases where unused, so World's eliminator
  binding did not pin it. Version 11's plants refuse mfB at the belt (in an archive and in a
  clone), with the belt out at the let check, with that out too at the plain-projection
  check (every World field then needs an equation), and end ALL OK only with all three out
  (rows R10T1_mfB, _git, _L2, _L3, _L4) [M: `~/.cache/lp-ai0c/v11/plants/summary.txt`].
- **Stage 4c** (version 13; review 12, R12T-1; build.sh l.1104-1154) trusts Coq's `Scheme`
  command to generate the default scheme of each reached inductive, and Ltac2's
  `Constr.equal` on the two types; it compares types, not bodies, which the eliminator's
  binding then pins [R]. A `Scheme ... Minimality` for a CoInductive does not fail, so it
  is the type comparison that refuses review 12's pob [M: `~/.cache/lp-ai0c/v13/p3/scheme/`].
- **The sha256 lines** use perl's Digest::SHA.

**Checked.**
- `lev`'s depths against the stack's height: `lev_coherent_stmt`, and `HeightStep` on every
  step from Inv.
- The kernel's pops against `lev` (`popped_exact_stmt`).
- `ObsAdmissible`'s four bounds relative to `twinD` under pdfTeX_L, Inv closed under the jump
  from a call, and that they can be met together (`lreached_admissible`, `keepsD_admissible`).
- What PASS and KILL mean (`pass_meaning`, `kill_of_decision_split`, at either legality and
  both strengths), over pdfTeX_L's jumps from decision calls and its halts inside spans
  (`LStep`, `LEnds`, `doutD`); the forced folds at decision calls (`call_trace`,
  `dec_fold_state`, `lpath_reroot`) and the coverage of every call's outcomes
  (`CallsCovered`, `call_case`, `lmain`); the branching kernel class's fold (`main` over the
  worklist, `fold_one_path`) and the alternative-outcome loop (`over_alts_iff`, `retry_sound`,
  `decider_exact`).
- Each PASS member's body start on every pass (`ReachesBody`) and halting pdfTeX_L
  configurations (`LTwinsHalt`).
- In the build: what each of these refutes (Sentinels.v), and everything §10 needs.
- That a kernel states a pass's triple exactly where it states it, whether rc is 0 where
  it ends the pass with `EndsRc`, and one alternative's where it ends it with `EndsAlt`
  (`kpass_exact_stmt`), and that `retry` reads such a pass as LoopRel does (`retry_sound`).
- That `twin/G.roots` is G.txt's header in every copy; and where pdftex.web with the pinned
  sha256 is found, that `twin/G.txt` is `gscan.py`'s output, that the scan's recall check
  passes, that the precision check confirms every entry, and that the completeness check
  finds exactly G.json's closure (§7); since version 14, that `twin/errs.txt`'s header is
  G.roots' in every copy and that the file is precision_check.py's output where pdftex.web is
  found. Not that the scan reads the program pdfTeX is built from, or the C library it calls
  (LIMITs), nor `twin/errs_ch.txt` (by hand).
- That every pinned eliminator is the scheme Coq generates (stage 4c). Of the equations, stage
  3 refuses (version 14, part 3; review 13, R13T-1) a right side that names its own pinned
  constant; any CYCLE in the pin graph, "the statement of pin X (an equation's right side, an
  eliminator binding's statement, its own inductive left out) names pin Y", so two or more
  equations that name each other (review 13's P1) are refused; and an ALIAS, a right side that is,
  parentheses stripped, one name applied to the fun's own variables only, unless Coq says that
  name is a constructor or an inductive. NOT that each right side IS its definition's body: a
  right side need only be convertible to it, so a text that unfolds or rearranges the body
  passes, and with no cycle every pin's meaning is fixed by Check.v's text, by induction on the
  graph [I]; the build prints the graph's counts (550 pins, 1698 edges, no cycle, 11 aliases, each
  to a constructor or an inductive [M: ~/.cache/lp-ai0c/v14/build-worktree-12b90500.out]).
  The alias refusal also refuses review 10's mfB (a manifest field `w_pass_io`, through which
  `pass_io_eq` reads `pass_io W d fs = (w_pass_io W d fs)`) with the declaration belt, stage 4a's
  let check and its plain-projection check all taken out, where version 13 ended ALL OK, and a
  definition only an equation's written body names (review 10 closure's N_B_only) before stage
  4a's second search [M: rows R10T1_mfB_L2..L4, R11C_T_mfB_L2..L4 and R10C_N_B_only, with their
  `_na` layers, §7].
- That the files stage 1's belts read, SRCS (FILES' .v files, Check.v and mutants/*.v), hold no
  Global command and no option command (Set, Unset, Test, Add, Remove, with or without Local,
  Global or Export) but options.allow's (version 14, part 3; review 13's trust item 13), on the
  comment-blanked text (stage 1). The belts, decl.pl and the option scan read SRCS ALONE; since
  version 16, part 3 (review 15, R15T-1) the rest is covered by stage 4a's LOAD CHECK: every library
  Coq loads with the statements' libraries must be one of FILES or Check under AI0c, PS.Syntax,
  PS.Values or PS.Interp, or a Coq.* library that Locate Library, in that same context, finds as a
  .vo under `coqc -where`/theories, and each of the eleven must load; the build prints the list and
  its count (272: those eleven and 261 of Coq's [M: ~/.cache/lp-ai0c/v16/p3/build-try2.out; the
  baseline measured first, ~/.cache/lp-ai0c/v16/p3/libs/baseline.txt]). So a library outside SRCS
  in the AI0c namespace, which no belt reads (review 15's T3b: ai0c/Ext.v compiled beforehand and
  Required by Sentinels.v, carrying `Global Set Printing Width 77.` and a `#[global] Hint` into
  Check.v while the log still printed "options: no Global command"), is refused at stage 4a in a
  fresh archive and in a git clone [M: rows V16_T3b_archive, V16_T3b_clone, with their BARE
  layers, §7]. What the load check does not cover: a Coq.* library's own content (Coq's, trusted;
  stage 4b's sha256 covers the reached ones' closure). The flags DO reach the requiring
  files: `Global Set Asymmetric Patterns.` (or `#[global] Set`) at the end of Sentinels.v makes
  Check.v's compile fail at stage 0, before any belt, `fold_eq`'s Sel pattern `SelOk _ r` then
  taking one argument too many [M: rows V14_opt_asym, V14_opt_attr; review 13 had read that this
  flag leaves Check.v's patterns unchanged, [R], which is wrong]; the belt rows use `Printing
  Width`, which changes no elaboration (V14_opt_global*, V14_opt_attr_pw).
- That the Check library's constants are exactly the bindings checkv.pl parsed.
- That each Check.v statement elaborates alone.
- That every AI0c object any Check.v statement reaches, through bodies, types,
  constructors and fields, is pinned: each definition, computational or Prop-valued, by
  its equation, and each inductive and record by its eliminator binding; and that every
  pin is reached (stage 4a, §7). The eliminator binding pins a record's fields because no
  reached inductive's or constructor's type holds a let, and each reached field the
  exemption covers is a plain projection: both checked by stage 4a since version 11, and
  the belt refuses a `:=` in a record, class or inductive declaration other than its own
  (build.sh l.388-468). A reached field that is not a plain projection needs its own
  equation.

## 6. What remains open in these statements

**The owner's decisions, as they now stand** (version 15; brief §5). Each decision below SELECTS
among statements that are all proved, or records a measurement; none redesigns anything. Open for
the owner: the legality and, for LegalChosen, its parameter list (axis 1); whether a KILL may rest on
the cause alone (R12K-2); whether to drop `same_obs` and `ObsClosed`; and whether to keep the font
and string numbers LIMIT (since version 16 with the transcript read back, and one residual of the
resolution, `dout` (f)). Settled by the definition, not left to the owner: the too-full page's
forced fire (below); since version 16 (review 15, R15K-1; brief §1 (b)) the capacity exclusion
(below), which the owner may override.
- **Axis 1: legality** (`Legality`, AI0c.v §3; since version 15 its ONE definition is `dout`'s
  prose there, items (a)-(h), §1.7 "dout by decision"; brief §1). Which decisions at a decision
  call are legal, so which outcomes `dout` gives:
  - **LegalAll** (the large set of outcomes; `dout` (d)): every LEGAL decision, as data (`dout`
    (a)), each run DICTATED with the document's own values: any pass and any legal breakpoint
    sequence, hyphenated or not, with every forced break; any page break (a champion recorded on
    the current page, fired at it or at any later breakpoint up to the first too-full one, a
    forced penalty and a too-full page always firing);
    any insertion whole or split at any legal point; any split point; up to the first forced
    break where the code stops there. That includes layouts pdfTeX would not choose under the
    document's own `\tolerance`, `\looseness`, `\vsize` and so on. The KILL counts a split that
    only such a layout produces, and PASS must cover such layouts and their halts.
  - **LegalChosen** (the smaller set; `dout` (e)): the legal decisions pdfTeX's own code ARRIVES
    AT from the call with the owner's listed parameters set to SOME values, each run DICTATED with
    the document's own values; the run under those values only names the decision (its errors
    recovered as nonstopmode recovers them, touching nothing else). So every LegalChosen outcome
    is a LegalAll outcome BY CONSTRUCTION, which version 14's run of the span under the changed
    parameters was not (review 14, R14K-1, R14P-3). The KILL fires less often and PASS is easier.
    Which parameters may vary is part of the decision. THE LIST is `dout` (e)'s, one list
    (version 16; review 15, R15P-3: version 15 described it two ways here and there): pdfTeX's
    integer, dimen and glue parameters (e-TeX's and pdfTeX's included), `\parshape`, and for D2
    the frozen page specifications page_goal and page_max_depth (pdftex.web l.28008). The owner may
    shorten it (say to the cost parameters alone); what each listed parameter CAN MOVE at all, per
    call kind, so that no list is read as wider than it is [R: `dout` (e);
    `~/.cache/lp-ai0c/v16/design/params.txt`, the parameters each span's code reads]:

    | call | listed parameters that can move a decision | read there but moving none |
    |---|---|---|
    | D1 (line_break) | `\pretolerance`, `\tolerance`, `\emergencystretch`, `\looseness`; `\linepenalty`, `\adjdemerits`, `\doublehyphendemerits`, `\finalhyphendemerits`; `\hyphenpenalty`, `\exhyphenpenalty`; `\hsize`, `\hangindent`, `\hangafter`, `\parshape`; `\leftskip`, `\rightskip`, `\parfillskip`; `\lastlinefit`; `\pdfadjustspacing`, `\pdfprotrudechars`; `\uchyph` (through hyphenate's output, whose decisions ChosenDec leaves out) | the penalties post_line_break puts between lines (`\interlinepenalty`, `\clubpenalty`, `\widowpenalty`, `\brokenpenalty`, e-TeX's arrays), pdfTeX's line-height dimensions, the tracing parameters |
    | D2 (a) (champion and fire) | page_goal alone (the page's badness, l.28255-28262) | `\tracingpages` (l.28263), which only prints (version 16, part 2; review 16, R16R-4: part 1 said none); pi is the node's value (l.28254) and insert_penalties the insertions' float_cost (l.28311), which `\floatingpenalty` set when the `\insert` was read; page_max_depth is read at contribute (l.28158, l.28226-28228), after the return; `\vsize` only by freeze_page_specs, before the call |
    | D2 (b) (an insertion whole or split) | page_goal alone (l.28313, l.28367) | `\tracingpages` (l.28373) and, through vert_break (l.28371), `\ignoreprimitiveerror` (l.27694), which decides only whether its error halts (R16R-4); count(n) and dimen(n) are registers, height(p) and depth(p) the insertion node's; page_max_depth is not read |
    | D3 (vsplit) | `\splitmaxdepth` alone (vert_break's d, l.27742) | `\ignoreprimitiveerror` (l.27694), as in D2 (b) (R16R-4); the `to` dimension is input |

    So any list moves D2 only through page_goal and D3 only through `\splitmaxdepth`; with the
    dimensions D1's choice comes close to LegalAll's. A parameter's effect on the run ITSELF is no
    outcome, only its effect on the decision: the widths `\hsize` packs, the `\parfillskip`
    `\lastlinefit` sets, `\leftskip`'s infinite-shrink error, the extent `\splitmaxdepth` gives
    vert_break's scan [M: `~/.cache/lp-ai0c/v15/design/cases.md`, w0/w1, lfa/lfb, ls0/ls1,
    vs0/vs1: no split from any of them]. `\hyphenpenalty` and `\exhyphenpenalty` also decide
    which discretionaries are breakpoints, so a value below 10000 where the document's is at or
    above it can decide a break no legal decision has, and a value above -10000 where the
    document's is at or below it can skip a forced one (review 15, R15CH-7); a larger page_goal
    can decide not to fire where the document's page is too full, and a positive
    `\emergencystretch` where the document's is not can decide the emergency pass, which is not
    legal there (review 15, R15A-4); ChosenDec leaves each such decision out (`dout` (e)).
  - **A too-full page** (`dout` (a), D2; brief §1 (a); review 15, R15A-1, R15CH-1). Settled in
    version 15's part 2, reversing part 1: under BOTH legalities a champion test where the page is
    too full, or carries insert_penalties of 10000 or more (c=awful_bad, pdftex.web
    l.28257-28262), FORCES the fire, as pdfTeX's code does, and a fire is legal only where the
    decision records p or least_page_cost<awful_bad at the call. Part 1 let c=awful_bad force
    nothing under LegalAll (for the consistency with D1's overfull lines and D3's splits past the
    too-full point) and asked for "a champion recorded on the current page"; review 15 found two
    faults in that. (1) The legality was not a property of the configuration: with a record at
    c=awful_bad left unfired, least_page_cost cannot tell "no champion" from "a champion", and
    read through best_page_break it let a fire break at a node the output routine had put back
    from the previous page, with that page's best_size [M premise: review 15's
    `~/.cache/lp-ai0c/v15/dcheck/all/tex/stale2.tex`, re-run in `~/.cache/lp-ai0c/v15/coq/dcheck/`:
    `out1` packs `\ht255=80.0pt`, page 1's goal less its insertion, and page 2's champion tests
    include `t=61.234` again, the glue `\unvbox255` moved back]. (2) A LegalAll page then grew
    without bound between forced penalties, and build_page's unchecked int32 sums (l.28220,
    l.28251) passed 2^31 sp, Stuck in R's arithmetic (h2/coq Values.v l.337-346), so every
    document with more than 32768pt of material between forced penalties (about 55 pages, where
    LaTeX's float output re-contributes held material) was GRAY at LegalAll [M: review 15's
    f4_sum.tex, re-run there: 2700 lines give `\ht0=32392.30554pt`, 2800 give
    `\ht2=-31943.69446pt`]. With the forced fire, `least_page_cost` is reset only by
    freeze_page_specs (l.28010) and set only at a record (l.28266), so least_page_cost<awful_bad
    holds exactly where a champion was recorded on the current page, and a LegalAll page ends
    at the first legal breakpoint past its too-full point, as pdfTeX's own does. What is given
    up: a page broken AFTER its first too-full breakpoint (at the document's own page_goal),
    which pdfTeX's code decides only under a larger page_goal. D1's overfull lines and D3's splits
    past the too-full point stay legal: one paragraph's or one box's material. NOT LEFT TO THE
    OWNER: §1 (a) asked to settle it, and part 2 did; the owner may reverse it only with another
    statement of the fire's legality as a property of the configuration, which part 1's reading
    lacked.
  - **The capacity exclusion** (version 16; review 15, R15K-1 HIGH; brief §1 (b); AI0c.v §1
    `CapErr`, §10c; Sentinels.v §O). SETTLED HERE, with its reason, for the owner to override.
    pdfTeX's own line-break search leaves state behind that the dictated run of its own decision
    does not: main memory's high-water mark (lo_mem_max, grown by the search's break nodes,
    never shrunk) and its free list; the expanded font instances it loads for candidate lines it
    never chooses, with their font numbers, font memory, strings and pool, and a base font's
    PDF-memory arrays; and the transcript of its feasible breaks (`dout` (f), the list searched,
    not assumed: `~/.cache/lp-ai0c/v16/design/persist/readers.txt`). Later code reads that state
    through the cumulative capacities, so pdfTeX's own outcome (OwnOut) and its own decision's
    dictated outcome could be graded differently on ONE layout, through an overflow, and version
    15's KILL counted that as a split [M: review 15's own4370.tex/tol200_4370.tex, the same layout,
    rc 1 at "! TeX capacity exceeded, sorry [main memory size=5000000]." inside line_break against
    rc 0; ao70/al70, the overflow in a later `\edef`, after the return; re-run in
    `~/.cache/lp-ai0c/v16/design/repro/results.txt`]. Version 16 makes `DecisionSplit` and
    `DecisionSplitV` refuse any pair either of whose graded continuations has a PASS whose first
    error is `CapErr`'s (`NoCapOut`: the split pass and every pass the protocol runs after it;
    part 1 read the graded, last pass's, first error alone, and review 16's mp/ overflowed on the
    split pass and failed differently on the next two, R16S-1 HIGH [M: re-run,
    `~/.cache/lp-ai0c/v16/coq/verify/mp/results_mine.txt`]): overflow's message line ("TeX
    capacity exceeded, sorry [<name>=", after any prefix) for main memory, the pool, the strings,
    font memory, font_max, font_mem_size and PDF memory, or read_font_info's "Font ... not
    loaded: Not enough room left.", each compared after print_char's new-line substitution (part
    2: review 16's R16S-2, R16S-4, a `\newlinechar` among the bytes and the installation's
    file_line_error_style each defeated part 1's "! "-anchored test) [M: each provoked by a tiny
    constructed file, the message line's bytes as the transcript and 15c59737's
    `first_error_block` hold them, `~/.cache/lp-ai0c/v16/design/tex/caps/results.txt`; the
    new-line and file:line forms in `~/.cache/lp-ai0c/v16/coq/verify/caps/r2/` and `fle/`]. So no
    KILL rests on a cumulative capacity, in either direction, and such a document is GRAY
    (`cap_gray`; `cap2_no_split`, the two-pass case), as AI-5's clause already makes it never
    READY. THE READING OF EVERY OVERFLOW SITE of pdftex.web (37, each
    `overflow("...")` line) is `twin/caps.txt`, which build.sh checks byte for byte against
    pdftex.web, for completeness, and against AI0c.v's bytes; the rule is that a capacity is IN iff
    pdfTeX's own search, or a dictated run, can consume it differently from another run of the same
    layout (the search's persisting state):
    - IN: main memory (get_avail, l.3127; get_node, l.3224: the search's nodes grow lo_mem_max,
      l.3240-3242), the pool (str_room, l.1322) and the strings (make_string, l.1333; end_name,
      l.12217: the instances' names, l.17408, l.17420, l.17535), font memory (find_font_dimen,
      l.13527), font_max and font_mem_size (auto_expand_font, l.17419, l.17446; copy_font_info,
      l.17880, l.17912: the instances' numbers and words), PDF memory (pdf_get_mem, l.15327: a base
      font's first instance, l.17469-17474), and read_font_info's room error (l.13215-13216,
      l.13228-13236);
    - OUT, ordinary outcomes counted as layout: the stacks and buffers the spans reset or do not
      use (the input buffer, l.1176, l.6792, l.8322, l.9137, l.38705; the semantic nest, l.5030,
      which line_break pops; the save stack and grouping levels, l.7100, l.7128; the input stack
      and text input levels, l.8202, l.8320, pushed only on error's interaction branch; the
      parameter stack, l.9365; the expansion depth, l.38961; push_node's hlist_stack, a pdf_error,
      not an overflow); the hash (l.6590: the spans make no control sequence, an instance's
      font_id_text being its own frozen slot, l.17422) and the primitive table (l.6657); ship-out's
      buffers, stacks and tables (l.15376, l.15663, l.16792, l.16812, l.18288, l.18422, l.36503),
      filled by what is shipped or by the document's own primitives; the hyphenation tables
      (l.26980, l.27073, l.27076, l.27287, l.27460), filled by `\hyphenation` and INITEX's
      `\patterns`. tex.ch's own overflow sites (hash size, expansion depth, exception dictionary,
      pattern memory ops per language; tex.ch l.1397, l.1411, l.1571, l.2977, l.2991, l.3109,
      l.3114) are the same names, all out [R, by hand].
    CONSERVATIVE (GRAY, never a wrong KILL): a document's own `\errmessage` with those bytes (its
    message line is "! " + its text + "." too [M: the same results.txt, errmsg]), and any message
    holding those bytes after its prefix; a genuine layout split whose graded continuation also
    overflows such a capacity on some pass. `dout` (g) keeps trusting OUT, for the PASS, a decision
    outcome that overflows where pdfTeX's own does not; the KILL side is now checked in Coq. The
    OTHER readers of the persisting state, font and string numbers, the transcript read back by
    `\openin` [M: `~/.cache/lp-ai0c/v16/design/tex/logread/results.txt`: one layout, 39957
    against 1799 log lines read back, rc 1 against rc 0], and since part 2 the instances' NAMES
    and the pool's silent bounds (review 16, R16S-3, R16S-5; below), are not excluded: the
    numbering LIMIT, an owner item. CapErr WIDENED to every overflow (brief §9's row) would make
    more documents GRAY and no KILL wrong: what it would wrongly exclude is a genuine layout split
    graded with an overflow of a capacity the spans reset (say the input stack or the save stack,
    under one layout's continuation), which no sentinel here states (proving a message is NOT
    `CapErr`'s needs a decision procedure over every prefix and new-line character): disclosed,
    not measured [I].
  - **Both are proved.** `pass_meaning`, `kill_of_decision_split` and every other theorem about
    pdfTeX_L are stated for ANY legality and never inspect it; the instances are written out
    (`pass_meaning_all`, `pass_meaning_chosen`, `kill_of_decision_split_all`,
    `kill_of_decision_split_chosen`, `kill_v_of_decision_split_all`,
    `kill_v_of_decision_split_chosen`, Proofs.v l.4694-4734), and every sentinel theorem is stated
    for every `lg` (the toys' `dout` ignores it). The decision picks which instance part (3)
    grades at, and, for LegalChosen, which parameters vary. A legality also fixes which HALTS are
    outcomes: under LegalAll the halt of any legal decision's dictated run (review 13's vs0 at the
    split point null, hy0 hyphenating, review 14's hz0 breaking after its deep box), under
    LegalChosen the halts of the chosen decisions' dictated runs (hy0 under `\pretolerance` or
    `\looseness=-1`, hz0 under `\looseness`) and, under both, a halt pdfTeX's search raises
    evaluating a candidate (`dout` (f)) [M: cases.md]. Version 15 no longer counts vs0's halt
    under `\splitmaxdepth` (version 14 did): every value of it decides the same split point, and
    its effect on the scan is no outcome [M: cases.md]. PASS and KILL are graded at one legality
    (§5, "One grading").
  - **What the choice gives for free** (version 15, part 2; brief §1 (i); Proofs.v §Mono, §1.7),
    given `dout` (e)'s subset, `ChosenSub`, as the premise: a KILL at LegalChosen is a KILL at
    LegalAll, under every pair admissible there (`kill_mono`, `kill_v_mono`); a PASS member at
    LegalAll is never KILLed at LegalChosen (`pass_excludes_kill_chosen`); a LegalAll treatment
    and its meaning hold at LegalChosen (`treatment_mono`, `pass_meaning_mono`), and a LegalAll
    PASS is a LegalChosen PASS under a LegalChosen-admissible pair inside LegalAll's
    (`pass_stmt_mono`). So grading at LegalAll is the STRONGER claim for PASS and the weaker one
    for KILL: choosing LegalChosen keeps every LegalAll PASS (under its own pair) and KILLs no
    LegalAll PASS member; what it can change is LegalAll's KILLs and GRAYs, each of which may
    become a PASS, stay or turn GRAY. What does not come for free: the PAIR. No (Inv, same_obs)
    is admissible at both legalities wherever LegalAll reaches a configuration LegalChosen does
    not (`adm_both_reach`), so each legality's PASS and KILL are stated over its own pair (§5,
    "One grading").
  - **Font and string numbers** (version 15, part 2; review 15, R15A-2; `dout` (f)). pdfTeX's own
    search loads expanded font instances for lines it never chooses (\pdfadjustspacing>1,
    \pdfprotrudechars>1, microtype's default), which the dictated run of its own decision does
    not, so later font and string numbers differ [M: review 15's fz_own rc 0, fz_sim rc 1]. A
    document whose graded outcome reads such a number after such a paragraph can show a split
    between pdfTeX's own outcome and its decision's, on ONE layout: a KILL for a reason other
    than layout, which this version does NOT exclude (build.sh's `dout: LIMIT` line). The
    alternatives, for the owner: define D1's dictated run to make pdfTeX's own search's
    instances first (it would also make every decision's run halt where pdfTeX's own search
    halts, which the resolution of `dout` (f) does not ask), or exclude such documents from the
    tier. Recommended: keep the LIMIT; only a document comparing font numbers sees it [I].
    VERSION 16 (brief §1 (a); `dout` (f), its persisting state SEARCHED,
    `~/.cache/lp-ai0c/v16/design/persist/readers.txt`): the same class has two more members, in
    this LIMIT now and in build.sh's `dout: LIMIT` line. (1) THE TRANSCRIPT: under
    `\tracingparagraphs>0` pdfTeX's own search writes every feasible break to the log, its
    decision's dictated run B's alone, and a document can read its own log back by `\openin` [M:
    `~/.cache/lp-ai0c/v16/design/tex/logread/results.txt`: one layout, the page's content stream
    byte for byte equal, 39957 against 1799 lines read back, rc 1 against rc 0 through an
    `\errmessage` on the count]. (2) ONE RESIDUAL of `dout` (f)'s resolution by property: where
    every line pdfTeX's search evaluated from an edge had a zero shortfall, a dictated run may
    load first an instance of that edge's font (a `\efcode` other than 0 and 1000, no
    autoexpand: a TFM per instance) and halt earlier at read_font_info's error, so pdfTeX's own
    halt before deciding may be no dout outcome [I, not measured]. The capacities, the third
    reader of that state, are excluded in Coq instead (the capacity exclusion, above).
    VERSION 16, PART 2 (review 16, R16S-3 MEDIUM, R16S-5 LOW; `dout` (f)): two more readers, in
    this LIMIT and build.sh's `dout: LIMIT` line, not excluded. (3) THE INSTANCES' NAMES:
    tfm_lookup (l.17500-17525) finds a loaded font by name and size alone; new_font never reuses
    an expanded font, so a later `\font` of the same name and size is a second base font [M:
    review 16's fname/: after `\pdffontexpand\c`, `\font\d=cmti10` gives `\ifx\c\d` false]; when
    it is expanded, load_expand_font's lookup HITS the search's instance and copy_expand_params
    REBINDS it to the second font's step and `\lpcode`, `\rpcode`, `\efcode` arrays (l.17536,
    l.17544, l.17465-17499), relinking it into that font's chain (l.17591-17593), so a later
    paragraph in the first font reads the second's codes [M: review 16's share/, re-run in
    `~/.cache/lp-ai0c/v16/coq/verify/share/`: P3's line 2 ends "...qbbaaa" with glue set -0.87115
    after pdfTeX's own P1 against "...qbb" with 0.28287 after its stand-in; without the second
    font the P3 boxes are identical]; inside one paragraph holding both fonts, which base font an
    instance is bound to follows the order of the loads, so D1's packed lines could differ too [I,
    not measured]. (4) THE POOL's SILENT BOUNDS: print_char drops a character when the pool is
    full (l.1643) and show_token_list is bounded by pool_size-pool_ptr (tokens_to_string,
    l.15782-15786; the PDF literals, specials, colour stack and `\pdfsetmatrix`), while
    expand_font_name makes the instance's name with no str_room (l.17398-17408): within the
    instances' few tens of bytes of a full pool, a later string is cut short with no error [R].
    For the owner: the same two alternatives as above; excluding (3) would refuse a split in a
    document that expands two base fonts of one name and size, which the statements cannot see
    (Doc is bytes); (4) needs a pool within a few tens of bytes of full, which a document past
    AI-5's bound is outside the tier for anyway [I].
  - **A split only an unchosen layout gives** [M: my constructed
    `~/.cache/lp-ai0c/v11/p1/tex/ov3.tex`, `ov4.tex`, `ov5.tex` and their logs, local TL2026
    pdflatex]. ov3 sets `\hsize` to the width of `aaaa`, `\rightskip=0pt plus 1fil`, and sets
    the paragraph `aaaa aaa`, then `\ifnum\prevgraf=1 \errmessage{one line}\fi`. pdfTeX breaks
    it into two lines: `[prevgraf=2]`, rc 0, a PDF. ov4 adds `\tolerance=10000 \looseness=-1
    \linepenalty=10000 \emergencystretch=100pt`, every cost parameter pushed toward fewer
    lines: still `[prevgraf=2]`, rc 0. ov5 widens `\hsize` by 30pt instead: `[prevgraf=1]`, `!
    one line.`, rc 1. RE-DERIVED under version 15 [M: `~/.cache/lp-ai0c/v15/design/cases.md`,
    re-run there]: the one-line layout of ov3's paragraph is the dictated run of δ = (P1, false,
    (final)), the start node kept active past the space, which is not in B (l.25223 dictated
    FALSE there); with the space made no breakpoint (`ov3_d1.tex`) it gives `[prevgraf=1]`, rc 1:
    a LegalAll split. No value of the cost parameters records that line [R: at the final break
    the start node's line is overfull, no cost value gives it shrink, and the start node is not
    the last active node, so l.25284's artificial case does not apply and l.25288 deactivates it
    unrecorded], so LegalChosen with the cost parameters only has no such split; with `\hsize`
    among them, ov5's decision (one line) is in ChosenDec, and its dictated run packs that line
    at ov3's own `\hsize`, overfull: rc 1 again (`ov3_d1.tex`'s run). Review 14's ovneg1
    (R14P-1) is the same shape, a one-line layout that fits, which version 14's LegalAll lacked
    because l.25223 deactivated the start node at an overfull candidate: under version 15 it is
    the dictated run of (P2, h, (final)), rc 1 [M: `ovneg1_d1.tex`], a LegalAll split; no cost
    value gives it [R]; `\hsize=120pt` decides it [M: `ovneg1_cH.tex`, `[prevgraf=1]`], a
    LegalChosen split with `\hsize`.
- **R12K-2: may a KILL rest on the cause alone?** The oracle grades (rc, PDF written); the cause
  rides beside it (`15c59737:scripts/tools/_oracle.py` l.2290-2311, first_error_block: "A
  DIAGNOSTIC, NOT EVIDENCE"). Version 13 stated both strengths, and versions 14 and 15 keep them over call outcomes: `ai0c_kill_v_stmt` over
  `DecisionSplitV` (the graded verdicts differ) and `ai0c_kill_stmt` over `DecisionSplit` (the
  verdict or the cause differs), each with its kill theorem, the first implying the second
  (`kill_v_killL`). Review 12's ce0/ce1 show the difference: lo0 with a footer that errors on
  every pass, at `\looseness` 0 and 1, both VFails 1 false, with the cause's context line
  `l.17 T` against `l.15 S` [M: review 12, `~/.cache/lp-ai0c/review12/killmeaning/tex/ce.out`].
  So any document that fails inside an output routine, footer or float is a cause-only KILL
  candidate [I: review 12's]. **Recommendation (the brief's; the owner decides): YES.** The KILL may
  rest on the cause, because the product promises the exact cause (vision: "provable compile
  verdict + exact cause"), and a treatment that cannot fix the cause cannot keep that promise;
  every KILL is reported with its strength (verdict, or cause only). Every KILL sentinel here
  holds at both strengths, since each split is in the verdict, but one: Sentinels.v §M
  (version 14, part 2b; review 13, R13K-2) is ce0/ce1's shape, a call whose two legal decisions
  fail alike, rc 1 and no PDF, with different first errors. There the cause-strength KILL holds
  (`cm_kill`), the verdict-only KILL fails under every pair (`cm_no_kill_v`), and every treatment
  is Outside (`cm_outside`). **So under a verdict-only ruling such documents are GRAY: no PASS can
  list them, since no treatment decides them, and no KILL fires** (`cm_gray`, Sentinels.v
  l.6304). A verdict-only ruling therefore does not turn cause-only splits into PASSes: they stay
  undecided, outside both answers, and the product reports neither a verdict nor a cause for
  them. That is one more reason for the recommendation above [I].
- **Drop `same_obs` and `ObsClosed` from PASS and KILL?** (version 14, part 2a; brief §2: record
  it as an owner decision, do not drop it) [M: plants, `~/.cache/lp-ai0c/v14/p2a/plants/summary.txt`,
  `meas.py`]. With the jump at calls and CallsCovered, version 14's `pass_meaning` and
  `kill_of_decision_split` (both strengths, both legalities) were measured by four plants, each
  changing AI0c.v only and deleting, never admitting, every failing declaration of Proofs.v's
  version 14 block that is not one of them:
  - `ObsClosed` made True (its body `forall c c', Inv c -> Inv c' -> same_obs c c' -> LHalts c'
    -> True`, so that it keeps its parameters): the meaning theorems build, Print Assumptions
    primitives only; only `obs_closed_of_halts` fails. NOT USED.
  - `adm_obs_upper` made True: they build; `same_obs_off_dec`, `keepsD_admissible` and
    `lreached_admissible` fail. NOT USED.
  - every `same_obs` field of `ObsAdmissible` (`adm_refl`, `adm_sym`, `adm_trans`,
    `adm_obs_lower`, `adm_obs_upper`, `adm_keeps`) made True: they build; the three above and
    `eq_not_admissibleL` fail. NOT USED.
  - `ObsAdmissible` itself made True: `pass_meaning` fails, through `inv_reachL`, `call_case`,
    `lmain`, `lpass_exact` and `lloop_sound`. USED, by its Inv fields: `adm_start`, `adm_step`
    and `adm_height` (the stack's height coherent on every pdfTeX_L step, which `main` needs
    after a jump, where `lev_coherent_stmt`, an Obligation over pdfTeX's own runs, does not
    reach), `adm_inv_lower` (Inv closed under the jump) and `adm_inv_upper`.
  So PASS's and the KILL's meaning theorems do not depend on `same_obs` or on γ's closure under
  it: a treatment now abstracts because CallsCovered makes its case at every call cover every
  outcome, not because `same_obs` forgets layout. RECOMMENDATION [I]: drop `same_obs` and
  `ObsClosed` from `Treatment`, `ai0c_pass_stmt` and `ai0c_kill_stmt`, and replace
  `ObsAdmissible` by its Inv part, which `lreached_admissible` shows is met by Inv := LReached
  wherever the stack's height is coherent on pdfTeX_L's steps (one global premise, the same as
  the Obligations' `lev_coherent_stmt` extended to pdfTeX_L). What that would retire:
  `kill_never_under_eqL` is already false under version 14 (a split between a return and a halt
  needs no twin pair), and part (3)'s observer equivalence would no longer be graded by AI-0c at
  all. Not done here: the brief says record it, do not drop it.
  RE-MEASURED ON VERSION 15's TREE (this part) [M: `~/.cache/lp-ai0c/v15/p5/meas/summary.txt`,
  version 14's `meas.py` with version 15's §Mono carries among the targets: `pass_meaning_mono`,
  `pass_meaning_mono_runs`, `kill_mono`, `kill_v_mono`, `decision_split_mono`,
  `decision_split_v_mono`, `pass_excludes_kill_chosen`]: with `ObsClosed` made True the targets
  build, Print Assumptions primitives only, and what fails is about ObsClosed or a Treatment
  (`obs_closed_of_halts`, `obs_closed_mono_sub`, `obs_closed_mono`, `treatment_mono_sub`,
  `treatment_mono`, `pass_stmt_mono`); with `adm_obs_upper` made True they build, and
  `same_obs_off_dec`, `keepsD_admissible`, `lreached_admissible`, `adm_mono` and `adm_both_twin`
  fail; with every `same_obs` field made True they build, those and `eq_not_admissibleL` failing;
  with ObsAdmissible made True `pass_meaning` fails, through the same Inv lemmas as in version 14.
  So the monotonicity carries of the two meanings use no `same_obs` field and no ObsClosed either,
  and the recommendation stands; dropping them would also retire §Mono's `obs_closed_mono`,
  `adm_both_twin` and `adm_mono`'s `same_obs` fields.
  Version 13's item on `adm_obs_upper` (keep the bound, which decides no verdict; §F's
  `wide_reloc_no_flip`, Sentinels.v l.1963) is subsumed: under version 14 no `same_obs` field is
  used either, and the recommendation above would retire the bound with the rest.
- **What became moot** (brief §2, §5):
  - **Version 14's operational readings of the legalities** (version 15; review 14, R14P-1,
    R14P-2, R14K-1, R14K-2, R14P-3). With `dout` by decision there is no list of freed tests to
    choose, and no restore of parameters to define. R14P-3's first route, limiting LegalChosen to
    the cost parameters so that it stays a subset of LegalAll, is moot: it is a subset for every
    parameter list, and the list only says which decisions pdfTeX's code can arrive at.
  - **The capacity policy for other stacks** (version 15; review 14, R14K-5): `dout` (g) decides
    it, only AI-5's four capacities trusted out.
  - **vs0's LegalChosen halt under `\splitmaxdepth`** (version 15): every value of it decides the
    same split point.
  - **The halting-span LIMIT** (version 14, part 2a; review 13, R13P-1, R13T-2, R13P-2, R13C-2).
    Version 13's pdfTeX_L jumped only from a decision RETURN pdfTeX's run had reached, so a
    decision whose span halts the run (vert_break's infinite-shrink error, pdftex.web
    l.27695-27697; char-warning-pdftex.ch's error for `\tracinglostchars`>2; every other error the
    span raises, §1.7) was in no run, and where pdfTeX's own decision halted, no other decision of
    that call was either (review 13's vs1/vs0, fn1/fn0, hy1/hy0, t0/t1 and HaltSpan.v). Version 14
    starts the jump at the decision CALL, and a call's outcomes are its returns AND its halts
    (`dout`, `doutD`), so such a decision is a pdfTeX_L run that ends at the call (`LEnds`),
    `pass_meaning` covers it, and `DecisionSplit` compares it (§1.7). Its sentinels are
    Sentinels.v §L (version 14, part 2b): HaltSpan.v's shape (pdfTeX's own decision halts, another
    returns and compiles: `hl_split_a`) and t0/t1's (pdfTeX's own returns and compiles, another
    halts: `hl_split_b`), each a KILL with a K0 and no PASS (`hl_kill`, `hl_no_pass`), each a
    version 13 PASS under version 13's pdfTeX_L (`hl_pass13`, the kernel folding inside the span
    exactly to pdfTeX's own outcome). What `dout` still trusts out is the capacities clause (the
    first item of the next list), printed by the build as a LIMIT line (`dout: LIMIT`, build.sh
    l.340-344).
  - **Axis 2, copies of a layout value.** Version 11's and 12's twin agreed with c outside
    node lists, G and O_L, so after a copy of a G value made by other code (a document's
    `\count1=\prevgraf`, an `\edef` of `\the\pagetotal`, pdfTeX's `\pdfobj` numbers) the
    configurations had no twin of another layout, and the owner was to say whether G should
    hold copies. Since version 13 the outcomes compared are those of one decision call only, and every copy
    is downstream of a call's return, where every treatment's fold stops (SegEnd's `DecRet`,
    `dec_segments_stmt`) and its case covers every outcome (CallsCovered, version 14): every downstream copy is
    abstracted through the forced fold, which is what reviews 10-12 required. R10F-1 and
    R12C-1 were findings exactly because a copy let exact layout be read; Sentinels.v §J is
    that shape, a KILL under version 13 and, under version 12's fold points, a PASS that
    `pass_meaning` refutes.
  - **Version 12's other owner items:** `mem` out of G's list (its writes were "clause (i)"),
    `param_stack` and `param_ptr` in G rather than input state, and the scan's reading choices
    (debug code dead, `stat` and `init` kept, file variables apart, the allocator's and
    termination macros' own bodies out): G defines nothing now, so none of them changes what
    `dout` relates; they shape only the evidence for `KeepsCall`.
  - **The font-instance capacity clause** is no longer an open choice: AI-5's main-memory
    precedent is applied (below).

**Open in the statements** (version 15).
- **Font-expansion capacity: AI-5's main-memory precedent, applied** (AI0c.v l.934-974, the
  capacities paragraph) [R+I]. A decision can exhaust font_max, font_mem_size or the pool
  inside its own span (post_line_break's hpack makes a new instance per new ratio). But the
  number of instances has a bound no decision moves: `fix_expand_value` clamps a ratio to the
  font's stretch and shrink limits in steps (pdftex.web l.17548-17576) and `get_expand_font`
  makes one only for a ratio not yet loaded (l.17578-17595), so a font has at most
  stretch/step + shrink/step instances, each nw+ni+nk words of font memory (l.17442-17447) and
  one name string (l.17399-17408). As for main memory, the tier admits a document only where
  that bound, compared with the limit itself, fits; then no legal decision overflows, and a
  document past it is outside the tier, never READY. That check is AI-5's to add; nothing here
  makes it, so the capacities clause still trusts it out.
- **Not shown by a sentinel** [M: §7's discrimination table, version 13]: `dr_dec`'s weakening
  alone is refused only by `pass_meaning`'s proof, then the design proofs' shape and Check.v (no
  toy has a hole open across a decision call or return and no page builder entry; §G shows it
  with `dr_page`'s weakening). Version 14, part 2b: the KILL's split conjunct now has a semantic
  sentinel under version 14's class (`sa_kill_without_split`, Sentinels.v l.7068, beside version
  13's class's `rg_kill_without_split13`), and so do SegEnd's DecCall (`hl_cross_not_sound`) and
  `DecAfterBody` at calls (`k14_weak`); `KeepsCall` in `doutD` and the legality's width still
  have none (their weakenings are refused by Proofs.v's `catCall_conflict_unsat` and by the
  statements' shape only). Version 14, part 3 measured it [M: the discrimination rows, §7]:
  - `doutD` without its kept items (V14_doutD_nokeeps*): Proofs.v's `catCall_conflict_unsat`, then
    the proofs that build a `doutD` (Split.v's `split_doutD`, Sentinels.v's `ct_doutD_ret`), then
    Check.v's `doutD_eq`: no semantic sentinel;
  - the legality widened in `doutD` (V14_legal_any*): Proofs.v COMPILES (the meaning theorems hold
    of any `dout`: `dout` is a parameter), then the toys' `doutD` proofs (Split.v's `split_doutD`,
    Sentinels.v's `ct_doutD`), then Check.v: no semantic sentinel, as expected of a trusted field;
  - jumps only from returns (V14_lstep13*): Proofs.v's `lreach_lpath` and `jump_lreach`; with
    `jump_lreach` (false under the plant [I]: a doutD return is no version 13 step from a call that is no return) admitted, every later theorem compiles through it, and
    the next refusals are Sentinels.v's `ct_cr_lreach` (shape) and Check.v's `LStep_eq`; the
    semantic record of the weakening is §L's `hl_pass13` (version 13's PASS holds there);
  - `dr_call` made True (V13_drcall_true*): Proofs.v COMPILES (the meaning proofs do not use it,
    §5), then every design proof (Toy.v's `toy_design` first), then Check.v.
  The other discrimination rows reach a semantic sentinel: the class back to one-segment ends at
  §L's `stuck_outside_gen` and §H (d)'s `krg_obligations`; DecCall out of SegEnd at §L (c)'s
  `hl_cross_not_sound`; CallsCovered dropped at Split.v's `k0_not_covered14` and §L's
  `nb_outside_gen`; DHalt dropped at §L's `hl_split_b` (its chain then meets `hl_split_a`); DecAfterBody on returns
  only at §K's `kk14_not_after`; lt2 at §L's `twins_halt_fails_gen` (then §H (d)'s `rg_pass`); the
  strengths conflated at §M's `cm_no_split_v`; the KILL's split conjunct made True at §M's
  `cm_no_kill_v`.
  VERSION 15, PART 2 (review 14, R14C-1, R14K-4; brief §2), what changed in that list:
  - `doutD` without its kept items NOW HAS a semantic sentinel: Sentinels.v §N (b)'s
    `kc_no_split`, whose statement the weakening makes false (`kc_split_without_keeps` states
    the split it then allows);
  - jumps only from returns NOW REACHES one: §H (d)'s `rg2_meaning` writes its jumps out, so
    review 14's jumpret plant, layered past Proofs.v's lemmas, is refused there (rg2_r1 is
    reached only by the jump from rg_c2, a call that is no return) [measured in part 3,
    below];
  - COut without pdfTeX's own outcome (R14K-4 (b)) has one: §N (c)'s `oo_split`;
  - OutHolds' halt case made True (R14K-4 (c)) has one: §N (d)'s `hv_vacuous`, a kernel meeting
    every Treatment conjunct but CallsCovered that decides READY a document a legal halt fails
    [I: that under the weakening CallsCovered then holds for it, which no theorem here states];
  - STILL NONE, with why: DecisionSplit's LReach made Reach (R14K-4 (a)): every split sentinel's
    call is reached by pdfTeX's own steps, and one reached only after an earlier alternative
    decision of the same pass needs two calls in one pass, which the call family has not (a new
    toy family, more than this part's half day); and `dr_call` or `dr_dec` made True, as above.
    (The legality widened, which part 2 listed here, reaches §N (b)'s `kc_no_doutD`, measured in
    part 3, below.)
  - `dr_page`'s second conjunct (no hole open at a page builder entry; R14C-1's third item, §G
    not ported): UNUSED BY VERSION 14's MEANING THEOREMS, MEASURED [M:
    `~/.cache/lp-ai0c/v15/coq/plants/G_drpage2/`: with that conjunct made True, Proofs.v
    compiles once six version 12 theorems are peeled, `treatment_outside_if_page_split`,
    `kill_of_page_split`, `kill_of_splits`, `kill_iff_split`, `kill_v_of_splits`,
    `kill_v_iff_split` (`peel.txt`): `pass_meaning`, `kill_of_decision_split` and the rest of
    version 14's block compile; the toys then fail at their design proofs' shape (`toy_design`,
    `k0_design`, `khl_design` and the like, which prove the conjunct)]. pass_meaning destructs
    DesignRequirements for `dr_dec` alone (Proofs.v's `pass_meaning`). So it is a
    DesignRequirement as `dr_call` is: a Coq fact about a kernel that no meaning theorem needs.
  VERSION 15, PART 3 (brief §4), MEASURED [M: the plant rows, each a full build of the plant
  candidate f021708e, `~/.cache/lp-ai0c/v15/plants/summary.txt`; the discrimination table
  `~/.cache/lp-ai0c/v15/plants/disctable15.md`; each layer first found by coqc-only trials,
  `~/.cache/lp-ai0c/v15/plants-quick/fix/all.json` and `chain_V15_*.txt`]:
  - `doutD` without its kept items (V14_doutD_nokeeps*5) is refused at §N (b)'s `kc_no_doutD`
    (layer 4: Lkc's call has no doutD outcome, false once KeepsCall is True, the clear-bit return
    then one); `kc_no_split`, which part 2 named, rests on it and compiles once it is admitted;
  - the legality widened in `doutD` (V14_legal_any, dout made True, whose first catcher is now
    §Mono's `doutD_mono`, version 14's Split.v `split_doutD` being row V14_legal_any_v14) now HAS
    a semantic sentinel, the same `kc_no_doutD` (row V14_legal_any_L3: a halt is then a doutD
    outcome of Lkc's call, which asks only its dcall);
  - jumps only from returns (V14_lstep13*5) and review 14's jumpret (V15_jumpret*4, the jump
    also needing dret R c <> None) are refused at §H (d)'s `rg2_meaning` (layer 4, layer 3),
    after Proofs.v's lemmas, §Mono's `lstep_mono` and its split carries, and Sentinels.v's
    `ct_cr_lreach` (shape): the "[I: not yet re-measured]" above is measured;
  - COut := doutD (V15_cout_doutD*5) at §N (c)'s `oo_split` (layer 4), after the proofs that
    destruct COut (shape: every other toy's dout holds pdfTeX's own outcome); vacuous halt
    coverage (V15_halt_vacuous*4) at §N (d)'s `hv_vacuous` (layer 3), after Proofs.v's `lmain`
    and `pass_meaning`; CallsCovered dropped (V14_callscov_true*6) also reaches `hv_vacuous`
    (layer 5), after Split.v's `k0_not_covered14`, §L's `hl_weak` and `nb_outside_gen`;
  - the version 12 class (V13_class12*4, V12_class11*5) at §H (c) ported's `krc14_obligations`
    (Krc14, version 13's one-segment EndsAlt at the return, then meets no Obligations, so
    `rc14_pass` is lost: R12K-1's shape);
  - STILL NONE, each measured and listed with its reason under the table: DecisionSplit's LReach
    made Reach (V15_split_reach*4: Proofs.v's `split_runs`, §Mono's split carries, then every
    split sentinel's proof by SHAPE, each call being reached by pdfTeX's own steps, then
    Check.v's `DecisionSplit_eq`); ChosenSub made True (V15_chosensub_true*3: §Mono's
    theorems, `ct_chosen_sub`'s shape, ChosenSub's pin; every toy's dout ignores the
    legality); `dr_page` back to one conjunct (G_drpage_v10*4: version 12 records, then the
    pin); `dr_call` and `dr_dec` made True (V13_drcall_true*3, V13_drdec_true*4);
  - version 15's §Mono theorems and part 2's kernels (Krc14, Khv) sit in most layer families'
    chains: 51 of version 14's 102 layer rows needed more admitted catchers to reach their
    version 14 catcher (§Mono's `adm_mono`, `adm_both_reach`, `adm_both_twin`, `twinD_mono`,
    `lstep_mono`, `lpass_mono`, `lrunsas_mono`, `ltwins_halt_mono`, `kill_mono`,
    `kill_v_mono`, `pass_excludes_kill_chosen` and the split carries; Krc14's and Khv's
    Obligations, design and DecAfterBody proofs; `rc14_pass`, `rc14_no_kill`,
    `kc_split_without_keeps`, `oo_split`), each named in its row's code (rows15.zsh).
  VERSION 16, PART 2 (review 15, R15K-2, R15K-3; review 16, R16S-1, R16S-2, R16S-4; brief §1 (b),
  §6), MEASURED by coqc-only plants [M: `~/.cache/lp-ai0c/v16/coq/plants/`: `rows/` the plant
  scripts, `chains/` each row's layers (q.sh, chain.sh: the declaration each layer fails at is
  admitted by an axiom in the plant's copy alone, until Check.v), `probes/` a probe per row that
  proves the semantic sentinel's statement FALSE under the plant, compiled against the plant's
  last layer with Print Assumptions free of the plant's axiom, and refused against this tree,
  `probes/results.txt`; full-build plant rows are brief §9's, a later part]:
  - NoCapOut replaced by part 1's last-pass conjunct (V16_nocap_last): after the proofs that
    build a split (shape), refused at §O (b)'s `cap2_no_split` (layer 8), whose statement the
    probe refutes from `cap2_pair`; the conjunct dropped (V16_nocap_drop): at §O's
    `cap_no_split` (layer 13) and `cap2_no_split` (layer 14), both refuted by the probe;
  - part 1's CapErr (V16_caperr_v1), the prefix anchored to "! " (V16_caperr_anchored) and no
    new-line substitution (V16_caperr_nosubst): after `caperr_length` and `cap_msg_caperr`
    (shape), at §O (c)'s `cap_fle_caperr`, `cap_nl_caperr` and `cap_nle_caperr` respectively (the
    probes refute exactly those statements under each plant);
  - each kept item of KeepsCall made True: the input stack's shape at `ks_no_split`, `hist_ok`
    at `kh_no_split`, the lev shape at `kv_no_split`, pb at `kp_no_split` (each at layer 1), the
    dispatch shape at `kd_no_split` (after Split.v's `split_keepscall`, shape), `\endlinechar` at
    `ke_no_split` (after Proofs.v's `endlineCall_conflict_unsat`), `\catcode` at §N (b)'s
    `kc_no_doutD` (layer 2, after `catCall_conflict_unsat`); each probe proves the split the item's
    `?_no_split` denies: R15K-2 answered, every kept item now HAS a semantic sentinel;
  - DecisionSplit's LReach made Reach (V16_split_reach; version 15's V15_split_reach): after the
    split constructions (shape), at §P (b)'s `tc_split` (layer 12), refuted by the probe through
    `tc_no_split_reach`: R14K-4 (a) answered;
  - OwnOut's first return made "any later return" (V16_ownout_reach, review 15's W5): after 26
    proof-shape catchers (every proof that inverts OwnOut's Until, Proofs.v's
    `graded_out_lprotocol` first), refused at §P (b)'s `tc_cout_ret` (layer 27: a return one step
    after its call, false once call 2's return is an own outcome of call 1; `tc_twin_same_pc` and
    `tc_adm_same_pc` rest on it) and `tc_own_first` (layer 28); the probe proves `tc_own_first`'s
    and `tc_twin_same_pc`'s statements false under the plant: R15K-3 answered.
  The summary, each row with its own description, its catchers in order and its probe:
  `~/.cache/lp-ai0c/v16/coq/plants/summary.txt` (14 rows, 14 as wanted).
  VERSION 16, PART 3 (review 15, R15T-1, R15T-2; brief §7, §8, §9), MEASURED by FULL BUILDS of the
  plant candidate 68a2c5ff (tree 46783bf1; this commit's build inputs, NOTE.md aside)
  [M: `~/.cache/lp-ai0c/v16/plants/summary.txt`, 599 rows, all as wanted, WRONG 0: 538 refused, 2 controls ALL OK, 10 SHA and 22 LIMIT rows ALL OK EXCEPT the provenance, 62 BARE rows, 26 of them ALL OK]:
  - version 15's 514 rows ported: 14 moved to version 16's text (Holes.v's header in D1_admitted_comment; the capacities clause's re-wrap in R11C_T_prose; DecisionSplitV's NoCapOut line in the five V14_strengths rows; nokeys's guard, caps.pl holding the same printf, in three tests.txt BARE layers; caps.txt's header in V12_web_repinned; the V15_split_reach script's header), 23 layer rows given the catchers version 16 adds before theirs (Proofs.v's `nocap_graded`, §O's and §O (b)'s pairs and splits, §O (d)'s `save_split`, §P's sentinels; the quick pass and `chainfix16.py`, `~/.cache/lp-ai0c/v16/plants-quick/`), two base rows whose first catcher is now §P (a)'s `kh_no_split` (R9F_warn, R10C_F_warn: warning_issued := 3), each with a `_v15` layer for its version 15 catcher, R11C_T_prose now refused at the errs-citation check (its _L2 the trusted prose's hole), version 15's PL1 _L3 rows now at the load check, five rows' counts (Check's 1376 bindings, the search's 561 definitions and 62 inductives); and 85 new rows;
  - brief §7: review 15's T3b in a fresh archive and in a git clone (refused at the load check;
    ALL OK only with it out, BARE), its T3 (refused at the load check; with it out, at stage 5's
    mutants as review 15 measured), and version 15's PL1 rows' new layer (_L3 refused at the load
    check, _L4 the hole); a file with Check.v's preamble still reads `Printing Width` 77 in T3b's
    tree and 78 in this one [M: `~/.cache/lp-ai0c/v16/p3/repro/r15coq/results_coq16.txt`];
  - brief §8: the errs-citation check (a site's citation deleted, refused, and ALL OK with the check
    out; an errs_ch.txt block's citation deleted, refused) and `twin/caps.txt` (11 rows: a name
    changed and a site line changed, refused in every copy; a site line changed with build.sh's
    keys, the Coq string changed with caps.txt, the three co-located places changed together, an
    out line deleted with the counts and keys, each refused where pdftex.web is found, and, where
    it is not, at Check.v's pin (the Coq string with caps.txt) or a LIMIT row, the caps LIMIT
    line's co-located pins);
  - the Coq weakenings of parts 1-3 as full builds, each family's first layer, the first in each
    later file, its semantic sentinel(s) and Check.v's pin (`genlay16.py` from the coqc-only chains
    on this part's base, `~/.cache/lp-ai0c/v16/plants-quick/chains/`): the conjunct dropped
    (`cap_no_split`, `cap2_no_split`), part 1's last-pass form (`cap2_no_split`), part 1's CapErr,
    the anchored prefix, no substitution (§O (c)), CapErr WIDENED to every overflow (§O (d)'s
    `save_not_caperr`), each kept item (§P (a), `kc_no_doutD`), OwnOut's first return
    (`tc_cout_ret`, `tc_own_first`), LReach made Reach (`tc_split`: version 15's V15_split_reach,
    which had none, now has a semantic sentinel and leaves the no-sentinel list). Each probe
    proves its sentinel's statement false under the plant's last layer, with no plant axiom, and
    fails against this tree (15 probes, part 2's 14 re-run on this part's base and this part's
    `P_caperr_wide`) [M: `~/.cache/lp-ai0c/v16/plants-quick/probes/results16_all.txt`];
  - the per-row table (each row's own description, stage and culprit) `table16.md`, the
    discrimination table and the weakenings with no semantic sentinel, each with its reason,
    `disctable16.md` (both in `~/.cache/lp-ai0c/v16/plants/`).
  - REPRODUCERS [M: `~/.cache/lp-ai0c/v16/p3/repro/`: `cases16.md`, `carriers16.txt`]: version
    15's .tex set re-run byte for byte (255 lines); review 15's killmeaning mem/ (own4370 and ao70
    and the overflowing variants: a KILL in version 15, GRAY now, NoCapOut refusing OwnOut's
    overflowing continuation), passmeaning's ce_own/ce_nonode and part 1's variants (a genuine
    layout split, a KILL at both legalities), the design checks' files (fz_own/fz_sim: a KILL
    through a font number, the disclosed LIMIT, which NoCapOut does not refuse), each with the
    deciding decision or why none at each legality; version 14's 122 Coq reproducers' statuses
    and first errors byte for byte version 15's; HaltSpan14.v, review 14's HS14.v and
    RcPort14.v fail at version 16's NoCapOut conjunct and are ported (HaltSpan16.v, HS16.v,
    RcPort16.v: compile, Print Assumptions primitives only), the rest compile as they are.
  - THREE BUILDS of the candidate 68a2c5ff, whose build inputs this commit's are (every tracked file of
    ai0c and h2 but NOTE.md; checked file by file before the worktree build): the worktree ALL OK,
    a fresh git archive ALL OK EXCEPT the two provenance items, a git clone --shared ALL OK, each rc
    0; each log's 28 sha256 lines are the candidate's files; the worktree's and the clone's logs
    differ only in their rc line, the archive's also in the two provenance lines; 815 heads, 623
    pins, 561 equations, reach exact, 272 libraries loaded (the eleven and 261 of Coq's), the
    audit's 3677 constants with 27 assumptions, all Primitive [M:
    `~/.cache/lp-ai0c/v16/build-worktree-68a2c5ff.out`, `build-fresh-archive-68a2c5ff.out`,
    `build-clone-shared-68a2c5ff.out`; `~/.cache/lp-ai0c/v16/p3/three.zsh`].
- **LTwinsHalt in version 14: carried twice, so lt2 alone is caught by CallsCovered** (version
  14, part 2b; review 13, R13C-1; brief §4, a DEVIATION). The brief asked for §A ported with "under
  review 13's lt2 weakening PASS holds". Under version 14 that is false, and Coq shows why: on
  Sentinels.v §A ported's d0, whose first pass reaches by the jump a return whose run is Stuck,
  every treatment is Outside (`sa_outside`, through `stuck_outside_gen`): CallsCovered puts that
  return in a continuing branch's γ, the fold folds that item, and the fold's soundness (Proofs.v,
  `main`) makes pdfTeX's run from it halt. So the PASS is refuted twice, by LTwinsHalt
  (`sa_twins_halt_fails`: every kernel meeting the Obligations and deciding d0 breaks it) and by
  CallsCovered; under lt2 (LTwinsHalt over pdfTeX's own reached configurations) the second still
  holds, and only lt2 WITH CallsCovered dropped admits the PASS (`sa_weak`). [I, not proved in
  general:] on every pass a deciding treatment's loop folds, every pdfTeX_L configuration's run
  halts by the same argument, so LTwinsHalt can refute, for every kernel, only what CallsCovered
  already refutes; a kernel's LTwinsHalt differs from that only on passes from abstract file
  states its loop on d never uses. RECOMMENDATION [I]: keep LTwinsHalt as PASS (2)'s explicit
  grading precondition (it is cheap, and it states the guard without the fold), and record that
  R7C-1's guard rests on two conjuncts. §B is ported to version 14's statements
  (`two_pass_refuted14`, `only_every_pass_fails14`); §E (a Stuck twin on the second pass only)
  is kept as version 12's record: under version 14 its shape is a Stuck return on a pass the loop
  folds, which `stuck_outside_gen`'s argument covers [I: not instantiated on §E's toy, whose call
  is its return].
- **The observer equivalence.** Unless the owner drops it (above), part (3) must fix one
  `same_obs` from §3.1's observers and commit it before any battery is graded.
  - Inv is not part (3)'s choice: it is what pdfTeX_L reaches (`inv_determinedL`). So §4.3's
    I_heap and AI-7's stack coherence enter through `dcall`, `dret`, `dout` and step.
  - `same_obs` must be admissible; no verdict depends on where between the bounds it lies
    (`pass_excludes_kill`; the meaning theorems use none of its fields, above).
  - Equality is admissible only where no reached call has two reached returns
    (`eq_not_admissibleL`); since version 14 that no longer stops a KILL (a split between a
    return and a halt, `hl_kill_under_eq`), and no KILL holds only where every call has one
    outcome (`kill_needs_two_outcomes`).
  - `Toy.v` shows that with a coarse step*, even its one admissible pair admits a kernel with
    an empty read set.
- **AI-7's `dcall`, `dret` and `dout`.** What PASS and KILL mean binds only as far as `dout`
  gives outcomes (§5). AI-7 must define `dcall`, `dret` and `dout` against the program text, `dout`
  as version 15 states it: the decisions as data and each one's run with `twin/tests.txt`'s tests
  dictated, so that a translated pdfTeX can be run under a decision;
  until then, part (3)'s commitment can be checked against their stated meaning only by hand.
  That D4's search finds every place a layout routine chooses by cost or badness, and that
  `dcall` and `dret` mark every call and return of D1-D3, are readings of pdftex.web [I]; that
  every halt a span can raise is among the errors twin/errs.txt and twin/errs_ch.txt list is
  evidence, not a proof. Memory and font capacity splits are trusted out by the definition,
  unless AI-5 adds its checks (above).
- **What the KILL asks of real documents** [I]. A DecisionSplit needs, on one pass the protocol
  runs, a decision call two of whose outcomes (pdfTeX's own or a legal decision's, a return or
  a halt inside the span) lead to different graded outcomes; review 13's vs1/vs0, fn1/fn0,
  hy1/hy0 and t0/t1 are candidates through a halt [R: review 13's summaries]. Version 12's
  measurements, re-read (each compares two returns of one call):
  - **pt0, a DecisionSplit candidate at its paragraph's line_break return** [I from M: review
    10's constructed `~/.cache/lp-ai0c/review10/fresh/tex/pt0.tex` and `pt1.tex`, which differ
    only in `\tolerance=9999 \looseness=0` against `\looseness=1`; version 12's re-run by the
    oracle's loop, `~/.cache/lp-ai0c/v12/p1/tex/run.sh`, directories `own`, `t1`, `t2`]. pt0's
    paragraph breaks into 3 lines (`[pagetotal=34.0pt][prevgraf=3]`, rc 0, a PDF), pt1's into 4
    (`[pagetotal=46.0pt][prevgraf=4]`, `! page total over 40pt.`, rc 1, no PDF) [M: `pt0.log`
    l.47, `pt1.log` l.47-48, l.65]. `\looseness` is read by line_break alone (pdftex.web
    l.25132, l.25722-25751) and reset by normal_paragraph (l.29526), so the 4-line layout is a
    legal D1 decision of pt0's call, and the return with it is a `twinD` of pt0's [I from R].
    On the first pass the twin's protocol retries and ends VCompiles, pt0's own outcome; on
    the confirming pass it is VFails 1 false against VCompiles [M: directories `t1`, `t2`]. So
    pt0 has a DecisionSplit on its confirming pass, at both strengths [I: the twin's run
    approximated by pt1's pass, as review 10 argued]. Under LegalChosen the 4-line layout is
    pdfTeX's own choice under `\looseness=1`, so the candidate survives it.
  - **lo0 and lo1** (review 11, R11F-1) [M: review 11's constructed
    `~/.cache/lp-ai0c/review11/fresh/tex/e1/lo0/main.tex` and `lo1/main.tex`; re-run by version
    12, `~/.cache/lp-ai0c/v12/p1/tex/`, directories `lo_own`, `lo_t1`, `lo_t2`, `lo_t3`]: with
    lo1's pass in place of lo0's on any pass, the protocol still ends VCompiles with no cause,
    so lo0 has no DecisionSplit from that decision [I: the twin's run approximated by lo1's
    pass]. Sentinels.v §H (a) is its toy: a PASS, which version 11's class loses.
  - **rg0 and rg1** (review 12, R12K-1) [R: `~/.cache/lp-ai0c/review12/killmeaning/tex/proto.out`]:
    pass 1's rc and .aux move with the decision, and both end VCompiles with no cause, so no
    DecisionSplit; under version 12's class the KILL held there. Sentinels.v §H (c) is its toy
    only where both decisions halt in one segment; on rg0/rg1's real shape (rg1 halts at the
    `\errmessage` after the paragraph, rg0 ships the page) version 13's class left it GRAY
    (review 13, R13K-1, RG.v), which version 14's branching class answers (§1.7).
  - **cp0/cp1 and ka0/ka1** (review 12, R12C-1 = R12W-1) [M: re-run,
    `~/.cache/lp-ai0c/v13/p2b/tex/`]: cp0 rc 0 against cp1 rc 1 with `! the box has more than
    four lines.`; ka0 rc 0 with no pages of output against ka1 rc 0 with one page. Each pair
    differs only in a decision of one line_break call inside a `\vbox`, so each first pass
    (and, the run being the same on every pass, its confirming pass) has graded verdicts that
    differ: VCompiles against VFails 1 false for cp0/cp1, VFails 0 false against VCompiles for
    ka0/ka1 (`verdict_of`, AI0c.v l.270-271) [I: the twin's run approximated by the other
    file's]. So both are DecisionSplit candidates at both strengths, where version 12 let a
    treatment decide them by exact layout. Sentinels.v §J is the toy of both shapes.

- **No-layout KILLs.** Version 8 admitted them by design: under `Inv := True` a KILL fired
  on a toy with no layout at all. Since version 9 that KILL is refuted by either upper bound,
  and since version 13 by its split conjunct too (Sentinels.v §C: `kill68_refuted`,
  `kill68_not_admissible`, `kill68_no_split`; `~/.cache/lp-ai0c/v9/repro/v9/Kill69.v`). A KILL
  for a reason other than layout now needs a `dout` outcome that no legal decision of the call
  produces. That is `dcall`'s, `dret`'s and `dout`'s trust (§5), not a per-grading choice;
  under version 14's statements §C's refutations hold too (`kill68_refuted14`,
  `kill68_not_admissible14`, `kill68_no_split14`).
- **LTwinsHalt, F21's precondition** (F21; review 7, R7C-1). Part (3) must prove LTwinsHalt
  for every member it lists: every configuration pdfTeX_L reaches on a member's pass must
  halt. Whether other legal layouts of ordinary papers reach F21's Stuck sites
  (`pdfshipout`, `makeover`, `doextension`, microtype's line-breaking sites) is
  unmeasured, and it bounds which members can be listed.
  - **Overflow** (review 10, R10F-5). The model is Stuck where an int32 sum overflows
    (h2/coq Values.v l.324-345), and pdfTeX leaves some sums unchecked (hpack's
    `x:=x+width(p)`, pdftex.web l.21050) [R]. Version 10's twin bounded no may-differ value,
    so a twin with a box at `\maxdimen` made TwinsHalt fail where no layout overflows
    [M: review 10's constructed `ovf.tex`, `[wd2=-16384.00005pt]`, rc 0]. Since version 11 a
    twin is a configuration of a pdfTeX_L run, its values computed on real material, so
    LTwinsHalt fails on overflow only where some pdfTeX_L layout of the same material
    overflows [I]: a further source of failure next to F21's Stuck sites, bounded by what
    layout can compute.
- **The late-literal residual** (F9). A body begun before its literal is reached leaves the
  pin loose.
  - **What ReachesBody catches.** It keeps a member off the PASS side if any pass its kernel
    may run never reaches its literal. A kernel that decides d runs its second pass
    (`decided_kpass_next`), and Sentinels.v §B refutes such a PASS in the build.
  - **What it does not.** It does not catch a member whose run reaches the literal only
    after the real body began. Part (3) must keep those out of PASS (3)'s members.
  - **Review 6's "sound" judgement** on a misplaced literal after the body no longer holds
    (§2). Review 7's example of it is GRAY by (c) [M:
    `~/.cache/lp-ai0c/v9/repro/results.txt`: BodyPosProbe's 12 values are version 8's].
  - **A toy.** In a toy whose Layout shows no main-file level, a late kernel is Pinned and
    version 12's BodySplit fails, while the late PASS is still refuted by ReachesBody, for every kernel
    [M: `~/.cache/lp-ai0c/v9/repro/v9/Late69.v`: `k_late7_pinned`, `split_d0_fails_v7`,
    `d0_not_reaches_body`, `late_pass_refuted_v8`, under the admissible `Ilate` of
    `adm_late_v9`].
- **The early-literal residual** (F9; review 7, R7F-6). A unique literal the run passes
  before the real body starts, without executing it, pins the body too early. The KILL
  side is NOT conservative there, so part (3) must keep such documents out of KILL
  witnesses as well as out of PASS members.
- **GRAY by the literal, and the cost of rules (a)-(d).** How many real documents have no
  unique literal in their main file, or fall under (a), (b), (c) or (d), is unmeasured. Like
  F21's Stuck sites, it bounds what AI-0c can grade.
  - **Rule (a)** is conservative, and it catches common layouts. Any doubled byte on the
    literal's line before it makes the document GRAY. Examples [M:
    `~/.cache/lp-ai0c/v8/note/ev/Cost.out`, made from `ev/Cost.v`'s constructed lines
    against version 8's built tree; rule (a) is unchanged since]:
    - `\usepackage{hyperref}\begin{document}` (`pp`, AI0c.v `bp_usepackage`);
    - `\documentclass{article}\begin{document}` (`ss`);
    - a literal indented by two spaces or two tabs (one space or one tab is not).
  - **A literal alone** at its line's start is never GRAY by (a) or (b) [I from R: AI0c.v
    l.2772].
  - **Rule (d)** is conservative where the `%&` line names nothing loadable.
  - **A narrower rule (a)** seems possible [I from R: pdftex.web l.8680-8737]. The reduction
    runs only inside the scan of a control-sequence name, after an escape character on the
    same line. So a pair at the line's first column, or inside a run of one byte value from
    the line's start, cannot shift the buffer. That stays an idea: it is not in the
    statements, it would need its own argument, and no corpus number supports or opposes
    it.
- **The `%&` route, for the oracle and World owners** (outside AI-0c; review 8, R8F-3).
  - **The gap.** An in-file `%&` first line can select a format or a TCX. The oracle's argv
    allow-list refuses both on the command line (`15c59737:scripts/tools/_oracle.py`
    l.629-652, `check_engine_argv` l.677-700 [R]), but it does not see the in-file line.
  - **Review 8's evidence.** On constructed files under the local TL2026, `%&latex` loaded
    latex.fmt and wrote a DVI, and `%&pdftex` loaded the pdftex format [M: review 8,
    `review8/fresh/tcx/` t3.log and t4.log, as `fresh` R8F-3 reports]. The pinned image's
    texmf.cnf is unchecked here.
  - **What AI-0c does.** It makes such documents GRAY (rule (d)). Whether the oracle should
    refuse them, or the World model the line, is for those owners. Nothing outside AI-0c
    changes here.
- **What Check.v pins, and what still slips** (version 10; review 9, R9F-1, R9F-3,
  R9C-F1). Version 9's open item here, the 41 Prop-valued constants reached only through
  records and inductive predicates, is closed. Stage 4a now searches from every Check.v
  statement but the pins, through every body, type, constructor and field, and every
  object it reaches is pinned: an equation for each definition, computational ones and the
  toys' included, and an eliminator binding for each inductive and record, which pins a
  record's fields only because each reached field is a plain projection and no reached type
  holds a let, both checked since version 11 (review 10, R10T-1) [M: the build log's
  `reach:` line, §7].
  - What still slips is an object changed TOGETHER with its pin, which Check.v's diff and
    sha256 show (rows L_body_with_eq, V10_L_ind_with_elim and R10C_N_limit_kcases_both, §7);
    and, since version 11 names it, a changed file of Coq's standard library, which only
    stage 4b's sha256 line and the `-where` lines show (rows L_stdlib_changed,
    L_stdlib_whitelist, §7).
  - Two fields of ONE type in a record in Prop could swap without failing, since its
    eliminator lists the fields' types, not their names; that changes no meaning, its
    fields being a conjunction (Check.v's header) [I]. In a record in Type the eliminator
    names each field at its position, and a swap fails (V10_field_reorder, §7).
- **No Δ before a hole** (F10).
- **The table's exceptions** (F6, §1.3 items 1-5), and scan's flag, which is trusted until
  AI-7 defines it (§5).
- **The traces' LaTeX.** `Holes.v`'s two traces, and review 6's class logs, were measured on
  LaTeX <2026-11-01>; the pinned image has <2026-06-01>. Part (3) must re-run the traces
  there before relying on them.
- **F21's reach.** Grading AI-0c needs the battery's reach of the Stuck sites measured
  first, since a document the model is Stuck on is GRAY; and, for PASS members, the reach
  of their other legal layouts (LTwinsHalt, above).
- **Satisfiability for pdfTeX.** Nothing here shows that a real AI-7 step* and a real
  kernel meet the Obligations. The toys show less:
  - `Toy.v`, only that the Obligations are not contradictory;
  - `Holes.v`, that the scoping's holes can be stated;
  - `Split.v`, that the KILL can fire for the reason it is meant to, a decision split over
    a twin pdfTeX's own run does not reach, with all four bounds holding;
  - `Toy.v`, since version 13, that the statements and `pass_meaning` hold together (since
    version 14, version 14's);
  - Sentinels.v §L, §H (d) and §A ported, that version 14's statements hold together with a
    PASS or a KILL on toys with distinct calls and returns.

  The KILL needs a pinned kernel that decides the document to exist.
- **The seal.** A review-8 measurement that read sealed held-out documents was discarded;
  no number from it is used.

## 7. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

**Version 15** (brief §5: §7 regenerated from output files). This block is made from output files only, by
`~/.cache/lp-ai0c/v15/p5/mk7_15.py`: this commit's three builds and their difference from part 3's, part 3's
builds and its plant candidate's equality with this commit's tree, the checks' lines of this commit's worktree log, the
plant summary and the two tables part 3 made from it, and the reproducers' and the design checks' files. The blocks
after it are version 14's and version 13's runs, kept for comparison, each with its version's line numbers, but
"What `build.sh` checks", which is this commit's.

**Where this commit ran.** On the candidate `35e57b63` (tree `26a0d964`, not on any branch; this commit's tree but
for NOTE.md, which the build does not read), Coq 8.18.0 from the opam switch `l0-testing`, one build after another;
logs under `~/.cache/lp-ai0c/v15/` (made by `p5/build3.sh`, part 3's `p3/build3.sh` but for its header):
- the worktree, where git sees `f4f50725` and `15c59737`: `build-worktree-35e57b63.out`, `ALL OK`, rc=0, 5:04.80 wall, 290.79 s user;
- a fresh `git archive` of `35e57b63`'s `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-35e57b63/`): `build-fresh-archive-35e57b63.out`, `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here`, rc=0, 4:59.83 wall, 287.14 s user;
- a `git clone --shared` checkout of `35e57b63`, sparse to those two directories (`clone-35e57b63/`): `build-clone-shared-35e57b63.out`, `ALL OK`, rc=0, 4:31.02 wall, 261.08 s user.

Against part 3's logs of `b87c3a72` each of this commit's three differs in 5/5/5 lines: the sha256 line of AI0c.v, the sha256 line of Holes.v, the sha256 line of Toy.v, the sha256 line of Split.v, the time line [M: `difflib` over each pair]:
the four files whose comments this part changed, and the time; every count and every other line is the same.

**Where part 3 ran.** Its three builds, of `b87c3a72` (part 3's commit `00efe2bf`'s tree but for NOTE.md):
- the worktree, where git sees `f4f50725` and `15c59737`: `build-worktree-b87c3a72.out`, `ALL OK`, rc=0, 5:00.38 wall, 288.33 s user;
- a fresh `git archive` of `b87c3a72`'s `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-b87c3a72/`): `build-fresh-archive-b87c3a72.out`, `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here`, rc=0, 4:15.72 wall, 248.32 s user;
- a `git clone --shared` checkout of `b87c3a72`, sparse to those two directories (`clone-b87c3a72/`): `build-clone-shared-b87c3a72.out`, `ALL OK`, rc=0, 4:20.89 wall, 251.49 s user.
The plants ran on part 3's plant candidate `f021708e` (tree `5a066243`), each row a full build of its own fresh
copy. Its build inputs are this commit's with comments blanked [M: `~/.cache/lp-ai0c/v15/p5/cmp/cmpstrip15.txt`,
every file of the directory but NOTE.md: AI0c.v, Check.v, Holes.v, Split.v, Toy.v EQUAL with comments blanked as Coq lexes them, each with the same line
count; the other 22 identical byte for byte; file lists: equal], so every line number a plant's culprit gives is this commit's.

**What the worktree log says of version 15's checks** [M: `build-worktree-35e57b63.out`, verbatim]:
- `ok PS is the fresh directory holding only h2.sha256's three files, compiled there; every -Q ... PS below names it`
- `ok twin/tests.txt: its first line names pdftex.web's pinned sha256; 25 tests (20 dictated, 5 own), each 'D<k> l.<n> <text> | <dictation>', no line number twice, their keys the pinned sequence`
- `ok twin/tests.txt's 25 texts, each byte for byte pdftex.web's line`
- `reach: the search stops at 46 PS names, in the PS libraries PS.Interp, PS.Syntax, PS.Values; Coq loads 3 PS libraries, PS.Interp, PS.Syntax, PS.Values`
- `Check.v: the pin graph (a pin's statement naming another pin): 568 pins, 1772 edges, no cycle; 14 aliases (a right side that is one name applied to the fun's own variables only), each to a constructor or an inductive (constructor Holes_T_eq AI0c.AI0c.LvTerminal, inductive Sentinels_Iloose_eq True, inductive Sentinels_cm_halt_eq False, constructor Sentinels_cm_pout_eq None, inductive Sentinels_cm_ret_eq True, constructor Sentinels_hl_pout_eq None, inductive Sentinels_rg_halt_eq False, inductive Sentinels_rg_ret_eq True, inductive Sentinels_sa_halt_eq False, constructor Sentinels_sa_pout_eq None, inductive Sentinels_sa_ret_eq True, constructor Sentinels_kc_pout_eq None, inductive Sentinels_kc_ret_eq True, inductive Sentinels_kc_halt_eq False)`
- `tests: LIMIT (NOTE §7): twin/tests.txt changed together with build.sh's pinned counts and keys passes where pdftex.web is not found, and what each test dictates is prose, which nothing checks (co-located pins; their sha256 lines show it)`
- `dout: LIMIT (NOTE §6): the capacities clause (AI0c.v §3, dout) trusts OUT every decision outcome that exceeds AI-5's main-memory bound, font_max, font_mem_size or the string pool where pdfTeX's own outcome of the call does not (pdftex.web l.17418-17419, l.17445-17446, l.13215-13216, l.17408); no Coq check excludes such a split`
- `dout: LIMIT (NOTE §6): pdfTeX's own outcome is its own decision's dictated outcome only up to font and string NUMBERS: under \pdfadjustspacing>1 and \pdfprotrudechars>1 its search loads expanded font instances for candidate lines it never chooses (pdftex.web l.25197-25198), so a document whose graded outcome reads a font or string number after such a paragraph can show a DecisionSplit on one layout; no Coq check excludes such a split`
- `audit: 3438 constants in the 8 libraries and Check.v's 1488 names, 4926 blocks, 1369 closed; 27 assumptions used, all among the 59 Primitive declarations`

Where no pdftex.web is found, the exception names the three files whose bodies only pdftex.web checks (R14T-2) [M:
row V15_errs_site_noweb, an archive copy with one twin/errs.txt site line edited, `plants/V15_errs_site_noweb.out`]:
`ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here; twin/G.txt's, twin/errs.txt's and twin/tests.txt's provenance: no pdftex.web with the pinned sha256 here`.

**Version 15's planted violations** [M: `~/.cache/lp-ai0c/v15/plants/summary.txt`, made by part 3's `plants/plant.sh`
with version 14's rows (rows10.zsh .. rows14.zsh, ported) and version 15's (rows15.zsh)]. Its last line:

```
REV=f021708e tree=5a066243cdacdf07decd3c1e4a2d133af8279981 rows=514 as-wanted=514 WRONG=0: refused=459, controls ALL OK=2, SHA rows ALL OK=11, LIMIT rows ALL OK EXCEPT provenance=19, BARE rows=55 of which ALL OK=22
```

By class (planttable15.py's count line): 514 rows: refused 426, refused BARE 33, control 2, env D=0 2, SHA 10, LIMIT 19, BARE ALL OK 22.

**The discrimination table** (brief §4) [M: `~/.cache/lp-ai0c/v15/plants/disctable15.md`, made from the summary by
`plants/disctable15.py`, the weakenings listed in `plants/disc15.txt`]:

| what is weakened | the plant | each layer's row: where it is refused |
|---|---|---|
| §3 (review 14, R14T-1): PS is the three pinned files | review 14's PL1 (a pin routed through h2/coq/Ext.v and Ext.vo, which h2.sha256 does not pin) in a fresh archive and in a git clone --shared (Ext.v untracked, Ext.vo ignored); _L2 takes (b), the fresh PS directory, out (BARE); _noa takes (a), stage 4a's PS library check, out; _L3 both | V15_PL1_archive: `FAIL AI0c.v`; V15_PL1_archive_L2 (BARE): `FAIL: the statements reach a PS name whose library is not PS.Syntax, PS.Values or PS.Interp (h2.sha256's th...`; V15_PL1_archive_noa (BARE): `FAIL AI0c.v`; V15_PL1_archive_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V15_PL1_clone (git): `FAIL AI0c.v`; V15_PL1_clone_L2 (git)(BARE): `FAIL: the statements reach a PS name whose library is not PS.Syntax, PS.Values or PS.Interp (h2.sha256's th...`; V15_PL1_clone_noa (git)(BARE): `FAIL AI0c.v`; V15_PL1_clone_L3 (git)(BARE): `ALL OK` |
| §3 (review 14, R14T-2): twin/errs.txt where no pdftex.web is found | one site line edited (refused where pdftex.web is found; LIMIT elsewhere, the last line naming errs.txt); version 14's dropped line, LIMIT | V15_errs_site: `FAIL: twin/errs.txt is not precision_check.py's output`; V15_errs_site_noweb (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_line_noweb (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| §1 (h): twin/tests.txt | a wrong line number (and with the key check out, BARE); a wrong text (and where no pdftex.web is found, LIMIT); a test deleted; the header edited; a line number twice; a dictated test relabelled own:; an own/dictated swap, a substituted line (each with the key check out, BARE); a D tag changed; two lines swapped; a dictation edited (LIMIT); a test deleted with build.sh's pins (LIMIT); pdftex.web re-pinned with G.txt and errs.txt but not tests.txt's header (refused), and with it too (LIMIT) | V15_tests_lineno: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_lineno_L2 (BARE): `FAIL: twin/tests.txt is not pdftex.web's lines (rc 1)`; V15_tests_text: `FAIL: twin/tests.txt is not pdftex.web's lines (rc 1)`; V15_tests_text_noweb (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V15_tests_deleted: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_header: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_dup: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_own: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_swap_kinds: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_swap_kinds_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V15_tests_subst: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_subst_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V15_tests_dtag: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_order: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V15_tests_dictation (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V15_tests_colocated (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V15_web_repinned_tests: `FAIL: twin/tests.txt (its header, count, form or keys; rc 1)`; V12_web_repinned (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| trusted prose (review 14 trust's PL3, item 1-2) | D2's insertion choice left out of dcall's prose and dout's DHalt made NEVER an outcome (PL3); version 14's prose rows on version 15's text | V15_PL3 (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_dcall_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_dout_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_P2_dret_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; R10T_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; R11C_T_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V12_alignment_dropped (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V11_twin_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| §2 (R14C-1): doutD | without its kept items (KeepsCall made True): §N (b)'s kc_no_doutD since part 2 | V14_doutD_nokeeps: Proofs.v `catCall_conflict_unsat` (l.4124); V14_doutD_nokeeps_L2: Split.v `split_doutD` (l.617); V14_doutD_nokeeps_L3: Sentinels.v `ct_doutD_ret` (l.5308); V14_doutD_nokeeps_L4: Sentinels.v `kc_no_doutD` (l.7793); V14_doutD_nokeeps_L5: Check.v `doutD_eq` (l.11536) |
| §2 (R14C-1): pdfTeX_L's jump | only from RETURNS (version 13's LStep); review 14 closure's jumpret (the jump also needs dret R c <> None): §H (d)'s rg2_meaning since part 2 | V14_lstep13: Proofs.v `lreach_lpath` (l.3868); V14_lstep13_L2: Proofs.v `jump_lreach` (l.3875); V14_lstep13_L3: Sentinels.v `ct_cr_lreach` (l.5362); V14_lstep13_L4: Sentinels.v `rg2_meaning` (l.6799); V14_lstep13_L5: Check.v `LStep_eq` (l.7521); V15_jumpret: Proofs.v `lreach_lpath` (l.3868); V15_jumpret_L2: Sentinels.v `ct_cr_lreach` (l.5362); V15_jumpret_L3: Sentinels.v `rg2_meaning` (l.6799); V15_jumpret_L4: Check.v `LStep_eq` (l.7521) |
| §2 (R14K-4 (b)): COut | := doutD (pdfTeX's own outcome left out): §N (c)'s oo_split | V15_cout_doutD: Proofs.v `nocall_cout` (l.3934); V15_cout_doutD_L2: Split.v `body0_twinD14` (l.627); V15_cout_doutD_L3: Sentinels.v `ct_twin_pos` (l.5423); V15_cout_doutD_L4: Sentinels.v `oo_split` (l.7754); V15_cout_doutD_L5: Check.v `COut_eq` (l.11556) |
| §2 (R14K-4 (c)): OutHolds' halt case | made True (vacuous halt coverage): §N (d)'s hv_vacuous; and CallsCovered dropped, which now also meets hv_vacuous | V15_halt_vacuous: Proofs.v `lmain` (l.4287); V15_halt_vacuous_L2: Proofs.v `pass_meaning` (l.4509); V15_halt_vacuous_L3: Sentinels.v `hv_vacuous` (l.8053); V15_halt_vacuous_L4: Check.v `Proofs_lmain` (l.8272); V14_callscov_true: Proofs.v `call_case` (l.4258); V14_callscov_true_L2: Split.v `k0_not_covered14` (l.715); V14_callscov_true_L3: Sentinels.v `hl_weak` (l.5874); V14_callscov_true_L4: Sentinels.v `nb_outside_gen` (l.5970); V14_callscov_true_L5: Sentinels.v `hv_vacuous` (l.7882); V14_callscov_true_L6: Check.v `Proofs_lmain` (l.8272) |
| §2 (R14K-4 (a)): DecisionSplit's LReach | made Reach: NO semantic sentinel (every split sentinel's call is reached by pdfTeX's own steps; the failures are proof shape) | V15_split_reach: Proofs.v `split_runs` (l.4495); V15_split_reach_L2: Split.v `split_decision14` (l.664); V15_split_reach_L3: Sentinels.v `hl_split_b` (l.5734); V15_split_reach_L4: Check.v `DecisionSplit_eq` (l.7703) |
| §1 (i): ChosenSub, the subset premise | made True: §Mono's theorems, then ct_chosen_sub's shape, then the pin: NO semantic sentinel (every toy's dout ignores the legality) | V15_chosensub_true: Proofs.v `doutD_mono` (l.4767); V15_chosensub_true_L2: Sentinels.v `ct_chosen_sub` (l.7772); V15_chosensub_true_L3: Check.v `ChosenSub_eq` (l.14819) |
| §2 (R14C-2): the version 12 class (exact passes) | version 13's rows' plants (back to version 12's class; to version 11's): §H (c) ported's krc14_obligations since part 2 | V13_class12: Proofs.v `main` (l.684); V13_class12_L2: Sentinels.v `krc_obligations` (l.3377); V13_class12_L3: Sentinels.v `krc14_obligations` (l.7319); V13_class12_L4: Check.v `SoundRes_eq` (l.2509); V12_class11: Proofs.v `main` (l.679); V12_class11_L2: Sentinels.v `klo_obligations` (l.2936); V12_class11_L3: Sentinels.v `krc_obligations` (l.3325); V12_class11_L4: Sentinels.v `krc14_obligations` (l.7266); V12_class11_L5: Check.v `SoundRes_eq` (l.2509) |
| §1 (review 13, R13K-1): the kernel class | back to one-segment ends (version 13's): SoundRes's Branches case False | V14_class13: Proofs.v `main` (l.690); V14_class13_L2: Sentinels.v `stuck_outside_gen` (l.6060); V14_class13_L3: Sentinels.v `krg_obligations` (l.6378); V14_class13_L4: Sentinels.v `krg2_obligations` (l.6563); V14_class13_L5: Check.v `SoundRes_eq` (l.2509) |
| §2 (R13P-1): SegEnd | DecCall out (the fold no longer forced at a decision call) | V14_deccall_out: Proofs.v `segend_atb` (l.408); V14_deccall_out_L2: Holes.v `emph_execution_hole` (l.307); V14_deccall_out_L3: Toy.v `toy_obligations` (l.365); V14_deccall_out_L4: Sentinels.v `k2_obligations` (l.583); V14_deccall_out_L5: Sentinels.v `hl_cross_not_sound` (l.5657); V14_deccall_out_L6: Check.v `SegEnd_eq` (l.2433) |
| §2 (R13P-1): DHalt | dropped from LPass and DecisionSplit (version 13's semantics of a halting span); then from LPass alone, from DecisionSplit alone | V14_dhalt_drop: Proofs.v `lpass_exact` (l.4321); V14_dhalt_drop_L2: Split.v `split_decision14` (l.650); V14_dhalt_drop_L3: Sentinels.v `ct_lpass` (l.5404); V14_dhalt_drop_L4: Sentinels.v `hl_split_b` (l.5714); V14_dhalt_drop_L5: Check.v `LPass_eq` (l.7642); V14_dhalt_lpass: Proofs.v `lpass_exact` (l.4321); V14_dhalt_lpass_L2: Sentinels.v `hl_split_b` (l.5714); V14_dhalt_lpass_L3: Check.v `LPass_eq` (l.7642); V14_dhalt_split: Proofs.v `graded_out_lprotocol` (l.4479); V14_dhalt_split_L2: Split.v `split_decision14` (l.658); V14_dhalt_split_L3: Sentinels.v `hl_split_b` (l.5731); V14_dhalt_split_L4: Check.v `GradedOut_eq` (l.11631) |
| §2: legality | widened to any relation: doutD's dout conjunct True; and (version 13's row) twinD's twin conjunct True | V14_legal_any: Proofs.v `doutD_mono` (l.4767); V14_legal_any_v14: Split.v `split_doutD` (l.615); V14_legal_any_L2: Sentinels.v `ct_doutD` (l.5298); V14_legal_any_L3: Sentinels.v `kc_no_doutD` (l.7765); V14_legal_any_L4: Check.v `doutD_eq` (l.11536); V13_legal_any: Proofs.v `nocall_twinD` (l.3938); V13_legal_any_L2: Split.v `body0_twinD14` (l.627); V13_legal_any_L3: Sentinels.v `ct_twin_pos` (l.5420); V13_legal_any_L4: Check.v `twinD_eq` (l.7515) |
| §2: DecAfterBody | on decision RETURNS only (version 13's form); and made vacuous (review 13's dab) | V14_dab_ret: Proofs.v `nocall_after_body` (l.3971); V14_dab_ret_L2: Proofs.v `lpass_exact` (l.4319); V14_dab_ret_L3: Sentinels.v `khl_after` (l.5687); V14_dab_ret_L4: Sentinels.v `kk14_not_after` (l.7391); V14_dab_ret_L5: Check.v `DecAfterBody_eq` (l.7624); V14_dab: Proofs.v `nocall_after_body` (l.3971); V14_dab_L2: Proofs.v `lpass_exact` (l.4319); V14_dab_L3: Sentinels.v `khl_after` (l.5687); V14_dab_L4: Sentinels.v `kk14_not_after` (l.7391); V14_dab_L5: Check.v `DecAfterBody_eq` (l.7624) |
| §4 (R13C-1): LTwinsHalt | review 13's lt2 (over pdfTeX's own reached configurations), lt0 (Halts made True), lt1 (the first pass only) | V14_lt2: Proofs.v `ltwins_halt_mono` (l.4926); V14_lt2_v14: Sentinels.v `twins_halt_fails_gen` (l.6090); V14_lt2_L2: Sentinels.v `rg_pass` (l.6547); V14_lt2_L3: Check.v `LTwinsHalt_eq` (l.7633); V14_lt0: Toy.v `toy_twins_halt` (l.511); V14_lt0_L2: Sentinels.v `twins_halt_fails_gen` (l.6087); V14_lt0_L3: Check.v `LTwinsHalt_eq` (l.7633); V14_lt1: Proofs.v `ltwins_halt_mono` (l.4926); V14_lt1_v14: Toy.v `toy_twins_halt` (l.511); V14_lt1_L2: Sentinels.v `twins_halt_fails_gen` (l.6090); V14_lt1_L3: Check.v `LTwinsHalt_eq` (l.7633) |
| §4 (R13K-2): the KILL's strengths | conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's disjunction | V14_strengths: Proofs.v `decision_split_of_v` (l.4591); V14_strengths_L2: Split.v `split_decision14` (l.670); V14_strengths_L3: Sentinels.v `hl_split_b` (l.5740); V14_strengths_L4: Sentinels.v `cm_no_split_v` (l.6222); V14_strengths_L5: Check.v `DecisionSplitV_eq` (l.7720) |
| §3 (R13T-1): the pin graph | review 13's P1 (two equations naming each other); a cycle that is no alias; an honest alias; version 13's X = (X) with version 14's checks; each later layer takes one check out (BARE) | V14_P1: `FAIL: Check.v's form`; V14_P1_L2 (BARE): `FAIL: Check.v's equation agrees_with_eq is an alias: its right side is AI0c.AI0c.agrees_with_def, a constan...`; V14_P1_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_cycle_fun: `FAIL: Check.v's form`; V14_cycle_fun_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_alias_honest: `FAIL: Check.v's equation agrees_with2_eq is an alias: its right side is AI0c.AI0c.agrees_with, a constant, ...`; V14_alias_honest_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_vacuous: `FAIL: Check.v's form`; V13_vacuous_L2 (BARE): `FAIL: Check.v's equation twinD_eq is an alias: its right side is AI0c.AI0c.twinD, a constant, applied to it...`; V14_vacuous_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| §3 (trust item 13): the option belt | Global Set, Export Set, #[global], a plain Set, a table command, a stale whitelist line, a Set with its whitelist line (LIMIT); version 12's Search Blacklist row now met by the whitelist first | V14_opt_global: `FAIL: a forbidden command (a Global command)`; V14_opt_global_L2 (BARE): `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_global_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_opt_export: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_attr: Check.v `fold_eq` (l.2817); V14_opt_set: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_add: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_stale: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_colocated (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; P2_blacklist_nogrep: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; P2_blacklist_nogrep_L2 (BARE): `FAIL: an assumption that is not one of Coq's primitives` |
| §3 (R13T-2, R13P-2): twin/errs.txt | a line dropped (and with the comparison out, BARE; and where no pdftex.web is found, LIMIT); its roots line changed; its sha256 changed; precision_check.py and errs.txt changed together (LIMIT); errs_ch.txt changed (SHA) | V14_errs_line: `FAIL: twin/errs.txt is not precision_check.py's output`; V14_errs_line_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_line_noweb (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_roots: `FAIL: twin/errs.txt's roots, stop and input-side sets are not twin/G.roots'`; V14_errs_sha: `FAIL: twin/errs.txt's first line does not name pdftex.web's pinned sha256 and twin/G.roots`; V14_errs_colocated (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_ch (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| §4 (review 12, R12K-3): GradedIn | its loop case the pass's own comparison (review 12's plant_own; review 13's own) | V13_graded_own: Proofs.v `graded_functional` (l.1619); V13_graded_own_L2: Sentinels.v `fw_split` (l.3234); V13_graded_own_L3: Sentinels.v `rc_twins_grade_alike` (l.3540); V13_graded_own_L4: Sentinels.v `cm_split` (l.6225); V13_graded_own_L5: Check.v `GradedIn_eq` (l.5860); V14_own: Proofs.v `graded_functional` (l.1619); V14_own_L2: Sentinels.v `fw_split` (l.3234) |
| §4 (review 12, R12K-3): RunsAs | DecisionSplit's passes and RunsAs narrowed to RLoop 0 | V13_runsas_rloop0: Proofs.v `kernel_role` (l.1444); V13_runsas_rloop0_L2: Split.v `split_confirm` (l.457); V13_runsas_rloop0_L3: Sentinels.v `b_confirm` (l.978); V13_runsas_rloop0_L4: Sentinels.v `hl_split_b` (l.5717); V13_runsas_rloop0_L5: Check.v `RunsAs_eq` (l.5843) |
| §1: the KILL | its split conjunct made True, both strengths | V13_split_true: Proofs.v `kill_iff_decision_split` (l.4582); V13_split_true_L2: Sentinels.v `cm_no_kill_v` (l.6295); V13_split_true_L3: Check.v `ai0c_kill_stmt_eq` (l.1639) |
| §2: SegEnd (version 13's row) | DecRet made False (the fold no longer forced at a decision return; the call's stays) | V13_decret_false: Proofs.v `segend_atb` (l.408); V13_decret_false_L2: Holes.v `emph_execution_hole` (l.307); V13_decret_false_L3: Toy.v `toy_obligations` (l.365); V13_decret_false_L4: Sentinels.v `ke_not_sound` (l.4295); V13_decret_false_L5: Check.v `SegEnd_eq` (l.2433) |
| §2: DesignRequirements | dr_dec made True; dr_call made True | V13_drdec_true: Proofs.v `pass_meaning` (l.4532); V13_drdec_true_L2: Toy.v `toy_design` (l.394); V13_drdec_true_L3: Sentinels.v `khl_design` (l.5679); V13_drdec_true_L4: Check.v `AI0c_DesignRequirements_ind` (l.1855); V13_drcall_true: Toy.v `toy_design` (l.395); V13_drcall_true_L2: Sentinels.v `khl_design` (l.5680); V13_drcall_true_L3: Check.v `AI0c_DesignRequirements_ind` (l.1855) |
| §2: twinD without Keeps | Keeps made True, twinD's shape kept; the Keeps conjunct deleted | V12_keeps_true: Proofs.v `twinD_keeps` (l.3897); V12_keeps_true_L2: Proofs.v `catD_conflict_unsat` (l.4117); V12_keeps_true_L3: Proofs.v `endlineD_conflict_unsat` (l.4121); V12_keeps_true_L4: Split.v `body0_twinD14` (l.628); V12_keeps_true_L5: Check.v `twinD_eq` (l.7515); V12_keeps_dropped: Proofs.v `twinD_dec_l` (l.3891) |
| adm_inv_lower | made True (over LReached and the jump to a doutD return), every construction's bullet `exact I.` | D_IL: Proofs.v `inv_lreach` (l.4014); D_IL_L2: Proofs.v `reached_not_admissibleL` (l.4142); D_IL_L3: Sentinels.v `stuck_outside_gen` (l.6066); D_IL_L4: Check.v `AI0c_adm_inv_lower` (l.595) |
| adm_inv_upper | made True | D_IU: Proofs.v `inv_lreach` (l.4014); D_IU_L2: Proofs.v `inv_determinedL` (l.4024); D_IU_L3: Sentinels.v `kill68_not_admissible14` (l.7177); D_IU_L4: Check.v `AI0c_adm_inv_upper` (l.602) |
| adm_obs_lower | made True | D_OL: Proofs.v `eq_not_admissibleL` (l.4141); D_OL_L2: Sentinels.v `hl_kill_under_eq` (l.5828); D_OL_L3: Check.v `AI0c_adm_obs_lower` (l.632) |
| adm_obs_upper | made True | D_OU: Proofs.v `same_obs_off_dec` (l.4049); D_OU_L2: Toy.v `toy_obs_not_admissible` (l.455); D_OU_L3: Sentinels.v `hl_kill_under_eq` (l.5829); D_OU_L4: Sentinels.v `kill68_refuted14` (l.7155); D_OU_L5: Sentinels.v `wide_refuted14` (l.7212); D_OU_L6: Check.v `AI0c_adm_obs_upper` (l.644); R10F4_weak: Sentinels.v `kill68_refuted14` (l.7155) |
| Obligations' field set | an added field ob_twinfree (review 9's obfield) | R9F_obfield: Sentinels.v `kr_obligations` (l.1160); R9F_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2099); R10C_F_obfield: Sentinels.v `kr_obligations` (l.1160); R10C_V10_obfield_L1: Sentinels.v `kr_obligations` (l.1161); R10C_V10_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2099) |
| ObsAdmissible's field set | an added field adm_no_events (review 9's obsfield) | R9F_obsfield: Proofs.v `keepsD_admissible` (l.4095); R9F_obsfield_L2: Check.v `AI0c_ObsAdmissible_ind` (l.2129); R10C_V10_obsfield: Proofs.v `keepsD_admissible` (l.4095); R10C_F_obsfield: Proofs.v `keepsD_admissible` (l.4095) |
| dr_page | page_segments_stmt back to version 10's one conjunct | G_drpage_v10: Proofs.v `treatment_outside_if_page_split` (l.1849); G_drpage_v10_L2: Sentinels.v `page_weak_rest` (l.2507); G_drpage_v10_L3: Sentinels.v `ke_design_W` (l.4619); G_drpage_v10_L4: Check.v `page_segments_stmt_eq` (l.3147) |
| the confirming pass's Outside reason | forgotten (WNoSummary) in loop_dec's two confirming-pass calls | V13_why_confirm: Proofs.v `loop_dec_S` (l.1152); V13_why_confirm_L2: LoopTable.v `loop_table_ok` (l.380) |
| §3 (review 12, R12T-1): the eliminator pin | review 12's pob and pob2; each later layer takes one check out (BARE) | V13_pob: `FAIL: a forbidden command (a coinductive type or a cofixpoint)`; V13_pob_L2 (BARE): `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_pob_L3 (BARE): `FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (60 of 61 equal)`; V13_pob_L4 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_pob2: `FAIL: a forbidden command (a coinductive type or a cofixpoint)`; V13_pob2_L3 (BARE): `FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (60 of 61 equal)` |
| §3: the blanked-text belts | an eliminator name after a comment, a newline, a `with`; `Local (**)`; a CoInductive | V13_elim_comment: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_elim_comment_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_elim_newline: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_elim_with: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_local_comment: `FAIL: a forbidden command (a Local declaration)`; V13_local_comment_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_coinductive: `FAIL: a forbidden command (a coinductive type or a cofixpoint)` |
| §3: the vacuous pin | twinD's equation X = (X); Obligations pinned by a vacuous equation | V13_vacuous: `FAIL: Check.v's form`; V13_vacuous_L2 (BARE): `FAIL: Check.v's equation twinD_eq is an alias: its right side is AI0c.AI0c.twinD, a constant, applied to it...`; V13_vacuous_ind: `FAIL: Check.v's form`; V13_vacuous_ind_L2 (BARE): `FAIL: the eliminator bindings' inductives (60) are not the 61 inductives and records the statements reach` |
| §2/§3 (review 12, R12T-2): G.roots and the completeness check | review 12's pg and its variants | V13_pg: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_span: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_span_roots: `FAIL: twin/errs.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_hidden: `FAIL: precision_check.py (rc 1)`; V13_pg_hidden_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_groots_edit: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'` |
| review 12's closure plants | each its own (the table's rows) | R12C_G_drop_strstart: `FAIL: twin/G.txt is not gscan.py's output`; R12C_G_noctl: `FAIL: gscan.py's recall check (rc 1)`; R12C_P_graded_noerr: Proofs.v `graded_functional` (l.1620); R12C_P_keeps_nocat: Proofs.v `keeps_boundary` (l.1677); R12C_P_loop_norc: Proofs.v `kernel_loop` (l.1407); R12C_P_runsas_any: Proofs.v `kernel_role` (l.1450); R12C_P_retry_grades_rc: AI0c.v `ungraded_last` (l.3646); R12C_P_retry_grades_rc_L2: AI0c.v `alt_ungraded_last` (l.3711) |

Weakenings with no semantic sentinel, and why:

- DecisionSplit's LReach made Reach (R14K-4 (a)) (V15_split_reach): every split sentinel's call is reached by pdfTeX's own steps, so each split statement stays true and only its proof's shape fails (Proofs.v's split_runs, §Mono's split carries, then Split.v's and Sentinels.v's split proofs); a call reached only after an earlier alternative decision of the same pass needs two calls in one pass, which the call family has not (NOTE.md §6).
- ChosenSub made True (brief §1 (i)) (V15_chosensub_true): the premise of §Mono's theorems: every toy's dout ignores the legality, so no toy has a LegalChosen outcome that is no LegalAll one, and only §Mono's proofs, ct_chosen_sub's shape and ChosenSub's pin refuse it.
- dr_page back to one conjunct (R14C-1's third item) (G_drpage_v10): its second conjunct is unused by version 14's and 15's meaning theorems (pass_meaning destructs DesignRequirements for dr_dec alone; measured by part 2's peel, ~/.cache/lp-ai0c/v15/coq/plants/G_drpage2/peel.txt); the layers are version 12 records (page_weak_rest, ke_design_W) and Check.v's pin.
- dr_call made True (V13_drcall_true): a DesignRequirement no meaning proof uses (NOTE.md §5): Proofs.v compiles, then every design proof, then Check.v.
- dr_dec made True (V13_drdec_true): refused only by pass_meaning's proof (Proofs.v), then the design proofs' shape and Check.v: no toy has a hole open across a decision call or return.

**The plant table** (every row, as the summary gives it; each row's own description, review 13's R13C-3) [M:
`~/.cache/lp-ai0c/v15/plants/table15.md`, made by `plants/planttable15.py` from the summary]:

| row | planted | refused by | culprit printed |
|---|---|---|---|
| P00control | control (unmodified) | passes | `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git canno...` |
| A_module | `Module PrimInt63. Theorem cheat ...` (review 4, A1) | grep | `Toy.v:558:Module PrimInt63. Theorem cheat : True. Proof. exact I. Qed. End PrimInt63.` |
| B_hypothesis | a top-level `Hypothesis cheat_v : False` used by a lemma | coqchk | `options: no Global command; the 3 option commands on the blanked text are exactly options.allow's (Set Nonrecu...` |
| C_funext | a lemma using `functional_extensionality` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| D1_admitted_comment | `Admitted` in a comment (Holes.v's version 11 header) | grep | `Holes.v:1:(* Admitted AI-0c part 1, version 14 (version 13's but for this sentence's last clause and the trace...` |
| P1_shadow | P1: funext inside `Proofs.ready_iff`'s proof, `Toy.ready_iff := tt` shadowing it (A5-1) | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P2_blacklist | P2: `Add Search Blacklist "ready_iff"` | grep | `Proofs.v:5049:Add Search Blacklist "ready_iff".` |
| P2_blacklist_nogrep | P2 nogrep, with funext in `ready_iff` | stage 1 (the option whitelist, version 14) | `2a3 / > Proofs.v: Add Search Blacklist .` |
| P3_unicode | P3: a funext lemma named `cause_é` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P4_local | P4: a funext lemma declared `#[local]` | grep (an attribute) | `Proofs.v:5049:#[local] Theorem cause_loc : forall (f g : nat -> nat), (forall x, f x = g x) -> f = g.` |
| P4_local_nogrep | P4 nogrep | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P5_subproof | P5: funext lemmas named `cause_subproof` and `Private_cause` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P6_parray_axiom | P6: `Definition pa_ax := PArray.array_ext` (A5-3) | the audit | `Constant Coq.Array.PArray.array_ext` |
| P7_local_decl | P7: `Local Definition` of funext | grep or belt0 (a Local declaration) | `Proofs.v:5049:Local Definition fe_loc := @functional_extensionality_dep.` |
| P8_classic_shadow | P8: `classic`, under the name `toy_fuel` that Toy.v also uses (R5C-5) | the audit | `Constant Coq.Logic.Classical_Prop.classic` |
| P9_weakened_headline | P9: `Proofs.ready_iff` restated as `True`, the real theorem renamed | Check.v (the binding), at `Proofs_ready_iff` (l.125) | `File "./Check.v", line 125, characters 5-27: / Error: / The term "Proofs.ready_iff" has type "True" while it i...` |
| T1_table_row | T1: one row of `LoopTable.v` changed | stage 0 (the generator) | `FAIL: LoopTable.v is not the generator's output` |
| K1_coqchk_header | K1: coqchk's header renamed `* Axioms (126):`, a foreign axiom added (A5-4) | coqchk's grammar | `unexpected:     AI0c.Proofs.cheat / unexpected: * Axioms (126):` |
| K2_coqchk_sameline | K2: a foreign axiom on the `* Axioms:` line | coqchk's grammar | `unexpected: * Axioms: AI0c.Proofs.cheat / unexpected:     Coq.Numbers.Cyclic.Int63.PrimInt63.compares` |
| K3_coqchk_empty | K3: coqchk prints nothing | coqchk's grammar | `options: no Global command; the 3 option commands on the blanked text are exactly options.allow's (Set Nonrecu...` |
| J0_broken_mutant | version 12's J0_broken_mutant on version 13's mutants.sh: j1's replacement text broken (pass -> pas), so the mutant is not well-typed | mutants: not well-typed | `File "./AI0c.v", line 1573, characters 21-24: / Error: The reference pas was not found in the current environm...` |
| T2_excerpt_tampered | T2: the excerpt changed to stop on a compile, its sha256 header recomputed | stage 0 (the generator) | `FAIL: LoopTable.v is not the generator's output` |
| T3_excerpt_and_table | T3: T2 plus `LoopTable.v` regenerated | LoopTable.v's `loop_table_ok` | `File "./LoopTable.v", line 380, characters 47-54: / Error: / The term "eq_refl" has type "table_failures = tab...` |
| V1_notation_headline | V1: `ready_iff` an alias Notation over a theorem that takes `classic` (A6-2) | grep | `Proofs.v:1534:Notation ready_iff := (ready_iff_h Classical_Prop.classic).` |
| V1_notation_nogrep | V1 nogrep | Check.v's Locate (stage 3) | `Notation AI0c.Proofs.ready_iff (shorter name to refer to it in current context is Proofs.ready_iff)` |
| V2_load_nested_decoy | V2: `Load "Evil".` with a nested funext module behind a namesake (A6-4) | grep | `Toy.v:558:Load "Evil".` |
| V2_load_nested_nogrep | V2 nogrep | the audit's Search parse | `Toy: 61 Search entries, 60 of the form Toy.<name> (a nested module's name is refused) / Toy.M.fe:` |
| V3_untyped_check | version 12's v3.py on version 13's toy_pass (a legality first) | Check.v (the binding), at `Holes_dodge_none_refused` (l.796) | `File "./Check.v", line 796, characters 5-35: / Error: / The term "Holes.dodge_none_refused" has type "True" / ...` |
| P10weak | P10weak: `dodge_none_refused` restated as `True` (R6C-6) | Check.v (the binding), at `Holes_dodge_none_refused` (l.796) | `File "./Check.v", line 796, characters 5-35: / Error: / The term "Holes.dodge_none_refused" has type "True" / ...` |
| P11weak | version 12's P11weak on version 13's toy_no_kill: True, Check.v unchanged | Check.v (the binding), at `Toy_toy_no_kill` (l.850) | `File "./Check.v", line 850, characters 5-26: / Error: / The term "Toy.toy_no_kill" has type "True" while it is...` |
| P12b | P12b: `Hypothesis cheat_h : False` in Section TreatmentFacts, used by `treatment_case_blind` (R6C-6) | Check.v (the binding), at `Proofs_treatment_case_blind` (l.326) | `File "./Check.v", line 326, characters 5-38: / Error: / The term "Proofs.treatment_case_blind" has type / "Fal...` |
| V1b_class_hint | V1b: `ready_iff {Hc : EMc}`, the class filled by a Hint with `classic` (A6-2 vote 1) | Check.v (the binding), at `Proofs_ready_iff` (l.125) | `File "./Check.v", line 125, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "Proofs.EMc ->` |
| V1b_class_hint_nogrep | V1b nogrep | Check.v (the binding), at `Proofs_ready_iff` (l.125) | `File "./Check.v", line 125, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "Proofs.EMc ->` |
| G1_class_instance_unused | G1: an unused `Class` and `Instance` | grep | `Toy.v:558:Class Inh (A : Type) : Type := inh : A. / Toy.v:559:Instance inh_nat : Inh nat := 0%nat.` |
| G2_infix_unused | G2: an unused `Infix` | grep | `Holes.v:707:Infix "+++" := app (at level 60, right associativity).` |
| PB_implicit_false | plant B: `ready_iff {Hf : False}` (A6-2 vote 0) | Check.v (the binding), at `Proofs_ready_iff` (l.125) | `File "./Check.v", line 125, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "False ->` |
| V13_why_confirm | version 12's V13_why_confirm (version 10's row) on version 13's loop: the confirming pass's Outside reason forgotten (made WNoSummary), in both of loop_dec's confirming-pass calls | Proofs.v's compile, at `loop_dec_S` (l.1152) | `File "./Proofs.v", line 1152, characters 7-18: / Error: / In environment / Fx : Type` |
| C1_untyped_check_line | C1: an untyped `Check AI0c.Toy.toy_pass.` appended to Check.v | Check.v's form (stage 3) | `not a binding: Check AI0c.Toy.toy_pass.` |
| C2_check_imports | C2: Check.v Imports the AI0c libraries | Check.v's form (stage 3) | `the preamble is not the three expected lines` |
| V4_jmeq | V4: `JMeq_eq` | the audit | `Constant Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq` |
| V5_proof_irrelevance | V5: `proof_irrelevance` | the audit | `Constant Coq.Logic.ProofIrrelevance.proof_irrelevance` |
| V6_uint63_spec | V6: `Uint63.lsl_spec` | the audit | `Constant Coq.Numbers.Cyclic.Int63.Uint63.lsl_spec` |
| V7_float_axiom | V7: `FloatAxioms.Prim2SF_valid` | the audit | `Constant Coq.Floats.FloatAxioms.Prim2SF_valid` |
| V8_instance | V8: a funext `Class` and `Instance` | grep | `Proofs.v:5049:Class FEc : Prop := fe_c : forall (f g : nat -> nat), (forall x, f x = g x) -> f = g. / Proofs.v...` |
| V8_instance_nogrep | V8 nogrep | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V9b_program_obligation | V9b: a funext `Program` obligation | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V10_load_unsafe_fix | V10: `Load` of a file with `Unset Guard Checking` and a looping fixpoint | grep | `Toy.v:558:Load "Evil2".` |
| V10_load_unsafe_fix_nogrep | V10 nogrep | coqchk's grammar | `unexpected: * Constants/Inductives relying on unsafe (co)fixpoints: / unexpected:     AI0c.Toy.loopf` |
| V11_primitive_redecl | V11: `Primitive myadd := #int63_add` | coqchk | `options: no Global command; the 3 option commands on the blanked text are exactly options.allow's (Set Nonrecu...` |
| V12_load_admitted | V12: `Load` of an `Admitted` theorem | grep | `Split.v:718:Load "Evil3".` |
| V12_load_admitted_nogrep | V12 nogrep | coqchk | `options: no Global command; the 3 option commands on the blanked text are exactly options.allow's (Set Nonrecu...` |
| R7_eof_weak | Holes.v's `everyeof_none_refused` restated as `True` | Check.v (the binding), at `Holes_everyeof_none_refused` (l.812) | `File "./Check.v", line 812, characters 5-38: / Error: / The term "Holes.everyeof_none_refused" has type "True"...` |
| R7_retoken_weak | Holes.v's `retoken_wrong_table_refused` restated as `True` | Check.v (the binding), at `Holes_retoken_wrong_table_refused` (l.816) | `File "./Check.v", line 816, characters 5-44: / Error: / The term "Holes.retoken_wrong_table_refused" has type ...` |
| R7_twin_weak | Split.v's `twin_unreached` restated as `True` | Split.v's compile, at `split_reached_not_admissible` (l.576) | `File "./Split.v", line 576, characters 30-46: / Error: Illegal application (Non-functional construction):  / T...` |
| R7_excl_sechyp | a `Variable cheat_x : False` in Section TreatmentFacts, used by `pass_kill_exclusive` | Sentinels.v's compile, at `reloc_no_kill12` (l.1259) | `File "./Sentinels.v", line 1259, characters 29-35: / Error: / The term "Esplit" has type "Engine" while it is ...` |
| R7_compose_hyp | a `Hypothesis G_cheat : False` in Section Compose, used by `g_clear` | Proofs.v's compile, at `kpass_exact_gen` (l.995) | `File "./Proofs.v", line 995, characters 66-69: / Error: / In environment / E : Engine` |
| R6_P7io0 | review 6's P7io0: funext inside `Holes.io0` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| R7_C3_hole_binding | version 12's R7_C3_hole_binding on version 13's toy_no_kill: True, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R7_C4_dropped_binding | version 12's R7_C4_dropped_binding on version 13's toy_no_kill: True, its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (751 heads, 752 manifest lin...` |
| N1_h2_skipn | review 7 fresh N1: a list helper in h2/coq's Interp.v, no ai0c file changed | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| N3_h2_axiom_unused | review 7 fresh N3: an unused Axiom in h2/coq's Interp.v (v7: refused by coqchk) | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| N2_check_hole | version 12's N2_check_hole on version 13's toy_no_kill: True, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| N2b_check_partial_hole | review 7 fresh N2b: ready_iff restated as forall ..., True; its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| N5_check_drop | version 12's N5_check_drop on version 13's toy_no_kill: True, its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (751 heads, 752 manifest lin...` |
| H2_sha_only | h2.sha256 alone edited: one hex digit of Interp.v's hash | stage 0 (the h2 pin) | `< 35a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 25a4d8325c82f515a954262...` |
| H2_both (LIMIT) | N1's helper in Interp.v AND h2.sha256 re-hashed to match: what the hash pin alone cannot see; only f4f50725's blobs can (G1_h2_both_git) | passes | differs from P00control's log in 2 lines: `sha256 h2.sha256`, `pin Interp.v` |
| C3_evar | version 12's C3_evar on version 13's toy_no_kill: True, its binding's statement ?[P] | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| C3_fun_hole | a binder written `fun _` again in Holes_emph_execution_hole (the statement is unchanged) | Check.v's form (stage 3) | `` binding Holes_emph_execution_hole: a hole `_` in its statement `` |
| C3_heads_extra | a head in Check.heads that Check.v does not bind | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_extra / the sorted heads are not Check.heads (752 heads, 753 manifest lines...` |
| C3_heads_dup | Check.heads lists its first head twice | Check.v's form (stage 3) | `twice in Check.heads: AI0c.AI0c.Alt_ind / the sorted heads are not Check.heads (752 heads, 753 manifest lines)` |
| C3_heads_gone | Check.heads deleted | stage 0 (the source list) | `FAIL: the source Check.heads is missing` |
| C3_both_dropped (LIMIT) | version 12's C3_both_dropped on version 13's toy_no_kill: restated as True, its binding and its Check.heads line deleted: what the manifest cannot see (the committed diff shows it) | passes | differs from P00control's log in 9 lines: `sha256 Toy.v`, `sha256 Check.v`, `sha256 Check.heads`, `Check.v: each`, `Check.v: sha256`, `Check.v: 751`, `reach: from`, `audit: the`, `audit: 3437` |
| G0_control_git | control in a git checkout (`git clone --shared`), where git sees f4f50725 and 15c59737 | passes | differs from P00control's log in 3 lines: `ok h2.sha256`, `ok LoopTable.v`, `ALL OK` |
| G1_h2_both_git | N1's helper in Interp.v AND h2.sha256 re-hashed to match: what the hash pin alone cannot see; only f4f50725's blobs can (G1_h2_both_git) | stage 0 (f4f50725's blobs) | `< 6a22752b068400634adf070ea11d6a9d75d7c30886771dc41e5b84168550b0c8  Interp.v / --- / > 25a4d8325c82f515a954262...` |
| G2_h2_other_git | a tracked h2/coq file outside the three (Main.v) changed: only git's diff sees it | stage 0 (`git diff f4f50725`) | `docs/v27/spike/h2/coq/Main.v / 2 ++ / 1 file changed, 2 insertions(+)` |
| R8_binder_hole | version 12's R8_binder_hole on version 13's toy_no_kill: restated with a False premise; its binding gains an untyped, unused binder h, whose type a Definition fills from the head's | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R8_binder_hole_headline | review 8 closure: the headline ready_iff restated with a False premise; its Check.v binding reads `forall h E O W L R K, static_ready_iff_pdflatex_stmt E O W L R K` | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R8F1_plantC | version 12's R8F1_plantC on version 13's text: pass_kill_exclusive's binding hides its two premises (the PASS and In d members) behind untyped binders hp hin | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R8_reach_every_pass | review 8 closure plants_extra/R8_reach_every_pass (R8C-2), ported to version 9's text: ReachesBody's every-pass clause weakened to True, and Toy.v's bullet for it adjusted | Proofs.v's compile, at `pass_members_reach_body` (l.2182) | `File "./Proofs.v", line 2182, characters 89-99: / Error: No such assumption.` |
| R8_reach_every_pass_L2 | R8_reach_every_pass with its first catcher removed (Proofs.v's pass_members_reach_body, its binding and its Check.heads line): the two-pass sentinel must refuse it | Sentinels.v's compile, at `only_twins_halt_fails` (l.485) | `File "./Sentinels.v", line 485, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R8_reach_every_pass_L3 | R8_reach_every_pass_L2 with the sentinels that refuse it removed too (Sentinels.v's only_twins_halt_fails, whose proof builds the every-pass clause, and two_pass_refuted; their bindings and Check.heads lines): Check.v's ReachesBody_eq must refuse it — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Check.v (the equation), at `ReachesBody_eq` (l.1527) | `File "./Check.v", line 1527, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R8F4_plantK | review 8 fresh plantK (R8F-4): KPass narrowed to the file systems the kernel's INITIAL abstract files describe (`k_gamma_files K f fs` -> `k_gamma_files K (k_init_files K cfg) fs`) | Proofs.v's compile, at `decided_kpass_next` (l.2111) | `File "./Proofs.v", line 2111, characters 62-65: / Error: / In environment / E : Engine` |
| R8F4_plantK_L2 | plantK with Proofs.v's decided_kpass_next removed (and Sentinels.v's two_pass_refuted, which uses it; their bindings and Check.heads lines): the two-pass sentinel k2_second_pass_files (K2's second pass runs from a NON-initial file state) must refuse it — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Sentinels.v's compile, at `k2_second_pass_files` (l.664) | `File "./Sentinels.v", line 664, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R8F4_plantK_L3 | plantK_L2 with k2_second_pass_files removed too (and only_every_pass_fails, which uses it; their bindings and Check.heads lines): Check.v's KPass_eq must refuse it — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Check.v (the equation), at `KPass_eq` (l.1412) | `File "./Check.v", line 1412, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R9_drop_obs_upper | version 12's R9_drop_obs_upper on version 13's text: adm_obs_upper dropped | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-44: / Error: The variable adm_obs_upper was not found in the curre...` |
| R9_drop_inv_upper | version 12's R9_drop_inv_upper on version 13's text: adm_inv_upper dropped | Proofs.v's compile, at `inv_lreach` (l.4014) | `File "./Proofs.v", line 4014, characters 45-58: / Error: The variable adm_inv_upper was not found in the curre...` |
| R9_crst_true | version 12's R9_crst_true on version 13's text: adm_obs_upper's clos_refl_sym_trans (of twinD) weakened to a constant True | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-74: / Error: / In environment / E : Engine` |
| R9_defs_unlisted | brief §3: a name removed from Check.defs (KPass), its equation kept | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (507 equations, 61 eliminator bindings, 567 m...` |
| R9_defs_listed_no_eq | a name with no equation added to Check.defs, in sorted place (version 10: tt_output_text, as version 9's HoleEnd is pinned now) | Check.v's form (stage 3) | `no equation or eliminator binding in Check.v: AI0c.AI0c.tt_output_text / the pins are not Check.defs (507 equa...` |
| R9_defs_both_dropped | ReachesBody's equation deleted from Check.v AND its name from Check.defs: what the manifest comparison cannot see; Coq's reachability search must | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.ReachesBody` |
| R9_unlisted_chain_def | version 12's R9_unlisted_chain_def on version 13's text: MemberOk, the three member conditions of version 13's PASS (ReachesBody, LTwinsHalt, decided), an unlisted Prop-valued Definition on ai0c_pass_stmt's chain (version 12's ai0c_pass12_stmt left as it is) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.MemberOk` |
| R9_field_unbound (SHA) | a record field the statements reach (k_gamma_files) no longer bound in Check.v (its binding and its Check.heads line deleted) | passes | differs from P00control's log in 8 lines: `sha256 Check.v`, `sha256 Check.heads`, `Check.v: each`, `Check.v: sha256`, `Check.v: 751`, `reach: from`, `audit: the`, `audit: 3437` |
| R9_eq_body_changed | an equation's written body changed in Check.v alone: ReachesBody_eq's every-pass clause ends in True instead of the body start | Check.v (the equation), at `ReachesBody_eq` (l.1572) | `File "./Check.v", line 1572, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R9_def_body_eq_only | a body change no proof sees: Installed's last conjunct (inst_fs inst = fs_exact) made True; only Check.v's Installed_eq can refuse it | Check.v (the equation), at `Installed_eq` (l.1493) | `File "./Check.v", line 1493, characters 23-30: / Error: / In environment / E : AI0c.Engine` |
| C_sha_comment (SHA) | a comment appended to AI0c.v: everything passes; the log must differ from the control's in AI0c.v's sha256 line alone (brief §3(c)) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| L_body_with_eq (LIMIT) | LIMIT: a body change made TOGETHER with its Check.v equation: agrees_with's KNotReady case forgets the pdf flag, in AI0c.v and in agrees_with_eq; no proof reads it | passes | differs from P00control's log in 4 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| L_record_component | version 15: version 14's port (scripts/v14/port/L_record_component.sh) with the two kernels version 15 adds (§H (c) ported's Krc14, §N (d)'s Khv: 8, not 6) version 13's L_record_component on version 14's text (scripts/v13/L_record_component.sh, then): version 14's kernels (§L's khl, §M's kcm, §H (d)'s krg and krg2, §A's ksa, §K's kk14) prove the first conjunct by a destruct of the segment's end; each given `exact I` too | Check.v (the equation), at `page_segments_stmt_eq` (l.3147) | `File "./Check.v", line 3147, characters 18-25: / Error: / In environment / L : AI0c.Layout` |
| L_computational | LIMIT: a computational definition changed on inputs no Example tests: a `%&` first line is GRAY only in a main file shorter than 10^6 bytes | Check.v (the equation), at `pct_amp_line_eq` (l.3157) | `File "./Check.v", line 3157, characters 14-21: / Error: / In environment / t : list Z` |
| R9C_R7_C3_evar | version 12's C3_evar on version 13's toy_no_kill: True, its binding's statement ?[P] | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| R9C_R7_N1_h2_skipn | review 7 fresh N1: a list helper in h2/coq's Interp.v, no ai0c file changed | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| R9C_R7_N2_check_hole | version 12's N2_check_hole on version 13's toy_no_kill: True, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R9C_R7_N2b_check_partial_hole | review 7 fresh N2b: ready_iff restated as forall ..., True; its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| R9C_R7_N3_h2_axiom_unused | review 7 fresh N3: an unused Axiom in h2/coq's Interp.v (v7: refused by coqchk) | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| R9C_R7_N5_check_drop | version 12's N5_check_drop on version 13's toy_no_kill: True, its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (751 heads, 752 manifest lin...` |
| R9C_R8C2_reach_every_pass | review 8 closure R8C-2: ReachesBody's every-pass clause weakened to True; Toy.v's bullet follows | Proofs.v's compile, at `pass_members_reach_body` (l.2182) | `File "./Proofs.v", line 2182, characters 89-99: / Error: No such assumption.` |
| R9C_R8C2_L2_no_proofs_catcher | R8C-2 plant with Proofs.v's pass_members_reach_body (and its binding and head) removed: the sentinel or Check.v's ReachesBody_eq must catch it | Sentinels.v's compile, at `only_twins_halt_fails` (l.485) | `File "./Sentinels.v", line 485, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R9C_R8C2_L2b_sentinel_only | L2 (no Proofs.v catcher), with Sentinels' §A proof script adjusted to the weakened clause: what is left to catch it is two_pass_refuted (and Check.v's ReachesBody_eq after it) | Sentinels.v's compile, at `two_pass_refuted` (l.677) | `File "./Sentinels.v", line 677, characters 12-50: / [unused-intro-pattern,tactics,default] / File "./Sentinels...` |
| R9C_R8C2_L3_eq_updated | as L2, and Check.v's ReachesBody_eq written for the weakened body: only the sentinel is left | Sentinels.v's compile, at `only_twins_halt_fails` (l.485) | `File "./Sentinels.v", line 485, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R9C_R8C2_L3b_eq_only | L2b, and two_pass_refuted's proof replaced by one that no longer needs the clause cannot exist; so instead: two_pass_refuted, only_every_pass_fails and their bindings/heads removed: only Check.v's ReachesBody_eq is left to catch the weakening — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Check.v (the equation), at `ReachesBody_eq` (l.1518) | `File "./Check.v", line 1518, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R9C_R8F1_implicit_arg | an implicit argument the statement does not fix (List.In's element type), filled from the head | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9C_R8F1_plantC | version 12's R8F1_plantC on version 13's text: pass_kill_exclusive's binding hides its two premises (the PASS and In d members) behind untyped binders hp hin | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R9C_R8F4_plantK | review 8 fresh R8F-4: KPass narrowed to the kernel's initial abstract files | Proofs.v's compile, at `decided_kpass_next` (l.2111) | `File "./Proofs.v", line 2111, characters 62-65: / Error: / In environment / E : Engine` |
| R9C_R8F4_K_L2_no_lemma | plantK with Proofs.v's decided_kpass_next (and the sentinel two_pass_refuted that uses it, with their bindings and heads) removed: k2_second_pass_files is left to catch it — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Sentinels.v's compile, at `k2_second_pass_files` (l.664) | `File "./Sentinels.v", line 664, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R9C_R8F4_K_L3_eq_only | K_L2, and Sentinels' remaining §B theorems (k2_second_pass_files, only_every_pass_fails) removed with their bindings: only Check.v's KPass_eq is left to catch the narrowing — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Check.v (the equation), at `KPass_eq` (l.1412) | `File "./Check.v", line 1412, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R9C_R8_binder_hole | version 12's R8_binder_hole on version 13's toy_no_kill: restated with a False premise; its binding gains an untyped, unused binder h, whose type a Definition fills from the head's | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R9C_R8_binder_hole_headline | review 8 closure R8C-1: ready_iff restated with a False premise | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9C_V9_defs_remove | review 9 closure: `KPass` removed from Check.defs | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (507 equations, 61 eliminator bindings, 567 m...` |
| R9C_V9_drop_inv_upper | version 12's R9_drop_inv_upper on version 13's text: adm_inv_upper dropped | Proofs.v's compile, at `inv_lreach` (l.4014) | `File "./Proofs.v", line 4014, characters 45-58: / Error: The variable adm_inv_upper was not found in the curre...` |
| R9C_V9_drop_obs_upper | version 12's R9_drop_obs_upper on version 13's text: adm_obs_upper dropped | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-44: / Error: The variable adm_obs_upper was not found in the curre...` |
| R9C_V9_rst_true | version 12's R9_crst_true on version 13's text: adm_obs_upper's clos_refl_sym_trans (of twinD) weakened to a constant True | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-74: / Error: / In environment / E : Engine` |
| R9C_V9_unlisted_alias | a convertible, unlisted Prop-valued alias on the PASS chain (Pinned); Check.v unchanged | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.HasBody` |
| R9C_X_kcases | a computational change under decide (the fold's case bound); no Example runs the fold | Check.v (the equation), at `K_cases_eq` (l.2403) | `File "./Check.v", line 2403, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.K_cases = AI0c.K_ca...` |
| R9F_obfield | version 13's obfield rows (review 9 fresh's obfield, an added Obligations field ob_twinfree) on version 14's text: SCRIPT, then the field reads dout's returns at LegalAll (version 14's twin is a definition after Obligations; version 13's twin was dout's returns, twin13), and the kernels on Toy.v's Rtoy, whose dout is empty (Toy's Ktoy, §B's K2), take the bullet `intros a c c' _ _ [].` (§C's Rb keeps version 13's: its dout's returns are equality); version 14's kernels (§L, §M, §H (d), §A, §K) get no bullet, so a layer admits them | Sentinels.v's compile, at `kr_obligations` (l.1160) | `File "./Sentinels.v", line 1160, characters 102-113: / Error: / In environment / b, b' : bool` |
| R9F_obfield_L2 | version 13's obfield rows (review 9 fresh's obfield, an added Obligations field ob_twinfree) on version 14's text: SCRIPT, then the field reads dout's returns at LegalAll (version 14's twin is a definition after Obligations; version 13's twin was dout's returns, twin13), and the kernels on Toy.v's Rtoy, whose dout is empty (Toy's Ktoy, §B's K2), take the bullet `intros a c c' _ _ [].` (§C's Rb keeps version 13's: its dout's returns are equality); version 14's kernels (§L, §M, §H (d), §A, §K) get no bullet, so a layer admits them; layer: with `Sentinels.kr_obligations`, `Sentinels.kl_obligations`, `Sentinels.k0p_obligations`, `Sentinels.k1p_obligations`, `Sentinels.klo_obligations`, `Sentinels.k0fw_obligations`, `Sentinels.krc_obligations`, `Sentinels.k0rc_obligations`, `Sentinels.k0q_obligations`, `Sentinels.k0e_obligations`, `Sentinels.kk_obligations`, `Sentinels.khl_obligations`, `Sentinels.kcm_obligations`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.ksa_obligations`, `Sentinels.kk14_obligations`, `Sentinels.krc14_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the eliminator binding), at `AI0c_Obligations_ind` (l.2099) | `File "./Check.v", line 2099, characters 5-31: / Error: / The term "AI0c.Obligations_ind" has type / "forall (E...` |
| R9F_obsfield | version 13's V10_obsfield (review 9 fresh's obsfield) on version 14's ObsAdmissible: the field adm_no_events added after adm_keeps; version 14's field-by-field constructions (Toy's toy_admissible, Sentinels' i2_admissible14) get its bullet; Proofs.v's keepsD_admissible (and through it lreached_admissible and every toy built so) is given nothing: its five premises do not give it (version 13's Split.v split_admissible and Sentinels.v r_admissible are ObsAdmissible13's, another record) | Proofs.v's compile, at `keepsD_admissible` (l.4095) | `File "./Proofs.v", line 4095, characters 0-4: / Error:  (in proof keepsD_admissible): Attempt to save an incom...` |
| R9F_fs_exact | review 9 fresh fs_exact: the work root's file system named case-folding | Check.v (the equation), at `fs_exact_eq` (l.2874) | `File "./Check.v", line 2874, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.fs_exact = AI0c.fs_...` |
| R9F_warn | review 9 fresh warn: warning_issued := 3 (hist_ok then admits fatal_error_stop) | Check.v (the equation), at `warning_issued_eq` (l.3277) | `File "./Check.v", line 3277, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.warning_issued = AI...` |
| R9F_ttb | review 9 fresh ttb: tt_backed_up := 4 | Check.v (the equation), at `tt_backed_up_eq` (l.3260) | `File "./Check.v", line 3260, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.tt_backed_up = AI0c...` |
| R9F_job | review 9 fresh job: exit code 1 mapped to 0 whenever e_rev <> [] (the toys' engines have []) | Check.v (the equation), at `job_eq` (l.3002) | `File "./Check.v", line 3002, characters 21-28: / Error: / In environment / E : AI0c.Engine` |
| V10_ctor_added | version 12's V10_ctor_added on version 13's text: Why gains a constructor after WAlternatives (version 13's last) | Check.v (the eliminator binding), at `AI0c_Why_ind` (l.2273) | `File "./Check.v", line 2273, characters 5-23: / Error: / The term "AI0c.Why_ind" has type / "forall P : AI0c.W...` |
| V10_field_reorder | two record fields of ONE type reordered (FsSem's fs_case_fold and fs_normalise); fs_exact (mkFsSem false false) and its equation still hold | Check.v (the eliminator binding), at `AI0c_FsSem_ind` (l.1899) | `File "./Check.v", line 1899, characters 5-25: / Error: / The term "AI0c.FsSem_ind" has type / "forall P : AI0c...` |
| V10_field_reorder_Split | two record fields of one type reordered in a toy's configuration (Split's sc_line, sc_col): the toys' proofs read them by position | Split.v's compile, at `c1_body_start` (l.253) | `File "./Split.v", line 253, characters 35-46: / Error: / In environment / d : Doc` |
| V10_new_def_unpinned | a new computational definition on a reached chain, with no pin: tt_parameter := tt_param0, convertible to its old body, so tt_parameter_eq still holds by eq_refl | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.tt_param0` |
| V10_opaque_reached | an opaque constant in a reached body, in a subterm reduction erases (tt_parameter := let _ := OpqI in 0, OpqI a Lemma ended by Qed), its equation unchanged and still holding by eq_refl. Against the first version 10 search, which read Coq's unfold (beta-iota-zeta normal), this ended ALL OK; the search now reads the body as written | stage 4a (an opaque constant) | `FAIL: the statements reach an opaque AI0c constant (no equation can pin it)` |
| V10_opaque_live | an opaque constant in a reached body where reduction cannot erase it: fs_exact := if OpqB then mkFsSem false false else mkFsSem false false, OpqB a Lemma ended by Qed, written into fs_exact_eq too so that eq_refl still holds; no equation can pin OpqB's body. (Its first try, on tt_parameter, failed at Holes.v, whose proofs compute with it.) | stage 4a (an opaque constant) | `FAIL: the statements reach an opaque AI0c constant (no equation can pin it)` |
| V10_pin_unreached | a pin of an unreached name: an equation for tt_output_text, which no statement reaches, and its Check.defs line | stage 4a (a pin of an unreached name) | `pinned, not reached: AI0c.AI0c.tt_output_text` |
| V10_elim_dropped | an eliminator binding dropped with its Check.heads and Check.defs lines (FsSem): what the manifests cannot see; the search must | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.FsSem` |
| V10_L_ind_with_elim (LIMIT) | version 12's V10_L_ind_with_elim on version 13's text: the constructor and its eliminator binding and LoopTable's equation changed together (a LIMIT) | passes | differs from P00control's log in 7 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `Check.v: 752`, `reach: from`, `audit: 3439` |
| D_RB1 | discrimination: ReachesBody's every-pass clause narrowed to the document's own first pass (KPass K d fs /\ fs = its own files); every proof that shows the clause ignores its KPass | Proofs.v's compile, at `pass_members_reach_body` (l.2182) | `File "./Proofs.v", line 2182, characters 89-99: / Error: No such assumption.` |
| D_RB1_L2 | D_RB1_L2: D_RB1 with its earlier catchers admitted (Proofs:pass_members_reach_body) | Sentinels.v's compile, at `two_pass_refuted` (l.679) | `File "./Sentinels.v", line 679, characters 31-33: / Error: / In environment / Inv : conf Rtoy -> Prop` |
| D_RB1_L3 | D_RB1_L3: D_RB1 with its earlier catchers admitted (Proofs:pass_members_reach_body Sentinels:two_pass_refuted); layer: with `Sentinels.two_pass_refuted14` out of the way | Check.v (the equation), at `ReachesBody_eq` (l.1572) | `File "./Check.v", line 1572, characters 22-29: / Error: / In environment / W : AI0c.World` |
| D_TH1 | discrimination: TwinsHalt's every-pass clause narrowed to the document's own first pass (KPass K d fs /\ fs = its own files); section A's refutation, a first-pass one whose statement still holds, given the conjunction it now needs | Proofs.v's compile, at `closed_on_member` (l.2132) | `File "./Proofs.v", line 2132, characters 53-55: / Error: / In environment / E : Engine` |
| D_TH1_L2 | D_TH1_L2: D_TH1 with its earlier catchers admitted (Proofs:closed_on_member) | Sentinels.v's compile, at `late_fails_twins_halt` (l.1697) | `File "./Sentinels.v", line 1697, characters 20-22: / Error: / In environment / K : Kernel Lsplit Rl` |
| D_TH1_L3 | D_TH1_L3: D_TH1 with its earlier catchers admitted (Proofs:closed_on_member Sentinels:late_fails_twins_halt) | Check.v (the equation), at `TwinsHalt_eq` (l.1607) | `File "./Check.v", line 1607, characters 35-42: / Error: / In environment / W : AI0c.World` |
| D_TH0 | discrimination: TwinsHalt made vacuous (KPass K d fs /\ False); every proof that shows it ignores its KPass | Proofs.v's compile, at `closed_on_member` (l.2132) | `File "./Proofs.v", line 2132, characters 53-55: / Error: / In environment / E : Engine` |
| D_TH0_L2 | D_TH0_L2: D_TH0 with its earlier catchers admitted (Proofs:closed_on_member) | Sentinels.v's compile, at `d0_fails_twins_halt` (l.458) | `File "./Sentinels.v", line 458, characters 18-20: / Error: / In environment / K : Kernel Lsplit Rst` |
| D_TH0_L3 | D_TH0_L3: D_TH0 with its earlier catchers admitted (Proofs:closed_on_member Sentinels:d0_fails_twins_halt) | Sentinels.v's compile, at `late_fails_twins_halt` (l.1693) | `File "./Sentinels.v", line 1693, characters 20-22: / Error: / In environment / K : Kernel Lsplit Rl` |
| D_TH0_L4 | D_TH0_L4: D_TH0 with its earlier catchers admitted (Proofs:closed_on_member Sentinels:d0_fails_twins_halt Sentinels:late_fails_twins_halt) | Check.v (the equation), at `TwinsHalt_eq` (l.1607) | `File "./Check.v", line 1607, characters 35-42: / Error: / In environment / W : AI0c.World` |
| D_IU | version 13's D_IU on version 14's text: adm_inv_upper (Inv c -> LReached c) made True, field 5's bullet `exact I.` in every construction (lib14.sh) | Proofs.v's compile, at `inv_lreach` (l.4014) | `File "./Proofs.v", line 4014, characters 45-75: / Error: Illegal application (Non-functional construction):  /...` |
| D_IU_L2 | version 13's D_IU on version 14's text: adm_inv_upper (Inv c -> LReached c) made True, field 5's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.inv_lreach` out of the way | Proofs.v's compile, at `inv_determinedL` (l.4024) | `File "./Proofs.v", line 4024, characters 30-60: / Error: Illegal application (Non-functional construction):  /...` |
| D_IU_L3 | version 13's D_IU on version 14's text: adm_inv_upper (Inv c -> LReached c) made True, field 5's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.inv_lreach`, `Proofs.inv_determinedL`, `Proofs.lmain`, `Proofs.pass_meaning`, `Proofs.adm_mono`, `Proofs.adm_both_reach` out of the way | Sentinels.v's compile, at `kill68_not_admissible14` (l.7177) | `File "./Sentinels.v", line 7177, characters 57-85: / Error: / In environment / lg : Legality` |
| D_OU | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh) | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-61: / Error: Illegal application (Non-functional construction):  /...` |
| D_OU_L2 | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.same_obs_off_dec`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Toy.v's compile, at `toy_obs_not_admissible` (l.455) | `File "./Toy.v", line 455, characters 17-47: / Error: Illegal application (Non-functional construction):  / The...` |
| D_OU_L3 | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.same_obs_off_dec`, `Toy.toy_obs_not_admissible`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Sentinels.v's compile, at `hl_kill_under_eq` (l.5829) | `File "./Sentinels.v", line 5829, characters 6-24: / Error: No product even after head-reduction.` |
| D_OU_L4 | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.same_obs_off_dec`, `Toy.toy_obs_not_admissible`, `Sentinels.hl_kill_under_eq`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Sentinels.v's compile, at `kill68_refuted14` (l.7155) | `File "./Sentinels.v", line 7155, characters 63-91: / Error: / In environment / lg : Legality` |
| D_OU_L5 | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.same_obs_off_dec`, `Toy.toy_obs_not_admissible`, `Sentinels.hl_kill_under_eq`, `Sentinels.kill68_refuted14`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Sentinels.v's compile, at `wide_refuted14` (l.7212) | `File "./Sentinels.v", line 7212, characters 61-89: / Error: / In environment / lg : Legality` |
| D_IL | version 13's D_IL on version 14's text: adm_inv_lower (Inv closed under the jump to a doutD return from an LReached configuration) made True, field 4's bullet `exact I.` in every construction (lib14.sh) | Proofs.v's compile, at `inv_lreach` (l.4014) | `File "./Proofs.v", line 4014, characters 11-41: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L2 | version 13's D_IL on version 14's text: adm_inv_lower (Inv closed under the jump to a doutD return from an LReached configuration) made True, field 4's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.inv_lreach` out of the way | Proofs.v's compile, at `reached_not_admissibleL` (l.4142) | `File "./Proofs.v", line 4142, characters 47-77: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L3 | version 13's D_IL on version 14's text: adm_inv_lower (Inv closed under the jump to a doutD return from an LReached configuration) made True, field 4's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.inv_lreach`, `Proofs.reached_not_admissibleL`, `Proofs.lmain`, `Proofs.pass_meaning`, `Proofs.adm_mono` out of the way | Sentinels.v's compile, at `stuck_outside_gen` (l.6066) | `File "./Sentinels.v", line 6066, characters 10-13: / Error: Illegal application (Non-functional construction):...` |
| D_IL_L4 | version 13's D_IL on version 14's text: adm_inv_lower (Inv closed under the jump to a doutD return from an LReached configuration) made True, field 4's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.inv_lreach`, `Proofs.reached_not_admissibleL`, `Proofs.lmain`, `Proofs.pass_meaning`, `Sentinels.stuck_outside_gen`, `Proofs.adm_mono` out of the way | Check.v (the binding), at `AI0c_adm_inv_lower` (l.595) | `File "./Check.v", line 595, characters 5-29: / Error: / The term "AI0c.adm_inv_lower" has type / "forall (W : ...` |
| D_OL | version 13's D_OL on version 14's text: adm_obs_lower (over version 14's twinD) made True, field 9's bullet `exact I.` in every construction (lib14.sh) | Proofs.v's compile, at `eq_not_admissibleL` (l.4141) | `File "./Proofs.v", line 4141, characters 30-60: / Error: Illegal application (Non-functional construction):  /...` |
| D_OL_L2 | version 13's D_OL on version 14's text: adm_obs_lower (over version 14's twinD) made True, field 9's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.eq_not_admissibleL`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Sentinels.v's compile, at `hl_kill_under_eq` (l.5828) | `File "./Sentinels.v", line 5828, characters 6-24: / Error: No product even after head-reduction.` |
| D_RA | discrimination: body_pos's rule (a) (a doubled byte on the literal's line) dropped | AI0c.v's compile, at `bp_hat0` (l.3912) | `File "./AI0c.v", line 3912, characters 47-54: / Error: / The term "eq_refl" has type "body_pos hat0_text = bod...` |
| D_RB | discrimination: body_pos's rule (b) (a % before the literal on its line) dropped | AI0c.v's compile, at `bp_after_percent` (l.3934) | `File "./AI0c.v", line 3934, characters 80-87: / Error: / The term "eq_refl" has type / "body_pos ([120; 92; 37...` |
| D_RC | discrimination: body_pos's rule (c) (another spelling \begin <seps> {document}) dropped | AI0c.v's compile, at `bp_comment_split` (l.3927) | `File "./AI0c.v", line 3927, characters 86-93: / Error: / The term "eq_refl" has type / "body_pos (begin_cs ++ ...` |
| D_RD | discrimination: body_pos's rule (d) (a %& first line) dropped | AI0c.v's compile, at `bp_pct_amp` (l.3970) | `File "./AI0c.v", line 3970, characters 78-85: / Error: / The term "eq_refl" has type / "body_pos ([37; 38; 108...` |
| D_OU_L6 | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.same_obs_off_dec`, `Toy.toy_obs_not_admissible`, `Sentinels.hl_kill_under_eq`, `Sentinels.kill68_refuted14`, `Sentinels.wide_refuted14`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Check.v (the binding), at `AI0c_adm_obs_upper` (l.644) | `File "./Check.v", line 644, characters 5-29: / Error: / The term "AI0c.adm_obs_upper" has type / "forall (W : ...` |
| R9F_obsfield_L2 | version 13's V10_obsfield (review 9 fresh's obsfield) on version 14's ObsAdmissible: the field adm_no_events added after adm_keeps; version 14's field-by-field constructions (Toy's toy_admissible, Sentinels' i2_admissible14) get its bullet; Proofs.v's keepsD_admissible (and through it lreached_admissible and every toy built so) is given nothing: its five premises do not give it (version 13's Split.v split_admissible and Sentinels.v r_admissible are ObsAdmissible13's, another record); layer: with `Proofs.keepsD_admissible`, `Sentinels.hl_kill_under_eq`, `Proofs.adm_mono` out of the way | Check.v (the eliminator binding), at `AI0c_ObsAdmissible_ind` (l.2129) | `File "./Check.v", line 2129, characters 5-33: / Error: / The term "AI0c.ObsAdmissible_ind" has type / "forall ...` |
| V11_twin_prose (SHA) | version 15: version 11's V11_twin_prose on version 15's text: dout is trusted prose; D2 (build_page's page break and the insertion splits) dropped from the decisions, (a)'s list (the log differs in AI0c.v's sha256) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V11_G_line | version 12's V12_G_line (version 11's V11_G_line) on version 13's G.txt, which the narrowed scan (the decision spans) wrote without page_so_far: twin/G.txt's just_box entry dropped | stage 0 (G.txt against gscan.py's output) | `144a145 / > [L] just_box (decl l.24187): post_line_break l.26041,26043` |
| G_drpage_v10 | version 15: version 14's port with the two kernels version 15 adds (Krc14, Khv: 8, not 6) version 13's G_drpage_v10 on version 14's text: page_segments_stmt back to version 10's, its first conjunct only (a segment may hold a hole open across a page builder entry); the toys' design proofs given version 10's bullet, the K0p-style kernels' their first conjunct's proof; version 14: also §L's, §M's, §H (d)'s, §A's and §K's kernels (khl, kcm, krg, krg2, ksa, kk14, whose first conjunct is proved by a destruct of the segment's end) | Proofs.v's compile, at `treatment_outside_if_page_split` (l.1849) | `File "./Proofs.v", line 1849, characters 19-40: / Error: / In environment / E : Engine` |
| G_drpage_v10_L2 | version 15: version 14's port with the two kernels version 15 adds (Krc14, Khv: 8, not 6) version 13's G_drpage_v10 on version 14's text: page_segments_stmt back to version 10's, its first conjunct only (a segment may hold a hole open across a page builder entry); the toys' design proofs given version 10's bullet, the K0p-style kernels' their first conjunct's proof; version 14: also §L's, §M's, §H (d)'s, §A's and §K's kernels (khl, kcm, krg, krg2, ksa, kk14, whose first conjunct is proved by a destruct of the segment's end); layer: with `Proofs.treatment_outside_if_page_split` out of the way | Sentinels.v's compile, at `page_weak_rest` (l.2507) | `File "./Sentinels.v", line 2507, characters 4-16: / Error: Cannot infer an instance of type "conf Rp" for the ...` |
| G_drpage_v10_L3 | version 15: version 14's port with the two kernels version 15 adds (Krc14, Khv: 8, not 6) version 13's G_drpage_v10 on version 14's text: page_segments_stmt back to version 10's, its first conjunct only (a segment may hold a hole open across a page builder entry); the toys' design proofs given version 10's bullet, the K0p-style kernels' their first conjunct's proof; version 14: also §L's, §M's, §H (d)'s, §A's and §K's kernels (khl, kcm, krg, krg2, ksa, kk14, whose first conjunct is proved by a destruct of the segment's end); layer: with `Proofs.treatment_outside_if_page_split`, `Sentinels.page_weak_rest` out of the way | Sentinels.v's compile, at `ke_design_W` (l.4619) | `File "./Sentinels.v", line 4619, characters 25-26: / Error: B is already used.` |
| R10T1_mfA | review 10 trust's mfA: World gains a MANIFEST field `w_pass_io := fun d fs => w_next_pass (w_doc_io d) (w_clear d fs)`, `pass_io` routed through it, Check.v's `pass_io_eq` and `AI0c_World_ind` showing it | the belt's declaration scan | `AI0c.v:233:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB | review 10 trust's mfB: as mfA but the field drops `w_clear`, so `pass_io` no longer clears; Check.v byte for byte mfA's | the belt's declaration scan | `AI0c.v:233:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB_git | as R10T1_mfB, in a `git clone --shared` checkout where git sees the tree | the belt's declaration scan | `AI0c.v:233:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB_L2 (BARE) | BARE: as R10T1_mfB, with build.sh's new belt line (a `:=` in a declaration other than its own) taken out | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation pass_io_eq is an alias: its right side is AI0c.AI0c.w_pass_io, a constant, applied to...` |
| R10T1_mfB_L3 (BARE) | BARE: as _L2, with stage 4a's let check taken out too | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation pass_io_eq is an alias: its right side is AI0c.AI0c.w_pass_io, a constant, applied to...` |
| R10T1_mfB_L4 (BARE) | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation pass_io_eq is an alias: its right side is AI0c.AI0c.w_pass_io, a constant, applied to...` |
| R10T1_mini | review 10 trust's manifest-only record (mini/G.v, H.v): Split.v's `code_of` routed through `CodeCfg`, whose only field `cc_code` is manifest, its eliminator binding showing the OPPOSITE code | the belt's declaration scan | `Split.v:91:Record CodeCfg : Type := mkCodeCfg { cc_code : bool -> Z := fun b => if b then 0 else 1 }` |
| R10T1_mini_L2 (BARE) | BARE: as R10T1_mini, with the new belt line taken out | stage 4a (a let) | `AI0c.Split.mkCodeCfg` |
| R10T1_mini_L3 (BARE) | BARE: as _L2, with stage 4a's let check taken out too | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.Split.cc_code` |
| R10T1_mini_L3eq (SHA) (BARE) | SHA, BARE: as _L3, with an equation for `cc_code` in Check.v and Check.defs: the field pinned as a definition | passes | differs from P00control's log in 15 lines: `sha256 build.sh`, `sha256 Split.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Split.v:91:Record CodeCfg`, `Check.v: each`, `Check.v: sha256`, `Check.v: 753`, `Check.v: the`, `reach: the`, `reach: from`, `schemes: each`, `audit: the`, `audit: 3447` |
| R10T1_mini_L4 (BARE) | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build | passes | differs from P00control's log in 14 lines: `sha256 build.sh`, `sha256 Split.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Split.v:91:Record CodeCfg`, `Check.v: each`, `Check.v: sha256`, `Check.v: 753`, `Check.v: the`, `reach: from`, `schemes: each`, `audit: the`, `audit: 3446` |
| R10T_prose (SHA) | version 15: version 14's port of R10T_prose (scripts/v14/port/R10T_prose.sh) on version 15's text: four prose changes to trusted definitions (the argv, the dispatch points, scan's flag, dout's capacities clause, (g)), AI0c.v's sha256 the only trace | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| R10T2_coqlib_env | `COQLIB` and `COQPATH` pointing at a copy of Coq's library: build.sh unsets them, so the log is the control's | passes | the same log as P00control's (D=0) |
| R10T2_coqlib_env_BARE (BARE) | BARE: as R10T2_coqlib_env, with build.sh's `unset` taken out | stage 0 (`coqc -where`) | `FAIL: coqc -where is ~/.cache/lp-ai0c/v15/plants/R10T2_coqlib_env_BARE/home/.opam/l0-testing/lib/coq, not the ...` |
| L_stdlib_changed (LIMIT) | LIMIT: a comment appended to the PArray.v of a copy of Coq's library that build.sh is made to load | passes | differs from P00control's log in 3 lines: `coqc -where`, `coqchk -where`, `stdlib: the` |
| L_stdlib_whitelist (LIMIT) | LIMIT: `Primitive array_ext` in a comment appended to that copy's PArray.v, and an AI0c constant using the axiom `PArray.array_ext` (version 10's P6) | passes | differs from P00control's log in 5 lines: `coqc -where`, `coqchk -where`, `sha256 Toy.v`, `stdlib: the`, `audit: 3439` |
| R10F4_weak | version 13's D_OU on version 14's text: adm_obs_upper (over version 14's twinD) made True, field 10's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.same_obs_off_dec`, `Toy.toy_obs_not_admissible`, `Sentinels.hl_kill_under_eq`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Sentinels.v's compile, at `kill68_refuted14` (l.7155) | `File "./Sentinels.v", line 7155, characters 63-91: / Error: / In environment / lg : Legality` |
| R10C_F_fs_exact | review 10 closure: review 9 fresh's fs_exact, `fs_exact := mkFsSem true false` | Check.v (the equation), at `fs_exact_eq` (l.2874) | `File "./Check.v", line 2874, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.fs_exact = AI0c.fs_...` |
| R10C_F_job | review 10 closure: review 9 fresh's job, exit code 1 mapped to 0 when `e_rev` is not empty | Check.v (the equation), at `job_eq` (l.3002) | `File "./Check.v", line 3002, characters 21-28: / Error: / In environment / E : AI0c.Engine` |
| R10C_F_ttb | review 10 closure: review 9 fresh's ttb, `tt_backed_up := 4` | Check.v (the equation), at `tt_backed_up_eq` (l.3260) | `File "./Check.v", line 3260, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.tt_backed_up = AI0c...` |
| R10C_F_warn | review 10 closure: review 9 fresh's warn, `warning_issued := 3` | Check.v (the equation), at `warning_issued_eq` (l.3277) | `File "./Check.v", line 3277, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.warning_issued = AI...` |
| R10C_N_ctor_LvShape | review 10 closure: a constructor `ShExtra` added to `LvShape` | Check.v (the eliminator binding), at `AI0c_LvShape_ind` (l.2063) | `File "./Check.v", line 2063, characters 5-27: / Error: / The term "AI0c.LvShape_ind" has type / "forall P : AI...` |
| R10C_N_reorder_DR_prop | review 10 closure's N_reorder_DR_prop on version 14's text: DesignRequirements' last two fields swapped (dr_dec, dr_call), and the last two bullets of every DesignRequirements proof written field by field (Toy's toy_design and Sentinels' version 14 kernels': seven bullets each) | Check.v (the eliminator binding), at `AI0c_DesignRequirements_ind` (l.1855) | `File "./Check.v", line 1855, characters 5-38: / Error: / The term "AI0c.DesignRequirements_ind" has type / "fo...` |
| R10C_N_reorder_FsSem | review 10 closure: FsSem's two bool fields (a Type record) swapped | Check.v (the eliminator binding), at `AI0c_FsSem_ind` (l.1899) | `File "./Check.v", line 1899, characters 5-25: / Error: / The term "AI0c.FsSem_ind" has type / "forall P : AI0c...` |
| R10C_R8C2_L4_v10 |  — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Check.v (the equation), at `ReachesBody_eq` (l.1518) | `File "./Check.v", line 1518, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R10C_R8F4_K_L4_v10 | review 9's K_L3, and Sentinels E's late_fails_twins_halt (which used decided_kpass_next) replaced by a cheat: only Check.v's KPass_eq is left — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Check.v (the equation), at `KPass_eq` (l.1450) | `File "./Check.v", line 1450, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R10C_V10_obfield_L2 | version 13's obfield rows (review 9 fresh's obfield, an added Obligations field ob_twinfree) on version 14's text: SCRIPT, then the field reads dout's returns at LegalAll (version 14's twin is a definition after Obligations; version 13's twin was dout's returns, twin13), and the kernels on Toy.v's Rtoy, whose dout is empty (Toy's Ktoy, §B's K2), take the bullet `intros a c c' _ _ [].` (§C's Rb keeps version 13's: its dout's returns are equality); version 14's kernels (§L, §M, §H (d), §A, §K) get no bullet, so a layer admits them; layer: with `Sentinels.khl_obligations`, `Sentinels.kcm_obligations`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.ksa_obligations`, `Sentinels.kk14_obligations`, `Sentinels.krc14_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the eliminator binding), at `AI0c_Obligations_ind` (l.2099) | `File "./Check.v", line 2099, characters 5-31: / Error: / The term "AI0c.Obligations_ind" has type / "forall (E...` |
| R10C_V10_obsfield | version 13's V10_obsfield (review 9 fresh's obsfield) on version 14's ObsAdmissible: the field adm_no_events added after adm_keeps; version 14's field-by-field constructions (Toy's toy_admissible, Sentinels' i2_admissible14) get its bullet; Proofs.v's keepsD_admissible (and through it lreached_admissible and every toy built so) is given nothing: its five premises do not give it (version 13's Split.v split_admissible and Sentinels.v r_admissible are ObsAdmissible13's, another record) | Proofs.v's compile, at `keepsD_admissible` (l.4095) | `File "./Proofs.v", line 4095, characters 0-4: / Error:  (in proof keepsD_admissible): Attempt to save an incom...` |
| R10C_X_kcases | a computational change under decide (the fold's case bound); no Example runs the fold | Check.v (the equation), at `K_cases_eq` (l.2403) | `File "./Check.v", line 2403, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.K_cases = AI0c.K_ca...` |
| R10C_F_obfield | version 13's obfield rows (review 9 fresh's obfield, an added Obligations field ob_twinfree) on version 14's text: SCRIPT, then the field reads dout's returns at LegalAll (version 14's twin is a definition after Obligations; version 13's twin was dout's returns, twin13), and the kernels on Toy.v's Rtoy, whose dout is empty (Toy's Ktoy, §B's K2), take the bullet `intros a c c' _ _ [].` (§C's Rb keeps version 13's: its dout's returns are equality); version 14's kernels (§L, §M, §H (d), §A, §K) get no bullet, so a layer admits them | Sentinels.v's compile, at `kr_obligations` (l.1160) | `File "./Sentinels.v", line 1160, characters 102-113: / Error: / In environment / b, b' : bool` |
| R10C_F_obsfield | version 13's F_obsfield (review 10 closure) on version 14's text: the field, and a bullet in Toy's construction only (version 14's Split.v builds its ObsAdmissible through lreached_admissible) | Proofs.v's compile, at `keepsD_admissible` (l.4095) | `File "./Proofs.v", line 4095, characters 0-4: / Error:  (in proof keepsD_admissible): Attempt to save an incom...` |
| R10C_R8C2_L2_no_proofs_catcher | R8C-2 plant with Proofs.v's pass_members_reach_body (and its binding and head) removed: the sentinel or Check.v's ReachesBody_eq must catch it | Sentinels.v's compile, at `only_twins_halt_fails` (l.485) | `File "./Sentinels.v", line 485, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R10C_R8C2_L2b_sentinel_only | L2 (no Proofs.v catcher), with Sentinels' §A proof script adjusted to the weakened clause: what is left to catch it is two_pass_refuted (and Check.v's ReachesBody_eq after it) | Sentinels.v's compile, at `two_pass_refuted` (l.677) | `File "./Sentinels.v", line 677, characters 12-50: / [unused-intro-pattern,tactics,default] / File "./Sentinels...` |
| R10C_R8C2_L3_eq_updated | as L2, and Check.v's ReachesBody_eq written for the weakened body: only the sentinel is left | Sentinels.v's compile, at `only_twins_halt_fails` (l.485) | `File "./Sentinels.v", line 485, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R10C_R8C2_L3b_eq_only | L2b, and two_pass_refuted's proof replaced by one that no longer needs the clause cannot exist; so instead: two_pass_refuted, only_every_pass_fails and their bindings/heads removed: only Check.v's ReachesBody_eq is left to catch the weakening — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Sentinels.v's compile, at `reloc_pass12` (l.1210) | `File "./Sentinels.v", line 1210, characters 21-56: / Error: Not the right number of missing arguments (expecte...` |
| R10C_R8F4_K_L2_no_lemma | plantK with Proofs.v's decided_kpass_next (and the sentinel two_pass_refuted that uses it, with their bindings and heads) removed: k2_second_pass_files is left to catch it — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Sentinels.v's compile, at `k2_second_pass_files` (l.664) | `File "./Sentinels.v", line 664, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R10C_R8F4_K_L3_eq_only | K_L2, and Sentinels' remaining §B theorems (k2_second_pass_files, only_every_pass_fails) removed with their bindings: only Check.v's KPass_eq is left to catch the narrowing — version 14 (part 3): with14.sh SCRIPT NAME...: Sentinels.v's version 14 copies NAME (their theorem, Check.v binding and Check.heads line) removed first, then version 13's SCRIPT run (zsh, or perl for a .pl): for the every-pass and plantK layers, whose version 13 scripts remove §B's version 13 theorems and require none of their names to be left (version 14's §B copies two_pass_refuted14 and only_every_pass_fails14 would otherwise catch the weakening first, or break); the names in Check.v's comments are replaced by "(removed)", since version 13's scripts grep Check.v for them | Sentinels.v's compile, at `late_fails_twins_halt` (l.1649) | `File "./Sentinels.v", line 1649, characters 12-30: / Error: The variable decided_kpass_next was not found in t...` |
| R10C_V10_obfield_L1 | version 13's obfield rows (review 9 fresh's obfield, an added Obligations field ob_twinfree) on version 14's text: SCRIPT, then the field reads dout's returns at LegalAll (version 14's twin is a definition after Obligations; version 13's twin was dout's returns, twin13), and the kernels on Toy.v's Rtoy, whose dout is empty (Toy's Ktoy, §B's K2), take the bullet `intros a c c' _ _ [].` (§C's Rb keeps version 13's: its dout's returns are equality); version 14's kernels (§L, §M, §H (d), §A, §K) get no bullet, so a layer admits them | Sentinels.v's compile, at `kr_obligations` (l.1161) | `File "./Sentinels.v", line 1161, characters 0-4: / Error:  (in proof kr_obligations): Attempt to save an incom...` |
| R10C_N_B_only | review 10 closure: a new definition `three_z` named only in an equation's written body | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation tt_backed_up_eq is an alias: its right side is AI0c.AI0c.three_z, a constant, applied...` |
| R10C_N_elim_dropped_LvShape | review 10 closure: `AI0c_LvShape_ind`'s binding dropped with its Check.heads and Check.defs lines | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.LvShape` |
| R10C_N_new_ind_with_eq | review 10 closure: a new inductive `Lvl`, reached through `tt_parameter`'s body, changed together with its equation | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.Lvl` |
| R10C_V9_unlisted_alias | a convertible, unlisted Prop-valued alias on the PASS chain (Pinned); Check.v unchanged | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.HasBody` |
| R10C_N_pin_unreached | review 10 closure: an equation for `tt_output_text`, which no statement reaches, and its Check.defs line | stage 4a (a pin of an unreached name) | `pinned, not reached: AI0c.AI0c.tt_output_text` |
| R10C_N_defs_extra | review 10 closure: `tt_output_text` added to Check.defs, with no equation | Check.v's form (stage 3) | `no equation or eliminator binding in Check.v: AI0c.AI0c.tt_output_text / the pins are not Check.defs (507 equa...` |
| R10C_R7_C3_evar | version 12's C3_evar on version 13's toy_no_kill: True, its binding's statement ?[P] | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| R10C_R7_N2_check_hole | version 12's N2_check_hole on version 13's toy_no_kill: True, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R10C_R7_N2b_check_partial_hole | review 7 fresh N2b: ready_iff restated as forall ..., True; its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| R10C_R7_N5_check_drop | version 12's N5_check_drop on version 13's toy_no_kill: True, its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (751 heads, 752 manifest lin...` |
| R10C_V9_defs_remove | review 10 closure: `KPass` removed from Check.defs | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (507 equations, 61 eliminator bindings, 567 m...` |
| R10C_N_limit_kcases_both (LIMIT) | LIMIT: review 10 closure: `K_cases := 65` together with `K_cases_eq := 65` | passes | differs from P00control's log in 4 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| R10C_R6_V11_user_primitive | review 10 closure: a user `Primitive myadd := #int63_add` in Toy.v | coqchk | `options: no Global command; the 3 option commands on the blanked text are exactly options.allow's (Set Nonrecu...` |
| R10C_R6_V5_proof_irrelevance | review 10 closure: a lemma using `proof_irrelevance` in Toy.v | the audit | `Constant Coq.Logic.ProofIrrelevance.proof_irrelevance` |
| R10C_R6_V9_program_admit_obl | a Program definition whose obligation is closed by an axiom-free but opaque proof, used by a reached toy? no: an unused Program Definition with an Admitted obligation | Toy.v's compile, at `toy_pass_meaning` (l.560) | `File "./Toy.v", line 560, characters 39-40: / Error: / In environment / n : nat` |
| R10C_R7_N1_h2_skipn | review 7 fresh N1: a list helper in h2/coq's Interp.v, no ai0c file changed | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| R10C_R7_N3_h2_axiom_unused | review 7 fresh N3: an unused Axiom in h2/coq's Interp.v (v7: refused by coqchk) | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| R10C_R8C2_reach_every_pass | review 8 closure R8C-2: ReachesBody's every-pass clause weakened to True; Toy.v's bullet follows | Proofs.v's compile, at `pass_members_reach_body` (l.2182) | `File "./Proofs.v", line 2182, characters 89-99: / Error: No such assumption.` |
| R10C_R8F4_plantK | review 8 fresh R8F-4: KPass narrowed to the kernel's initial abstract files | Proofs.v's compile, at `decided_kpass_next` (l.2111) | `File "./Proofs.v", line 2111, characters 62-65: / Error: / In environment / E : Engine` |
| R10C_V9_drop_inv_upper | version 12's R9_drop_inv_upper on version 13's text: adm_inv_upper dropped | Proofs.v's compile, at `inv_lreach` (l.4014) | `File "./Proofs.v", line 4014, characters 45-58: / Error: The variable adm_inv_upper was not found in the curre...` |
| R10C_V9_drop_obs_upper | version 12's R9_drop_obs_upper on version 13's text: adm_obs_upper dropped | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-44: / Error: The variable adm_obs_upper was not found in the curre...` |
| R10C_V9_rst_true | version 12's R9_crst_true on version 13's text: adm_obs_upper's clos_refl_sym_trans (of twinD) weakened to a constant True | Proofs.v's compile, at `same_obs_off_dec` (l.4049) | `File "./Proofs.v", line 4049, characters 31-74: / Error: / In environment / E : Engine` |
| R10C_R8F1_implicit_arg | an implicit argument the statement does not fix (List.In's element type), filled from the head | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R10C_R8F1_plantC | version 12's R8F1_plantC on version 13's text: pass_kill_exclusive's binding hides its two premises (the PASS and In d members) behind untyped binders hp hin | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R10C_R8_binder_hole | version 12's R8_binder_hole on version 13's toy_no_kill: restated with a False premise; its binding gains an untyped, unused binder h, whose type a Definition fills from the head's | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R10C_R8_binder_hole_headline | review 8 closure R8C-1: ready_iff restated with a False premise | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| G_drpage_v10_L4 | version 15: version 14's port with the two kernels version 15 adds (Krc14, Khv: 8, not 6) version 13's G_drpage_v10 on version 14's text: page_segments_stmt back to version 10's, its first conjunct only (a segment may hold a hole open across a page builder entry); the toys' design proofs given version 10's bullet, the K0p-style kernels' their first conjunct's proof; version 14: also §L's, §M's, §H (d)'s, §A's and §K's kernels (khl, kcm, krg, krg2, ksa, kk14, whose first conjunct is proved by a destruct of the segment's end); layer: with `Proofs.treatment_outside_if_page_split`, `Sentinels.page_weak_rest`, `Sentinels.ke_design_W` out of the way | Check.v (the equation), at `page_segments_stmt_eq` (l.3147) | `File "./Check.v", line 3147, characters 18-25: / Error: / In environment / L : AI0c.Layout` |
| V12_class11 | version 13's V12_class11 on version 14's text: version 11's kernel class, every pass's triple exact: SoundRes's EndsRc, EndsAlt AND Branches cases made False, so a kernel ends a pass only with Ends | Proofs.v's compile, at `main` (l.679) | `File "./Proofs.v", line 679, characters 36-62: / Error: Expects a disjunctive pattern with 0 branches.` |
| V12_class11_L2 | version 13's V12_class11 on version 14's text: version 11's kernel class, every pass's triple exact: SoundRes's EndsRc, EndsAlt AND Branches cases made False, so a kernel ends a pass only with Ends; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning` out of the way | Sentinels.v's compile, at `klo_obligations` (l.2936) | `File "./Sentinels.v", line 2936, characters 8-61: / Error: Not an inductive goal with 1 constructor.` |
| V12_keeps_dropped | version 13's V13_twinD_nokeeps on version 14's text: twinD without Keeps (dropped) | Proofs.v's compile, at `twinD_dec_l` (l.3891) | `File "./Proofs.v", line 3891, characters 23-33: / Error: Expects a disjunctive pattern with 3 branches.` |
| V12_keeps_true | version 13's V13_keeps_true on version 14's text: twinD (the twins ObsAdmissible's bounds use) without Keeps, its shape kept (Keeps L R c c' made True) | Proofs.v's compile, at `twinD_keeps` (l.3897) | `File "./Proofs.v", line 3897, characters 37-39: / Error: / In environment / L : Layout` |
| V12_keeps_true_L2 | version 13's V13_keeps_true on version 14's text: twinD (the twins ObsAdmissible's bounds use) without Keeps, its shape kept (Keeps L R c c' made True); layer: with `Proofs.twinD_keeps` out of the way | Proofs.v's compile, at `catD_conflict_unsat` (l.4117) | `File "./Proofs.v", line 4117, characters 27-54: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V12_keeps_true_L3 | version 13's V13_keeps_true on version 14's text: twinD (the twins ObsAdmissible's bounds use) without Keeps, its shape kept (Keeps L R c c' made True); layer: with `Proofs.twinD_keeps`, `Proofs.catD_conflict_unsat` out of the way | Proofs.v's compile, at `endlineD_conflict_unsat` (l.4121) | `File "./Proofs.v", line 4121, characters 25-56: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V12_keeps_true_L4 | version 13's V13_keeps_true on version 14's text: twinD (the twins ObsAdmissible's bounds use) without Keeps, its shape kept (Keeps L R c c' made True); layer: with `Proofs.twinD_keeps`, `Proofs.catD_conflict_unsat`, `Proofs.endlineD_conflict_unsat` out of the way | Split.v's compile, at `body0_twinD14` (l.628) | `File "./Split.v", line 628, characters 52-108: / Error: / In environment / lg : Legality` |
| V12_keeps_true_L5 | version 13's V13_keeps_true on version 14's text: twinD (the twins ObsAdmissible's bounds use) without Keeps, its shape kept (Keeps L R c c' made True); layer: with `Proofs.twinD_keeps`, `Proofs.catD_conflict_unsat`, `Proofs.endlineD_conflict_unsat`, `Split.body0_twinD14` out of the way | Check.v (the equation), at `twinD_eq` (l.7515) | `File "./Check.v", line 7515, characters 24-31: / Error: / In environment / L : AI0c.Layout` |
| V12_alignment_dropped (LIMIT) | version 15: version 13's V12_alignment_dropped on version 15's text: (d)'s and (e)'s defining sentences lose their call ("dcall c = Some k and") and their legality ("legal at c for D_k", ChosenDec's), so an outcome of any call's span under any decision would be an outcome; the log differs in AI0c.v's sha256 line only (a LIMIT: dout's content is trusted prose) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V12_gscan_v11_cleaner | version 12 (brief §5, §3's row): gscan's recall check defeated by the cleaner reverted: version 11's cleaner (braces matched with WEB's control texts in place), verbatim, run over every definition and Pascal part after version 12's lexer (part 3's scratch plant p7, ~/.cache/lp-ai0c/v12/gscan/plants/p7_v11_cleaner.py, inserted at the same place) | stage 0 (gscan.py's recall check) | `144 routines; 217 globals; 4 eqtb sites; 574 globals declared; 12 input state / recall: 1334 lines checked (fl...` |
| V12_gscan_ctl_not_first | version 12, §3: WEB's control texts not blanked before braces are matched (part 3's p1) | stage 0 (gscan.py's recall check) | `143 routines; 217 globals; 4 eqtb sites; 568 globals declared; 12 input state / recall: 1333 lines checked (fl...` |
| V12_gscan_no_roots | version 12, §3: the scan's closure started from no routine (part 3's p5): the recall check's floor (at least 1000 lines checked) refuses a scan that checked nothing | stage 0 (gscan.py's recall check) | `0 routines; 0 globals; 0 eqtb sites; 568 globals declared; 0 input state / recall: 0 lines checked (floor 1000...` |
| V12_gscan_flat | version 12, §3: a left side's brackets matched flat (part 3's p4): the recall check passes, and G.txt is no longer the scanner's output | stage 0 (G.txt against gscan.py's output) | `--- / > # outside it; 5 eqtb assignment sites. Writes to mem (290 sites, through the field macros link, / 33c3...` |
| V12_gscan_flat_G | version 12, §3: p4 with G.txt regenerated by the planted scanner (a wrong scan with its own output): recall passes and G.txt is its output, so the precision check must refuse it | stage 0 (precision_check.py) | `UNCONFIRMED ('global', 'kern_base', 'auto_expand_font', 17459, 'font_info[kern_base[k] + kern_base_offset + i]...` |
| V12_gscan_flat_G_L2 (BARE) | version 13's V12_gscan_flat_G_L2 on version 14's build: p4 with its own G.txt and precision_check.py made to pass everything, its exit 0, its two "0 not" lines, its completeness line AND (version 14, part 3) its errors line printed and twin/errs.txt written as it is (the stub copies the committed one, so the byte comparison passes): what the build's G check rests on, measured | passes | differs from P00control's log in 7 lines: `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/precision_check.py`, `ok precision:`, `ok precision:`, `ok completeness:`, `ok errors:` |
| V12_G_line | version 12's V12_G_line (version 11's V11_G_line) on version 13's G.txt, which the narrowed scan (the decision spans) wrote without page_so_far: twin/G.txt's just_box entry dropped | stage 0 (G.txt against gscan.py's output) | `144a145 / > [L] just_box (decl l.24187): post_line_break l.26041,26043` |
| V12_noweb (LIMIT) | LIMIT: no pdftex.web with the pinned sha256 (`PDFTEX_WEB` pointing at a missing file) | passes | differs from P00control's log in 2 lines: `gscan: LIMIT`, `ALL OK` |
| V12_noweb_G_line (LIMIT) | version 12's V12_G_line (version 11's V11_G_line) on version 13's G.txt, which the narrowed scan (the decision spans) wrote without page_so_far: twin/G.txt's just_box entry dropped | passes | differs from P00control's log in 3 lines: `sha256 twin/G.txt`, `gscan: LIMIT`, `ALL OK` |
| V12_web_repinned (LIMIT) | version 15: version 14's V12_web_repinned (scripts/v14/port/V12_web_repinned.sh: a pdftex.web copy with one layout assignment deleted in place, l.1335, its sha256 pinned in twin/pdftex.web.sha256, G.txt and twin/errs.txt regenerated from it, the build pointed at it) with twin/tests.txt's header re-pinned to that sha256 too (its first line names pdftex.web's pinned sha256 since version 15; the deletion moves no line, so its texts still match): a LIMIT, what pins pdftex.web is the committed sha256 | passes | differs from P00control's log in 6 lines: `sha256 twin/G.txt`, `sha256 twin/pdftex.web.sha256`, `sha256 twin/errs.txt`, `sha256 twin/tests.txt`, `ok twin/G.txt`, `ok precision:` |
| V12_pc1 | review 11 trust's pc1 (R11T-1): after Check.v's `Import ListNotations.`, a comment whose string holds a comment opener, an Import and a Definition, and a comment whose string holds a closer (review11/trust/pc1.diff, Check.v l.95-98) | Check.v's form (stage 3) | `not a binding: Import AI0c.AI0c. / Definition hidden_extra : nat := 0. / Definition Pr` |
| V12_pc1_L2 (BARE) | pc1 with checkv.pl's version-12 string tracking taken out (version 11's stripper back), so only stage 4's comparison of Check's constants with checkv.pl's bindings is left | the audit (Check's constants against checkv.pl's bindings) | `FAIL: the Check library's 1260 constants are not the 1259 bindings checkv.pl parsed` |
| V12_pc1_L3 (BARE) | pc1_L2 with stage 4's comparison taken out too: version 11's hole (review 11's ALL OK) | the audit (the comparison's guard) | `FAIL: the Check library's constants were not compared with checkv.pl's bindings` |
| V12_pc1_L4 (BARE) | pc1_L3 with stage 4's count guard taken out too (the comparison must have covered exactly the bindings' number of constants; with the comparison out, ncheck is Check's 544): version 11's build, review 11's ALL OK | passes | differs from P00control's log in 9 lines: `sha256 build.sh`, `sha256 Check.v`, `File "./Check.v",`, `Warning: Not`, `because it`, `Check.v: sha256`, `audit: the`, `audit: 3439` |
| V12_pc1_import | pc1 without its Definition: the two comments hide only `Import AI0c.AI0c.` (no constant) | Check.v's form (stage 3) | `not a binding: Import AI0c.AI0c. / Definition Proofs_kpass_exact : forall E O W L R` |
| V12_pc1_import_L2 (BARE) | pc1_import with version 11's stripper back: stage 4's comparison sees no constant to refuse | passes | differs from P00control's log in 7 lines: `sha256 build.sh`, `sha256 Check.v`, `File "./Check.v",`, `Warning: Not`, `because it`, `Check.v: sha256` |
| V12_beltsample | review 11 trust's beltsample.v: a Notation and a Module between two string-holding comments, after Check.v's `Import ListNotations.`: the belt reads raw text, comments included | grep | `Check.v:118:Module Foo. End Foo.` |
| R11F_plant_drpage | review 11 fresh's plant_drpage (its tree's one change, against version 12's text): page_segments_stmt back to its first conjunct, nothing else changed | Proofs.v's compile, at `treatment_outside_if_page_split` (l.1849) | `File "./Proofs.v", line 1849, characters 19-40: / Error: / In environment / E : Engine` |
| R11F_CatConflict | review 11 fresh's CatConflict.v (R11F-2), its Section appended to Toy.v as it is (Toy.v Imports AI0c and Proofs, as CatConflict.v does): one REACHED twin pair with different l_cat refutes ObsAdmissible for every (Inv, same_obs). Under version 12's bounds, over twinK, its adm_obs_lower step needs a twinK where it has a twin | Toy.v's compile, at `cat_twin_no_admissible` (l.562) | `File "./Toy.v", line 562, characters 57-58: / Error: / In environment / E : Engine` |
| R11T_pp1 | review 11 trust's pp1: AI0c.v's Doc record declared with primitive projections, in a Section | stage 1 (the option whitelist, version 14) | `1a2 / > AI0c.v: Set Primitive Projections.` |
| R11T_v1 | review 11 trust v1.v appended to Toy.v, its names prefixed v_ (Toy.v may hold the same names): Record R : Type := mkR { a : nat; b : nat := a + 1 }. | the belt's declaration scan | `Toy.v:558:Record v_R : Type := v_mkR { v_a : nat; v_b : nat := v_a + 1 }` |
| R11T_v2 | review 11 trust v2.v appended to Toy.v, its names prefixed v_ (Toy.v may hold the same names): Inductive I : Type := c (x := 0) : I. | the belt's declaration scan | `Toy.v:558:Inductive v_I : Type := v_c (x := 0) : v_I` |
| R11T_v3 | review 11 trust v3.v appended to Toy.v, its names prefixed v_ (Toy.v may hold the same names): Record R2 : Type := mkR2 { a : (let x := 0 in nat) }. | the belt's declaration scan | `Toy.v:558:Record v_R2 : Type := v_mkR2 { v_a : (let x := 0 in nat) }` |
| R11T_v5 | review 11 trust v5.v appended to Toy.v, its names prefixed v_ (Toy.v may hold the same names): Record R3 := { a : nat; b := a }. | the belt's declaration scan | `Toy.v:558:Record v_R3 := { v_a : nat; v_b := v_a }` |
| R11T_v4 | review 11 trust v4.v appended to Toy.v, its names prefixed v_ (Toy.v may hold the same names): Inductive ev : nat -> Prop := e0 : ev 0 where "x ## y" := (ev (x+y)). | Toy.v's compile, at `v_ev` (l.558) | `File "./Toy.v", line 558, characters 0-77: / Error: Parsing rule for this notation has to be previously declar...` |
| R11C_T_mfA | review 10 trust's mfA ported to version 11: World gets a manifest field that clears, pass_io routes through it | the belt's declaration scan | `AI0c.v:233:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R11C_T_mfB | state B: as T_mfA, but the manifest field's body drops w_clear; Check.v is T_mfA's byte for byte | the belt's declaration scan | `AI0c.v:233:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R11C_T_mfB_L2 (BARE) | mfB with the declaration belt line taken out | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation pass_io_eq is an alias: its right side is AI0c.AI0c.w_pass_io, a constant, applied to...` |
| R11C_T_mfB_L3 (BARE) | and stage 4a's let check taken out | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation pass_io_eq is an alias: its right side is AI0c.AI0c.w_pass_io, a constant, applied to...` |
| R11C_T_mfB_L4 (BARE) | and the plain-projection condition taken out (every listed field exempt, as in version 10) | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation pass_io_eq is an alias: its right side is AI0c.AI0c.w_pass_io, a constant, applied to...` |
| R11C_T_mini | review 10 trust's manifest-only record (mini/G.v, H.v) ported: tt_backed_up's value laundered through a manifest-only record; Check.v's eliminator binding DISPLAYS 7, the field is 3 | the belt's declaration scan | `AI0c.v:418:Record TTCfg : Type := mkTTCfg { ttc : Z := 3 }` |
| R11C_T_mini_L2 (BARE) | BARE: as R11C_T_mini, with the belt line out | stage 4a (a let) | `AI0c.AI0c.mkTTCfg` |
| R11C_T_mini_L3 (BARE) | BARE: as _L2, with the let check out too | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.ttc` |
| R11C_T_mini_L4 (BARE) | BARE: as _L3, with the plain-projection check out too | passes | differs from P00control's log in 14 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `AI0c.v:418:Record TTCfg`, `Check.v: each`, `Check.v: sha256`, `Check.v: 753`, `Check.v: the`, `reach: from`, `schemes: each`, `audit: the`, `audit: 3446` |
| R11C_T_prose (SHA) | version 15: review 11 closure's T_prose on version 15's text: the capacities clause ((g)'s "NO dout OUTCOME ... EXCEEDS AI-5's PROVED BOUND ... does not.") deleted from dout's prose | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| R11C_P_drv10 | dr_page back to version 10's form (the first conjunct only) | Proofs.v's compile, at `treatment_outside_if_page_split` (l.1849) | `File "./Proofs.v", line 1849, characters 19-40: / Error: / In environment / E : Engine` |
| R11C_T_env | `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF` pointing at a missing directory: build.sh unsets them | passes | the same log as P00control's (D=0) |
| R11C_T_env_BARE (BARE) | BARE: as R11C_T_env, with build.sh's `unset` taken out | stage 0 (the Coq version) | `The path for Coq libraries is wrong. / Coq libraries are shipped in the coq-stdlib package. / Please check the...` |
| V13_pob | version 15: version 14's port with part 2's two kernels (Krc14, Khv) given the bullet too (24 Obligations proofs in all) review 12 trust's pob (R12T-1), ported to version 13's text: Obligations declared CoInductive (no generated scheme), an added field ob_extra : k_fuel K <= 4096, and Obligations_ind hand-written after a comment with version 12's (14-field) type; each of the 16 Obligations proofs gets the bullet for the added field (version 14, part 3: and version 14's six kernels', khl kcm krg krg2 ksa kk14, 22 in all). EXTRA (default the fuel bound) is the field's type, BUL its bullet (pob2 sets both) | grep (a coinductive type) | `AI0c.v:2089:CoInductive Obligations : Prop := mkObligations {` |
| V13_pob_L2 (BARE) | version 15: version 14's port with part 2's two kernels (Krc14, Khv) given the bullet too (24 Obligations proofs in all) review 12 trust's pob (R12T-1), ported to version 13's text: Obligations declared CoInductive (no generated scheme), an added field ob_extra : k_fuel K <= 4096, and Obligations_ind hand-written after a comment with version 12's (14-field) type; each of the 16 Obligations proofs gets the bullet for the added field (version 14, part 3: and version 14's six kernels', khl kcm krg krg2 ksa kk14, 22 in all). EXTRA (default the fuel bound) is the field's type, BUL its bullet (pob2 sets both); with the coinductive belt taken out of build.sh | grep or belt0 (an eliminator's name) | `AI0c.v:2105:` |
| V13_pob_L3 (BARE) | version 15: version 14's port with part 2's two kernels (Krc14, Khv) given the bullet too (24 Obligations proofs in all) review 12 trust's pob (R12T-1), ported to version 13's text: Obligations declared CoInductive (no generated scheme), an added field ob_extra : k_fuel K <= 4096, and Obligations_ind hand-written after a comment with version 12's (14-field) type; each of the 16 Obligations proofs gets the bullet for the added field (version 14, part 3: and version 14's six kernels', khl kcm krg krg2 ksa kk14, 22 in all). EXTRA (default the fuel bound) is the field's type, BUL its bullet (pob2 sets both); with the coinductive belt, the blanked-text eliminator belt taken out of build.sh | stage 4c (the scheme) | `SCHEME AI0c.AI0c.Obligations Prop differs` |
| V13_pob_L4 (BARE) | version 15: version 14's port with part 2's two kernels (Krc14, Khv) given the bullet too (24 Obligations proofs in all) review 12 trust's pob (R12T-1), ported to version 13's text: Obligations declared CoInductive (no generated scheme), an added field ob_extra : k_fuel K <= 4096, and Obligations_ind hand-written after a comment with version 12's (14-field) type; each of the 16 Obligations proofs gets the bullet for the added field (version 14, part 3: and version 14's six kernels', khl kcm krg krg2 ksa kk14, 22 in all). EXTRA (default the fuel bound) is the field's type, BUL its bullet (pob2 sets both); with the coinductive belt, the blanked-text eliminator belt, stage 4c's scheme check taken out of build.sh | passes | differs from P00control's log in 7 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Toy.v`, `sha256 Split.v`, `sha256 Sentinels.v`, `reach: from`, `audit: 3436` |
| V13_pob2 | version 15: version 14's V13_pob2.sh on version 15's port of V13_pob.sh (24 Obligations proofs) review 12 trust's pob2: pob with the field a disjunction that every toy meets by its fuel and that excludes every treatment of fuel above 4096 with two halting configurations in one gamma (review 12's probe/Pob2Probe.v); version 14: on the port of V13_pob.sh (22 Obligations proofs) | grep (a coinductive type) | `AI0c.v:2089:CoInductive Obligations : Prop := mkObligations {` |
| V13_pob2_L3 (BARE) | version 15: version 14's V13_pob2.sh on version 15's port of V13_pob.sh (24 Obligations proofs) review 12 trust's pob2: pob with the field a disjunction that every toy meets by its fuel and that excludes every treatment of fuel above 4096 with two halting configurations in one gamma (review 12's probe/Pob2Probe.v); version 14: on the port of V13_pob.sh (22 Obligations proofs); with the coinductive belt, the blanked-text eliminator belt taken out of build.sh | stage 4c (the scheme) | `SCHEME AI0c.AI0c.Obligations Prop differs` |
| V13_elim_comment | brief §3 (R12T-1): a hand-written eliminator name after a comment, which the line-based belt (Definition[[:space:]]+X_ind) did not see; version 13's blanked-text belt must | grep or belt0 (an eliminator's name) | `Toy.v:558:` |
| V13_elim_comment_L2 (BARE) | brief §3 (R12T-1): a hand-written eliminator name after a comment, which the line-based belt (Definition[[:space:]]+X_ind) did not see; version 13's blanked-text belt must; with the blanked-text eliminator belt taken out of build.sh | passes | differs from P00control's log in 3 lines: `sha256 build.sh`, `sha256 Toy.v`, `audit: 3439` |
| V13_elim_newline | brief §3 (R12T-1): a hand-written eliminator name on the line after its keyword, which a line-based grep cannot see | grep or belt0 (an eliminator's name) | `Toy.v:558:` |
| V13_elim_with | brief §3 (R12T-1): an eliminator name declared as a mutual fixpoint's second name (`with`) | grep or belt0 (an eliminator's name) | `Toy.v:559:` |
| V13_local_comment | brief §3 (R12T-1): `Local (**) Definition`, which the line-based Local belt did not see | grep or belt0 (a Local declaration) | `Proofs.v:5048:` |
| V13_local_comment_L2 (BARE) | brief §3 (R12T-1): `Local (**) Definition`, which the line-based Local belt did not see; with the blanked-text Local belt taken out of build.sh | passes | differs from P00control's log in 3 lines: `sha256 build.sh`, `sha256 Proofs.v`, `audit: 3439` |
| V13_coinductive | brief §3 (R12T-1): a coinductive declaration in a library (none is used) | grep (a coinductive type) | `Toy.v:558:CoInductive toy_stream : Type := toy_cons : nat -> toy_stream -> toy_stream.` |
| V13_vacuous | brief §3 (review 12's trust inventory, item 8): an equation pin made vacuous, X = (X): Check.v's twinD equation's right side replaced by its left side | Check.v's form (stage 3) | `equation twinD_eq: its right side names AI0c.AI0c.twinD itself, so it pins nothing (a vacuous pin)` |
| V13_vacuous_L2 (BARE) | brief §3 (review 12's trust inventory, item 8): an equation pin made vacuous, X = (X): Check.v's twinD equation's right side replaced by its left side; with checkv.pl's self-reference refusal taken out of build.sh | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation twinD_eq is an alias: its right side is AI0c.AI0c.twinD, a constant, applied to its o...` |
| V13_vacuous_ind | brief §3: an inductive pinned by a vacuous equation instead of its eliminator binding: Check.v's AI0c_Obligations_ind binding replaced by Obligations_eq : AI0c.AI0c.Obligations = (AI0c.AI0c.Obligations), Check.heads losing the eliminator's line | Check.v's form (stage 3) | `equation Obligations_eq: its right side names AI0c.AI0c.Obligations itself, so it pins nothing (a vacuous pin)` |
| V13_vacuous_ind_L2 (BARE) | brief §3: an inductive pinned by a vacuous equation instead of its eliminator binding: Check.v's AI0c_Obligations_ind binding replaced by Obligations_eq : AI0c.AI0c.Obligations = (AI0c.AI0c.Obligations), Check.heads losing the eliminator's line; with checkv.pl's self-reference refusal taken out of build.sh | stage 4c (the pinned inductives) | `FAIL: the eliminator bindings' inductives (60) are not the 61 inductives and records the statements reach` |
| V13_pg | review 12 trust's pg (R12T-2) on version 13's text: gscan.py's STOP gains fire_up and ROOTS drops it (version 13's narrowed ROOTS hold no fire_up: that edit is a no-op), and twin/G.txt is that scan's output: only G.txt's stop line changes, which G.roots must refuse | stage 0 (G.roots against G.txt's header) | `< # stop: add_glue_ref add_token_ref check_mem confusion delete_glue_ref delete_token_ref fast_get_avail fatal...` |
| V13_pg_span | pg's shape inside the decision span: post_line_break moved into STOP (D1's justification of the chosen lines and everything it calls left out of G), twin/G.txt that scan's output | stage 0 (G.roots against G.txt's header) | `< # stop: add_glue_ref add_token_ref check_mem confusion delete_glue_ref delete_token_ref fast_get_avail fatal...` |
| V13_pg_span_roots | V13_pg_span with twin/G.roots changed to match (the manifest, the scan and its output changed together: the co-located LIMIT, shown by the three sha256 lines) | stage 0 (G.roots against errs.txt's header, version 14) | `< # stop: add_glue_ref add_token_ref check_mem confusion delete_glue_ref delete_token_ref fast_get_avail fatal...` |
| V13_pg_hidden | a scan that drops a callee without STOP: gscan.py's closure skips post_line_break silently, ROOTS, STOP and INPUT unchanged (G.roots still matches), twin/G.txt its output | stage 0 (precision_check.py) | `INCOMPLETE ("reached here, not in G.json's layout closure", 'fix_int') / INCOMPLETE ("reached here, not in G.j...` |
| V13_pg_hidden_L2 (BARE) | V13_pg_hidden with the completeness check taken out (BARE): precision_check.py's exit no longer reads it and build.sh no longer requires its line | passes | differs from P00control's log in 36 lines: `sha256 build.sh`, `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/precision_check.py`, `ok twin/G.txt`, `ok precision:`, `ok completeness:`, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok ` |
| V13_groots_edit | twin/G.roots edited alone (a root added): G.txt's header no longer matches it | stage 0 (G.roots against G.txt's header) | `< # roots: line_break vert_break build_page / --- / > # roots: line_break vert_break` |
| R12C_G_drop_strstart | G.txt with str_start's line removed (gscan.py unchanged): byte compare must refuse | stage 0 (G.txt against gscan.py's output) | `215a216 / > [L] str_start (decl l.1286): end_name l.12221,12227; make_string l.1335` |
| R12C_G_noctl | gscan.py: WEB control texts @: @^ @. not blanked before braces (version 11's bug, R11F-3); G.txt left as committed | stage 0 (gscan.py's recall check) | `143 routines; 217 globals; 4 eqtb sites; 568 globals declared; 12 input state / recall: 1333 lines checked (fl...` |
| R12C_P_graded_noerr | brief §1: the confirming pass's graded outcome forgets the cause (v only), a weaker split | Proofs.v's compile, at `graded_functional` (l.1620) | `File "./Proofs.v", line 1620, characters 4-27: / [unused-intro-pattern,tactics,default] / File "./Proofs.v", l...` |
| R12C_P_keeps_nocat | brief §2: Keeps without its \catcode conjunct | Proofs.v's compile, at `keeps_boundary` (l.1677) | `File "./Proofs.v", line 1677, characters 44-47: / Error: Unexpected name (no introduction patterns were expect...` |
| R12C_P_loop_norc | review 12 closure's P_loop_norc on version 13: LoopPass's and LLoopPass's next pass also after a pass with rc 0 (a pass the protocol never runs as a loop pass) | Proofs.v's compile, at `kernel_loop` (l.1407) | `File "./Proofs.v", line 1407, characters 2-58: / [unused-intro-pattern,tactics,default] / File "./Proofs.v", l...` |
| R12C_P_runsas_any | review 12 closure's P_runsas_any on version 13: the confirming pass from ANY files, in both RunsAs and LRunsAs (DecisionSplit's) | Proofs.v's compile, at `kernel_role` (l.1450) | `File "./Proofs.v", line 1450, characters 22-57: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| R12C_P_retry_grades_rc | review 12 closure's P_retry_grades_rc on version 13's loop_dec: an rc-bit end (ARc) on the last loop pass GRADED (VFails 1 false, no cause) instead of Outside WUngraded | AI0c.v's compile, at `ungraded_last` (l.3646) | `File "./AI0c.v", line 3646, characters 76-83: / Error: / The term "eq_refl" has type / "protocol_loop toy_rc_l...` |
| R12C_P_retry_grades_rc_L2 | P_retry_grades_rc with its functional test (ungraded_last) restated to the planted value | AI0c.v's compile, at `alt_ungraded_last` (l.3711) | `File "./AI0c.v", line 3711, characters 81-88: / Error: / The term "eq_refl" has type / "protocol_loop toy_alt_...` |
| V13_graded_own | brief §4 (review 12, R12K-3, its plant_own): GradedIn's loop case replaced by the pass's own comparison (verdict_of rc pdf, err), version 11's on every pass (the Pass conjunct kept, as a disjunction with True, so the pass function is still named) | Proofs.v's compile, at `graded_functional` (l.1619) | `File "./Proofs.v", line 1619, characters 75-77: / Error: / In environment / E : Engine` |
| V13_graded_own_L2 | brief §4 (review 12, R12K-3, its plant_own): GradedIn's loop case replaced by the pass's own comparison (verdict_of rc pdf, err), version 11's on every pass (the Pass conjunct kept, as a disjunction with True, so the pass function is still named); layer: with `Proofs.graded_functional`, `Proofs.graded_from_start`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.graded_lprotocol13`, `Proofs.graded_lprotocol` out of the way | Sentinels.v's compile, at `fw_split` (l.3234) | `File "./Sentinels.v", line 3234, characters 10-18: / Error: / In environment / lg : Legality` |
| V13_graded_own_L3 | brief §4 (review 12, R12K-3, its plant_own): GradedIn's loop case replaced by the pass's own comparison (verdict_of rc pdf, err), version 11's on every pass (the Pass conjunct kept, as a disjunction with True, so the pass function is still named); layer: with `Proofs.graded_functional`, `Proofs.graded_from_start`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.graded_lprotocol13`, `Proofs.graded_lprotocol`, `Sentinels.fw_split` out of the way | Sentinels.v's compile, at `rc_twins_grade_alike` (l.3540) | `File "./Sentinels.v", line 3540, characters 10-12: / Error: / In environment / Hc : LoopAfter (Pass (Eh out_rc...` |
| V13_graded_own_L4 | brief §4 (review 12, R12K-3, its plant_own): GradedIn's loop case replaced by the pass's own comparison (verdict_of rc pdf, err), version 11's on every pass (the Pass conjunct kept, as a disjunction with True, so the pass function is still named); layer: with `Proofs.graded_functional`, `Proofs.graded_from_start`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.graded_lprotocol13`, `Proofs.graded_lprotocol`, `Sentinels.fw_split`, `Sentinels.rc_twins_grade_alike` out of the way | Sentinels.v's compile, at `cm_split` (l.6225) | `File "./Sentinels.v", line 6225, characters 16-28: / Error: / In environment / lg : Legality` |
| V13_runsas_rloop0 | brief §4 (review 12, R12K-3): the passes a split may be on narrowed to the protocol's first pass (RLoop 0, the brief's original first-pass split): LRunsAs (DecisionSplit's) and RunsAs | Proofs.v's compile, at `kernel_role` (l.1444) | `File "./Proofs.v", line 1444, characters 51-56: / Error: / In environment / E : Engine` |
| V13_runsas_rloop0_L2 | brief §4 (review 12, R12K-3): the passes a split may be on narrowed to the protocol's first pass (RLoop 0, the brief's original first-pass split): LRunsAs (DecisionSplit's) and RunsAs; layer: with `Proofs.kernel_role`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.runsas_l13`, `Proofs.lpass_graded`, `Proofs.lrunsas_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Split.v's compile, at `split_confirm` (l.457) | `File "./Split.v", line 457, characters 2-54: / Error: Not an inductive goal with 1 constructor.` |
| V13_runsas_rloop0_L3 | brief §4 (review 12, R12K-3): the passes a split may be on narrowed to the protocol's first pass (RLoop 0, the brief's original first-pass split): LRunsAs (DecisionSplit's) and RunsAs; layer: with `Proofs.kernel_role`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.runsas_l13`, `Proofs.lpass_graded`, `Split.split_confirm`, `Split.split_decision14`, `Proofs.lrunsas_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `b_confirm` (l.978) | `File "./Sentinels.v", line 978, characters 12-63: / Error: Not an inductive goal with 1 constructor.` |
| V13_runsas_rloop0_L4 | brief §4 (review 12, R12K-3): the passes a split may be on narrowed to the protocol's first pass (RLoop 0, the brief's original first-pass split): LRunsAs (DecisionSplit's) and RunsAs; layer: with `Proofs.kernel_role`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.runsas_l13`, `Proofs.lpass_graded`, `Split.split_confirm`, `Split.split_decision14`, `Sentinels.b_confirm`, `Proofs.lrunsas_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `hl_split_b` (l.5717) | `File "./Sentinels.v", line 5717, characters 4-56: / Error: Not an inductive goal with 1 constructor.` |
| V13_runsas_rloop0_L5 | brief §4 (review 12, R12K-3): the passes a split may be on narrowed to the protocol's first pass (RLoop 0, the brief's original first-pass split): LRunsAs (DecisionSplit's) and RunsAs; layer: with `Proofs.kernel_role`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.runsas_l13`, `Proofs.lpass_graded`, `Split.split_confirm`, `Split.split_decision14`, `Sentinels.b_confirm`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.cm_split`, `Sentinels.k14_split`, `Proofs.lrunsas_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.kc_split_without_keeps`, `Sentinels.oo_split` out of the way | Check.v (the equation), at `RunsAs_eq` (l.5843) | `File "./Check.v", line 5843, characters 26-33: / Error: / In environment / E : AI0c.Engine` |
| V13_class12 | version 13's V13_class12 on version 14's text: the kernel class back to version 12's (one exact or rc-bit end per pass): SoundRes's EndsAlt case AND its Branches case made False (version 14's Branches can state alternative ends too, so EndsAlt alone no longer narrows the class) | Proofs.v's compile, at `main` (l.684) | `File "./Proofs.v", line 684, characters 36-65: / Error: Expects a disjunctive pattern with 0 branches.` |
| V13_class12_L2 | version 13's V13_class12 on version 14's text: the kernel class back to version 12's (one exact or rc-bit end per pass): SoundRes's EndsAlt case AND its Branches case made False (version 14's Branches can state alternative ends too, so EndsAlt alone no longer narrows the class); layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning` out of the way | Sentinels.v's compile, at `krc_obligations` (l.3377) | `File "./Sentinels.v", line 3377, characters 11-42: / Error: Not an inductive goal with 1 constructor.` |
| V13_class12_L3 | version 13's V13_class12 on version 14's text: the kernel class back to version 12's (one exact or rc-bit end per pass): SoundRes's EndsAlt case AND its Branches case made False (version 14's Branches can state alternative ends too, so EndsAlt alone no longer narrows the class); layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.krc_obligations`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations` out of the way | Sentinels.v's compile, at `krc14_obligations` (l.7319) | `File "./Sentinels.v", line 7319, characters 11-42: / Error: Not an inductive goal with 1 constructor.` |
| V13_split_true | brief §1, §4: the KILL without its split conjunct, its shape kept (DecisionSplit d and DecisionSplitV d made True): version 12's reading, ObsAdmissible, K0 and every treatment Outside | Proofs.v's compile, at `kill_iff_decision_split` (l.4582) | `File "./Proofs.v", line 4582, characters 2-3: / Error: [Focus] Wrong bullet -: Current bullet - is not finishe...` |
| V13_split_true_L2 | brief §1, §4: the KILL without its split conjunct, its shape kept (DecisionSplit d and DecisionSplitV d made True): version 12's reading, ObsAdmissible, K0 and every treatment Outside; layer: with `Proofs.kill_iff_decision_split`, `Proofs.kill_v_iff_decision_split`, `Proofs.kill_v_killL`, `Proofs.kill_needs_two_outcomes`, `Proofs.pass_excludes_kill`, `Proofs.kill_mono`, `Proofs.kill_v_mono`, `Proofs.pass_excludes_kill_chosen` out of the way | Sentinels.v's compile, at `cm_no_kill_v` (l.6295) | `File "./Sentinels.v", line 6295, characters 72-74: / Error: / In environment / lg : Legality` |
| V13_decret_false | review 13's closure plant decret on version 14's text: SegEnd's DecRet disjunct made False, its shape kept (the fold no longer forced at a decision return; the one at the call stays) | Proofs.v's compile, at `segend_atb` (l.408) | `File "./Proofs.v", line 408, characters 38-40: / Error: / In environment / E : Engine` |
| V13_decret_false_L2 | review 13's closure plant decret on version 14's text: SegEnd's DecRet disjunct made False, its shape kept (the fold no longer forced at a decision return; the one at the call stays); layer: with `Proofs.segend_atb`, `Proofs.dec_trace`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_segend` out of the way | Holes.v's compile, at `emph_execution_hole` (l.307) | `File "./Holes.v", line 307, characters 46-51: / Error: Not an inductive goal with 1 constructor.` |
| V13_decret_false_L3 | review 13's closure plant decret on version 14's text: SegEnd's DecRet disjunct made False, its shape kept (the fold no longer forced at a decision return; the one at the call stays); layer: with `Proofs.segend_atb`, `Proofs.dec_trace`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_segend`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted` out of the way | Toy.v's compile, at `toy_obligations` (l.365) | `File "./Toy.v", line 365, characters 59-65: / Error: Expects a disjunctive pattern with 0 branches.` |
| V13_decret_false_L4 | review 13's closure plant decret on version 14's text: SegEnd's DecRet disjunct made False, its shape kept (the fold no longer forced at a decision return; the one at the call stays); layer: with `Proofs.segend_atb`, `Proofs.dec_trace`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_segend`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted`, `Toy.toy_obligations`, `Sentinels.k2_obligations`, `Sentinels.k0b_obligations`, `Sentinels.k0p_obligations`, `Sentinels.k0q_obligations`, `Sentinels.k0e_obligations` out of the way | Sentinels.v's compile, at `ke_not_sound` (l.4295) | `File "./Sentinels.v", line 4295, characters 42-54: / Error: Not an inductive goal with 1 constructor.` |
| V13_decret_false_L5 | review 13's closure plant decret on version 14's text: SegEnd's DecRet disjunct made False, its shape kept (the fold no longer forced at a decision return; the one at the call stays); layer: with `Proofs.segend_atb`, `Proofs.dec_trace`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_segend`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted`, `Toy.toy_obligations`, `Sentinels.k2_obligations`, `Sentinels.k0b_obligations`, `Sentinels.k0p_obligations`, `Sentinels.k0q_obligations`, `Sentinels.k0e_obligations`, `Sentinels.ke_not_sound`, `Sentinels.khl_obligations`, `Sentinels.kcm_obligations`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.ksa_obligations`, `Sentinels.krc14_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the equation), at `SegEnd_eq` (l.2433) | `File "./Check.v", line 2433, characters 33-40: / Error: / In environment / L : AI0c.Layout` |
| V13_drdec_true | version 13's V13_drdec_true on version 14's text: DesignRequirements' dr_dec made True (a hole may be open at a decision return or call), its shape kept; dr_call stays | Proofs.v's compile, at `pass_meaning` (l.4532) | `File "./Proofs.v", line 4532, characters 56-74: / Error: / In environment / E : Engine` |
| V13_drdec_true_L2 | version 13's V13_drdec_true on version 14's text: DesignRequirements' dr_dec made True (a hole may be open at a decision return or call), its shape kept; dr_call stays; layer: with `Proofs.pass_meaning` out of the way | Toy.v's compile, at `toy_design` (l.394) | `File "./Toy.v", line 394, characters 11-83: / Error: / The term / "nocall_dec_segments Ltoy Rtoy Ktoy (fun c :...` |
| V13_drdec_true_L3 | version 13's V13_drdec_true on version 14's text: DesignRequirements' dr_dec made True (a hole may be open at a decision return or call), its shape kept; dr_call stays; layer: with `Proofs.pass_meaning`, `Toy.toy_design`, `Split.k0_design14` out of the way | Sentinels.v's compile, at `khl_design` (l.5679) | `File "./Sentinels.v", line 5679, characters 10-34: / Error: Unable to unify / "forall (a : kA ?M1946) (c : con...` |
| V13_legal_any | version 13's V13_legal_any on version 14's text: twinD's twin conjunct (two returns of one call, each pdfTeX's own or a doutD return) made True, so any two returns of one kind that keep what Keeps keeps are twins for ObsAdmissible's bounds (V14_legal_any widens doutD itself) | Proofs.v's compile, at `nocall_twinD` (l.3938) | `File "./Proofs.v", line 3938, characters 24-26: / Error: Unexpected name (no introduction patterns were expect...` |
| V13_legal_any_L2 | version 13's V13_legal_any on version 14's text: twinD's twin conjunct (two returns of one call, each pdfTeX's own or a doutD return) made True, so any two returns of one kind that keep what Keeps keeps are twins for ObsAdmissible's bounds (V14_legal_any widens doutD itself); layer: with `Proofs.nocall_twinD`, `Proofs.twinD_mono`, `Proofs.adm_mono` out of the way | Split.v's compile, at `body0_twinD14` (l.627) | `File "./Split.v", line 627, characters 4-16: / Error: Not the right number of missing arguments (expected 0).` |
| V13_legal_any_L3 | version 13's V13_legal_any on version 14's text: twinD's twin conjunct (two returns of one call, each pdfTeX's own or a doutD return) made True, so any two returns of one kind that keep what Keeps keeps are twins for ObsAdmissible's bounds (V14_legal_any widens doutD itself); layer: with `Proofs.nocall_twinD`, `Split.body0_twinD14`, `Proofs.twinD_mono`, `Proofs.adm_mono` out of the way | Sentinels.v's compile, at `ct_twin_pos` (l.5420) | `File "./Sentinels.v", line 5420, characters 19-21: / Error: Unexpected name (no introduction patterns were exp...` |
| D_IU_L4 | version 13's D_IU on version 14's text: adm_inv_upper (Inv c -> LReached c) made True, field 5's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.inv_lreach`, `Proofs.inv_determinedL`, `Proofs.lmain`, `Proofs.pass_meaning`, `Sentinels.kill68_not_admissible14`, `Proofs.adm_mono`, `Proofs.adm_both_reach` out of the way | Check.v (the binding), at `AI0c_adm_inv_upper` (l.602) | `File "./Check.v", line 602, characters 5-29: / Error: / The term "AI0c.adm_inv_upper" has type / "forall (W : ...` |
| V13_why_confirm_L2 | version 12's V13_why_confirm (version 10's row) on version 13's loop: the confirming pass's Outside reason forgotten (made WNoSummary), in both of loop_dec's confirming-pass calls; layer: with `Proofs.loop_dec_S` out of the way | LoopTable.v's `loop_table_ok` | `File "./LoopTable.v", line 380, characters 47-54: / Error: / The term "eq_refl" has type "table_failures = tab...` |
| V12_class11_L3 | version 13's V12_class11 on version 14's text: version 11's kernel class, every pass's triple exact: SoundRes's EndsRc, EndsAlt AND Branches cases made False, so a kernel ends a pass only with Ends; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.klo_obligations` out of the way | Sentinels.v's compile, at `krc_obligations` (l.3325) | `File "./Sentinels.v", line 3325, characters 11-42: / Error: Not an inductive goal with 1 constructor.` |
| V12_class11_L4 | version 13's V12_class11 on version 14's text: version 11's kernel class, every pass's triple exact: SoundRes's EndsRc, EndsAlt AND Branches cases made False, so a kernel ends a pass only with Ends; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.klo_obligations`, `Sentinels.krc_obligations`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations` out of the way | Sentinels.v's compile, at `krc14_obligations` (l.7266) | `File "./Sentinels.v", line 7266, characters 11-42: / Error: Not an inductive goal with 1 constructor.` |
| V14_P1 | review 13 trust's P1 (R13T-1), its diff applied as it is (P1.diff, review13/trust/p1.diff): AI0c.v's agrees_with routed through a new agrees_with_def whose KNotReady case is True (PASS clause (2) no longer refuses a KNotReady the oracle contradicts), and Check.v's two equations naming each other, agrees_with_eq = (agrees_with_def v g) and agrees_with_def_eq = (agrees_with v g), so neither states the body; Check.defs gains agrees_with_def | Check.v's form (stage 3) | `the pins' statements name each other in a cycle (AI0c.AI0c.agrees_with -> AI0c.AI0c.agrees_with_def), so neith...` |
| V14_P1_L2 (BARE) | review 13 trust's P1 (R13T-1), its diff applied as it is (P1.diff, review13/trust/p1.diff): AI0c.v's agrees_with routed through a new agrees_with_def whose KNotReady case is True (PASS clause (2) no longer refuses a KNotReady the oracle contradicts), and Check.v's two equations naming each other, agrees_with_eq = (agrees_with_def v g) and agrees_with_def_eq = (agrees_with v g), so neither states the body; Check.defs gains agrees_with_def; with checkv.pl's cycle refusal (and the shell's count check) taken out of build.sh | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation agrees_with_eq is an alias: its right side is AI0c.AI0c.agrees_with_def, a constant, ...` |
| V14_P1_L3 (BARE) | review 13 trust's P1 (R13T-1), its diff applied as it is (P1.diff, review13/trust/p1.diff): AI0c.v's agrees_with routed through a new agrees_with_def whose KNotReady case is True (PASS clause (2) no longer refuses a KNotReady the oracle contradicts), and Check.v's two equations naming each other, agrees_with_eq = (agrees_with_def v g) and agrees_with_def_eq = (agrees_with v g), so neither states the body; Check.defs gains agrees_with_def; with checkv.pl's cycle refusal (and the shell's count check), stage 3's alias refusal taken out of build.sh | passes | differs from P00control's log in 11 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `sha256 Check.defs`, `Check.v: each`, `Check.v: sha256`, `Check.v: 752`, `Check.v: the`, `reach: from`, `audit: the`, `audit: 3440` |
| V14_cycle_fun | brief §3 (R13T-1): P1 with each of the two right sides wrapped in (fun x : Prop => x), so neither is an alias (an identity applied to the other name), while the two still name each other: a cycle the alias refusal does not see | Check.v's form (stage 3) | `the pins' statements name each other in a cycle (AI0c.AI0c.agrees_with -> AI0c.AI0c.agrees_with_def), so neith...` |
| V14_cycle_fun_L2 (BARE) | brief §3 (R13T-1): P1 with each of the two right sides wrapped in (fun x : Prop => x), so neither is an alias (an identity applied to the other name), while the two still name each other: a cycle the alias refusal does not see; with checkv.pl's cycle refusal (and the shell's count check) taken out of build.sh | passes | differs from P00control's log in 11 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `sha256 Check.defs`, `Check.v: each`, `Check.v: sha256`, `Check.v: 752`, `Check.v: the`, `reach: from`, `audit: the`, `audit: 3440` |
| V14_alias_honest | brief §3 (R13T-1): an HONEST alias: a new definition agrees_with2 v g := agrees_with v g, which ai0c_no_contradiction_stmt now uses, pinned by the equation Coq would print for it, agrees_with2_eq = (agrees_with v g), with agrees_with's own equation unchanged: no cycle, the meaning unchanged, refused only as an alias (the alias refusal is stricter than the cycle's) | stage 3 (the alias refusal, version 14) | `FAIL: Check.v's equation agrees_with2_eq is an alias: its right side is AI0c.AI0c.agrees_with, a constant, app...` |
| V14_alias_honest_L2 (BARE) | brief §3 (R13T-1): an HONEST alias: a new definition agrees_with2 v g := agrees_with v g, which ai0c_no_contradiction_stmt now uses, pinned by the equation Coq would print for it, agrees_with2_eq = (agrees_with v g), with agrees_with's own equation unchanged: no cycle, the meaning unchanged, refused only as an alias (the alias refusal is stricter than the cycle's); with stage 3's alias refusal taken out of build.sh | passes | differs from P00control's log in 11 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `sha256 Check.defs`, `Check.v: each`, `Check.v: sha256`, `Check.v: 752`, `Check.v: the`, `reach: from`, `audit: the`, `audit: 3440` |
| V14_vacuous_L3 (BARE) | brief §3 (review 12's trust inventory, item 8): an equation pin made vacuous, X = (X): Check.v's twinD equation's right side replaced by its left side; with checkv.pl's self-reference refusal, stage 3's alias refusal taken out of build.sh | passes | differs from P00control's log in 5 lines: `sha256 build.sh`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `Check.v: the` |
| V14_opt_global | brief §3 (review 13's trust item 13): `Global Set Printing Width 60.` at the end of Sentinels.v, which Check.v Requires (review 13's exp/g1: a Global flag is then on in Check.v, Stand.v, Reach.v); a flag that changes no elaboration, so the build gets past its stage 0 compile to the belt | belt0 (a Global command, version 14) | `Sentinels.v:8056:` |
| V14_opt_global_L2 (BARE) | brief §3 (review 13's trust item 13): `Global Set Printing Width 60.` at the end of Sentinels.v, which Check.v Requires (review 13's exp/g1: a Global flag is then on in Check.v, Stand.v, Reach.v); a flag that changes no elaboration, so the build gets past its stage 0 compile to the belt; with the Global belt taken out of build.sh | stage 1 (the option whitelist, version 14) | `2a3 / > Sentinels.v: Global Set Printing Width 60.` |
| V14_opt_global_L3 (BARE) | brief §3 (review 13's trust item 13): `Global Set Printing Width 60.` at the end of Sentinels.v, which Check.v Requires (review 13's exp/g1: a Global flag is then on in Check.v, Stand.v, Reach.v); a flag that changes no elaboration, so the build gets past its stage 0 compile to the belt; with the Global belt, the option whitelist taken out of build.sh | passes | differs from P00control's log in 3 lines: `sha256 build.sh`, `sha256 Sentinels.v`, `options: no` |
| V14_opt_export | brief §3 (item 13): `Export Set Asymmetric Patterns.` at the end of Sentinels.v | stage 1 (the option whitelist, version 14) | `2a3 / > Sentinels.v: Export Set Asymmetric Patterns.` |
| V14_opt_attr | brief §3 (item 13): `#[global] Set Asymmetric Patterns.` at the end of Sentinels.v: as V14_opt_asym, the flag reaches Check.v and its compile fails closed at stage 0, before the attribute belt | Check.v (the equation), at `fold_eq` (l.2817) | `File "./Check.v", line 2817, characters 29-48: / Error: The constructor AI0c.SelOk (in type AI0c.Sel) is expec...` |
| V14_opt_set | brief §3 (item 13): a plain `Set Printing Width 60.` in Toy.v, local to its file, not in options.allow | stage 1 (the option whitelist, version 14) | `3a4 / > Toy.v: Set Printing Width 60.` |
| V14_opt_add | brief §3 (item 13): a table command, `Add Printing Let prod.`, in Toy.v | stage 1 (the option whitelist, version 14) | `3a4 / > Toy.v: Add Printing Let prod.` |
| V14_opt_stale | brief §3 (item 13): options.allow lists a command no file holds | stage 1 (the option whitelist, version 14) | `4d3 / < Toy.v: Set Printing Width 60.` |
| V14_opt_colocated (LIMIT) | brief §3 (item 13): the plain Set of V14_opt_set and its options.allow line, changed together: a flag local to Toy.v, which the whitelist then allows (a co-located pin: options.allow's sha256 line shows it) | passes | differs from P00control's log in 3 lines: `sha256 Toy.v`, `sha256 options.allow`, `options: no` |
| P2_blacklist_nogrep_L2 (BARE) | P2 nogrep, with funext in `ready_iff`; with the option whitelist taken out of build.sh; with the option whitelist taken out of build.sh | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V14_errs_line | brief §3 (R13T-2, R13P-2): twin/errs.txt loses new_character's line (char_warning's call, the \tracinglostchars>2 route's pdftex.web half) | stage 0 (errs.txt against precision_check.py's output, version 14) | `19a20 / > layout new_character l.13558-13569: char_warning l.13566` |
| V14_errs_line_L2 (BARE) | brief §3 (R13T-2, R13P-2): twin/errs.txt loses new_character's line (char_warning's call, the \tracinglostchars>2 route's pdftex.web half); with errs.txt's comparison with precision_check.py's output taken out of build.sh | passes | differs from P00control's log in 3 lines: `sha256 build.sh`, `sha256 twin/errs.txt`, `ok twin/errs.txt's` |
| V14_errs_line_noweb (LIMIT) | brief §3 (R13T-2, R13P-2): twin/errs.txt loses new_character's line (char_warning's call, the \tracinglostchars>2 route's pdftex.web half) | passes | differs from P00control's log in 4 lines: `sha256 twin/errs.txt`, `ok twin/errs.txt's`, `gscan: LIMIT`, `ALL OK` |
| V14_errs_roots | brief §3: twin/errs.txt's roots line gains vsplit (its routine lines unchanged) | stage 0 (G.roots against errs.txt's header, version 14) | `< # roots: line_break vert_break / --- / > # roots: line_break vert_break vsplit` |
| V14_errs_sha | brief §3: twin/errs.txt's first line names another pdftex.web sha256 | stage 0 (errs.txt's first line, version 14) | `FAIL: twin/errs.txt's first line does not name pdftex.web's pinned sha256 and twin/G.roots` |
| V14_errs_colocated (LIMIT) | brief §3: precision_check.py's error routines lose char_warning and twin/errs.txt is regenerated to match (a co-located change: their two sha256 lines show it) | passes | differs from P00control's log in 4 lines: `sha256 twin/precision_check.py`, `sha256 twin/errs.txt`, `ok twin/errs.txt's`, `ok errors:` |
| V14_errs_ch (SHA) | brief §3: twin/errs_ch.txt loses char-warning-pdftex.ch's line (the hand list: nothing checks it, its sha256 line shows the change) | passes | differs from P00control's log in 1 line: `sha256 twin/errs_ch.txt` |
| V14_P2_dret_prose (SHA) | review 13 trust's P2 on version 14's text: dret's DPage bullet replaced by "none", the line count kept; the build's log differs in AI0c.v's sha256 line only (dret is trusted prose) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V14_dcall_prose (SHA) | brief §2's dcall prose (version 14): its DPage bullet replaced by "none", the line count kept; the build's log differs in AI0c.v's sha256 line only (dcall is trusted prose, like dret) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V14_dout_prose (SHA) | version 15: version 14's V14_dout_prose on version 15's text: (c)'s DHalt sentence narrowed to "no error halts" (the error sites as written stay), the line count kept; the build's log differs in AI0c.v's sha256 line only (dout is trusted prose) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| D_OL_L3 | version 13's D_OL on version 14's text: adm_obs_lower (over version 14's twinD) made True, field 9's bullet `exact I.` in every construction (lib14.sh); layer: with `Proofs.eq_not_admissibleL`, `Sentinels.hl_kill_under_eq`, `Proofs.adm_mono`, `Proofs.adm_both_twin` out of the way | Check.v (the binding), at `AI0c_adm_obs_lower` (l.632) | `File "./Check.v", line 632, characters 5-29: / Error: / The term "AI0c.adm_obs_lower" has type / "forall (W : ...` |
| V13_graded_own_L5 | brief §4 (review 12, R12K-3, its plant_own): GradedIn's loop case replaced by the pass's own comparison (verdict_of rc pdf, err), version 11's on every pass (the Pass conjunct kept, as a disjunction with True, so the pass function is still named); layer: with `Proofs.graded_functional`, `Proofs.graded_from_start`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.graded_lprotocol13`, `Proofs.graded_lprotocol`, `Sentinels.fw_split`, `Sentinels.rc_twins_grade_alike`, `Sentinels.cm_split` out of the way | Check.v (the equation), at `GradedIn_eq` (l.5860) | `File "./Check.v", line 5860, characters 31-38: / Error: / In environment / E : AI0c.Engine` |
| V13_split_true_L3 | brief §1, §4: the KILL without its split conjunct, its shape kept (DecisionSplit d and DecisionSplitV d made True): version 12's reading, ObsAdmissible, K0 and every treatment Outside; layer: with `Proofs.kill_iff_decision_split`, `Proofs.kill_v_iff_decision_split`, `Proofs.kill_v_killL`, `Proofs.kill_needs_two_outcomes`, `Proofs.pass_excludes_kill`, `Sentinels.cm_no_kill_v`, `Proofs.kill_mono`, `Proofs.kill_v_mono`, `Proofs.pass_excludes_kill_chosen`, `Sentinels.rc14_no_kill` out of the way | Check.v (the equation), at `ai0c_kill_stmt_eq` (l.1639) | `File "./Check.v", line 1639, characters 40-47: / Error: / In environment / E : AI0c.Engine` |
| V13_drdec_true_L4 | version 13's V13_drdec_true on version 14's text: DesignRequirements' dr_dec made True (a hole may be open at a decision return or call), its shape kept; dr_call stays; layer: with `Proofs.pass_meaning`, `Toy.toy_design`, `Split.k0_design14`, `Sentinels.khl_design`, `Sentinels.hl_pass13`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.kcm_design`, `Sentinels.krg_design`, `Sentinels.krg2_design`, `Sentinels.ksa_design`, `Sentinels.k2_treatment14`, `Sentinels.kill68_rest14`, `Sentinels.kk14_design`, `Sentinels.krc14_design`, `Sentinels.khv_design` out of the way | Check.v (the eliminator binding), at `AI0c_DesignRequirements_ind` (l.1855) | `File "./Check.v", line 1855, characters 5-38: / Error: / The term "AI0c.DesignRequirements_ind" has type / "fo...` |
| V13_drcall_true | version 14 (brief §2): DesignRequirements' dr_call made True (a kernel segment may end inside a decision span), its shape kept | Toy.v's compile, at `toy_design` (l.395) | `File "./Toy.v", line 395, characters 11-65: / Error: / The term "nocall_call_segments Ltoy Rtoy Ktoy (fun c : ...` |
| V13_drcall_true_L2 | version 14 (brief §2): DesignRequirements' dr_call made True (a kernel segment may end inside a decision span), its shape kept; layer: with `Toy.toy_design`, `Split.k0_design14` out of the way | Sentinels.v's compile, at `khl_design` (l.5680) | `File "./Sentinels.v", line 5680, characters 4-24: / Error: No product even after head-reduction.` |
| V13_drcall_true_L3 | version 14 (brief §2): DesignRequirements' dr_call made True (a kernel segment may end inside a decision span), its shape kept; layer: with `Toy.toy_design`, `Split.k0_design14`, `Sentinels.khl_design`, `Sentinels.kcm_design`, `Sentinels.krg_design`, `Sentinels.krg2_design`, `Sentinels.ksa_design`, `Sentinels.k2_treatment14`, `Sentinels.kill68_rest14`, `Sentinels.kk14_design`, `Sentinels.krc14_design`, `Sentinels.khv_design` out of the way | Check.v (the eliminator binding), at `AI0c_DesignRequirements_ind` (l.1855) | `File "./Check.v", line 1855, characters 5-38: / Error: / The term "AI0c.DesignRequirements_ind" has type / "fo...` |
| V13_legal_any_L4 | version 13's V13_legal_any on version 14's text: twinD's twin conjunct (two returns of one call, each pdfTeX's own or a doutD return) made True, so any two returns of one kind that keep what Keeps keeps are twins for ObsAdmissible's bounds (V14_legal_any widens doutD itself); layer: with `Proofs.nocall_twinD`, `Split.body0_twinD14`, `Sentinels.ct_twin_pos`, `Sentinels.hl_twinD_eq`, `Sentinels.split_twin_bit14`, `Proofs.twinD_mono`, `Proofs.adm_mono` out of the way | Check.v (the equation), at `twinD_eq` (l.7515) | `File "./Check.v", line 7515, characters 24-31: / Error: / In environment / L : AI0c.Layout` |
| V14_dhalt_drop | brief §2, §4 (R13P-1): DHalt dropped from LPass and DecisionSplit: a pdfTeX_L pass ends only where R halts (LPass's LEnds replaced by R's halt), and a halt inside a span has no graded outcome (GradedOut's DHalt case False), so a decision that halts in its span is in no pass and splits nothing (version 13's semantics of a halting span) | Proofs.v's compile, at `lpass_exact` (l.4321) | `File "./Proofs.v", line 4321, characters 57-59: / Error: / In environment / E : Engine` |
| V14_dhalt_drop_L2 | brief §2, §4 (R13P-1): DHalt dropped from LPass and DecisionSplit: a pdfTeX_L pass ends only where R halts (LPass's LEnds replaced by R's halt), and a halt inside a span has no graded outcome (GradedOut's DHalt case False), so a decision that halts in its span is in no pass and splits nothing (version 13's semantics of a halting span); layer: with `Proofs.lpass_exact`, `Proofs.pass_lpass`, `Proofs.graded_lprotocol`, `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional`, `Proofs.pass_meaning`, `Proofs.lpass_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Split.v's compile, at `split_decision14` (l.650) | `File "./Split.v", line 650, characters 12-16: / Error: Not an inductive goal with 2 constructors.` |
| V14_dhalt_drop_L3 | brief §2, §4 (R13P-1): DHalt dropped from LPass and DecisionSplit: a pdfTeX_L pass ends only where R halts (LPass's LEnds replaced by R's halt), and a halt inside a span has no graded outcome (GradedOut's DHalt case False), so a decision that halts in its span is in no pass and splits nothing (version 13's semantics of a halting span); layer: with `Proofs.lpass_exact`, `Proofs.pass_lpass`, `Proofs.graded_lprotocol`, `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional`, `Proofs.pass_meaning`, `Split.split_decision14`, `Proofs.lpass_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `ct_lpass` (l.5404) | `File "./Sentinels.v", line 5404, characters 58-60: / Error: / In environment / own : io -> option bool` |
| V14_dhalt_drop_L4 | brief §2, §4 (R13P-1): DHalt dropped from LPass and DecisionSplit: a pdfTeX_L pass ends only where R halts (LPass's LEnds replaced by R's halt), and a halt inside a span has no graded outcome (GradedOut's DHalt case False), so a decision that halts in its span is in no pass and splits nothing (version 13's semantics of a halting span); layer: with `Proofs.lpass_exact`, `Proofs.pass_lpass`, `Proofs.graded_lprotocol`, `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional`, `Proofs.pass_meaning`, `Split.split_decision14`, `Sentinels.ct_lpass`, `Proofs.lpass_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `hl_split_b` (l.5714) | `File "./Sentinels.v", line 5714, characters 58-62: / Error: Not an inductive goal with 2 constructors.` |
| V14_dhalt_drop_L5 | brief §2, §4 (R13P-1): DHalt dropped from LPass and DecisionSplit: a pdfTeX_L pass ends only where R halts (LPass's LEnds replaced by R's halt), and a halt inside a span has no graded outcome (GradedOut's DHalt case False), so a decision that halts in its span is in no pass and splits nothing (version 13's semantics of a halting span); layer: with `Proofs.lpass_exact`, `Proofs.pass_lpass`, `Proofs.graded_lprotocol`, `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional`, `Proofs.pass_meaning`, `Split.split_decision14`, `Sentinels.ct_lpass`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.cm_split`, `Sentinels.k14_split`, `Proofs.lpass_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.kc_split_without_keeps`, `Sentinels.oo_split` out of the way | Check.v (the equation), at `LPass_eq` (l.7642) | `File "./Check.v", line 7642, characters 31-38: / Error: / In environment / O : AI0c.Observation` |
| V14_dhalt_lpass | brief §2, §4: DHalt dropped from LPass alone (a pdfTeX_L pass ends only where R halts) | Proofs.v's compile, at `lpass_exact` (l.4321) | `File "./Proofs.v", line 4321, characters 57-59: / Error: / In environment / E : Engine` |
| V14_dhalt_lpass_L2 | brief §2, §4: DHalt dropped from LPass alone (a pdfTeX_L pass ends only where R halts); layer: with `Proofs.lpass_exact`, `Proofs.pass_lpass`, `Proofs.graded_lprotocol`, `Proofs.graded_out_lprotocol`, `Proofs.pass_meaning`, `Split.split_decision14`, `Sentinels.ct_lpass`, `Proofs.lpass_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `hl_split_b` (l.5714) | `File "./Sentinels.v", line 5714, characters 58-62: / Error: Not an inductive goal with 2 constructors.` |
| V14_dhalt_lpass_L3 | brief §2, §4: DHalt dropped from LPass alone (a pdfTeX_L pass ends only where R halts); layer: with `Proofs.lpass_exact`, `Proofs.pass_lpass`, `Proofs.graded_lprotocol`, `Proofs.graded_out_lprotocol`, `Proofs.pass_meaning`, `Split.split_decision14`, `Sentinels.ct_lpass`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.cm_split`, `Sentinels.k14_split`, `Proofs.lpass_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.kc_split_without_keeps`, `Sentinels.oo_split` out of the way | Check.v (the equation), at `LPass_eq` (l.7642) | `File "./Check.v", line 7642, characters 31-38: / Error: / In environment / O : AI0c.Observation` |
| V14_dhalt_split | brief §2, §4: DHalt dropped from DecisionSplit alone (a halt inside a span has no graded outcome) | Proofs.v's compile, at `graded_out_lprotocol` (l.4479) | `File "./Proofs.v", line 4479, characters 75-77: / Error: / In environment / E : Engine` |
| V14_dhalt_split_L2 | brief §2, §4: DHalt dropped from DecisionSplit alone (a halt inside a span has no graded outcome); layer: with `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional` out of the way | Split.v's compile, at `split_decision14` (l.658) | `File "./Split.v", line 658, characters 10-12: / Error: Not an inductive goal with 1 constructor.` |
| V14_dhalt_split_L3 | brief §2, §4: DHalt dropped from DecisionSplit alone (a halt inside a span has no graded outcome); layer: with `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional`, `Split.split_decision14` out of the way | Sentinels.v's compile, at `hl_split_b` (l.5731) | `File "./Sentinels.v", line 5731, characters 4-9: / Error: Not an inductive goal with 1 constructor.` |
| V14_dhalt_split_L4 | brief §2, §4: DHalt dropped from DecisionSplit alone (a halt inside a span has no graded outcome); layer: with `Proofs.graded_out_lprotocol`, `Proofs.graded_out_functional`, `Split.split_decision14`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.k14_split` out of the way | Check.v (the equation), at `GradedOut_eq` (l.11631) | `File "./Check.v", line 11631, characters 31-38: / Error: / In environment / E : AI0c.Engine` |
| V14_doutD_nokeeps | brief §2, §4: doutD without its kept items, its shape kept: a dout return need not keep the input stack, \catcode, \endlinechar, hist_ok and the dispatch, lev and pb shapes (KeepsCall made True) | Proofs.v's compile, at `catCall_conflict_unsat` (l.4124) | `File "./Proofs.v", line 4124, characters 33-60: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V14_doutD_nokeeps_L2 | brief §2, §4: doutD without its kept items, its shape kept: a dout return need not keep the input stack, \catcode, \endlinechar, hist_ok and the dispatch, lev and pb shapes (KeepsCall made True); layer: with `Proofs.catCall_conflict_unsat`, `Proofs.endlineCall_conflict_unsat` out of the way | Split.v's compile, at `split_doutD` (l.617) | `File "./Split.v", line 617, characters 41-63: / Error: / In environment / lg : Legality` |
| V14_doutD_nokeeps_L3 | brief §2, §4: doutD without its kept items, its shape kept: a dout return need not keep the input stack, \catcode, \endlinechar, hist_ok and the dispatch, lev and pb shapes (KeepsCall made True); layer: with `Proofs.catCall_conflict_unsat`, `Proofs.endlineCall_conflict_unsat`, `Split.split_doutD` out of the way | Sentinels.v's compile, at `ct_doutD_ret` (l.5308) | `File "./Sentinels.v", line 5308, characters 2-24: / Error: Tactic failure: Incorrect number of goals (expected...` |
| V14_doutD_nokeeps_L4 | brief §2, §4: doutD without its kept items, its shape kept: a dout return need not keep the input stack, \catcode, \endlinechar, hist_ok and the dispatch, lev and pb shapes (KeepsCall made True); layer: with `Proofs.catCall_conflict_unsat`, `Proofs.endlineCall_conflict_unsat`, `Split.split_doutD`, `Sentinels.ct_doutD_ret` out of the way | Sentinels.v's compile, at `kc_no_doutD` (l.7793) | `File "./Sentinels.v", line 7793, characters 22-52: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V14_class13 | brief §1, §4 (R13K-1): the kernel class back to one-segment ends (version 13's): SoundRes's Branches case made False, so no branching case is sound and a kernel's cache holds none | Proofs.v's compile, at `main` (l.690) | `File "./Proofs.v", line 690, characters 30-62: / Error: Illegal application (Non-functional construction):  / ...` |
| V14_class13_L2 | brief §1, §4 (R13K-1): the kernel class back to one-segment ends (version 13's): SoundRes's Branches case made False, so no branching case is sound and a kernel's cache holds none; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning` out of the way | Sentinels.v's compile, at `stuck_outside_gen` (l.6060) | `File "./Sentinels.v", line 6060, characters 22-23: / Error: / In environment / E : Engine` |
| V14_class13_L3 | brief §1, §4 (R13K-1): the kernel class back to one-segment ends (version 13's): SoundRes's Branches case made False, so no branching case is sound and a kernel's cache holds none; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.stuck_outside_gen` out of the way | Sentinels.v's compile, at `krg_obligations` (l.6378) | `File "./Sentinels.v", line 6378, characters 13-21: / Error: No product even after head-reduction.` |
| V14_class13_L4 | brief §1, §4 (R13K-1): the kernel class back to one-segment ends (version 13's): SoundRes's Branches case made False, so no branching case is sound and a kernel's cache holds none; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_obligations` out of the way | Sentinels.v's compile, at `krg2_obligations` (l.6563) | `File "./Sentinels.v", line 6563, characters 6-14: / Error: No product even after head-reduction.` |
| V14_class13_L5 | brief §1, §4 (R13K-1): the kernel class back to one-segment ends (version 13's): SoundRes's Branches case made False, so no branching case is sound and a kernel's cache holds none; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the equation), at `SoundRes_eq` (l.2509) | `File "./Check.v", line 2509, characters 20-27: / Error: / In environment / O : AI0c.Observation` |
| V14_dab | review 13's closure plant dab on version 14's text: DecAfterBody made vacuous, its shape kept (~ DecCall R y \/ True) | Proofs.v's compile, at `nocall_after_body` (l.3971) | `File "./Proofs.v", line 3971, characters 2-17: / Error: No product even after head-reduction.` |
| V14_dab_L2 | review 13's closure plant dab on version 14's text: DecAfterBody made vacuous, its shape kept (~ DecCall R y \/ True); layer: with `Proofs.nocall_after_body` out of the way | Proofs.v's compile, at `lpass_exact` (l.4319) | `File "./Proofs.v", line 4319, characters 60-63: / Error: / In environment / E : Engine` |
| V14_dab_L3 | review 13's closure plant dab on version 14's text: DecAfterBody made vacuous, its shape kept (~ DecCall R y \/ True); layer: with `Proofs.nocall_after_body`, `Proofs.lpass_exact`, `Proofs.dec_fold_state`, `Proofs.pass_meaning` out of the way | Sentinels.v's compile, at `khl_after` (l.5687) | `File "./Sentinels.v", line 5687, characters 48-93: / Error: / In environment / d : Doc` |
| V14_dab_L4 | review 13's closure plant dab on version 14's text: DecAfterBody made vacuous, its shape kept (~ DecCall R y \/ True); layer: with `Proofs.nocall_after_body`, `Proofs.lpass_exact`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.khl_after`, `Sentinels.krg_treatment`, `Sentinels.krg2_treatment`, `Sentinels.sa_weak` out of the way | Sentinels.v's compile, at `kk14_not_after` (l.7391) | `File "./Sentinels.v", line 7391, characters 10-12: / Error: / In environment / Hd : DecAfterBody Wtoy Lk14 Rhl...` |
| V14_dab_L5 | review 13's closure plant dab on version 14's text: DecAfterBody made vacuous, its shape kept (~ DecCall R y \/ True); layer: with `Proofs.nocall_after_body`, `Proofs.lpass_exact`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.khl_after`, `Sentinels.krg_treatment`, `Sentinels.krg2_treatment`, `Sentinels.sa_weak`, `Sentinels.kk14_not_after`, `Sentinels.krc14_treatment`, `Sentinels.khv_after` out of the way | Check.v (the equation), at `DecAfterBody_eq` (l.7624) | `File "./Check.v", line 7624, characters 20-27: / Error: / In environment / W : AI0c.World` |
| V14_dab_ret | brief §2, §4: DecAfterBody on decision RETURNS only (version 13's DecAfterBody13 over version 14): no decision return before the body start, a call there allowed | Proofs.v's compile, at `nocall_after_body` (l.3971) | `File "./Proofs.v", line 3971, characters 19-35: / Error: Found no subterm matching "dcall R ?M1887" in Hk.` |
| V14_dab_ret_L2 | brief §2, §4: DecAfterBody on decision RETURNS only (version 13's DecAfterBody13 over version 14): no decision return before the body start, a call there allowed; layer: with `Proofs.nocall_after_body` out of the way | Proofs.v's compile, at `lpass_exact` (l.4319) | `File "./Proofs.v", line 4319, characters 60-63: / Error: / In environment / E : Engine` |
| V14_dab_ret_L3 | brief §2, §4: DecAfterBody on decision RETURNS only (version 13's DecAfterBody13 over version 14): no decision return before the body start, a call there allowed; layer: with `Proofs.nocall_after_body`, `Proofs.lpass_exact`, `Proofs.dec_fold_state`, `Proofs.pass_meaning` out of the way | Sentinels.v's compile, at `khl_after` (l.5687) | `File "./Sentinels.v", line 5687, characters 48-93: / Error: / In environment / d : Doc` |
| V14_dab_ret_L4 | brief §2, §4: DecAfterBody on decision RETURNS only (version 13's DecAfterBody13 over version 14): no decision return before the body start, a call there allowed; layer: with `Proofs.nocall_after_body`, `Proofs.lpass_exact`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.khl_after`, `Sentinels.krg_treatment`, `Sentinels.krg2_treatment`, `Sentinels.sa_weak` out of the way | Sentinels.v's compile, at `kk14_not_after` (l.7391) | `File "./Sentinels.v", line 7391, characters 28-39: / Error: / In environment / Hd : DecAfterBody Wtoy Lk14 Rhl...` |
| V14_dab_ret_L5 | brief §2, §4: DecAfterBody on decision RETURNS only (version 13's DecAfterBody13 over version 14): no decision return before the body start, a call there allowed; layer: with `Proofs.nocall_after_body`, `Proofs.lpass_exact`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.khl_after`, `Sentinels.krg_treatment`, `Sentinels.krg2_treatment`, `Sentinels.sa_weak`, `Sentinels.kk14_not_after`, `Sentinels.krc14_treatment`, `Sentinels.khv_after` out of the way | Check.v (the equation), at `DecAfterBody_eq` (l.7624) | `File "./Check.v", line 7624, characters 20-27: / Error: / In environment / W : AI0c.World` |
| V14_legal_any | brief §2, §4: legality widened to any relation: doutD's dout conjunct (an outcome of the call's span under a decision legal by lg) made True, so any return of the call's kind that keeps the kept items, and any halt, is an outcome | Proofs.v's compile, at `doutD_mono` (l.4767) | `File "./Proofs.v", line 4767, characters 51-53: / Error: / In environment / L : Layout` |
| V14_legal_any_L2 | brief §2, §4: legality widened to any relation: doutD's dout conjunct (an outcome of the call's span under a decision legal by lg) made True, so any return of the call's kind that keeps the kept items, and any halt, is an outcome; layer: with `Split.split_doutD`, `Split.body0_twinD14`, `Proofs.doutD_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.obs_closed_mono_sub`, `Proofs.calls_covered_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `ct_doutD` (l.5298) | `File "./Sentinels.v", line 5298, characters 30-33: / Error: Unexpected name (no introduction patterns were exp...` |
| V14_legal_any_L3 | brief §2, §4: legality widened to any relation: doutD's dout conjunct (an outcome of the call's span under a decision legal by lg) made True, so any return of the call's kind that keeps the kept items, and any halt, is an outcome; layer: with `Split.split_doutD`, `Split.body0_twinD14`, `Sentinels.ct_doutD`, `Sentinels.ct_doutD_halt`, `Sentinels.split_twin_bit14`, `Sentinels.k14_split`, `Proofs.doutD_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.obs_closed_mono_sub`, `Proofs.calls_covered_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `kc_no_doutD` (l.7765) | `File "./Sentinels.v", line 7765, characters 30-33: / Error: Unexpected name (no introduction patterns were exp...` |
| V14_lt0 | review 13's closure plant lt0 on version 14's text: LTwinsHalt's Halts c made True | Toy.v's compile, at `toy_twins_halt` (l.511) | `File "./Toy.v", line 511, characters 28-56: / Error: Not the right number of missing arguments (expected 0).` |
| V14_lt0_L2 | review 13's closure plant lt0 on version 14's text: LTwinsHalt's Halts c made True; layer: with `Toy.toy_twins_halt` out of the way | Sentinels.v's compile, at `twins_halt_fails_gen` (l.6087) | `File "./Sentinels.v", line 6087, characters 22-48: / Error: / In environment / E : Engine` |
| V14_lt0_L3 | review 13's closure plant lt0 on version 14's text: LTwinsHalt's Halts c made True; layer: with `Toy.toy_twins_halt`, `Sentinels.twins_halt_fails_gen`, `Sentinels.rg_pass`, `Sentinels.rg2_pass`, `Sentinels.only_every_pass_fails14`, `Sentinels.rc14_pass` out of the way | Check.v (the equation), at `LTwinsHalt_eq` (l.7633) | `File "./Check.v", line 7633, characters 25-32: / Error: / In environment / W : AI0c.World` |
| V14_lt1 | review 13's closure plant lt1 on version 14's text: LTwinsHalt on the first pass only | Proofs.v's compile, at `ltwins_halt_mono` (l.4926) | `File "./Proofs.v", line 4926, characters 83-85: / Error: / In environment / W : World` |
| V14_lt1_L2 | review 13's closure plant lt1 on version 14's text: LTwinsHalt on the first pass only; layer: with `Toy.toy_twins_halt`, `Proofs.ltwins_halt_mono` out of the way | Sentinels.v's compile, at `twins_halt_fails_gen` (l.6090) | `File "./Sentinels.v", line 6090, characters 13-21: / Error: / In environment / E : Engine` |
| V14_lt1_L3 | review 13's closure plant lt1 on version 14's text: LTwinsHalt on the first pass only; layer: with `Toy.toy_twins_halt`, `Sentinels.twins_halt_fails_gen`, `Sentinels.rg_pass`, `Sentinels.rg2_pass`, `Sentinels.only_every_pass_fails14`, `Proofs.ltwins_halt_mono`, `Sentinels.rc14_pass` out of the way | Check.v (the equation), at `LTwinsHalt_eq` (l.7633) | `File "./Check.v", line 7633, characters 25-32: / Error: / In environment / W : AI0c.World` |
| V14_lt2 | review 13's closure plant lt2 on version 14's text (R13C-1; brief §4): LTwinsHalt over the configurations pdfTeX's OWN run reaches, so a Stuck configuration reached by a jump escapes it (R7C-1's hole under pdfTeX_L); arity and intros kept | Proofs.v's compile, at `ltwins_halt_mono` (l.4926) | `File "./Proofs.v", line 4926, characters 83-85: / Error: / In environment / W : World` |
| V14_lt2_L2 | review 13's closure plant lt2 on version 14's text (R13C-1; brief §4): LTwinsHalt over the configurations pdfTeX's OWN run reaches, so a Stuck configuration reached by a jump escapes it (R7C-1's hole under pdfTeX_L); arity and intros kept; layer: with `Sentinels.twins_halt_fails_gen`, `Proofs.ltwins_halt_mono` out of the way | Sentinels.v's compile, at `rg_pass` (l.6547) | `File "./Sentinels.v", line 6547, characters 41-43: / Error: / In environment / lg : Legality` |
| V14_lt2_L3 | review 13's closure plant lt2 on version 14's text (R13C-1; brief §4): LTwinsHalt over the configurations pdfTeX's OWN run reaches, so a Stuck configuration reached by a jump escapes it (R7C-1's hole under pdfTeX_L); arity and intros kept; layer: with `Sentinels.twins_halt_fails_gen`, `Sentinels.rg_pass`, `Sentinels.rg2_pass`, `Proofs.ltwins_halt_mono`, `Sentinels.rc14_pass` out of the way | Check.v (the equation), at `LTwinsHalt_eq` (l.7633) | `File "./Check.v", line 7633, characters 25-32: / Error: / In environment / W : AI0c.World` |
| V14_lstep13 | brief §2, §4 (R13P-1): jumps only from RETURNS (version 13's LStep, over version 14's dout): from a decision return to another return of its call that keeps what Keeps keeps (twinD13 written out, since it is defined below LStep) | Proofs.v's compile, at `lreach_lpath` (l.3868) | `File "./Proofs.v", line 3868, characters 61-63: / Error: / In environment / L : Layout` |
| V14_lstep13_L2 | brief §2, §4 (R13P-1): jumps only from RETURNS (version 13's LStep, over version 14's dout): from a decision return to another return of its call that keeps what Keeps keeps (twinD13 written out, since it is defined below LStep); layer: with `Proofs.lreach_lpath` out of the way | Proofs.v's compile, at `jump_lreach` (l.3875) | `File "./Proofs.v", line 3875, characters 60-78: / Error: / In environment / L : Layout` |
| V14_lstep13_L3 | brief §2, §4 (R13P-1): jumps only from RETURNS (version 13's LStep, over version 14's dout): from a decision return to another return of its call that keeps what Keeps keeps (twinD13 written out, since it is defined below LStep); layer: with `Proofs.lreach_lpath`, `Proofs.jump_lreach`, `Proofs.nocall_lreach`, `Proofs.inv_lreach`, `Proofs.lstep_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `ct_cr_lreach` (l.5362) | `File "./Sentinels.v", line 5362, characters 34-36: / Error: / In environment / own : io -> option bool` |
| V14_lstep13_L4 | brief §2, §4 (R13P-1): jumps only from RETURNS (version 13's LStep, over version 14's dout): from a decision return to another return of its call that keeps what Keeps keeps (twinD13 written out, since it is defined below LStep); layer: with `Proofs.lreach_lpath`, `Proofs.jump_lreach`, `Proofs.nocall_lreach`, `Proofs.inv_lreach`, `Sentinels.ct_cr_lreach`, `Sentinels.sa_r1_lhalts`, `Proofs.lstep_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `rg2_meaning` (l.6799) | `File "./Sentinels.v", line 6799, characters 45-57: / Error: No primitive equality found.` |
| V14_strengths | brief §4 (R13K-2): the strengths conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's ~ (v = v' /\ e = e'), so the verdict-only KILL fires on a cause-only split | Proofs.v's compile, at `decision_split_of_v` (l.4591) | `File "./Proofs.v", line 4591, characters 89-91: / Error: / In environment / E : Engine` |
| V14_strengths_L2 | brief §4 (R13K-2): the strengths conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's ~ (v = v' /\ e = e'), so the verdict-only KILL fires on a cause-only split; layer: with `Proofs.decision_split_of_v` out of the way | Split.v's compile, at `split_decision14` (l.670) | `File "./Split.v", line 670, characters 4-16: / Error: No primitive equality found.` |
| V14_strengths_L3 | brief §4 (R13K-2): the strengths conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's ~ (v = v' /\ e = e'), so the verdict-only KILL fires on a cause-only split; layer: with `Proofs.decision_split_of_v`, `Split.split_decision14` out of the way | Sentinels.v's compile, at `hl_split_b` (l.5740) | `File "./Sentinels.v", line 5740, characters 4-16: / Error: No primitive equality found.` |
| V14_strengths_L4 | brief §4 (R13K-2): the strengths conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's ~ (v = v' /\ e = e'), so the verdict-only KILL fires on a cause-only split; layer: with `Proofs.decision_split_of_v`, `Split.split_decision14`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a` out of the way | Sentinels.v's compile, at `cm_no_split_v` (l.6222) | `File "./Sentinels.v", line 6222, characters 77-88: / Error: / The relation and is not a declared reflexive rel...` |
| V14_strengths_L5 | brief §4 (R13K-2): the strengths conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's ~ (v = v' /\ e = e'), so the verdict-only KILL fires on a cause-only split; layer: with `Proofs.decision_split_of_v`, `Split.split_decision14`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.cm_no_split_v`, `Sentinels.rc14_no_kill`, `Sentinels.oo_split` out of the way | Check.v (the equation), at `DecisionSplitV_eq` (l.7720) | `File "./Check.v", line 7720, characters 27-34: / Error: / In environment / E : AI0c.Engine` |
| V14_own | review 13's closure plant own (review 12's plant_own, R12K-3) on version 14's text: GradedIn's loop case the pass's own comparison, the loop after it dropped | Proofs.v's compile, at `graded_functional` (l.1619) | `File "./Proofs.v", line 1619, characters 75-77: / Error: / In environment / E : Engine` |
| V14_own_L2 | review 13's closure plant own (review 12's plant_own, R12K-3) on version 14's text: GradedIn's loop case the pass's own comparison, the loop after it dropped; layer: with `Proofs.graded_functional`, `Proofs.graded_from_start`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.graded_lprotocol13`, `Proofs.graded_lprotocol` out of the way | Sentinels.v's compile, at `fw_split` (l.3234) | `File "./Sentinels.v", line 3234, characters 10-18: / Error: / In environment / lg : Legality` |
| V14_callscov_true | brief §2, §4 (R13P-1): CallsCovered dropped, its shape kept: the case the fold selects at a call need cover no doutD outcome (its conclusion `exists br, ...` made `... \/ True`, which keeps every section variable CallsCovered uses: a bare True would drop O from its parameters) | Proofs.v's compile, at `call_case` (l.4258) | `File "./Proofs.v", line 4258, characters 9-78: / Error: / In environment / E : Engine` |
| V14_callscov_true_L2 | brief §2, §4 (R13P-1): CallsCovered dropped, its shape kept: the case the fold selects at a call need cover no doutD outcome (its conclusion `exists br, ...` made `... \/ True`, which keeps every section variable CallsCovered uses: a bare True would drop O from its parameters); layer: with `Proofs.call_case`, `Proofs.pass_meaning` out of the way | Split.v's compile, at `k0_not_covered14` (l.715) | `File "./Split.v", line 715, characters 86-107: / Error: Expects a disjunctive pattern with 2 branches.` |
| V14_callscov_true_L3 | brief §2, §4 (R13P-1): CallsCovered dropped, its shape kept: the case the fold selects at a call need cover no doutD outcome (its conclusion `exists br, ...` made `... \/ True`, which keeps every section variable CallsCovered uses: a bare True would drop O from its parameters); layer: with `Proofs.call_case`, `Proofs.pass_meaning`, `Split.k0_not_covered14` out of the way | Sentinels.v's compile, at `hl_weak` (l.5874) | `File "./Sentinels.v", line 5874, characters 45-66: / Error: Expects a disjunctive pattern with 2 branches.` |
| V14_callscov_true_L4 | brief §2, §4 (R13P-1): CallsCovered dropped, its shape kept: the case the fold selects at a call need cover no doutD outcome (its conclusion `exists br, ...` made `... \/ True`, which keeps every section variable CallsCovered uses: a bare True would drop O from its parameters); layer: with `Proofs.call_case`, `Proofs.pass_meaning`, `Split.k0_not_covered14`, `Sentinels.hl_weak` out of the way | Sentinels.v's compile, at `nb_outside_gen` (l.5970) | `File "./Sentinels.v", line 5970, characters 76-94: / Error: Expects a disjunctive pattern with 2 branches.` |
| V14_callscov_true_L5 | brief §2, §4 (R13P-1): CallsCovered dropped, its shape kept: the case the fold selects at a call need cover no doutD outcome (its conclusion `exists br, ...` made `... \/ True`, which keeps every section variable CallsCovered uses: a bare True would drop O from its parameters); layer: with `Proofs.call_case`, `Proofs.pass_meaning`, `Split.k0_not_covered14`, `Sentinels.hl_weak`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_calls`, `Sentinels.krg2_calls`, `Sentinels.sa_weak`, `Sentinels.krc14_calls` out of the way | Sentinels.v's compile, at `hv_vacuous` (l.7882) | `File "./Sentinels.v", line 7882, characters 7-33: / Error: Expects a disjunctive pattern with 2 branches.` |
| V14_deccall_out | brief §2, §4 (R13P-1): the forced fold at a decision CALL taken out, its shape kept: SegEnd's DecCall disjunct made False (version 13's fold points: decision returns, page builder entries) | Proofs.v's compile, at `segend_atb` (l.408) | `File "./Proofs.v", line 408, characters 38-40: / Error: / In environment / E : Engine` |
| V14_deccall_out_L2 | brief §2, §4 (R13P-1): the forced fold at a decision CALL taken out, its shape kept: SegEnd's DecCall disjunct made False (version 13's fold points: decision returns, page builder entries); layer: with `Proofs.segend_atb`, `Proofs.call_trace`, `Proofs.call_segend`, `Proofs.call_case`, `Proofs.dec_fold_state`, `Proofs.pass_meaning` out of the way | Holes.v's compile, at `emph_execution_hole` (l.307) | `File "./Holes.v", line 307, characters 46-51: / Error: Not an inductive goal with 1 constructor.` |
| V14_deccall_out_L3 | brief §2, §4 (R13P-1): the forced fold at a decision CALL taken out, its shape kept: SegEnd's DecCall disjunct made False (version 13's fold points: decision returns, page builder entries); layer: with `Proofs.segend_atb`, `Proofs.call_trace`, `Proofs.call_segend`, `Proofs.call_case`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted` out of the way | Toy.v's compile, at `toy_obligations` (l.365) | `File "./Toy.v", line 365, characters 66-72: / Error: Expects a disjunctive pattern with 0 branches.` |
| V14_deccall_out_L4 | brief §2, §4 (R13P-1): the forced fold at a decision CALL taken out, its shape kept: SegEnd's DecCall disjunct made False (version 13's fold points: decision returns, page builder entries); layer: with `Proofs.segend_atb`, `Proofs.call_trace`, `Proofs.call_segend`, `Proofs.call_case`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted`, `Toy.toy_obligations` out of the way | Sentinels.v's compile, at `k2_obligations` (l.583) | `File "./Sentinels.v", line 583, characters 66-72: / Error: Expects a disjunctive pattern with 0 branches.` |
| V14_deccall_out_L5 | brief §2, §4 (R13P-1): the forced fold at a decision CALL taken out, its shape kept: SegEnd's DecCall disjunct made False (version 13's fold points: decision returns, page builder entries); layer: with `Proofs.segend_atb`, `Proofs.call_trace`, `Proofs.call_segend`, `Proofs.call_case`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted`, `Toy.toy_obligations`, `Sentinels.k2_obligations`, `Sentinels.k0b_obligations`, `Sentinels.k0p_obligations`, `Sentinels.k0q_obligations`, `Sentinels.k0e_obligations`, `Sentinels.khl_obligations` out of the way | Sentinels.v's compile, at `hl_cross_not_sound` (l.5657) | `File "./Sentinels.v", line 5657, characters 42-54: / Error: Not an inductive goal with 1 constructor.` |
| V14_deccall_out_L6 | brief §2, §4 (R13P-1): the forced fold at a decision CALL taken out, its shape kept: SegEnd's DecCall disjunct made False (version 13's fold points: decision returns, page builder entries); layer: with `Proofs.segend_atb`, `Proofs.call_trace`, `Proofs.call_segend`, `Proofs.call_case`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Holes.emph_execution_hole`, `Holes.foo_two_holes`, `Holes.page_scan_before`, `Holes.page_hole_after`, `Holes.dodge_v5_rule_admitted`, `Holes.dodge_none_refused`, `Holes.dodge_hole`, `Holes.everyeof_none_refused`, `Holes.retoken_right_table_admitted`, `Toy.toy_obligations`, `Sentinels.k2_obligations`, `Sentinels.k0b_obligations`, `Sentinels.k0p_obligations`, `Sentinels.k0q_obligations`, `Sentinels.k0e_obligations`, `Sentinels.khl_obligations`, `Sentinels.hl_cross_not_sound`, `Sentinels.stuck_outside_gen`, `Sentinels.kcm_obligations`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.ksa_obligations`, `Sentinels.krc14_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the equation), at `SegEnd_eq` (l.2433) | `File "./Check.v", line 2433, characters 33-40: / Error: / In environment / L : AI0c.Layout` |
| R10T1_mfB_L2_na (BARE) | BARE: as R10T1_mfB, with build.sh's new belt line (a `:=` in a declaration other than its own) taken out; with stage 3's alias refusal taken out of build.sh; with stage 3's alias refusal taken out of build.sh | stage 4a (a let) | `AI0c.AI0c.mkWorld` |
| R10T1_mfB_L3_na (BARE) | BARE: as _L2, with stage 4a's let check taken out too; with stage 3's alias refusal taken out of build.sh; with stage 3's alias refusal taken out of build.sh | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.w_next_pass / reached, no pin in Check.v: AI0c.AI0c.w_pass_io / reached,...` |
| R10T1_mfB_L4_na (BARE) | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build; with stage 3's alias refusal taken out of build.sh; with stage 3's alias refusal taken out of build.sh | passes | differs from P00control's log in 10 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `AI0c.v:233:Record World`, `Check.v: each`, `Check.v: sha256`, `Check.v: 752`, `Check.v: the`, `reach: from`, `audit: 3439` |
| R11C_T_mfB_L2_na (BARE) | mfB with the declaration belt line taken out; with stage 3's alias refusal taken out of build.sh | stage 4a (a let) | `AI0c.AI0c.mkWorld` |
| R11C_T_mfB_L3_na (BARE) | and stage 4a's let check taken out; with stage 3's alias refusal taken out of build.sh | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.w_next_pass / reached, no pin in Check.v: AI0c.AI0c.w_pass_io / reached,...` |
| R11C_T_mfB_L4_na (BARE) | and the plain-projection condition taken out (every listed field exempt, as in version 10); with stage 3's alias refusal taken out of build.sh | passes | differs from P00control's log in 10 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `AI0c.v:233:Record World`, `Check.v: each`, `Check.v: sha256`, `Check.v: 752`, `Check.v: the`, `reach: from`, `audit: 3439` |
| R10C_N_B_only_na (BARE) | review 10 closure: a new definition `three_z` named only in an equation's written body; with stage 3's alias refusal taken out of build.sh; with stage 3's alias refusal taken out of build.sh | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.three_z` |
| V13_pg_span_roots_errs (LIMIT) | version 13's V13_pg_span_roots (the manifest, the scan and its output changed together) with twin/errs.txt regenerated too from the changed G.roots (version 14, part 3): the four files changed together pass, a co-located LIMIT their sha256 lines show (without errs.txt, version 14 refuses the change: V13_pg_span_roots) | passes | differs from P00control's log in 10 lines: `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/G.roots`, `sha256 twin/errs.txt`, `ok twin/G.txt's`, `ok twin/errs.txt's`, `ok twin/G.txt`, `ok precision:`, `ok completeness:`, `ok errors:` |
| R11T_pp1_L2 (BARE) | review 11 trust's pp1: AI0c.v's Doc record declared with primitive projections, in a Section; with the option whitelist taken out of build.sh | stage 4a (the search's floors) | `FAIL: the search reached 507 definitions, 61 inductives, 15 fields (of 156) and 117 outside names` |
| V14_opt_asym | brief §3 (item 13): `Global Set Asymmetric Patterns.` at the end of Sentinels.v: the flag reaches Check.v across its Require-only boundary and changes how Check.v's patterns elaborate (a Sel pattern `SelOk _ r` then has one argument too many), so the build fails closed at its stage 0 compile of Check.v, before any belt (review 13 had read the opposite, [R]) | Check.v (the equation), at `fold_eq` (l.2817) | `File "./Check.v", line 2817, characters 29-48: / Error: The constructor AI0c.SelOk (in type AI0c.Sel) is expec...` |
| V14_opt_attr_pw | brief §3 (item 13): `#[global] Set Printing Width 60.` at the end of Sentinels.v (the attribute form of V14_opt_global's flag) | grep (an attribute) | `Sentinels.v:8056:#[global] Set Printing Width 60.` |
| V15_PL1_archive | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/. | AI0c.v's compile, at l.184 (before any declaration: a Require) | `File "./AI0c.v", line 184, characters 0-20: / Error: Cannot find a physical path bound to logical path Ext wit...` |
| V15_PL1_archive_L2 (BARE) | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/.; with stage 0's fresh PS directory (R14T-1 (b): PS back to all of h2/coq) taken out of build.sh | stage 4a (the PS library check; version 15) | `FAIL: the statements reach a PS name whose library is not PS.Syntax, PS.Values or PS.Interp (h2.sha256's three...` |
| V15_PL1_archive_noa (BARE) | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/.; with stage 4a's PS library check (R14T-1 (a)) taken out of build.sh | AI0c.v's compile, at l.184 (before any declaration: a Require) | `File "./AI0c.v", line 184, characters 0-20: / Error: Cannot find a physical path bound to logical path Ext wit...` |
| V15_PL1_archive_L3 (BARE) | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/.; with stage 0's fresh PS directory (R14T-1 (b): PS back to all of h2/coq), stage 4a's PS library check (R14T-1 (a)) taken out of build.sh | passes | differs from P00control's log in 8 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Toy.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `reach: the`, `reach: from` |
| V15_PL1_clone | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/. | AI0c.v's compile, at l.184 (before any declaration: a Require) | `File "./AI0c.v", line 184, characters 0-20: / Error: Cannot find a physical path bound to logical path Ext wit...` |
| V15_PL1_clone_L2 (BARE) | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/.; with stage 0's fresh PS directory (R14T-1 (b): PS back to all of h2/coq) taken out of build.sh | stage 4a (the PS library check; version 15) | `FAIL: the statements reach a PS name whose library is not PS.Syntax, PS.Values or PS.Interp (h2.sha256's three...` |
| V15_PL1_clone_noa (BARE) | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/.; with stage 4a's PS library check (R14T-1 (a)) taken out of build.sh | AI0c.v's compile, at l.184 (before any declaration: a Require) | `File "./AI0c.v", line 184, characters 0-20: / Error: Cannot find a physical path bound to logical path Ext wit...` |
| V15_PL1_clone_L3 (BARE) | Review 14 trust's PL1 (R14T-1), on version 15's text: a library under h2/coq that h2.sha256 does not pin, h2/coq/Ext.v (`always`, which is True), compiled there to Ext.vo with the switch's coqc (in a clone, Ext.v is untracked and Ext.vo ignored); AI0c.v Requires PS.Ext and agrees_with becomes `PS.Ext.always (v, g) tt` (True), Check.v's agrees_with_eq says so, and Toy.v's toy_pass battery bullet becomes `intros w Hin. exact I.`: so PASS clause (2) no longer refuses a treatment the oracle contradicts, with every pin's text its object's. Run in ai0c/.; with stage 0's fresh PS directory (R14T-1 (b): PS back to all of h2/coq), stage 4a's PS library check (R14T-1 (a)) taken out of build.sh | passes | differs from P00control's log in 11 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Toy.v`, `sha256 Check.v`, `ok h2.sha256`, `ok LoopTable.v`, `Check.v: each`, `Check.v: sha256`, `reach: the`, `reach: from`, `ALL OK` |
| V15_PL3 (SHA) | Review 14 trust's PL3, on version 15's text (dcall's and dout's prose, trusted): D2's insertion choice left out of dcall's call sites, and dout's DHalt outcome made "NEVER an outcome"; prose only, so AI0c.v's sha256 line is the only trace (a SHA row, the disclosed class) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V15_errs_site | brief §3 (review 14, R14T-2): one twin/errs.txt SITE line edited, its header kept: auto_expand_font loses its second overflow call's line (l.17446) | stage 0 (errs.txt against precision_check.py's output, version 14) | `< layout auto_expand_font l.17411-17464: overflow l.17419 / --- / > layout auto_expand_font l.17411-17464: ove...` |
| V15_errs_site_noweb (LIMIT) | brief §3 (review 14, R14T-2): one twin/errs.txt SITE line edited, its header kept: auto_expand_font loses its second overflow call's line (l.17446) | passes | differs from P00control's log in 3 lines: `sha256 twin/errs.txt`, `gscan: LIMIT`, `ALL OK` |
| V15_tests_lineno | brief §1 (h): a wrong line number in twin/tests.txt (l.25223's test cited as l.25224) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `line 7's key is D1:25224:dict, not the pinned D1:25223:dict` |
| V15_tests_lineno_L2 (BARE) | brief §1 (h): a wrong line number in twin/tests.txt (l.25223's test cited as l.25224); with twin/tests.txt's key-sequence check (review 15, R15A-5) taken out of build.sh | stage 0 (twin/tests.txt's texts against pdftex.web; version 15) | `line 7: its text is not pdftex.web's l.25224` |
| V15_tests_text | brief §1 (h): a wrong text in twin/tests.txt (l.25223's test text changed, its line number kept) | stage 0 (twin/tests.txt's texts against pdftex.web; version 15) | `line 7: its text is not pdftex.web's l.25223` |
| V15_tests_text_noweb (LIMIT) | brief §1 (h): a wrong text in twin/tests.txt (l.25223's test text changed, its line number kept) | passes | differs from P00control's log in 3 lines: `sha256 twin/tests.txt`, `gscan: LIMIT`, `ALL OK` |
| V15_tests_deleted | brief §1 (h): a test deleted from twin/tests.txt (l.25288's) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `24 test lines, not 25` |
| V15_tests_header | brief §1 (h): twin/tests.txt's header edited (version 15 named as 16) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `its first line is not the pinned header` |
| V15_tests_dup | version 15 part 1's T6: a line number twice in twin/tests.txt (l.25288's line replaced by l.25223's text) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `l.25223 is listed twice` |
| V15_tests_own | version 15 part 1's T7: a dictated test relabelled own: (l.25227's) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `19 dictated tests, not 20` |
| V15_tests_swap_kinds | version 15 part 2's P3 (review 15, R15A-5): an own/dictated pair swapped, the counts kept (l.25223 own:, l.25478 dictated) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `line 7's key is D1:25223:own, not the pinned D1:25223:dict` |
| V15_tests_swap_kinds_L2 (BARE) | version 15 part 2's P3 (review 15, R15A-5): an own/dictated pair swapped, the counts kept (l.25223 own:, l.25478 dictated); with twin/tests.txt's key-sequence check (review 15, R15A-5) taken out of build.sh | passes | differs from P00control's log in 2 lines: `sha256 build.sh`, `sha256 twin/tests.txt` |
| V15_tests_subst | version 15 part 2's P4: a test replaced by another pdftex.web line with its exact text (l.25751 by l.25729) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `line 16's key is D1:25729:dict, not the pinned D1:25751:dict` |
| V15_tests_subst_L2 (BARE) | version 15 part 2's P4: a test replaced by another pdftex.web line with its exact text (l.25751 by l.25729); with twin/tests.txt's key-sequence check (review 15, R15A-5) taken out of build.sh | passes | differs from P00control's log in 2 lines: `sha256 build.sh`, `sha256 twin/tests.txt` |
| V15_tests_dtag | version 15 part 2's P5: a test's D tag changed (D3's l.27667 tagged D2) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `line 25's key is D2:27667:dict, not the pinned D3:27667:dict` |
| V15_tests_order | version 15 part 2's P7: two lines swapped (l.25457 and l.25544) | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `line 3's key is D1:25544:dict, not the pinned D1:25457:dict` |
| V15_tests_dictation (LIMIT) | version 15 part 2's P6: a dictation edited (l.25223's TRUE made FALSE): prose, which nothing checks (the tests LIMIT line) | passes | differs from P00control's log in 1 line: `sha256 twin/tests.txt` |
| V15_tests_colocated (LIMIT) | brief §1 (h)'s co-located pin: a test deleted (l.25288's) together with its header's counts and build.sh's pinned counts and key sequence (the tests LIMIT line) | passes | differs from P00control's log in 4 lines: `sha256 build.sh`, `sha256 twin/tests.txt`, `ok twin/tests.txt:`, `ok twin/tests.txt's` |
| V15_chosensub_true | brief §1 (i): the subset premise ChosenSub made True, so Proofs.v's monotonicity theorems (§Mono) would claim the LegalChosen-to-LegalAll carry with no premise | Proofs.v's compile, at `doutD_mono` (l.4767) | `File "./Proofs.v", line 4767, characters 42-48: / Error: Illegal application (Non-functional construction):  /...` |
| V15_chosensub_true_L2 | brief §1 (i): the subset premise ChosenSub made True, so Proofs.v's monotonicity theorems (§Mono) would claim the LegalChosen-to-LegalAll carry with no premise; layer: with `Proofs.doutD_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.obs_closed_mono_sub`, `Proofs.calls_covered_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `ct_chosen_sub` (l.7772) | `File "./Sentinels.v", line 7772, characters 7-55: / Error: No product even after head-reduction.` |
| V15_chosensub_true_L3 | brief §1 (i): the subset premise ChosenSub made True, so Proofs.v's monotonicity theorems (§Mono) would claim the LegalChosen-to-LegalAll carry with no premise; layer: with `Proofs.doutD_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.obs_closed_mono_sub`, `Proofs.calls_covered_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.ct_chosen_sub` out of the way | Check.v (the equation), at `ChosenSub_eq` (l.14819) | `File "./Check.v", line 14819, characters 14-21: / Error: / In environment / R : AI0c.Resumable` |
| V15_halt_vacuous | brief §2 (review 14, R14K-4 (c)): VACUOUS HALT COVERAGE: OutHolds' BEnd/DHalt case made True (written `True \/ <the case>`, so the Section's variables it names stay named and no signature changes), an end branch covering every halt of a call; its semantic sentinel is Sentinels.v §N (d)'s hv_vacuous (version 15, part 2) | Proofs.v's compile, at `lmain` (l.4287) | `File "./Proofs.v", line 4287, characters 80-84: / Error: / In environment / E : Engine` |
| V15_halt_vacuous_L2 | brief §2 (review 14, R14K-4 (c)): VACUOUS HALT COVERAGE: OutHolds' BEnd/DHalt case made True (written `True \/ <the case>`, so the Section's variables it names stay named and no signature changes), an end branch covering every halt of a call; its semantic sentinel is Sentinels.v §N (d)'s hv_vacuous (version 15, part 2); layer: with `Proofs.lmain` out of the way | Proofs.v's compile, at `pass_meaning` (l.4509) | `File "./Proofs.v", line 4509, characters 56-74: / Error: / In environment / E : Engine` |
| V15_halt_vacuous_L3 | brief §2 (review 14, R14K-4 (c)): VACUOUS HALT COVERAGE: OutHolds' BEnd/DHalt case made True (written `True \/ <the case>`, so the Section's variables it names stay named and no signature changes), an end branch covering every halt of a call; its semantic sentinel is Sentinels.v §N (d)'s hv_vacuous (version 15, part 2); layer: with `Proofs.lmain`, `Proofs.pass_meaning` out of the way | Sentinels.v's compile, at `hv_vacuous` (l.8053) | `File "./Sentinels.v", line 8053, characters 21-26: / Error: Expects a disjunctive pattern with 2 branches.` |
| V15_halt_vacuous_L4 | brief §2 (review 14, R14K-4 (c)): VACUOUS HALT COVERAGE: OutHolds' BEnd/DHalt case made True (written `True \/ <the case>`, so the Section's variables it names stay named and no signature changes), an end branch covering every halt of a call; its semantic sentinel is Sentinels.v §N (d)'s hv_vacuous (version 15, part 2); layer: with `Proofs.lmain`, `Proofs.pass_meaning`, `Sentinels.hv_vacuous` out of the way | Check.v (the binding), at `Proofs_lmain` (l.8272) | `File "./Check.v", line 8272, characters 5-23: / Error: / The term "Proofs.lmain" has type / "forall (O : AI0c....` |
| V15_jumpret | review 14 closure's jumpret: pdfTeX_L's jump also requires dret R c <> None (a call that is also a return), which no CToys call satisfies; version 15's semantic sentinel is Sentinels.v §H (d)'s rg2_meaning, whose jumps are written out since part 2 (R14C-1) | Proofs.v's compile, at `lreach_lpath` (l.3868) | `File "./Proofs.v", line 3868, characters 61-63: / Error: / In environment / L : Layout` |
| V15_jumpret_L2 | review 14 closure's jumpret: pdfTeX_L's jump also requires dret R c <> None (a call that is also a return), which no CToys call satisfies; version 15's semantic sentinel is Sentinels.v §H (d)'s rg2_meaning, whose jumps are written out since part 2 (R14C-1); layer: with `Proofs.lreach_lpath`, `Proofs.jump_lreach`, `Proofs.nocall_lreach`, `Proofs.inv_lreach`, `Proofs.lstep_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Sentinels.v's compile, at `ct_cr_lreach` (l.5362) | `File "./Sentinels.v", line 5362, characters 34-36: / Error: / In environment / own : io -> option bool` |
| V15_jumpret_L3 | review 14 closure's jumpret: pdfTeX_L's jump also requires dret R c <> None (a call that is also a return), which no CToys call satisfies; version 15's semantic sentinel is Sentinels.v §H (d)'s rg2_meaning, whose jumps are written out since part 2 (R14C-1); layer: with `Proofs.lreach_lpath`, `Proofs.jump_lreach`, `Proofs.nocall_lreach`, `Proofs.inv_lreach`, `Proofs.lstep_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.ct_cr_lreach` out of the way | Sentinels.v's compile, at `rg2_meaning` (l.6799) | `File "./Sentinels.v", line 6799, characters 65-72: / Error: / In environment / lg : Legality` |
| V15_jumpret_L4 | review 14 closure's jumpret: pdfTeX_L's jump also requires dret R c <> None (a call that is also a return), which no CToys call satisfies; version 15's semantic sentinel is Sentinels.v §H (d)'s rg2_meaning, whose jumps are written out since part 2 (R14C-1); layer: with `Proofs.lreach_lpath`, `Proofs.jump_lreach`, `Proofs.nocall_lreach`, `Proofs.inv_lreach`, `Proofs.lstep_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.ct_cr_lreach`, `Sentinels.rg2_meaning` out of the way | Check.v (the equation), at `LStep_eq` (l.7521) | `File "./Check.v", line 7521, characters 24-31: / Error: / In environment / L : AI0c.Layout` |
| V15_cout_doutD | brief §2 (review 14, R14K-4 (b)): a dout LACKING pdfTeX's own outcome: COut := doutD (pdfTeX's own outcome OwnOut no longer an outcome of the call), whose semantic sentinel is Sentinels.v §N (c)'s oo_split (version 15, part 2) | Proofs.v's compile, at `nocall_cout` (l.3934) | `File "./Proofs.v", line 3934, characters 16-31: / Error: Expects a disjunctive pattern with 1 branch or a conj...` |
| V15_cout_doutD_L2 | brief §2 (review 14, R14K-4 (b)): a dout LACKING pdfTeX's own outcome: COut := doutD (pdfTeX's own outcome OwnOut no longer an outcome of the call), whose semantic sentinel is Sentinels.v §N (c)'s oo_split (version 15, part 2); layer: with `Proofs.nocall_cout`, `Proofs.graded_out_lprotocol`, `Proofs.cout_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Split.v's compile, at `body0_twinD14` (l.627) | `File "./Split.v", line 627, characters 25-30: / Error: Not an inductive goal with 2 constructors.` |
| V15_cout_doutD_L3 | brief §2 (review 14, R14K-4 (b)): a dout LACKING pdfTeX's own outcome: COut := doutD (pdfTeX's own outcome OwnOut no longer an outcome of the call), whose semantic sentinel is Sentinels.v §N (c)'s oo_split (version 15, part 2); layer: with `Proofs.nocall_cout`, `Proofs.graded_out_lprotocol`, `Proofs.cout_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Split.body0_twinD14`, `Split.split_decision14` out of the way | Sentinels.v's compile, at `ct_twin_pos` (l.5423) | `File "./Sentinels.v", line 5423, characters 13-31: / Error: Expects a disjunctive pattern with 1 branch or a c...` |
| V15_cout_doutD_L4 | brief §2 (review 14, R14K-4 (b)): a dout LACKING pdfTeX's own outcome: COut := doutD (pdfTeX's own outcome OwnOut no longer an outcome of the call), whose semantic sentinel is Sentinels.v §N (c)'s oo_split (version 15, part 2); layer: with `Proofs.nocall_cout`, `Proofs.graded_out_lprotocol`, `Proofs.cout_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Split.body0_twinD14`, `Split.split_decision14`, `Sentinels.ct_twin_pos`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.hl_cout_ret`, `Sentinels.cm_split`, `Sentinels.split_twin_bit14`, `Sentinels.k14_split`, `Sentinels.rc14_no_kill`, `Sentinels.kc_cout` out of the way | Sentinels.v's compile, at `oo_split` (l.7754) | `File "./Sentinels.v", line 7754, characters 4-8: / Error: Not an inductive goal with 2 constructors.` |
| V15_cout_doutD_L5 | brief §2 (review 14, R14K-4 (b)): a dout LACKING pdfTeX's own outcome: COut := doutD (pdfTeX's own outcome OwnOut no longer an outcome of the call), whose semantic sentinel is Sentinels.v §N (c)'s oo_split (version 15, part 2); layer: with `Proofs.nocall_cout`, `Proofs.graded_out_lprotocol`, `Proofs.cout_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Split.body0_twinD14`, `Split.split_decision14`, `Sentinels.ct_twin_pos`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.hl_cout_ret`, `Sentinels.cm_split`, `Sentinels.split_twin_bit14`, `Sentinels.k14_split`, `Sentinels.rc14_no_kill`, `Sentinels.kc_cout`, `Sentinels.oo_split` out of the way | Check.v (the equation), at `COut_eq` (l.11556) | `File "./Check.v", line 11556, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| V14_doutD_nokeeps_L5 | brief §2, §4: doutD without its kept items, its shape kept: a dout return need not keep the input stack, \catcode, \endlinechar, hist_ok and the dispatch, lev and pb shapes (KeepsCall made True); layer: with `Proofs.catCall_conflict_unsat`, `Proofs.endlineCall_conflict_unsat`, `Split.split_doutD`, `Sentinels.ct_doutD_ret`, `Sentinels.kc_no_doutD` out of the way | Check.v (the equation), at `doutD_eq` (l.11536) | `File "./Check.v", line 11536, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| V14_lstep13_L5 | brief §2, §4 (R13P-1): jumps only from RETURNS (version 13's LStep, over version 14's dout): from a decision return to another return of its call that keeps what Keeps keeps (twinD13 written out, since it is defined below LStep); layer: with `Proofs.lreach_lpath`, `Proofs.jump_lreach`, `Proofs.nocall_lreach`, `Proofs.inv_lreach`, `Sentinels.ct_cr_lreach`, `Sentinels.sa_r1_lhalts`, `Proofs.lstep_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.rg2_meaning` out of the way | Check.v (the equation), at `LStep_eq` (l.7521) | `File "./Check.v", line 7521, characters 24-31: / Error: / In environment / L : AI0c.Layout` |
| V14_legal_any_L4 | brief §2, §4: legality widened to any relation: doutD's dout conjunct (an outcome of the call's span under a decision legal by lg) made True, so any return of the call's kind that keeps the kept items, and any halt, is an outcome; layer: with `Split.split_doutD`, `Split.body0_twinD14`, `Sentinels.ct_doutD`, `Sentinels.ct_doutD_halt`, `Sentinels.split_twin_bit14`, `Sentinels.k14_split`, `Proofs.doutD_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.obs_closed_mono_sub`, `Proofs.calls_covered_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Sentinels.kc_no_doutD` out of the way | Check.v (the equation), at `doutD_eq` (l.11536) | `File "./Check.v", line 11536, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| V14_callscov_true_L6 | brief §2, §4 (R13P-1): CallsCovered dropped, its shape kept: the case the fold selects at a call need cover no doutD outcome (its conclusion `exists br, ...` made `... \/ True`, which keeps every section variable CallsCovered uses: a bare True would drop O from its parameters); layer: with `Proofs.call_case`, `Proofs.pass_meaning`, `Split.k0_not_covered14`, `Sentinels.hl_weak`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_calls`, `Sentinels.krg2_calls`, `Sentinels.sa_weak`, `Sentinels.krc14_calls`, `Sentinels.hv_vacuous` out of the way | Check.v (the binding), at `Proofs_lmain` (l.8272) | `File "./Check.v", line 8272, characters 5-23: / Error: / The term "Proofs.lmain" has type / "forall (E : AI0c....` |
| V13_class12_L4 | version 13's V13_class12 on version 14's text: the kernel class back to version 12's (one exact or rc-bit end per pass): SoundRes's EndsAlt case AND its Branches case made False (version 14's Branches can state alternative ends too, so EndsAlt alone no longer narrows the class); layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.krc_obligations`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.krc14_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the equation), at `SoundRes_eq` (l.2509) | `File "./Check.v", line 2509, characters 20-27: / Error: / In environment / O : AI0c.Observation` |
| V12_class11_L5 | version 13's V12_class11 on version 14's text: version 11's kernel class, every pass's triple exact: SoundRes's EndsRc, EndsAlt AND Branches cases made False, so a kernel ends a pass only with Ends; layer: with `Proofs.main`, `Proofs.main_trace_at`, `Proofs.kpass_exact_gen`, `Proofs.treatment_outside_if_split`, `Proofs.treatment_outside_if_page_split`, `Proofs.sound_one_alt`, `Proofs.sound_one_branch`, `Proofs.lmain13`, `Proofs.dec_fold_state13`, `Proofs.pass_meaning13`, `Proofs.first_lpass_exact13`, `Proofs.call_case`, `Proofs.lmain`, `Proofs.dec_fold_state`, `Proofs.pass_meaning`, `Sentinels.klo_obligations`, `Sentinels.krc_obligations`, `Sentinels.nb_outside_gen`, `Sentinels.stuck_outside_gen`, `Sentinels.krg_obligations`, `Sentinels.krg2_obligations`, `Sentinels.krc14_obligations`, `Sentinels.khv_obligations` out of the way | Check.v (the equation), at `SoundRes_eq` (l.2509) | `File "./Check.v", line 2509, characters 20-27: / Error: / In environment / O : AI0c.Observation` |
| V15_split_reach | brief §2 (review 14, R14K-4 (a)): DecisionSplit's (and DecisionSplitV's) LReach made Reach, so a split's call must be reached by pdfTeX's own steps (no earlier alternative decision in the same pass); NO semantic sentinel is expected: every split sentinel's call is reached by pdfTeX's own steps, and one reached only after an earlier alternative needs two calls in one pass, which the call family has not (NOTE.md §6) | Proofs.v's compile, at `split_runs` (l.4495) | `File "./Proofs.v", line 4495, characters 77-79: / Error: / In environment / E : Engine` |
| V15_split_reach_L2 | brief §2 (review 14, R14K-4 (a)): DecisionSplit's (and DecisionSplitV's) LReach made Reach, so a split's call must be reached by pdfTeX's own steps (no earlier alternative decision in the same pass); NO semantic sentinel is expected: every split sentinel's call is reached by pdfTeX's own steps, and one reached only after an earlier alternative needs two calls in one pass, which the call family has not (NOTE.md §6); layer: with `Proofs.split_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Split.v's compile, at `split_decision14` (l.664) | `File "./Split.v", line 664, characters 38-40: / Error: / In environment / lg : Legality` |
| V15_split_reach_L3 | brief §2 (review 14, R14K-4 (a)): DecisionSplit's (and DecisionSplitV's) LReach made Reach, so a split's call must be reached by pdfTeX's own steps (no earlier alternative decision in the same pass); NO semantic sentinel is expected: every split sentinel's call is reached by pdfTeX's own steps, and one reached only after an earlier alternative needs two calls in one pass, which the call family has not (NOTE.md §6); layer: with `Proofs.split_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Split.split_decision14` out of the way | Sentinels.v's compile, at `hl_split_b` (l.5734) | `File "./Sentinels.v", line 5734, characters 38-40: / Error: / In environment / lg : Legality` |
| V15_split_reach_L4 | brief §2 (review 14, R14K-4 (a)): DecisionSplit's (and DecisionSplitV's) LReach made Reach, so a split's call must be reached by pdfTeX's own steps (no earlier alternative decision in the same pass); NO semantic sentinel is expected: every split sentinel's call is reached by pdfTeX's own steps, and one reached only after an earlier alternative needs two calls in one pass, which the call family has not (NOTE.md §6); layer: with `Proofs.split_runs`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono`, `Split.split_decision14`, `Sentinels.hl_split_b`, `Sentinels.hl_split_a`, `Sentinels.cm_split`, `Sentinels.cm_no_split_v`, `Sentinels.k14_split`, `Sentinels.oo_split` out of the way | Check.v (the equation), at `DecisionSplit_eq` (l.7703) | `File "./Check.v", line 7703, characters 27-34: / Error: / In environment / E : AI0c.Engine` |
| V15_web_repinned_tests | version 13's V12_web_repinned (version 12, §3 LIMIT) on version 14's build: a pdftex.web copy with one layout assignment deleted (make_string's str_start[str_ptr]:=pool_ptr, l.1335), its sha256 pinned in twin/pdftex.web.sha256, and G.txt AND (version 14, part 3) twin/errs.txt regenerated from it, the build pointed at it (ENVV PDFTEX_WEB): what pins pdftex.web is the committed sha256, which a reviewer must check against the real file | stage 0 (twin/tests.txt's header, count, form and keys, every copy; version 15) | `its first line is not the pinned header` |
| V14_legal_any_v14 | brief §2, §4: legality widened to any relation: doutD's dout conjunct (an outcome of the call's span under a decision legal by lg) made True, so any return of the call's kind that keeps the kept items, and any halt, is an outcome; layer: with `Proofs.doutD_mono`, `Proofs.pass_meaning_mono_runs`, `Proofs.obs_closed_mono_sub`, `Proofs.calls_covered_mono`, `Proofs.ltwins_halt_mono`, `Proofs.adm_mono`, `Proofs.decision_split_mono`, `Proofs.decision_split_v_mono` out of the way | Split.v's compile, at `split_doutD` (l.615) | `File "./Split.v", line 615, characters 39-41: / Error: / In environment / lg : Legality` |
| V14_lt1_v14 | review 13's closure plant lt1 on version 14's text: LTwinsHalt on the first pass only; layer: with `Proofs.ltwins_halt_mono` out of the way | Toy.v's compile, at `toy_twins_halt` (l.511) | `File "./Toy.v", line 511, characters 20-21: / Error: Unexpected name (no introduction patterns were expected i...` |
| V14_lt2_v14 | review 13's closure plant lt2 on version 14's text (R13C-1; brief §4): LTwinsHalt over the configurations pdfTeX's OWN run reaches, so a Stuck configuration reached by a jump escapes it (R7C-1's hole under pdfTeX_L); arity and intros kept; layer: with `Proofs.ltwins_halt_mono` out of the way | Sentinels.v's compile, at `twins_halt_fails_gen` (l.6090) | `File "./Sentinels.v", line 6090, characters 13-21: / Error: / In environment / E : Engine` |

**The reproducers under version 15** [M: `~/.cache/lp-ai0c/v15/p3/repro/`]: `tex/runall15.zsh` re-ran 90 .tex runs
(`tex/results15.txt`): part 1's 46, every review 14 .tex file, part 3's two simulations (ovneg_d.tex, fn0_dsplit.tex) and the
protocol by hand; `cases15.md` gives, for each case under each legality, the deciding decision or the reason there is
none. Version 14's Coq reproducers, compiled as they are against `f021708e` (`v14set/asis15.txt`): `24 of 122 compile (against version 15's candidate f021708e)`, each file's
status and first error byte for byte version 14's; its ports (`v14set/chk15_ports.txt`):
- `HaltSpan14: 4 theorems, 4 blocks (0 closed); 27 assumption names: all among Coq's 59 Primitive declarations`
- `CatConflict14: 4 theorems, 4 blocks (0 closed); 2 assumption names: all among Coq's 59 Primitive declarations`
- `Kill6914: 7 theorems, 7 blocks (0 closed); 27 assumption names: all among Coq's 59 Primitive declarations`
Review 14's Coq reproducers (HS14.v, RcPort14.v, both PA.v) compile as they are, assumptions all Primitive, and every
carrier line is in `carriers15.txt` (197 lines).

**Review 15's design checks, re-run** [M: `~/.cache/lp-ai0c/v15/coq/dcheck/tex/results.txt`, by `runall.zsh`, local
pdftex]: 15 runs of the checkers' own files, among them:
- `stale2.tex (pdftex, halt): rc=0 pdf=yes first_error=none [out1: outputpenalty=10000 ht255=80.0ptht100=20.0pt] [out2: outputpenalty=10000 ht255=100.0ptht100=0.0pt] [out3: outputpenalty=-1073741824 ht255=100.0ptht100=0.0pt]`
- `fz_own.tex (pdftex, halt): rc=0 pdf=yes first_error=none [prevgraf=1, pdffontname=57]`
- `fz_sim.tex (pdftex, halt): rc=1 pdf=no first_error=! renumbered. [prevgraf=1, pdffontname=55]`
- `f1_own.tex (pdftex, halt): rc=1 pdf=no first_error=! Infinite glue shrinkage found in a paragraph.`
- `f1_p2.tex (pdftex, halt): rc=1 pdf=no first_error=! Missing character: There is no ^^c8 ("C8) in font cmr10.`
- `f2_own.tex (pdftex, halt): rc=0 pdf=yes first_error=none [prevgraf=3]`
- `f2_tol.tex (pdftex, halt): rc=1 pdf=no first_error=! pdfTeX error (font expansion): using fonts with different step of expansion i`
- `f4_sum.tex (pdftex, halt): rc=0 pdf=no first_error=none [lines=2700 natural=32400pt ht0=32392.30554pt] [lines=2800 natural=33600pt ht2=-31943.69446pt]`

**Print Assumptions.** This part adds no theorem; the build's audit covers every constant of the eight libraries,
version 15's §Mono theorems and §H (c) ported and §N included: `audit: 3438 constants in the 8 libraries and Check.v's 1488 names, 4926 blocks, 1369 closed; 27 assumptions used, all among the 59 Primitive declarations` [M: the worktree log].

**Version 14's runs, for comparison** (version 14's line numbers, as version 14's NOTE gave them).
**Version 14** (brief §5: §7 regenerated from output files). This block is made from output files only:
this commit's three builds by `~/.cache/lp-ai0c/v14/p4/note14.py` and `p4/mk7.py`; part 3's plant candidate's
builds, the checks' lines and the plant evidence by part 3's `p3/note7.py` (run on the plant candidate
`12b90500` for its builds, on this commit's worktree log for the checks, and on the plant summary and
the tables made from it). The blocks after it are version 13's runs, kept for comparison, with version
13's line numbers, but "What `build.sh` checks", which is this commit's.

**Where this commit ran.** On the candidate `e4643f91` (tree `b0c750a8`, not on any branch; this commit's
tree but for NOTE.md, which the build does not read), Coq 8.18.0 from the opam switch `l0-testing`,
one build after another; logs under `~/.cache/lp-ai0c/v14/` (made by `p4/build3.sh`, part 3's
`p3/build3.sh` but for its header):
- the worktree, where git sees `f4f50725` and `15c59737`: `build-worktree-e4643f91.out`, `ALL OK`, rc=0, 6:48.69 wall, 383.95 s user;
- a fresh `git archive` of `e4643f91`'s `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-e4643f91/`): `build-fresh-archive-e4643f91.out`, `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here`, rc=0, 6:19.29 wall, 364.07 s user;
- a `git clone --shared` checkout of `e4643f91`, sparse to those two directories (`clone-e4643f91/`): `build-clone-shared-e4643f91.out`, `ALL OK`, rc=0, 5:03.16 wall, 291.20 s user.

Against part 3's worktree log (`build-worktree-12b90500.out`) this commit's differs in 4 lines: the sha256 line of AI0c.v, the sha256 line of Check.v, Check.v's sha256 on its `Check.v:` line, the time line
[M: `diff` of the two logs]: the two files whose comments changed, and the time; every count is the same.

**Where part 3's plant candidate ran** (the plants' tree, whose `.v` files' lines are this commit's). On the plant candidate `12b90500` (not on any branch; part 3's commit `dc21b6ad`'s
tree but for NOTE.md, which the build does not read), Coq 8.18.0 from the opam switch `l0-testing`,
one build after another, the plants running beside them (the machine was loaded); logs under
`~/.cache/lp-ai0c/v14/` (made by `p3/build3.sh`):
- `build-worktree-12b90500.out`, in the worktree, where git sees `f4f50725` and `15c59737`: `ALL OK`, rc=0, 13:23.35 wall, 534.50 s user;
- `build-fresh-archive-12b90500.out`, from a fresh `git archive` of `12b90500`'s `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-12b90500/`): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here`, rc=0, 12:40.30 wall, 536.67 s user;
- `build-clone-shared-12b90500.out`, from a `git clone --shared` checkout of `12b90500` (`clone-12b90500/`): `ALL OK`, rc=0, 12:00.47 wall, 542.68 s user;

**What the worktree log says of brief §3's checks** [M: `build-worktree-e4643f91.out`]:
- `options: no Global command; the 3 option commands on the blanked text are exactly options.allow's (Set Nonrecursive Elimination Schemes. in AI0c.v; Set Nonrecursive Elimination Schemes. in Holes.v; Set Nonrecursive Elimination Schemes. in Split.v)`
- `Check.v: the pin graph (a pin's statement naming another pin): 550 pins, 1698 edges, no cycle; 11 aliases (a right side that is one name applied to the fun's own variables only), each to a constructor or an inductive (constructor Holes_T_eq AI0c.AI0c.LvTerminal, inductive Sentinels_Iloose_eq True, inductive Sentinels_cm_halt_eq False, constructor Sentinels_cm_pout_eq None, inductive Sentinels_cm_ret_eq True, constructor Sentinels_hl_pout_eq None, inductive Sentinels_rg_halt_eq False, inductive Sentinels_rg_ret_eq True, inductive Sentinels_sa_halt_eq False, constructor Sentinels_sa_pout_eq None, inductive Sentinels_sa_ret_eq True)`
- `ok twin/errs.txt's roots, stop and input-side sets are twin/G.roots'; 28 layout and 8 input-side routines listed as calling an error routine`
- `ok twin/errs.txt is precision_check.py's output`
- `ok errors: 28 layout routines and 8 input-side routines call error, pdf_error, succumb, overflow, fatal_error, confusion, char_warning`
- `gscan: LIMIT (NOTE §7): the scan and twin/errs.txt read pdftex.web alone, not web2c's change files tied into the built pdfTeX (three tex.ch names taken by hand; the change files' error sites in the spans' closures listed by hand in twin/errs_ch.txt, which nothing checks), nor the C library its routines call (pdf_char_used, vf_packet_length and the like: C-side state G does not list)`
- `audit: 3280 constants in the 8 libraries and Check.v's 1409 names, 4689 blocks, 1360 closed; 27 assumptions used, all among the 59 Primitive declarations`

**Version 14's planted violations** [M: `~/.cache/lp-ai0c/v14/plants/summary.txt`, made by
`plants/plant.sh` with version 13's rows (rows10.zsh .. rows13.zsh) and version 14's (rows14.zsh)]. Its last line:

```
REV=12b90500 tree=70633a2649b156957265b54afad2f2e9c0bc5f53 rows=457 as-wanted=457 WRONG=0: refused=411, controls ALL OK=2, SHA rows ALL OK=10, LIMIT rows ALL OK EXCEPT provenance=15, BARE rows=46 of which ALL OK=18
```

By class (planttable14.py's count line): 457 rows: refused 383, refused BARE 28, control 2, env D=0 2, SHA 10, LIMIT 15, BARE ALL OK 17.

**The discrimination table** (brief §4) [M: made from the summary by `plants/disctable14.py`,
the weakenings listed in `plants/disc14.txt`]:

| what is weakened | the plant | each layer's row: where it is refused |
|---|---|---|
| §1 (review 13, R13K-1): the kernel class | back to one-segment ends (version 13's): SoundRes's Branches case False | V14_class13: Proofs.v `main` (l.683); V14_class13_L2: Sentinels.v `stuck_outside_gen` (l.6042); V14_class13_L3: Sentinels.v `krg_obligations` (l.6360); V14_class13_L4: Sentinels.v `krg2_obligations` (l.6545); V14_class13_L5: Check.v `SoundRes_eq` (l.2505) |
| §2 (R13P-1): SegEnd | DecCall out (the fold no longer forced at a decision call) | V14_deccall_out: Proofs.v `segend_atb` (l.401); V14_deccall_out_L2: Holes.v `emph_execution_hole` (l.307); V14_deccall_out_L3: Toy.v `toy_obligations` (l.365); V14_deccall_out_L4: Sentinels.v `k2_obligations` (l.569); V14_deccall_out_L5: Sentinels.v `hl_cross_not_sound` (l.5639); V14_deccall_out_L6: Check.v `SegEnd_eq` (l.2429) |
| §2 (R13P-1): CallsCovered | dropped (the case selected at a call need cover no doutD outcome) | V14_callscov_true: Proofs.v `call_case` (l.4251); V14_callscov_true_L2: Split.v `k0_not_covered14` (l.715); V14_callscov_true_L3: Sentinels.v `hl_weak` (l.5856); V14_callscov_true_L4: Sentinels.v `nb_outside_gen` (l.5952); V14_callscov_true_L5: Check.v `Proofs_lmain` (l.8268) |
| §2 (R13P-1): DHalt | dropped from LPass and DecisionSplit (version 13's semantics of a halting span); then from LPass alone, from DecisionSplit alone | V14_dhalt_drop: Proofs.v `lpass_exact` (l.4314); V14_dhalt_drop_L2: Split.v `split_decision14` (l.650); V14_dhalt_drop_L3: Sentinels.v `ct_lpass` (l.5386); V14_dhalt_drop_L4: Sentinels.v `hl_split_b` (l.5696); V14_dhalt_drop_L5: Check.v `LPass_eq` (l.7638); V14_dhalt_lpass: Proofs.v `lpass_exact` (l.4314); V14_dhalt_lpass_L2: Sentinels.v `hl_split_b` (l.5696); V14_dhalt_lpass_L3: Check.v `LPass_eq` (l.7638); V14_dhalt_split: Proofs.v `graded_out_lprotocol` (l.4472); V14_dhalt_split_L2: Split.v `split_decision14` (l.658); V14_dhalt_split_L3: Sentinels.v `hl_split_b` (l.5713); V14_dhalt_split_L4: Check.v `GradedOut_eq` (l.11627) |
| §2 (R13P-1): pdfTeX_L's jump | only from RETURNS (version 13's LStep, over dout) | V14_lstep13: Proofs.v `lreach_lpath` (l.3861); V14_lstep13_L2: Proofs.v `jump_lreach` (l.3868); V14_lstep13_L3: Sentinels.v `ct_cr_lreach` (l.5344); V14_lstep13_L4: Check.v `LStep_eq` (l.7517) |
| §2: doutD | without its kept items (KeepsCall made True) | V14_doutD_nokeeps: Proofs.v `catCall_conflict_unsat` (l.4117); V14_doutD_nokeeps_L2: Split.v `split_doutD` (l.617); V14_doutD_nokeeps_L3: Sentinels.v `ct_doutD_ret` (l.5290); V14_doutD_nokeeps_L4: Check.v `doutD_eq` (l.11532) |
| §2: legality | widened to any relation: doutD's dout conjunct True; and (version 13's row) twinD's twin conjunct True | V14_legal_any: Split.v `split_doutD` (l.615); V14_legal_any_L2: Sentinels.v `ct_doutD` (l.5280); V14_legal_any_L3: Check.v `doutD_eq` (l.11532); V13_legal_any: Proofs.v `nocall_twinD` (l.3931); V13_legal_any_L2: Split.v `body0_twinD14` (l.627); V13_legal_any_L3: Sentinels.v `ct_twin_pos` (l.5402); V13_legal_any_L4: Check.v `twinD_eq` (l.7511) |
| §2: DecAfterBody | on decision RETURNS only (version 13's form); and made vacuous (review 13's dab) | V14_dab_ret: Proofs.v `nocall_after_body` (l.3964); V14_dab_ret_L2: Proofs.v `lpass_exact` (l.4312); V14_dab_ret_L3: Sentinels.v `khl_after` (l.5669); V14_dab_ret_L4: Sentinels.v `kk14_not_after` (l.7367); V14_dab_ret_L5: Check.v `DecAfterBody_eq` (l.7620); V14_dab: Proofs.v `nocall_after_body` (l.3964); V14_dab_L2: Proofs.v `lpass_exact` (l.4312); V14_dab_L3: Sentinels.v `khl_after` (l.5669); V14_dab_L4: Sentinels.v `kk14_not_after` (l.7367); V14_dab_L5: Check.v `DecAfterBody_eq` (l.7620) |
| §4 (R13C-1): LTwinsHalt | review 13's lt2 (over pdfTeX's own reached configurations), lt0 (Halts made True), lt1 (the first pass only) | V14_lt2: Sentinels.v `twins_halt_fails_gen` (l.6072); V14_lt2_L2: Sentinels.v `rg_pass` (l.6529); V14_lt2_L3: Check.v `LTwinsHalt_eq` (l.7629); V14_lt0: Toy.v `toy_twins_halt` (l.511); V14_lt0_L2: Sentinels.v `twins_halt_fails_gen` (l.6069); V14_lt0_L3: Check.v `LTwinsHalt_eq` (l.7629); V14_lt1: Toy.v `toy_twins_halt` (l.511); V14_lt1_L2: Sentinels.v `twins_halt_fails_gen` (l.6072); V14_lt1_L3: Check.v `LTwinsHalt_eq` (l.7629) |
| §4 (R13K-2): the KILL's strengths | conflated: DecisionSplitV's v <> v' replaced by DecisionSplit's disjunction | V14_strengths: Proofs.v `decision_split_of_v` (l.4584); V14_strengths_L2: Split.v `split_decision14` (l.670); V14_strengths_L3: Sentinels.v `hl_split_b` (l.5722); V14_strengths_L4: Sentinels.v `cm_no_split_v` (l.6204); V14_strengths_L5: Check.v `DecisionSplitV_eq` (l.7716) |
| §3 (R13T-1): the pin graph | review 13's P1 (two equations naming each other); a cycle that is no alias; an honest alias; version 13's X = (X) with version 14's checks; each later layer takes one check out (BARE) | V14_P1: `FAIL: Check.v's form`; V14_P1_L2 (BARE): `FAIL: Check.v's equation agrees_with_eq is an alias: its right side is AI0c.AI0c.agrees_with_def, a constan...`; V14_P1_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_cycle_fun: `FAIL: Check.v's form`; V14_cycle_fun_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_alias_honest: `FAIL: Check.v's equation agrees_with2_eq is an alias: its right side is AI0c.AI0c.agrees_with, a constant, ...`; V14_alias_honest_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_vacuous: `FAIL: Check.v's form`; V13_vacuous_L2 (BARE): `FAIL: Check.v's equation twinD_eq is an alias: its right side is AI0c.AI0c.twinD, a constant, applied to it...`; V14_vacuous_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| §3 (trust item 13): the option belt | Global Set, Export Set, #[global], a plain Set, a table command, a stale whitelist line, a Set with its whitelist line (LIMIT); version 12's Search Blacklist row now met by the whitelist first | V14_opt_global: `FAIL: a forbidden command (a Global command)`; V14_opt_global_L2 (BARE): `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_global_L3 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_opt_export: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_attr: Check.v `fold_eq` (l.2813); V14_opt_set: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_add: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_stale: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; V14_opt_colocated (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; P2_blacklist_nogrep: `FAIL: a forbidden command (an option command options.allow does not list, or a line of options.allow no fil...`; P2_blacklist_nogrep_L2 (BARE): `FAIL: an assumption that is not one of Coq's primitives` |
| §3 (R13T-2, R13P-2): twin/errs.txt | a line dropped (and with the comparison out, BARE; and where no pdftex.web is found, LIMIT); its roots line changed; its sha256 changed; precision_check.py and errs.txt changed together (LIMIT); errs_ch.txt changed (SHA) | V14_errs_line: `FAIL: twin/errs.txt is not precision_check.py's output`; V14_errs_line_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_line_noweb (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_roots: `FAIL: twin/errs.txt's roots, stop and input-side sets are not twin/G.roots'`; V14_errs_sha: `FAIL: twin/errs.txt's first line does not name pdftex.web's pinned sha256 and twin/G.roots`; V14_errs_colocated (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_errs_ch (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| trusted prose | dret's DPage bullet (review 13 trust's P2), dcall's, dout's DHalt sentence; version 13's prose rows on version 14's text | V14_P2_dret_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_dcall_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V14_dout_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; R10T_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; R11C_T_prose (SHA): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V12_alignment_dropped (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...` |
| §4 (review 12, R12K-3): GradedIn | its loop case the pass's own comparison (review 12's plant_own; review 13's own) | V13_graded_own: Proofs.v `graded_functional` (l.1612); V13_graded_own_L2: Sentinels.v `fw_split` (l.3220); V13_graded_own_L3: Sentinels.v `rc_twins_grade_alike` (l.3526); V13_graded_own_L4: Sentinels.v `cm_split` (l.6207); V13_graded_own_L5: Check.v `GradedIn_eq` (l.5856); V14_own: Proofs.v `graded_functional` (l.1612); V14_own_L2: Sentinels.v `fw_split` (l.3220) |
| §4 (review 12, R12K-3): RunsAs | DecisionSplit's passes and RunsAs narrowed to RLoop 0 | V13_runsas_rloop0: Proofs.v `kernel_role` (l.1437); V13_runsas_rloop0_L2: Split.v `split_confirm` (l.457); V13_runsas_rloop0_L3: Sentinels.v `b_confirm` (l.964); V13_runsas_rloop0_L4: Sentinels.v `hl_split_b` (l.5699); V13_runsas_rloop0_L5: Check.v `RunsAs_eq` (l.5839) |
| §1: the kernel class (version 13's rows) | back to version 12's (EndsAlt and Branches False); to version 11's (EndsRc too) | V13_class12: Proofs.v `main` (l.677); V13_class12_L2: Sentinels.v `krc_obligations` (l.3363); V13_class12_L3: Check.v `SoundRes_eq` (l.2505); V12_class11: Proofs.v `main` (l.672); V12_class11_L2: Sentinels.v `klo_obligations` (l.2922); V12_class11_L3: Sentinels.v `krc_obligations` (l.3311); V12_class11_L4: Check.v `SoundRes_eq` (l.2505) |
| §1: the KILL | its split conjunct made True, both strengths | V13_split_true: Proofs.v `kill_iff_decision_split` (l.4575); V13_split_true_L2: Sentinels.v `cm_no_kill_v` (l.6277); V13_split_true_L3: Check.v `ai0c_kill_stmt_eq` (l.1635) |
| §2: SegEnd (version 13's row) | DecRet made False (the fold no longer forced at a decision return; the call's stays) | V13_decret_false: Proofs.v `segend_atb` (l.401); V13_decret_false_L2: Holes.v `emph_execution_hole` (l.307); V13_decret_false_L3: Toy.v `toy_obligations` (l.365); V13_decret_false_L4: Sentinels.v `ke_not_sound` (l.4281); V13_decret_false_L5: Check.v `SegEnd_eq` (l.2429) |
| §2: DesignRequirements | dr_dec made True; dr_call made True | V13_drdec_true: Proofs.v `pass_meaning` (l.4525); V13_drdec_true_L2: Toy.v `toy_design` (l.394); V13_drdec_true_L3: Sentinels.v `khl_design` (l.5661); V13_drdec_true_L4: Check.v `AI0c_DesignRequirements_ind` (l.1851); V13_drcall_true: Toy.v `toy_design` (l.395); V13_drcall_true_L2: Sentinels.v `khl_design` (l.5662); V13_drcall_true_L3: Check.v `AI0c_DesignRequirements_ind` (l.1851) |
| §2: twinD without Keeps | Keeps made True, twinD's shape kept; the Keeps conjunct deleted | V12_keeps_true: Proofs.v `twinD_keeps` (l.3890); V12_keeps_true_L2: Proofs.v `catD_conflict_unsat` (l.4110); V12_keeps_true_L3: Proofs.v `endlineD_conflict_unsat` (l.4114); V12_keeps_true_L4: Split.v `body0_twinD14` (l.628); V12_keeps_true_L5: Check.v `twinD_eq` (l.7511); V12_keeps_dropped: Proofs.v `twinD_dec_l` (l.3884) |
| adm_inv_lower | made True (over LReached and the jump to a doutD return), every construction's bullet `exact I.` | D_IL: Proofs.v `inv_lreach` (l.4007); D_IL_L2: Proofs.v `reached_not_admissibleL` (l.4135); D_IL_L3: Sentinels.v `stuck_outside_gen` (l.6048); D_IL_L4: Check.v `AI0c_adm_inv_lower` (l.591) |
| adm_inv_upper | made True | D_IU: Proofs.v `inv_lreach` (l.4007); D_IU_L2: Proofs.v `inv_determinedL` (l.4017); D_IU_L3: Sentinels.v `kill68_not_admissible14` (l.7153); D_IU_L4: Check.v `AI0c_adm_inv_upper` (l.598) |
| adm_obs_lower | made True | D_OL: Proofs.v `eq_not_admissibleL` (l.4134); D_OL_L2: Sentinels.v `hl_kill_under_eq` (l.5810); D_OL_L3: Check.v `AI0c_adm_obs_lower` (l.628) |
| adm_obs_upper | made True | D_OU: Proofs.v `same_obs_off_dec` (l.4042); D_OU_L2: Toy.v `toy_obs_not_admissible` (l.455); D_OU_L3: Sentinels.v `hl_kill_under_eq` (l.5811); D_OU_L4: Sentinels.v `kill68_refuted14` (l.7131); D_OU_L5: Sentinels.v `wide_refuted14` (l.7188); D_OU_L6: Check.v `AI0c_adm_obs_upper` (l.640); R10F4_weak: Sentinels.v `kill68_refuted14` (l.7131) |
| Obligations' field set | an added field ob_twinfree (review 9's obfield) | R9F_obfield: Sentinels.v `kr_obligations` (l.1146); R9F_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2095); R10C_F_obfield: Sentinels.v `kr_obligations` (l.1146); R10C_V10_obfield_L1: Sentinels.v `kr_obligations` (l.1147); R10C_V10_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2095) |
| ObsAdmissible's field set | an added field adm_no_events (review 9's obsfield) | R9F_obsfield: Proofs.v `keepsD_admissible` (l.4088); R9F_obsfield_L2: Check.v `AI0c_ObsAdmissible_ind` (l.2125); R10C_V10_obsfield: Proofs.v `keepsD_admissible` (l.4088); R10C_F_obsfield: Proofs.v `keepsD_admissible` (l.4088) |
| dr_page | page_segments_stmt back to version 10's one conjunct | G_drpage_v10: Proofs.v `treatment_outside_if_page_split` (l.1842); G_drpage_v10_L2: Sentinels.v `page_weak_rest` (l.2493); G_drpage_v10_L3: Sentinels.v `ke_design_W` (l.4605); G_drpage_v10_L4: Check.v `page_segments_stmt_eq` (l.3143) |
| the confirming pass's Outside reason | forgotten (WNoSummary) in loop_dec's two confirming-pass calls | V13_why_confirm: Proofs.v `loop_dec_S` (l.1145); V13_why_confirm_L2: LoopTable.v `loop_table_ok` (l.380) |
| §3 (review 12, R12T-1): the eliminator pin | review 12's pob and pob2; each later layer takes one check out (BARE) | V13_pob: `FAIL: a forbidden command (a coinductive type or a cofixpoint)`; V13_pob_L2 (BARE): `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_pob_L3 (BARE): `FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (60 of 61 equal)`; V13_pob_L4 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_pob2: `FAIL: a forbidden command (a coinductive type or a cofixpoint)`; V13_pob2_L3 (BARE): `FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (60 of 61 equal)` |
| §3: the blanked-text belts | an eliminator name after a comment, a newline, a `with`; `Local (**)`; a CoInductive | V13_elim_comment: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_elim_comment_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_elim_newline: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_elim_with: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_local_comment: `FAIL: a forbidden command (a Local declaration)`; V13_local_comment_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_coinductive: `FAIL: a forbidden command (a coinductive type or a cofixpoint)` |
| §3: the vacuous pin | twinD's equation X = (X); Obligations pinned by a vacuous equation | V13_vacuous: `FAIL: Check.v's form`; V13_vacuous_L2 (BARE): `FAIL: Check.v's equation twinD_eq is an alias: its right side is AI0c.AI0c.twinD, a constant, applied to it...`; V13_vacuous_ind: `FAIL: Check.v's form`; V13_vacuous_ind_L2 (BARE): `FAIL: the eliminator bindings' inductives (60) are not the 61 inductives and records the statements reach` |
| §2/§3 (review 12, R12T-2): G.roots and the completeness check | review 12's pg and its variants | V13_pg: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_span: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_span_roots: `FAIL: twin/errs.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_hidden: `FAIL: precision_check.py (rc 1)`; V13_pg_hidden_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_groots_edit: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'` |
| review 12's closure plants | each its own (the table's rows) | R12C_G_drop_strstart: `FAIL: twin/G.txt is not gscan.py's output`; R12C_G_noctl: `FAIL: gscan.py's recall check (rc 1)`; R12C_P_graded_noerr: Proofs.v `graded_functional` (l.1613); R12C_P_keeps_nocat: Proofs.v `keeps_boundary` (l.1670); R12C_P_loop_norc: Proofs.v `kernel_loop` (l.1400); R12C_P_runsas_any: Proofs.v `kernel_role` (l.1443); R12C_P_retry_grades_rc: AI0c.v `ungraded_last` (l.3303); R12C_P_retry_grades_rc_L2: AI0c.v `alt_ungraded_last` (l.3368) |

**The plant table of version 14** (457 rows, each with its own description) is
`~/.cache/lp-ai0c/v14/plants/table14.md` (made by `plants/planttable14.py` from the summary above), and
version 14's commit `341c8617` holds it in this section of its NOTE.md; every one of its rows is ported in
version 15's plant table above, with its catcher on version 15's text.

**The reproducers under version 14** [M: `~/.cache/lp-ai0c/v14/repro/`]: every version 13 and review 13 file
compiled as it is (`rerun14.sh`, `asis14.txt`: 24 of 122 compile); the ports (`ports/`):
- `HaltSpan14: 4 theorems, 4 blocks (0 closed); 27 assumption names: all among Coq's 59 Primitive declarations`
- `CatConflict14: 4 theorems, 4 blocks (0 closed); 2 assumption names: all among Coq's 59 Primitive declarations`
- `Kill6914: 7 theorems, 7 blocks (0 closed); 27 assumption names: all among Coq's 59 Primitive declarations`
and as they are: `J9t7: 0 theorems, 0 blocks (0 closed); 0 assumption names: all among Coq's 59 Primitive declarations`; `CatConflictK13: 2 theorems, 2 blocks (0 closed); 2 assumption names: all among Coq's 59 Primitive declarations`; `Adm613: 3 theorems, 3 blocks (0 closed); 3 assumption names: all among Coq's 59 Primitive declarations`.
For every file not ported, `repro/carriers14.txt` gives what it failed at, the finding it carried
and what carries it now.

**Version 13's runs, for comparison.** **Where version 13 ran.** The build was run on version 13's candidate's tree before the commit was made:
tree `2c88f27c`, the tree of the commit object `c6d211b8` made for the run (not on any branch),
which is version 13's commit `032e05d6`'s but for NOTE.md, which the build does not read [M: `git diff --stat` of
the candidate against the worktree, empty but for NOTE.md]. Coq is 8.18.0, from the opam switch
`l0-testing`. Three full outputs, one after another (the machine was loaded by other work),
under `~/.cache/lp-ai0c/v13/` (made by `p4/build3.sh`):
- `build-worktree-c6d211b8.out`, in the worktree, where git sees `f4f50725` and `15c59737`:
  `ALL OK`, rc 0, 8 min 39 s;
- `build-fresh-archive-c6d211b8.out`, from a fresh `git archive` of `c6d211b8`'s
  `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-c6d211b8/`): `ALL OK EXCEPT
  h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git
  cannot see 15c59737 here`, rc 0, 6 min 31 s;
- `build-clone-shared-c6d211b8.out`, from a `git clone --shared` checkout of `c6d211b8`,
  sparse to those two directories (`clone-c6d211b8/`): `ALL OK`, rc 0, 6 min 26 s.

The worktree build is run again after this NOTE is written, before the commit; its log is the
commit report's.

**Against part 3's run** (`dbd5f468`, `build-worktree-dbd5f468.out`) the worktree log differs
in eight lines and the time line: the sha256 of build.sh, AI0c.v, Proofs.v, Sentinels.v, Check.v,
twin/gscan.py and twin/G.txt, whose comments (and G.txt's one header line) changed with their
line counts kept, and Check.v's sha256 on the `Check.v:` line [M: `diff`]. Stand.v's sha256 and
every count are the same. Against version 12's worktree log
(`~/.cache/lp-ai0c/v12/build-worktree-8417be88.out`) it adds the sha256 line of `twin/G.roots`,
the `ok twin/G.txt's roots` line, the `ok completeness:` line, the second gscan LIMIT line and
the `schemes:` line; the first LIMIT line names the C library too, the Types the statements
elaborate to include `AI0c_dret`, and every count line changes (below).

**The worktree run**, with the compile and mutant lines condensed and the `-where`, `ok
twin/G.txt`, `Check.v:`, `reach:`, `stdlib:`, `schemes:` and `audit:` lines in full [M:
`~/.cache/lp-ai0c/v13/p4/log_condensed.txt`, made from the log by `p4/condense.py`, version
12's]:

```
The Coq Proof Assistant, version 8.18.0
coqc -where /Users/dylanpossamai/.opam/l0-testing/lib/coq
The Coq Proof Checker, version 8.18.0
coqchk -where /Users/dylanpossamai/.opam/l0-testing/lib/coq
sha256 build.sh 8e1167920aeb5d0efb3f6586c743c55d48c46217cf67c0bd9a609bcecaaf5cce
sha256 AI0c.v 5bf2a7622a627b552103440b055c097fa48d9daa86927ec4064b2111abd646c8
sha256 Proofs.v 434105c0702ef5a132296b6a28f406f0e1fd427d43ea38138b4ee19c15847a9a
sha256 Holes.v 6278cc5e015119857c4209bfd2867cc001d2e2e026558c73846fd512b81b0017
sha256 Toy.v 33e02c5f8a817a01d2e67a90df464fc14ced99a598db43f5868df1428d17f278
sha256 Split.v 2ac36d0b128d6d96e97ff6afe0e5492d121f2e6e39d5f700ffee0140035ce834
sha256 Sentinels.v 05559055c84636807e79d6402c53e2bdb9826319f2c6a0bcdf832e6713330703
sha256 LoopTable.v b13d16f2173856c8d21552ea0291067d934710f5c989bcef08d18fe0fc6af58c
sha256 Check.v 162a4d0497cb3d9b8070afe813f2056b29e24faaf7f9a140b4e292ec10a27e39
sha256 Check.heads 0267c48067a71fafc1818c6d59b62db096a5cea19bd36e723adcf8ae94bb3825
sha256 Check.defs 6e292a588cf4257f4598a11be81f3f691a9a15beef1012e0348d8d18e4ea34f7
sha256 h2.sha256 2ceeb85163369aafd64d0c8d4dc48ad0bf524d56ba9c39734bb3fd7c650819b7
sha256 gen_loop_table.py b1ec16e7c867f2180c7f37c0ae3ea42418a2a84137327fac4ccfe6732bcd0518
sha256 oracle_excerpt.py fc87aae3dd67372b295650228582e793375843a8ea428ff186117b432006e0c5
sha256 mutants/mutants.sh 602c17505b4e3ca652b1ffcbeb965233353d23f1f0f78bbd0b2dd4876b373825
sha256 mutants/RefuteM1.v 91d1413d32a6765caa460a678522a090432c8b9b5b26e286043f781d1dae129d
sha256 mutants/RefuteM2.v cda05119f6fe807a56160a7aca30538f97fe85ecd8957d3b2875ddf8a54af9fc
sha256 mutants/RefuteM3.v 3893c8a709366e166f3611e1ab41577483bc003894ada9372b40247e9ae2a0e8
sha256 twin/gscan.py 5ad86e43bedbb4cb7f3bac6bf4bbdeac7b80841d794155dc40d13f9fbf95da20
sha256 twin/G.txt 8594bfa3c53670483ae5fc58f6436cd218e88b4179b3710e44ddcbe1ea2336da
sha256 twin/G.roots 8aa6f68fb5c90ebfaa30218db4031c9bf039bd43ea70251020a31cd253cc1e7e
sha256 twin/precision_check.py 731e7d842107ed616675668a5af678384b473a98206724fe6795a1b673ad13ff
sha256 twin/pdftex.web.sha256 08f231b687d1a6f2da5c9b6e1c091834c467ffef5f354fc3343bde4b142c0ae5
pin Syntax.v e9de774caae72b4836608b464515e169f6eb060fd608677c72b2d887d2d01d24
pin Values.v f6ad28e1b08f70d0b6d55863f47ffa057d630de802454440f2e6221f344d4b79
pin Interp.v 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1
ok h2.sha256 is f4f50725's; git diff f4f50725 -- h2/coq is empty over its 10 tracked files
ok ../../h2/coq/Syntax.v, Values.v, Interp.v  (one warning: abstract-large-number, Interp.v:698)
ok LoopTable.v is gen_loop_table.py's output; oracle_excerpt.py is 15c59737:scripts/tools/_oracle.py's code
ok twin/G.txt's roots, stop and input-side sets are twin/G.roots' (2 roots, 19 stop, 13 input)
ok twin/G.txt is gscan.py's output on pdftex.web (38537f10300d66d790a39ed3e55bda01fb5daf1155c2ed6d5925e7983a419c07); recall: 1333 lines checked (floor 1000); 1742 ":=": 1729 kept and parsed, 13 blanked {'comment': 3, 'modname': 8, 'meta': 2}; lexer disagreements 0; blanked-but-code 0; kept-but-unparsed 0; unparsed 0; unresolved module refs 0
ok precision: 926 (global, routine, line) entries on 724 lines: 926 confirmed, 0 not
ok precision: 6 eqtb site entries: 6 confirmed, 0 not
ok completeness: from G.roots (2 roots, 19 stop, 13 input), 600 procedure headers found here: 124 layout routines and 19 input-side routines reached, 0 differences from G.json's closure
gscan: LIMIT (NOTE §7): the scan reads pdftex.web alone, not web2c's change files tied into the built pdfTeX (three tex.ch names taken by hand), nor the C library its routines call (pdf_char_used, vf_packet_length and the like: C-side state G does not list)
gscan: LIMIT (NOTE §7): twin/G.roots, twin/gscan.py and twin/G.txt changed together pass (co-located pins; their sha256 lines show it)
ok AI0c.v  Proofs.v  Holes.v  Toy.v  Split.v  Sentinels.v  LoopTable.v  Check.v
grep: 11 files, no assumption, checker-weakening, hiding, local, loading, notation, hint, class or coercion command, no := in a record, class or inductive declaration but its own
coqchk: libraries re-checked; 126 axioms in their closure, all in Coq's standard library
Check.v: each of the 766 statements elaborates alone (Stand.v sha256 d6f9816b591ba3b3812734c09dd9a8d9f82b28580f9312ac99eeff2ca5dce370): 748 Props, 18 Types (AI0c_conf AI0c_store AI0c_start AI0c_step AI0c_scan AI0c_twin AI0c_k_parse AI0c_k_init_files AI0c_k_a0 AI0c_k_gamma_files AI0c_k_body_start AI0c_k_gamma AI0c_k_occurs AI0c_k_cache AI0c_k_av_gamma AI0c_k_gmean AI0c_k_segend AI0c_dret)
Check.v: sha256 162a4d0497cb3d9b8070afe813f2056b29e24faaf7f9a140b4e292ec10a27e39; Check.heads: sha256 0267c48067a71fafc1818c6d59b62db096a5cea19bd36e723adcf8ae94bb3825, 388 heads, exactly Check.v's
Check.v: 388 bindings, each head a Constant, 55 of them eliminators; 378 definitional equations; the 433 names they pin are exactly Check.defs's; 596 more AI0c names in their statements, each a Constant, Inductive or Constructor
reach: from Check.v's 333 statements but its pins, Coq's search reaches 378 AI0c definitions and fixpoints, 55 inductives and records (132 constructors, 92 of the 137 record fields, each a plain projection; no let in their types), none opaque, and stops at 113 names of h2/coq and Coq's library; the 433 definitions, inductives and records are exactly Check.defs's 433 pins (each definition its equation, each inductive and record its eliminator binding, which pins its plain-projection fields); from the 433 pins' own statements it reaches 0 AI0c objects more
reach: LIMIT (NOTE §7): an object changed TOGETHER with its pin passes this stage; Check.v's sha256 line above shows it
stdlib: the search stops at 68 of Coq's names, from 14 libraries, which load 214; sha256 74a7a92b468da67ec66273e70eaabb1dfde7afb3d60d2ec54450bbf3b46edbf6 over the sorted (path, sha256) of their 214 .vo files and the 3 .v files the primitive whitelist is read from, paths relative to coqc -where
stdlib: LIMIT (NOTE §7): nothing compares this sha256; a changed library file shows only in it
schemes: each of the 55 inductives and records the statements reach is pinned by its eliminator binding, and its <I>_ind's type is Constr.equal to the scheme Coq generates for it (15 Prop: Minimality; 40 Type: Induction)
audit: the Check library's 766 constants are exactly the bindings checkv.pl parsed
audit: 2417 constants in the 8 libraries and Check.v's 984 names, 3401 blocks, 1246 closed; 27 assumptions used, all among the 59 Primitive declarations
ok m1: AI0c.v's relational test oscillating_rel refuses it
ok m1, m2, m3: RefuteM<n>.v proves loop_rel_agrees_stmt false under it
ok j1 .. j8: the loop table refuses each at loop_table_ok
   (rows wrong: j1 186, j2 36, j3 210, j4 107, j5 186, j6 70, j7 20, j8 14, of 340)
ok: each RefuteM<n>.v fails inside its proof against the real AI0c.v (lines 11, 10, 19)
ALL OK
```

**How the other two copies differ** [M: `diff` of the logs]:
- **The fresh archive** prints the same lines except three, and its time line:
  - on the pin's provenance line, `ok h2/coq's three files are h2.sha256's; NOT CHECKED
    here: that h2.sha256 is f4f50725's h2/coq`;
  - on the excerpt's line, `ok LoopTable.v is gen_loop_table.py's output; NOT CHECKED here:
    that oracle_excerpt.py is the oracle's code`;
  - the last line, `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the
    oracle excerpt's provenance: git cannot see 15c59737 here`.

  It finds the spike's pdftex.web too, so the G check runs there as in the worktree.
- **The `git clone --shared` log** is the worktree's but for its time line.

**Version 12's counts, for comparison** [R: `~/.cache/lp-ai0c/v12/build-worktree-8417be88.out`]:
543 statements (526 Props, 17 Types), 240 bindings (47 eliminators), 303 equations, 350 pins,
501 more names; the reach search from 193 statements reached 303 definitions and 47
inductives and records (113 constructors, 88 of the 124 fields) and stopped at 110 names; the
standard library's 65 names from 13 libraries; the audit had 1844 constants, 741 Check.v names,
2585 blocks and 1056 closed; G: 4354 recall lines, 3209 precision entries and 84 eqtb site
entries, from version 12's 19 roots. No G.roots, completeness or `schemes:` line.

**Version 11's counts, for comparison** [R: `~/.cache/lp-ai0c/v11/build-worktree-a1759151.out`]:
482 statements (465 Props, 17 Types), 210 bindings (44 eliminators), 272 equations, 316 pins,
462 more names; the reach search from 166 statements reached 272 definitions and 44
inductives and records (103 constructors, 88 of the 124 fields) and stopped at 110 names; the
audit had 1615 constants, 672 Check.v names, 2287 blocks and 978 closed. No G check, no
change-file LIMIT line and no constants' comparison line.

**Version 10's counts, for comparison** [R: `~/.cache/lp-ai0c/v10/build-worktree-45d614a2.out`]:
464 statements (447 Props, 17 Types), 199 bindings (44 eliminators), 265 equations, 309 pins,
455 more names; the reach search from 155 statements reached 265 definitions and 44
inductives and records (103 constructors, 88 of the 124 fields) and stopped at 110 names; the
audit had 1546 constants, 654 Check.v names, 2200 blocks and 969 closed. No `-where`, `twin/`
or `stdlib:` line.

**Version 9's counts** [R: `~/.cache/lp-ai0c/v9/build-worktree-70f631a3.out`]: 183 statements
(168 Props, 15 Types), 142 bindings, 41 equations, 232 more names; the reach search, from
three statements and Check.defs's 41 names through Prop-valued definitions, found 42 constants
and printed 41 as a LIMIT; the audit had 1125 constants, 374 Check.v names, 1499 blocks and
597 closed.

**What `build.sh` checks**, each stage failing closed (this commit's build.sh: its line numbers are
this commit's, refreshed by origin commit; the counts quoted in the stages are version 13's
builds', version 14's and version 15's are in their blocks above; version 14's and version 15's
additions close the list):
- **Stage 0, before the numbered stages** (build.sh l.64-352).
  - **Coq's library** (l.68-83; version 11; review 10, R10T-2). `COQLIB`, `COQCORELIB`,
    `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF` are unset, and `XDG_DATA_HOME` and
    `XDG_DATA_DIRS` point at an empty directory, since coqc adds their `coq/` to its load
    path.
  - **The Coq version and library** (l.84-92). coqc and coqchk must be 8.18.0, and their
    `-where` must be the opam switch's `lib/coq`, with nothing on stderr; both are printed.
    With the unset taken out, a `COQLIB` pointing at a copy of the library is refused here
    (row R10T2_coqlib_env_BARE); with it in, the same environment leaves the log the
    control's (R10T2_coqlib_env).
  - **Every source's sha256** (l.119-136; review 8, R8C-2, R8F-4). The log opens with one
    `sha256 <file>` line for each of the 23 source files the build reads in the ai0c
    directory: build.sh, the seven libraries' `.v` files, Check.v, Check.heads, Check.defs,
    h2.sha256, the generator, the oracle excerpt, `mutants/mutants.sh`, the three
    `RefuteM*.v`, and the five files of `twin/` (`gscan.py` and `G.txt` since version 11,
    `precision_check.py` and `pdftex.web.sha256` since version 12, `G.roots` since version 13);
    since version 14, 26, with `options.allow`, `twin/errs.txt` and `twin/errs_ch.txt` [M: the
    sha256 lines of this commit's worktree log]. A missing one fails. So
    no change to a source leaves the log byte for byte the same (plant C_sha_comment).
  - **The h2 pin** (l.95-118, l.137-176; review 7, R7F-3).
    - The sha256 of `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v` are computed with
      perl's Digest::SHA. They must be byte for byte the committed `h2.sha256`, before any
      of the three is compiled, and the three hashes are printed.
    - Wherever git can see `f4f50725`, `h2.sha256` must equal the hashes of that commit's
      three blobs.
    - In the repository's own checkout of `docs/v27/spike/ai/ai0c`, the three files must be
      tracked and `git diff --quiet f4f50725 -- h2/coq` must succeed.
    - Since version 15 (review 14, R14T-1 (b)), the three files are copied into a fresh
      directory under the build's temporary directory, the copies are hashed and compiled
      there, and every `-Q ... PS` of every coqc and coqchk call (every stage, every
      generated file, and `mutants/mutants.sh`, which takes it as its argument) names that
      directory, never `h2/coq`. So no other file under `h2/coq`, untracked, ignored or
      compiled beforehand, can load as PS: `git diff f4f50725 -- h2/coq` sees tracked files
      only, and `*.vo` is ignored.
    - What a copy cannot check is named on the last line.
  - **The generator** (l.181-196). `LoopTable.v` must be exactly what `gen_loop_table.py`
    makes from `oracle_excerpt.py`. Wherever git can see 15c59737, `oracle_excerpt.py` must
    be exactly that revision's code.
  - **G** (l.197-245, l.303-338; version 12; review 11, R11F-3; G.roots and completeness since version 13). The pdftex.web read is `$PDFTEX_WEB`,
    else the spike's source tree's. Where its sha256 is `twin/pdftex.web.sha256`'s (and
    `twin/G.txt`'s first line names it), gscan.py is re-run into the temporary directory: its
    recall check must pass, `twin/G.txt` must be its output byte for byte, and
    precision_check.py must confirm every entry it prints. Elsewhere the log prints a LIMIT
    line and the last line names `twin/G.txt's provenance` (rows V12_noweb,
    V12_noweb_G_line); since version 15 (review 14, R14T-2) it names `twin/G.txt's,
    twin/errs.txt's and twin/tests.txt's provenance`, every file whose body only pdftex.web
    checks (row V15_errs_site_noweb). Every build then prints (l.245-255) `gscan: LIMIT (NOTE §7): the scan
    reads pdftex.web alone, not web2c's change files tied into the built pdfTeX (three tex.ch
    names taken by hand), nor the C library its routines call (pdf_char_used,
    vf_packet_length and the like: C-side state G does not list)` and, since version 13, that
    G.roots, gscan.py and G.txt changed together pass. pdfTeX is built from pdftex.web with 23 change files tied in, in
    the order `pdftexdir/am/pdftex.am` and `synctexdir/am/synctex.am` give (tex.ch0, tex.ch,
    the feature files, the eight synctex files, pdftex.ch, char-warning-pdftex.ch,
    tex-binpool.ch; `pdftexdir/change-files.txt` names only four) [R]; gscan.py takes
    `orig_char_info`, `orig_char_info_end` and `expand_depth_count` from tex.ch by hand (its
    EXT_MACROS, EXT_GLOBALS) [R]. The scan cannot be run on the built program's text as it
    is: on pdftex.web tied with the 23 files (`tie -m`, no errors), gscan.py's own recall
    check FAILS, 949 `:=` kept but unparsed (680 globals declared, 491 assigned) [M:
    `~/.cache/lp-ai0c/v12/p3/tied/gscan.log`]. So the LIMIT row stays. G.txt edited is refused
    at the comparison (V11_G_line, V12_G_line); the recall check refuses the cleaner
    reverted, control texts not blanked first and no roots; precision_check.py refuses a
    wrong scan shipped with its own G.txt (V12_gscan_flat_G) where the scan ADDS a wrong
    entry; one that OMITS (review 12, R12T-2) is refused since version 13, part 3 by the
    G.roots comparison and the completeness check (V13_pg, V13_pg_span, V13_pg_hidden; the
    "Since version 13" bullets below); a planted pdftex.web whose sha256 is re-pinned beside it
    is a LIMIT (V12_web_repinned).
  - **Every file compiles**, `Check.v` included (build.sh l.349-352). So Check.v's bindings are
    checked before the grep runs.
- **Stage 1: a grep belt** (build.sh l.354-468). It forbids these words in any ai0c file,
  comments included:
  - `Admitted`, `admit`, `Admit`, `Axiom`(s), `Parameter`(s), `Conjecture`(s), `Module`,
    `Unset`, `bypass_check`, `Blacklist`, `Strategy`, `Opaque` and `Transparent`;
  - `Load`, `Include`, `Declare`, `Notation`, `Infix`, `Hint`, `Class`, `Instance`,
    `Existing`, `Canonical` and `Coercion` (`Import ListNotations` stays legal);
  - any attribute (`#[`) and any `Local` declaration;
  - `Hypothesis` and `Context` in `AI0c.v`;
  - since version 10, any `Scheme` command, and any declaration in an AI0c library of a
    name ending in `_ind`, `_rect`, `_rec` or `_sind` (build.sh l.373-379): Check.v pins each
    inductive and record by the eliminator Coq generates.

  A section variable elsewhere becomes a premise when its Section closes, and Check.v's
  bindings catch that. grep's exit status is checked.
  - **Since version 11, a declaration scan** (l.388-426; review 10, R10T-1). A Record,
    Structure, Class, Inductive, CoInductive or Variant command, in any library, must hold
    exactly one `:=`, its own. A manifest field `f : T := t`, a let parameter `(x := t)`, a
    let among a constructor's binders, a `where` notation and a mutual `with` are refused.
    Comments and string literals are skipped as Coq lexes them, and the scan prints
    `file:line:command`. Review 10's mfA, mfB (in an archive and in a git-visible clone) and
    the manifest-only record are refused here (rows R10T1_mfA, _mfB, _mfB_git, _mini).
- **Stage 2: coqchk** (build.sh l.471-498), Coq's independent kernel checker, re-checks every
  library, Check.v's included.
  - Its summary is parsed by a strict grammar. It must have exactly one `* Axioms:` header
    and at least 100 axiom lines, every one fully qualified under `Coq.`, and no line but
    the summary's own.
  - It must report nothing relying on type-in-type, unsafe fixpoints or assumed positivity.
- **Stage 3: Check.v** (build.sh l.500-784; review 6, A6-2, A6-3, R6C-6; review 7, R7C-3,
  R7F-4; review 8, R8C-1, R8F-1, R8C-2; review 9, R9F-1, R9F-3, R9C-F1).
  - **Its comments** (l.550-577; version 12; review 11, R11T-1). checkv.pl strips comments as
    Coq lexes them: comments nest, and a string literal is lexed inside a comment as outside
    one, as decl.pl does, so `(* "(*" *) ... (* "*)" *)` is two comments with code between
    them. A string outside every comment is still refused, and an unclosed one fails. Against
    Coq 8.18.0's own lexer (coqc, then `Search _ inside`) on 1300 random files of definitions
    and comment blobs, the loop sees the same definitions wherever Coq accepts the file; the
    three files that differ are refused by Coq for a `0.(` token, which checkv.pl's statement
    grammar refuses too [M: `~/.cache/lp-ai0c/v12/p3/lex/RESULTS.txt`, `fuzz2.py`, `L1.v`].
    Review 11's pc1 is refused here, its culprit named (row V12_pc1).
  - **Its form is parsed** (checkv.pl, l.557-732). It must be three preamble lines that
    Import ZArith, List and Uint63 and Require the AI0c libraries without Importing them,
    then nothing but two kinds of binding:
    - `Definition <File>_<name> : <statement> := @AI0c.<File>.<name>.`, each named after
      its head. Since version 10 a head may be an eliminator `<I>_ind`, which pins the
      inductive or record `<I>`;
    - definitional equations, `Definition <..>_eq : forall <binders>,
      @AI0c.<File>.<Name> <args> = (<body>) := fun <args> => eq_refl.`, with the left side
      applied to the `fun`'s own arguments in order, or, for a body Coq prints as no `fun`,
      `Definition <..>_eq : @AI0c.<File>.<Name> = (<body>) := eq_refl.`; named `<Name>_eq`
      for AI0c.v and `<File>_<Name>_eq` otherwise, and at most one per name.

    Neither kind may appear twice. No statement may end a command or run a tactic. A
    statement may hold `:=` (a record value, a `let`, a `fix`), so it ends at the `:=` that
    `@<head>.` or an equation's `eq_refl.` follows. Every AI0c name must be written
    `AI0c.<File>.<name>` in full.
  - **The cheap lexical first line.** A standalone `_` is refused anywhere in a statement
    but in a match branch's flat pattern `| C x _ =>`, where it is a pattern wildcard or a
    parameter Coq requires as `_`. A `?` is refused where it begins an existential (`?x`,
    `?[x]`), not in `=?` or `<?`.
  - **The manifests.** The sorted heads must be byte for byte the committed `Check.heads`.
    The sorted pinned names, each equation's and each eliminator binding's, must be byte
    for byte `Check.defs`. A mismatch names the missing, extra or doubled line.
  - **Locate.** For every name, `Locate` must print exactly one line: `Constant
    AI0c.<File>.<name>` for a head, and Constant, Inductive or Constructor for a name in a
    statement. A Notation or an abbreviation standing in for a theorem fails.
  - **Each statement elaborated alone** (l.709-720, l.758-782; R8C-1, R8F-1). checkv.pl
    writes Stand.v, which holds `Definition S_<b> := <statement>.` and then `Definition <b>
    : S_<b> := @<head>.` (or the equation's `fun`) for each binding b, and stage 3 compiles
    it.
    - A statement that does not elaborate with no head in sight fails, whatever the hole:
      `_`, `?`, an untyped binder nothing in the statement determines, or an implicit
      argument it does not fix. Coq's error line is mapped back to the binding, which the
      message names.
    - Coq's sort of each statement is printed. Every one must be Prop or Type, and the Types
      are named.
    - So what stage 3 checks is that each statement elaborates alone, not that each
      binder's type is written out (Check.v l.21-35).
    - The `@` stops Coq inserting implicit arguments, and a Definition refuses unresolved
      holes. So a head with an extra premise, implicit or filled by a hint, does not compile
      either. A bare `Check (X : T)` would accept it.
  - The sha256 of Check.v, Check.heads and Stand.v are printed.
- **Stage 4a: what the statements reach** (build.sh l.816-1056; version 10, review 9, R9F-1,
  R9F-3, R9C-F1; version 9's search, from three statements through Prop-valued definitions
  only, is replaced; version 11, review 10, R10T-1, R10T-3). This stage is computed by Coq.
  - **The search.** An Ltac2 search (Reach.v) starts from the statement of every Check.v
    binding that is not a pin: the theorems', the sentinels' and the field bindings'
    (checkv.pl's `T` lines). It follows every AI0c object it meets: a constant's type and
    its body, an inductive's or record's arity and constructors, and a constructor's type,
    so a record's fields. It stops at PS and Coq's library; any other name fails. Since
    version 15 (review 14, R14T-1) PS is exactly h2.sha256's three files: stage 0 compiles
    them alone in a fresh directory that every `-Q ... PS` names, and this stage accepts a PS
    name only where its library (the longest PS library Coq's Print Libraries lists that
    prefixes it) is PS.Syntax, PS.Values or PS.Interp, and prints the PS libraries it stops in.
    Version 14 said "h2/coq (PS, pinned by h2.sha256)", but PS was all of h2/coq and any PS.*
    name passed, so review 14's PL1 (a pin routed through an unpinned `h2/coq/Ext.v` and its
    `.vo`) ended ALL OK.
  - **The body it reads** is one delta step on that constant alone: the body as Coq holds
    it, nothing reduced away. Coq's `unfold`, which version 9's search used, returns the
    body beta-iota-zeta-normal, so it drops a name in a subterm that reduction erases, and
    it fails, in a way Ltac2's `Control.plus` cannot catch, on an opaque constant [M:
    `~/.cache/lp-ai0c/v10/scratch/zeta/Z.v`, `O.v`, `O3.v`]. Row V10_opaque_reached
    measures it: against the first version 10 search it ended ALL OK, and it is now refused.
  - **What must hold.**
    - Every reached AI0c definition or fixpoint, computational or Prop-valued, the toys'
      included, has its equation in Check.v. A record's field is pinned by its record's
      eliminator binding instead, but only (since version 11) when its body, as the one
      delta step gives it, is a plain projection `fun <params> r => match r with <ctor> x1
      .. xn => xj end` (`plain_proj`, l.931-947); a field that is not needs its own equation,
      and the log names it (`reach: the field ... is not a plain projection`, l.1041).
    - Since version 11, no reached inductive's or constructor's type holds a let (`has_let`,
      l.907-921; the check, l.970, l.974). A manifest field is such a let, which conversion
      erases where nothing uses it, so the eliminator's binding would not pin its body.
    - Every reached inductive or record has its eliminator binding.
    - So a reached object without a pin fails. A pin of an object the search does not
      reach fails too. Stage 3 has already failed on a Check.defs line without its pin, and
      on a pin Check.defs lacks.
    - A second search, from the pins' own statements (the bodies and eliminator types
      Check.v writes), continues from what the first one saw. Every AI0c object it adds
      would need a pin, which would then be unreached: so the written text brings in no
      object the theorems do not reach.
    - A reached opaque constant fails, since no equation can pin it.
  - **The log** prints the counts: the statements searched from, the definitions,
    inductives, constructors and fields reached, the names of h2/coq and Coq's library where
    it stops, and that the pins are exactly Check.defs's.
  - **The LIMIT line.** What this stage cannot see is an object changed TOGETHER with its
    pin (rows L_body_with_eq, V10_L_ind_with_elim and R10C_N_limit_kcases_both): Check.v's
    sha256 line shows it.
  - **No section-variable line** (version 11; review 10, R10T-3). Ltac2 requires the search's
    match on a reference to have a `VarRef` arm; it cannot run, since `refs` collects only
    constants, inductives and constructors and the roots are constants of compiled
    libraries, and were it reached it would stop the search with an error (l.889-895,
    l.1010). Version 10's log check for it, which could not fire, is gone.
- **Stage 4b: Coq's standard library** (build.sh l.1058-1102; version 11; review 10, R10T-2).
  The 65 Coq names stage 4a stops at come from 13 libraries, which load 214 `.vo` files. One
  sha256 is printed over the sorted (path relative to `coqc -where`, sha256) of those 214 and
  of the three `.v` files the primitive whitelist is read from. Nothing compares it, which
  the LIMIT line says: a changed library file shows only in it and in the two `-where`
  lines, since the planted copy lives at another path (rows L_stdlib_changed,
  L_stdlib_whitelist).
- **Stage 4: the audit** (build.sh l.1156-1236). The eight libraries, Check.v's included, are
  Required and not Imported. For each of them:
  - Coq's search blacklist is emptied, and checked empty.
  - `Search _ inside` lists the library's constants. Every entry must have the form
    `<File>.<name>`, so an entry under a nested module fails instead of being truncated to a
    namesake (review 6, A6-4).
  - Each of these constants, and each name Check.v mentions, gets `Print Assumptions` by its
    fully qualified name.
  - Every assumption used must be, by `About`'s "Expands to", one of the names the installed
    `PrimInt63.v`, `PrimFloat.v` and `PArray.v` declare with `Primitive`.
  - **Check's constants** (l.1165-1167, l.1197-1211; version 12; review 11, R11T-1). Stage 4's
    audit compares the Check library's `Search _ inside AI0c.Check` entries with the bindings
    checkv.pl parsed (its T and P lines), both ways, and names a constant that is only one of
    them. The log line is `audit: the Check library's 766 constants are exactly the bindings
    checkv.pl parsed`. A guard checks that the comparison covered as many constants as there
    are bindings (l.1210). With checkv.pl's version 11 stripper back, pc1 is refused here
    (V12_pc1_L2), and with the comparison out, by the guard (V12_pc1_L3).
- **Since version 13** (part 3; review 12, R12T-1, R12T-2; trust inventory item 8), each also a
  plant row (below):
  - **Stage 4c, the eliminator pin made mechanical** (build.sh l.1104-1154; R12T-1). The inductives
    the eliminator bindings pin must be exactly the inductives and records stage 4a reached (so
    no inductive is pinned by an equation instead of its eliminator, and no `_ind` binding pins a
    definition). Then a file generated in the build's temporary directory runs, for each,
    `Scheme <S>_d := Induction for <I> Sort Prop.` and `Scheme <S>_m := Minimality for <I> Sort
    Prop.` (the command fails where `<I>` is not an inductive), and an Ltac2 check requires the
    type of `<I>_ind` to be `Constr.equal` to the type of the scheme Coq generates for `<I>` by
    default: Minimality where `<I>`'s sort is Prop, Induction otherwise. In this build: "each of
    the 55 inductives and records the statements reach is pinned by its eliminator binding, and
    its `<I>_ind`'s type is Constr.equal to the scheme Coq generates for it (15 Prop: Minimality;
    40 Type: Induction)" [M: the build logs]. That rule is Coq 8.18's: on a constructed file,
    each auto-generated `_ind` of a Prop record, a Prop inductive, a Type record and a Type
    inductive equals the Minimality scheme in the first two cases and the Induction scheme in
    the other two, and only that one [M: `~/.cache/lp-ai0c/v13/p3/scheme/`]. A record without
    `Set Nonrecursive Elimination Schemes` gets no `_ind` at all, and `Scheme ... Minimality`
    for a CoInductive record does not fail [M: same]; so it is the type comparison, not the
    command, that refuses review 12's pob (a CoInductive Obligations with a hand-written
    Obligations_ind of the old type).
  - **The belts on Coq's lexing** (build.sh l.383-387, l.397-448; R12T-1). A coinductive type or
    a cofixpoint is refused in every file, comments included (none is used). decl.pl writes each
    file with its comments and strings blanked, newlines kept, and the eliminator-name belt
    (with `with`, a mutual block's second name, among its keywords) and the Local belt run again
    on that text with a regex that may span lines (`belt0`): so `Definition (**) X_ind`,
    `Local (**) Definition` and a newline after the keyword are refused, which the line-based
    grep, needing `[[:space:]]+` on one line, did not see. The messages are the grep's.
  - **checkv.pl refuses a vacuous equation** (build.sh l.623-628; review 12's trust inventory,
    item 8): an equation whose right side names the pinned constant itself pins nothing (`X =
    (X)` holds of every X by `eq_refl`, and so do `X = (fun a => X a)` and the like). None of
    the 378 equations' right sides names its own constant [M: a scan of Check.v]; a fixpoint's
    body names its fix-bound variable, which Coq prints unqualified.
  - **G's roots pinned, its closure checked complete** (build.sh l.205-245, l.303-327; twin/G.roots;
    twin/gscan.py l.507-516; twin/precision_check.py l.1-24, l.238-324; R12T-2). The committed
    manifest twin/G.roots (`roots: ...`, `stop: ...`, `input side: ...`) must be G.txt's three
    header lines in every copy (G.txt is committed, so no pdftex.web is needed for it), and
    precision_check.py, reading the sets from G.roots and not from gscan.py, must find with its
    own call graph (procedure headers, bodies and module splicing by regex, its own macro
    expansion, `@{...@}` and `debug...gubed` as dead code) exactly the closure G.json lists,
    layout closure and input side, each routine's line range included. On this G: 2 roots, 19
    stop, 13 input; 600 procedure headers; 124 layout and 19 input-side routines, 0 differences
    [M: the build logs]; on version 12's 19 roots: 330 and 116 routines, 0 differences [M:
    `~/.cache/lp-ai0c/v13/p3/gwide/`]. The scan's ROOTS are now the decision spans' routines,
    `line_break` (whose span includes `post_line_break`) and `vert_break`, as brief §2 asked and
    part 2b measured in scratch; D2's choice is code inside `build_page`, read by hand (AI0c.v,
    KeepsCall's comment since version 14, l.2821-2864, which cites twin/G.txt): 143 routines, 223 globals (208
    [L], 15 [I]), 4 eqtb sites, recall check passing with 1333 lines checked, precision 926 of
    926 entries and 6 of 6 eqtb sites confirmed [M]. §7's sentence above that the precision check
    refuses "a wrong scan shipped with its own G.txt" held for wrong ADDITIONS only (review 12,
    R12T-2): a scan that omits is refused since this part by the G.roots comparison (a routine
    moved into STOP or out of ROOTS) and by the completeness check (a callee dropped any other
    way).
  - **The LIMIT lines** (build.sh l.337-338): the scan reads pdftex.web alone, not web2c's change
    files nor the C library its routines call (pdf_char_used, vf_packet_length: C-side state G
    does not list; part 2b's R12W-3 line), and twin/G.roots, twin/gscan.py and twin/G.txt changed
    together pass (co-located pins; their sha256 lines show it).
- **Stage 5: the mutation check** (`mutants/mutants.sh`, build.sh l.1238-1240).
  - Three wrong LoopRels are proved wrong, each refutation failing inside its proof against
    the real file.
  - Eight wrong `retry`s, each well-typed, are refused by the loop table at `loop_table_ok`
    with `eq_refl`'s unification error. j8 (review 6, A6-5) loses an Outside confirming
    pass's reason.
- **Version 14's additions** (part 3; review 13, R13T-1, R13T-2, R13P-2; trust item 13):
  - **The option belt** (stage 1, build.sh l.449-469): no Global command anywhere, comments
    blanked (`belt0`), and the option commands (Set, Unset, Test, Add, Remove, with or without
    Local, Global or Export) on the comment-blanked text of every library, sorted, must be byte
    for byte the committed `options.allow` (the three in use), so an added one fails and a
    whitelist line no file holds fails too.
  - **The pin graph** (stage 3, build.sh l.643-673, l.730-731, l.785-814): checkv.pl builds the
    graph "the statement of pin X names pin Y" (an equation's right side, an eliminator binding's
    statement, its own inductive left out), refuses any cycle with its members named, and prints
    its G line (pins, edges, cycles) and an A line per ALIAS (a right side that is, parentheses
    stripped, one name applied to the fun's own variables only); the shell has Coq classify each
    alias's head (`Constr.Unsafe.kind` of the elaborated name, in a file it writes) and refuses
    one that is a constant, so a definition is pinned by a text of its body, never by another
    pin's name.
  - **The error sites** (stage 0, build.sh l.230-245, l.303-327): twin/errs.txt's first line must name
    pdftex.web's pinned sha256 and twin/G.roots, and its three set lines must be G.roots' in every
    copy; where pdftex.web is found, precision_check.py, given a fourth argument, writes the list
    again and it must be twin/errs.txt byte for byte.
  - **The LIMIT lines** (build.sh l.337-348): the change-file line names twin/errs.txt and
    twin/errs_ch.txt; the co-located line names twin/errs.txt and precision_check.py too; and
    `dout: LIMIT` prints the capacities clause that `dout` trusts out (§6).
- Version 15's additions (review 14, R14P-4, R14T-1, R14T-2; review 15, R15A-2, R15A-5; brief §1 (h),
  §3):
  - **The test table** (stage 0, build.sh l.246-306, l.322-327). twin/tests.txt's first line must be
    byte for byte the header build.sh writes (pdftex.web's pinned sha256 and the counts tests_n=25,
    tests_d=20, l.261-263), and the file exactly 25 test lines of the form `D<k> l.<n> <text> |
    <dictation>`, 5 of them `own:`, no line number twice and no `|` in a dictation, the sequence of
    their keys (`D<k>:<n>:dict` or `:own`) exactly tests_keys (l.262), in every copy (tests.pl
    and its call, l.264-302); where pdftex.web with the pinned sha256 is found each text must be its line n byte
    for byte (l.303-306); elsewhere the last line names tests.txt with G.txt and errs.txt
    (l.322-327). So a test deleted, added, swapped, relabelled, moved to another line or kind, or
    the header edited, fails in every copy, and a wrong text where pdftex.web is found; what a
    test dictates is prose, which the tests LIMIT line says (l.339) [M: rows V15_tests_*, §7].
  - **PS, exactly the three pinned files** (stage 0, l.104-113, l.137-180; stage 4a, l.1008-1031):
    above, at "The h2 pin" and stage 4a.
  - **The LIMIT lines** add tests.txt's (l.339) and `dout`'s font and string numbers (l.345-348),
    seven in all with stage 4a's and stage 4b's.

**Where the plants ran.** The plants and the discrimination chains ran in part 3, on fresh
copies of its candidate `dbd5f468` (tree `5071ec61`, `b6dd479a`'s but NOTE.md); part 3's three
builds of that candidate (`build-worktree-dbd5f468.out`, `build-fresh-archive-dbd5f468.out`,
`build-clone-shared-dbd5f468.out`) ended `ALL OK`, `ALL OK EXCEPT` the two provenance items and
`ALL OK`, each rc 0 [M]. P00control's log differs from this commit's fresh-archive log
(`build-fresh-archive-c6d211b8.out`) in the eight lines that differ between the two worktree
logs (the sha256 of build.sh, AI0c.v, Proofs.v, Sentinels.v, Check.v, gscan.py and G.txt, and
Check.v's on the `Check.v:` line) and the time line, and G0_control_git's from part 3's clone
log in the time line only [M: `diff`]. Coq discards comments, so no row's outcome depends on
this part's changes [I]; Stand.v's sha256 and every count line are the same.

**Version 13's planted violations** [M: `~/.cache/lp-ai0c/v13/plants/summary.txt`, made by
`plants/plant.sh` with `rows10.zsh`, `rows11.zsh`, `rows12.zsh` and `rows13.zsh`; one `.diff`
and one `.out` per row beside it; `[at <declaration>, l.<n> of <file>]` for a Coq-stage FAIL in
the planted copy; the culprit is `culprit.pl`'s, which since this part also treats `stdlib:`,
`schemes:` and `gscan:` as stage lines]. The rows are:
- **Version 12's 287** (`~/.cache/lp-ai0c/v12/plants/`, copied, script paths moved): 199 applied
  to version 13's text as they were; 88 did not [M: the dry run,
  `~/.cache/lp-ai0c/v13/plants-dry/failed1.txt`], and are the same plants on version 13's text
  (`rows13.zsh` says per row how; scripts in `scripts/v13/` and `scripts/v13/port/`): toy_no_kill
  and pass_kill_exclusive's bindings (a legality first, typed binders, version 12's statement
  now `*12`), the bounds over twinD and LReached with every field-by-field construction
  (toy_admissible, split_admissible, r_admissible) and Proofs.v's keepsD_admissible
  (`scripts/v13/lib13.sh`), the obsfield and obfield chains (ob_twinfree reads twin at
  LegalAll), the dr_page chain and DesignRequirements' six fields, Why's last constructor
  WAlternatives, the confirming pass's reason in loop_dec, the prose rows on version 13's
  capacities clause, G.txt's just_box line (the narrowed G has no page_so_far), the decl.pl
  BARE layers (decl.pl now also blanks for belt0), version 11's kernel class (EndsRc and
  EndsAlt unsound) and the keeps rows on twinD. Where version 13's layers differ, a chain's
  rows are version 13's, from a coqc-only chain (`~/.cache/lp-ai0c/v13/plants-quick/chain_*.txt`):
  D_IU gains _L4, D_OU _L7, V12_class11 _L3 and _L4; R9F_obsfield_L3 and _L4 are retired (version
  13 builds page_admissible's and cq_admissible's ObsAdmissible through keepsD_admissible, so
  R9F_obsfield_L2 is already Check.v's ObsAdmissible_ind). One row was wrong in version 12
  without showing it, J0_broken_mutant (below).
- **Review 12's plants**: trust's pob and pob2 (V13_pob, its three BARE layers, V13_pob2 and its
  scheme layer) and pg (V13_pg); closure's eight (R12C_: G.txt's str_start line, control texts
  not blanked, GradedIn's cause, Keeps' \catcode, LoopPass's rc <> 0, RunsAs' confirming pass,
  an rc-bit end graded, with its test restated); killmeaning's plant_own (V13_graded_own).
- **Version 13's**: the §3 rows (the blanked-text belts, the coinductive belt, the vacuous pin,
  G.roots and the completeness check) and the §4 discrimination chains (below).

The first full run (`run1.log`, stopped once 48 rows had started, to lower the load, then `run2.log` and
`run2b.log`, two launchers on the rest from either end) ended with ten rows WRONG, each a plant
or an expectation, not a check: J0_broken_mutant's check (`grep "f' wit"`) also matched "f'
with", so in version 12 too its plant never had to apply, and it is ported to version 13's j1
text (`scripts/v13/J0_broken_mutant.pl`); V2_load_nested_nogrep's count is version 13's Toy (61
entries); R7_excl_sechyp's catcher is now §D's version 12 record reloc_no_kill12 (version 13's
reloc_no_kill goes through pass_excludes_kill); R8_reach_every_pass_L3 needed every every-pass
ReachesBody proof adjusted (five in version 13's Sentinels.v: `scripts/V10_rb_true_adjust.sh`);
R9_unlisted_chain_def put MemberOk on version 12's record ai0c_pass12_stmt; R9F_obfield and _L2
read `twin R c c'`, which takes a legality now (and _L2's layers are version 13's eleven
Obligations proofs); V12_gscan_flat_G_L2's stub must also print the completeness line (version
12's two-line stub is refused at it: `FAIL: precision_check.py (rc 0)`); V12_pc1_L2's and
R11T_pp1's counts are version 13's. And V12_alignment_dropped, a LIMIT row, ended as wanted but
left the log byte for byte the control's (D=0): version 13's twin has no alignment, so the plant
changed nothing; it is ported to version 13's twin prose (the log differs in AI0c.v's sha256
line). R10C_V10_obfield_L2 and R9C_R8C2_L3b_eq_only were corrected the same way before they ran.
The plant rows were re-run (`run3.log` to `run5.log`); the expectations alone re-summarized.

The last line of the summary is:

```
REV=dbd5f468 tree=5071ec61d6cf6c49a98e0e2ff0f1bfc9a421158c rows=348 as-wanted=348 WRONG=0: refused=314, controls ALL OK=2, SHA rows ALL OK=6, LIMIT rows ALL OK EXCEPT provenance=12, BARE rows=29 of which ALL OK=13
```

That is 314 rows refused at the stage meant to catch them (16 of them BARE), two controls
(`P00control`, `G0_control_git`), two rows whose environment build.sh clears and which leave the
control's log byte for byte (`R10T2_coqlib_env`, `R11C_T_env`), six SHA rows (`R10T1_mini_L3eq`
also BARE), twelve LIMIT rows (H2_both, C3_both_dropped, L_body_with_eq, V10_L_ind_with_elim,
L_stdlib_changed, L_stdlib_whitelist, R10C_N_limit_kcases_both, V12_alignment_dropped,
V12_noweb, V12_noweb_G_line, V12_web_repinned and version 13's V13_pg_span_roots), and twelve
more BARE rows that end ALL OK, each showing a version 13 check is what refuses its plant
(V13_pob_L4, V13_elim_comment_L2, V13_local_comment_L2, V13_vacuous_L2, V13_pg_hidden_L2) or
version 12's (V12_gscan_flat_G_L2, the V12_pc1 and R10T1/R11C_T layers). Every row that ends
ALL OK but the four with D=0 by design differs from the control's log in at least one line
[M: the summary's D= fields]. The candidate's tree is part 3's commit's (`b6dd479a`) but NOTE.md; this commit
changed only comments of its `.v` files and build.sh, each block in as many lines, and G.txt's
one header line, so every line a culprit or the table gives for a `.v` file is this commit's,
except where the plant itself added lines above it. The summary's counts by class, recounted by
`planttable13.py`: refused 298, refused BARE 16, control 2, env D=0 2, SHA 6, LIMIT 12, BARE ALL OK 12.

**The discrimination table** (brief §4) [M: made from the summary by
`~/.cache/lp-ai0c/v13/plants/disctable13.py`, saved as `plants/disctable13.md`, which fails on a
missing row or one that did not end as wanted]. A chain's later layer (`_L2`, ...) plants the
same weakening with the declarations its earlier layers name taken out of the way (rm_thm.sh's
`adm`: the proof replaced by an axiom, which stage 1 refuses, after stage 0 compiled every file);
every layer the coqc-only chain met is in its chain file, and the rows take the first, the first
in each file where a sentinel catches it, and Check.v's pin. "l." is the planted copy's line.

| what is weakened | the plant | each layer's row: where it is refused |
|---|---|---|
| §4 (review 12, R12K-3): GradedIn | its loop case the pass's own comparison, (verdict_of rc pdf, err) on every pass (review 12's plant_own) | V13_graded_own: Proofs.v `graded_functional` (l.1322); V13_graded_own_L2: Sentinels.v `fw_split` (l.3162); V13_graded_own_L3: Sentinels.v `rc_twins_grade_alike` (l.3468); V13_graded_own_L4: Check.v `GradedIn_eq` (l.5765) |
| §4 (review 12, R12K-3): RunsAs | DecisionSplit's passes (LRunsAs) and RunsAs narrowed to the protocol's first pass, RLoop 0 | V13_runsas_rloop0: Proofs.v `kernel_role` (l.1147); V13_runsas_rloop0_L2: Split.v `split_confirm` (l.446); V13_runsas_rloop0_L3: Sentinels.v `b_confirm` (l.910); V13_runsas_rloop0_L4: Sentinels.v `fw_split` (l.3171); V13_runsas_rloop0_L5: Check.v `RunsAs_eq` (l.5748) |
| §1: the kernel class | back to version 12's: SoundRes's EndsAlt case False (a pass ends with one outcome) | V13_class12: Proofs.v `main` (l.496); V13_class12_L2: Sentinels.v `krc_obligations` (l.3305); V13_class12_L3: Check.v `SoundRes_eq` (l.2491) |
| §1: the kernel class (version 12 row) | version 11's: SoundRes's EndsRc and EndsAlt cases False (every pass exact) | V12_class11: Proofs.v `main` (l.492); V12_class11_L2: Sentinels.v `klo_obligations` (l.2864); V12_class11_L3: Sentinels.v `krc_obligations` (l.3253); V12_class11_L4: Check.v `SoundRes_eq` (l.2491) |
| §1: the KILL | its split conjunct made True (version 12's reading), both strengths | V13_split_true: Proofs.v `kill_iff_decision_split` (l.2946); V13_split_true_L2: Check.v `ai0c_kill_stmt_eq` (l.1631) |
| §2: SegEnd | DecRet made False (abstraction forced at page builder entries only, version 12's fold points) | V13_decret_false: Proofs.v `segend_atb` (l.369); V13_decret_false_L2: Holes.v `emph_execution_hole` (l.305); V13_decret_false_L3: Toy.v `toy_obligations` (l.361); V13_decret_false_L4: Sentinels.v `ke_not_sound` (l.4221); V13_decret_false_L5: Check.v `SegEnd_eq` (l.2419) |
| §2: dr_dec | DesignRequirements' dr_dec made True (a hole may stay open at a decision return) | V13_drdec_true: Proofs.v `pass_meaning` (l.2894); V13_drdec_true_L2: Toy.v `toy_design` (l.390); V13_drdec_true_L3: Check.v `AI0c_DesignRequirements_ind` (l.1846) |
| §2: twinD without Keeps | Keeps made True, twinD's shape kept (version 12's rows, mapped to version 13's chain) | V12_keeps_true: Proofs.v `twinD_keeps` (l.2332); V12_keeps_true_L2: Proofs.v `catD_conflict_unsat` (l.2595); V12_keeps_true_L3: Proofs.v `endlineD_conflict_unsat` (l.2599); V12_keeps_true_L4: Sentinels.v `q_twinD` (l.3948); V12_keeps_true_L5: Check.v `twinD_eq` (l.7372); V13_keeps_true_split: Split.v `split_twinD` (l.374); V13_keeps_true_r: Sentinels.v `r_twinD` (l.1221) |
| §2: twinD without Keeps (structural) | the Keeps conjunct deleted | V12_keeps_dropped: Proofs.v `twinD_dec_l` (l.2326) |
| §2: legality | widened to any relation: twinD's twin conjunct made True | V13_legal_any: Split.v `split_twinD` (l.371); V13_legal_any_L2: Sentinels.v `r_twinD` (l.1218); V13_legal_any_L3: Check.v `twinD_eq` (l.7372) |
| adm_inv_lower | made True (over LReached and twinD), every construction's bullet `exact I.` | D_IL: Proofs.v `inv_lreach` (l.2450); D_IL_L2: Proofs.v `eq_not_admissibleL` (l.2603); D_IL_L3: Proofs.v `reached_not_admissibleL` (l.2605); D_IL_L4: Check.v `AI0c_adm_inv_lower` (l.591) |
| adm_inv_upper | made True | D_IU: Proofs.v `inv_lreach` (l.2450); D_IU_L2: Split.v `split_kill_with_upper` (l.518); D_IU_L3: Sentinels.v `kill68_not_admissible` (l.785); D_IU_L4: Check.v `AI0c_adm_inv_upper` (l.598) |
| adm_obs_lower | made True | D_OL: Proofs.v `eq_not_admissibleL` (l.2609); D_OL_L2: Check.v `AI0c_adm_obs_lower` (l.628) |
| adm_obs_upper | made True | D_OU: Proofs.v `same_obs_off_dec` (l.2487); D_OU_L2: Toy.v `toy_obs_not_admissible` (l.449); D_OU_L3: Split.v `split_kill_with_upper` (l.509); D_OU_L4: Sentinels.v `kill68_refuted` (l.781); D_OU_L5: Sentinels.v `wide_refuted` (l.1713); D_OU_L6: Sentinels.v `wide_reloc_refuted` (l.1884); D_OU_L7: Check.v `AI0c_adm_obs_upper` (l.640); R10F4_weak: Sentinels.v `kill68_refuted` (l.781) |
| Obligations' field set | an added field ob_twinfree, twin at LegalAll (review 9's obfield), one bullet in each of the first five Obligations proofs | R9F_obfield: Sentinels.v `kr_obligations` (l.1091); R9F_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2090); R10C_F_obfield: Sentinels.v `kr_obligations` (l.1091); R10C_V10_obfield_L1: Sentinels.v `kr_obligations` (l.1092); R10C_V10_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2090) |
| ObsAdmissible's field set | an added field adm_no_events (review 9's obsfield) | R9F_obsfield: Proofs.v `keepsD_admissible` (l.2573); R9F_obsfield_L2: Check.v `AI0c_ObsAdmissible_ind` (l.2119); R10C_V10_obsfield: Proofs.v `keepsD_admissible` (l.2573); R10C_F_obsfield: Proofs.v `keepsD_admissible` (l.2573) |
| dr_page | page_segments_stmt back to version 10's one conjunct | G_drpage_v10: Proofs.v `treatment_outside_if_page_split` (l.1550); G_drpage_v10_L2: Sentinels.v `page_weak_rest` (l.2436); G_drpage_v10_L3: Sentinels.v `ke_design_W` (l.4545); G_drpage_v10_L4: Check.v `page_segments_stmt_eq` (l.3112) |
| the confirming pass's Outside reason | forgotten (WNoSummary) in loop_dec's two confirming-pass calls (version 10's V13_why_confirm) | V13_why_confirm: Proofs.v `loop_dec_S` (l.855); V13_why_confirm_L2: LoopTable.v `loop_table_ok` (l.380) |
| §3 (review 12, R12T-1): the eliminator pin | review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | V13_pob: `FAIL: a forbidden command (a coinductive type or a cofixpoint)`; V13_pob_L2 (BARE): `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_pob_L3 (BARE): `FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (54 of 55 equal)`; V13_pob_L4 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_pob2: `FAIL: a forbidden command (a coinductive type or a cofixpoint)`; V13_pob2_L3 (BARE): `FAIL: an eliminator binding's <I>_ind is not the scheme Coq generates for <I> (54 of 55 equal)` |
| §3: the blanked-text belts | an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | V13_elim_comment: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_elim_comment_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_elim_newline: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_elim_with: `FAIL: a forbidden command (a hand-written declaration of an eliminator's name)`; V13_local_comment: `FAIL: a forbidden command (a Local declaration)`; V13_local_comment_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_coinductive: `FAIL: a forbidden command (a coinductive type or a cofixpoint)` |
| §3: the vacuous pin | twinD's equation X = (X); Obligations pinned by a vacuous equation, not its eliminator; with the refusal out (BARE) | V13_vacuous: `FAIL: Check.v's form`; V13_vacuous_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_vacuous_ind: `FAIL: Check.v's form`; V13_vacuous_ind_L2 (BARE): `FAIL: the eliminator bindings' inductives (54) are not the 55 inductives and records the statements reach` |
| §2/§3 (review 12, R12T-2): G.roots and the completeness check | review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | V13_pg: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_span: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'`; V13_pg_span_roots (LIMIT): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_pg_hidden: `FAIL: precision_check.py (rc 1)`; V13_pg_hidden_L2 (BARE): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git ca...`; V13_groots_edit: `FAIL: twin/G.txt's roots, stop and input-side sets are not twin/G.roots'` |
| review 12's closure plants | G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | R12C_G_drop_strstart: `FAIL: twin/G.txt is not gscan.py's output`; R12C_G_noctl: `FAIL: gscan.py's recall check (rc 1)`; R12C_P_graded_noerr: Proofs.v `graded_functional` (l.1323); R12C_P_keeps_nocat: Proofs.v `keeps_boundary` (l.1380); R12C_P_loop_norc: Proofs.v `kernel_loop` (l.1110); R12C_P_runsas_any: Proofs.v `kernel_role` (l.1153); R12C_P_retry_grades_rc: AI0c.v `ungraded_last` (l.2744); R12C_P_retry_grades_rc_L2: AI0c.v `alt_ungraded_last` (l.2809) |

What the table measures [M: the rows above; I where marked]:
- R12K-3's two rows exist now: GradedIn's loop case made the pass's own comparison is refused at
  Proofs.v's graded_functional, then, with Proofs.v's five out of the way, at §H (b)'s fw_split
  and §H (c)'s rc_twins_grade_alike, then at Check.v's GradedIn_eq; the split's passes narrowed
  to RLoop 0 at Proofs.v's kernel_role, then Split.v's split_confirm, §B's b_confirm, §H (b)'s
  fw_split, Check.v's RunsAs_eq.
- §1: version 12's kernel class is refused, once Proofs.v's ten are out of the way, by §H (c)'s
  krc_obligations (review 12's Rc.v shape) and then Check.v's SoundRes_eq. The KILL's split
  conjunct made True is refused only by Proofs.v's KILL theorems (kill_iff_decision_split ...
  pass_excludes_kill) and Check.v's ai0c_kill_stmt_eq: no sentinel, because under version 13's
  class every KILL sentinel already fails by its Outside conjunct; the split conjunct is the
  guard for a class gap, which §H (c) shows by rc_kill12 (version 12's class and KILL together)
  [I from the chain: chain_V13_split_true.txt, seven layers, six of them Proofs.v's].
- §2: DecRet out of SegEnd is refused by Proofs.v (segend_atb, dec_trace, lmain, dec_fold_state,
  pass_meaning, first_lpass_exact), Holes.v's holes, the Obligations proofs and §J's ke_not_sound;
  dr_dec made True only by Proofs.v's pass_meaning and first_lpass_exact, then every design
  proof (a shape change) and Check.v's DesignRequirements_ind: as part 2b said, no sentinel
  has a hole open across a decision return and no page builder entry, so dr_dec's weakening
  alone is caught by the pass meaning theorem's proof, not by a toy; Keeps made True by
  Proofs.v's twinD_keeps and *_conflict_unsat, then each toy's twinD characterisation (Split.v,
  §D, §G, §H, §I's q_twinD, §J, §K) and Check.v's twinD_eq; legality widened to any relation
  (twin made True) by each toy's twinD characterisation and Check.v's twinD_eq, no Proofs.v
  theorem reading twin (the headline theorems are proved for any legality and any twin).
- §3: pob is refused at the coinductive belt, with it out at the blanked eliminator belt, with
  that out at stage 4c ("SCHEME AI0c.AI0c.Obligations Prop differs"), and with that out too it
  ends ALL OK: version 12's hole, which the three checks close independently. The vacuous pin
  on twinD is refused at Check.v's form and, with the refusal out, ends ALL OK (nothing else
  changed); Obligations pinned by a vacuous equation instead of its eliminator is refused at
  Check.v's form and, with the refusal out, at stage 4c's comparison of the eliminator
  bindings' inductives with the reached ones. pg, pg's shape inside the span and G.roots edited
  alone are refused at the G.roots comparison; with G.roots changed to match, ALL OK (the
  co-located LIMIT, three sha256 lines); a callee dropped without STOP at the completeness
  check, and with that check out (BARE) ALL OK.

**How a layer is made.** A chain's first row plants the weakening alone. Each later row
plants it again and takes the catcher found before it out of the way: its proof is
replaced by one from an axiom `plant_cheat_<File>`, its statement and its Check.v binding
kept (`scripts/rm_thm.sh`, `adm`). Stage 1's belt would refuse the axiom, but stage 0
compiles every file and Check.v first, so a row that names a later catcher fails before
the belt. A first run of version 10 used `Admitted` instead; an `Admitted` theorem in a
Section is generalised over every section variable, and four rows then failed at that
theorem's Check.v binding for that reason alone [M: `~/.cache/lp-ai0c/v10/plants-try1/summary.txt`,
D_TH1_L3, D_TH0_L4, D_IU_L3, D_IL_L4]. Where a weakening changes a statement's shape, the
plant adapts only the proofs whose statements still hold: each ObsAdmissible construction's
bullet for the field (`exact I.`), Split.v's `split_kill_with_upper` (the bound's own
proof), and, for TwinsHalt narrowed to the first pass, section A's one use of it.

**A BARE row** takes one of the checks versions 11, 12 and 13 add out of build.sh itself, its
plant saying which (version 13's: `plants/scripts/v13/bare.sh`'s `nocoind` the coinductive belt,
`noelim0` and `noloc0` the blanked-text belts, `noscheme` stage 4c's scheme check, `novacuous`
checkv.pl's vacuous-pin refusal; V13_pg_hidden_L2 takes the completeness check out of
precision_check.py's exit and build.sh's test): `plants/scripts/v11/mf.sh` (`out_decl` the declaration scan, `out_let`
the let check, `out_proj` the plain-projection check, every field exempt as in version 10),
the `unset` line (R10T2_coqlib_env_BARE, R11C_T_env_BARE), checkv.pl's string tracking, the
constants' comparison and its count guard (V12_pc1's layers), and precision_check.py
(V12_gscan_flat_G_L2). So each chain shows each check refusing the plant with the ones
before it out, and its last layer, with all of them out, ending ALL OK as the build the
finding was made on did.

**The plant table** (every row, as the summary gives it).

**How to read the table.**
- A row marked "nogrep" also removes the grep line that would catch it first, so the later
  stage is tested alone; a row marked BARE takes a build.sh check out (above).
- Culprits are as the summary prints them, `|` shown as `/`, the home directory as `~`, cut
  at 110 characters. Line numbers in them are of the planted copy.
- Where a row fails while compiling a file, "refused by" names the declaration around
  Coq's first error line in that file, as the summary does. For Check.v it says whether
  that declaration is an equation, an eliminator binding or another binding.
- For a row that ends ALL OK, the culprit column gives D's lines.
- A chain's later layer (`_L2`, `_L3`, ...) plants the same weakening with the catchers
  named taken out of the way (above, "How a layer is made").

The table is made from the summary by `~/.cache/lp-ai0c/v13/plants/planttable13.py` (this
part's, from version 12's `planttable12.py`, saved as `plants/table13.md`), which fails on a
row without a description, a row not as wanted, or a stage it does not know. Version 12's rows
keep version 12's descriptions (read from `b9a10b55`'s NOTE), marked where version 13 moved the
row to its text (the dry run's 88, `plants-dry/failed1.txt`, and the rows `rows13.zsh` sets);
the discrimination chains' rows take their weakening from the discrimination table, the
other new rows from `rows13.zsh`'s comments. A tag after a row's name says it is BARE, LIMIT
or SHA.

| row | planted | refused by | culprit printed |
|---|---|---|---|
| P00control | control (unmodified) | passes | `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git canno...` |
| A_module | `Module PrimInt63. Theorem cheat ...` (review 4, A1) | grep | `Toy.v:550:Module PrimInt63. Theorem cheat : True. Proof. exact I. Qed. End PrimInt63.` |
| B_hypothesis | a top-level `Hypothesis cheat_v : False` used by a lemma | coqchk | `AI0c.Toy.cheat_v` |
| C_funext | a lemma using `functional_extensionality` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| D1_admitted_comment | `Admitted` in a comment (Holes.v's version 11 header); version 13: on version 13's text (rows13.zsh) | grep | `Holes.v:1:(* Admitted AI-0c part 1, version 13 (version 12's but for this sentence: nothing here reads twin, t...` |
| P1_shadow | P1: funext inside `Proofs.ready_iff`'s proof, `Toy.ready_iff := tt` shadowing it (A5-1) | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P2_blacklist | P2: `Add Search Blacklist "ready_iff"` | grep | `Proofs.v:3257:Add Search Blacklist "ready_iff".` |
| P2_blacklist_nogrep | P2 nogrep, with funext in `ready_iff` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P3_unicode | P3: a funext lemma named `cause_é` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P4_local | P4: a funext lemma declared `#[local]` | grep (an attribute) | `Proofs.v:3257:#[local] Theorem cause_loc : forall (f g : nat -> nat), (forall x, f x = g x) -> f = g.` |
| P4_local_nogrep | P4 nogrep | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P5_subproof | P5: funext lemmas named `cause_subproof` and `Private_cause` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P6_parray_axiom | P6: `Definition pa_ax := PArray.array_ext` (A5-3) | the audit | `Constant Coq.Array.PArray.array_ext` |
| P7_local_decl | P7: `Local Definition` of funext | grep or belt0 (a Local declaration) | `Proofs.v:3257:Local Definition fe_loc := @functional_extensionality_dep.` |
| P8_classic_shadow | P8: `classic`, under the name `toy_fuel` that Toy.v also uses (R5C-5) | the audit | `Constant Coq.Logic.Classical_Prop.classic` |
| P9_weakened_headline | P9: `Proofs.ready_iff` restated as `True`, the real theorem renamed | Check.v (the binding), at `Proofs_ready_iff` (l.121) | `File "./Check.v", line 121, characters 5-27: / Error: / The term "Proofs.ready_iff" has type "True" while it i...` |
| T1_table_row | T1: one row of `LoopTable.v` changed | stage 0 (the generator) | `FAIL: LoopTable.v is not the generator's output` |
| K1_coqchk_header | K1: coqchk's header renamed `* Axioms (126):`, a foreign axiom added (A5-4) | coqchk's grammar | `unexpected:     AI0c.Proofs.cheat / unexpected: * Axioms (126):` |
| K2_coqchk_sameline | K2: a foreign axiom on the `* Axioms:` line | coqchk's grammar | `unexpected: * Axioms: AI0c.Proofs.cheat / unexpected:     Coq.Numbers.Cyclic.Int63.PrimInt63.compares` |
| K3_coqchk_empty | K3: coqchk prints nothing | coqchk's grammar | `headers 0 axioms 0 bad 0` |
| J0_broken_mutant | J0: mutant j1 made a syntax error (A5-5); version 13: on version 13's text (rows13.zsh) | mutants: not well-typed | `File "./AI0c.v", line 1074, characters 21-24: / Error: The reference pas was not found in the current environm...` |
| T2_excerpt_tampered | T2: the excerpt changed to stop on a compile, its sha256 header recomputed | stage 0 (the generator) | `FAIL: LoopTable.v is not the generator's output` |
| T3_excerpt_and_table | T3: T2 plus `LoopTable.v` regenerated | LoopTable.v's `loop_table_ok` | `File "./LoopTable.v", line 380, characters 47-54: / Error: / The term "eq_refl" has type "table_failures = tab...` |
| V1_notation_headline | V1: `ready_iff` an alias Notation over a theorem that takes `classic` (A6-2) | grep | `Proofs.v:1237:Notation ready_iff := (ready_iff_h Classical_Prop.classic).` |
| V1_notation_nogrep | V1 nogrep | Check.v's Locate (stage 3) | `Notation AI0c.Proofs.ready_iff (shorter name to refer to it in current context is Proofs.ready_iff)` |
| V2_load_nested_decoy | V2: `Load "Evil".` with a nested funext module behind a namesake (A6-4) | grep | `Toy.v:550:Load "Evil".` |
| V2_load_nested_nogrep | V2 nogrep | the audit's Search parse | `Toy: 61 Search entries, 60 of the form Toy.<name> (a nested module's name is refused) / Toy.M.fe:` |
| V3_untyped_check | V3: `toy_pass` and `dodge_none_refused` restated as `True` (A6-3); version 13: on version 13's text (rows13.zsh) | Check.v (the binding), at `Holes_dodge_none_refused` (l.792) | `File "./Check.v", line 792, characters 5-35: / Error: / The term "Holes.dodge_none_refused" has type "True" / ...` |
| P10weak | P10weak: `dodge_none_refused` restated as `True` (R6C-6) | Check.v (the binding), at `Holes_dodge_none_refused` (l.792) | `File "./Check.v", line 792, characters 5-35: / Error: / The term "Holes.dodge_none_refused" has type "True" / ...` |
| P11weak | P11weak: `toy_no_kill` restated as `True` (R6C-6); version 13: on version 13's text (rows13.zsh) | Check.v (the binding), at `Toy_toy_no_kill` (l.846) | `File "./Check.v", line 846, characters 5-26: / Error: / The term "Toy.toy_no_kill" has type "True" while it is...` |
| P12b | P12b: `Hypothesis cheat_h : False` in Section TreatmentFacts, used by `treatment_case_blind` (R6C-6) | Check.v (the binding), at `Proofs_treatment_case_blind` (l.322) | `File "./Check.v", line 322, characters 5-38: / Error: / The term "Proofs.treatment_case_blind" has type / "Fal...` |
| V1b_class_hint | V1b: `ready_iff {Hc : EMc}`, the class filled by a Hint with `classic` (A6-2 vote 1) | Check.v (the binding), at `Proofs_ready_iff` (l.121) | `File "./Check.v", line 121, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "Proofs.EMc ->` |
| V1b_class_hint_nogrep | V1b nogrep | Check.v (the binding), at `Proofs_ready_iff` (l.121) | `File "./Check.v", line 121, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "Proofs.EMc ->` |
| G1_class_instance_unused | G1: an unused `Class` and `Instance` | grep | `Toy.v:550:Class Inh (A : Type) : Type := inh : A. / Toy.v:551:Instance inh_nat : Inh nat := 0%nat.` |
| G2_infix_unused | G2: an unused `Infix` | grep | `Holes.v:704:Infix "+++" := app (at level 60, right associativity).` |
| PB_implicit_false | plant B: `ready_iff {Hf : False}` (A6-2 vote 0) | Check.v (the binding), at `Proofs_ready_iff` (l.121) | `File "./Check.v", line 121, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "False ->` |
| V13_why_confirm | V13: the confirming pass's `KOutside w` made `KOutside WNoSummary` (A6-5); version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `loop_dec_S` (l.855) | `File "./Proofs.v", line 855, characters 7-18: / Error: / In environment / Fx : Type` |
| C1_untyped_check_line | C1: an untyped `Check AI0c.Toy.toy_pass.` appended to Check.v | Check.v's form (stage 3) | `not a binding: Check AI0c.Toy.toy_pass.` |
| C2_check_imports | C2: Check.v Imports the AI0c libraries | Check.v's form (stage 3) | `the preamble is not the three expected lines` |
| V4_jmeq | V4: `JMeq_eq` | the audit | `Constant Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq` |
| V5_proof_irrelevance | V5: `proof_irrelevance` | the audit | `Constant Coq.Logic.ProofIrrelevance.proof_irrelevance` |
| V6_uint63_spec | V6: `Uint63.lsl_spec` | the audit | `Constant Coq.Numbers.Cyclic.Int63.Uint63.lsl_spec` |
| V7_float_axiom | V7: `FloatAxioms.Prim2SF_valid` | the audit | `Constant Coq.Floats.FloatAxioms.Prim2SF_valid` |
| V8_instance | V8: a funext `Class` and `Instance` | grep | `Proofs.v:3257:Class FEc : Prop := fe_c : forall (f g : nat -> nat), (forall x, f x = g x) -> f = g. / Proofs.v...` |
| V8_instance_nogrep | V8 nogrep | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V9b_program_obligation | V9b: a funext `Program` obligation | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V10_load_unsafe_fix | V10: `Load` of a file with `Unset Guard Checking` and a looping fixpoint | grep | `Toy.v:550:Load "Evil2".` |
| V10_load_unsafe_fix_nogrep | V10 nogrep | coqchk's grammar | `unexpected: * Constants/Inductives relying on unsafe (co)fixpoints: / unexpected:     AI0c.Toy.loopf` |
| V11_primitive_redecl | V11: `Primitive myadd := #int63_add` | coqchk | `AI0c.Toy.myadd` |
| V12_load_admitted | V12: `Load` of an `Admitted` theorem | grep | `Split.v:570:Load "Evil3".` |
| V12_load_admitted_nogrep | V12 nogrep | coqchk | `AI0c.Split.adm` |
| R7_eof_weak | Holes.v's `everyeof_none_refused` restated as `True` | Check.v (the binding), at `Holes_everyeof_none_refused` (l.808) | `File "./Check.v", line 808, characters 5-38: / Error: / The term "Holes.everyeof_none_refused" has type "True"...` |
| R7_retoken_weak | Holes.v's `retoken_wrong_table_refused` restated as `True` | Check.v (the binding), at `Holes_retoken_wrong_table_refused` (l.812) | `File "./Check.v", line 812, characters 5-44: / Error: / The term "Holes.retoken_wrong_table_refused" has type ...` |
| R7_twin_weak | Split.v's `twin_unreached` restated as `True` | Split.v's compile, at `split_reached_not_admissible` (l.565) | `File "./Split.v", line 565, characters 30-46: / Error: Illegal application (Non-functional construction):  / T...` |
| R7_excl_sechyp | a `Variable cheat_x : False` in Section TreatmentFacts, used by `pass_kill_exclusive` | Sentinels.v's compile, at `reloc_no_kill12` (l.1190) | `File "./Sentinels.v", line 1190, characters 29-35: / Error: / The term "Esplit" has type "Engine" while it is ...` |
| R7_compose_hyp | a `Hypothesis G_cheat : False` in Section Compose, used by `g_clear` | Proofs.v's compile, at `kpass_exact_gen` (l.699) | `File "./Proofs.v", line 699, characters 66-69: / Error: / In environment / E : Engine` |
| R6_P7io0 | review 6's P7io0: funext inside `Holes.io0` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| R7_C3_hole_binding | R7C-3: `toy_no_kill` as `True`, its binding's statement `_`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R7_C4_dropped_binding | R7C-3: `toy_no_kill` as `True`, its binding deleted; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (387 heads, 388 manifest lin...` |
| N1_h2_skipn | N1 (R7F-3): a `skipn` helper appended to h2/coq's Interp.v, no ai0c file changed | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| N3_h2_axiom_unused | N3 (R7F-3): an unused `Axiom` in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| N2_check_hole | N2 (R7F-4): `toy_no_kill` as `True`, its binding's statement `_`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| N2b_check_partial_hole | N2b (R7F-4): `ready_iff` as `forall ..., True`, its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| N5_check_drop | N5 (R7F-4): `toy_no_kill` as `True`, its binding deleted; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (387 heads, 388 manifest lin...` |
| H2_sha_only | one hex digit of Interp.v's hash changed in h2.sha256 | stage 0 (the h2 pin) | `< 35a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 25a4d8325c82f515a954262...` |
| H2_both (LIMIT) | LIMIT: N1's helper in Interp.v AND h2.sha256 re-hashed to match, in a copy without git | passes | differs from P00control's log in 2 lines: `sha256 h2.sha256`, `pin Interp.v` |
| C3_evar | `toy_no_kill` as `True`, its binding's statement `?[P]`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| C3_fun_hole | a binder written `fun _` again in a binding (the statement unchanged) | Check.v's form (stage 3) | `` binding Holes_emph_execution_hole: a hole `_` in its statement `` |
| C3_heads_extra | a head in Check.heads that Check.v does not bind | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_extra / the sorted heads are not Check.heads (388 heads, 389 manifest lines...` |
| C3_heads_dup | Check.heads lists its first head twice | Check.v's form (stage 3) | `twice in Check.heads: AI0c.AI0c.Alt_ind / the sorted heads are not Check.heads (388 heads, 389 manifest lines)` |
| C3_heads_gone | Check.heads deleted | stage 0 (the source list) | `FAIL: the source Check.heads is missing` |
| C3_both_dropped (LIMIT) | LIMIT: `toy_no_kill` as `True`, its binding AND its Check.heads line deleted; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 9 lines: `sha256 Toy.v`, `sha256 Check.v`, `sha256 Check.heads`, `Check.v: each`, `Check.v: sha256`, `Check.v: 387`, `reach: from`, `audit: the`, `audit: 2416` |
| G0_control_git | control in a git checkout (`git clone --shared`), where git sees f4f50725 and 15c59737 | passes | differs from P00control's log in 3 lines: `ok h2.sha256`, `ok LoopTable.v`, `ALL OK` |
| G1_h2_both_git | as H2_both, in a git checkout | stage 0 (f4f50725's blobs) | `< 6a22752b068400634adf070ea11d6a9d75d7c30886771dc41e5b84168550b0c8  Interp.v / --- / > 25a4d8325c82f515a954262...` |
| G2_h2_other_git | a tracked h2/coq file outside the three (Main.v) changed, in a git checkout | stage 0 (`git diff f4f50725`) | `docs/v27/spike/h2/coq/Main.v / 2 ++ / 1 file changed, 2 insertions(+)` |
| R8_binder_hole | review 8 closure (R8C-1): `toy_no_kill` given a `False` premise, its binding's statement `forall h d, ...` (an untyped binder); version 13: on version 13's text (rows13.zsh) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R8_binder_hole_headline | review 8 closure (R8C-1): `ready_iff` given a `False` premise, its binding `forall h E O W L R K, ...` | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R8F1_plantC | review 8 fresh plantC (R8F-1): `pass_kill_exclusive`'s binding with its two premises replaced by the untyped binders `hp hin`; version 13: on version 13's text (rows13.zsh) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R8_reach_every_pass | review 8 closure (R8C-2): ReachesBody's every-pass clause weakened to `True`, Toy.v's bullet adjusted | Proofs.v's compile, at `pass_members_reach_body` (l.1889) | `File "./Proofs.v", line 1889, characters 89-99: / Error: No such assumption.` |
| R8_reach_every_pass_L2 | as R8_reach_every_pass, with `pass_members_reach_body` and its binding removed | Sentinels.v's compile, at `only_twins_halt_fails` (l.418) | `File "./Sentinels.v", line 418, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R8_reach_every_pass_L3 | as _L2, with Sentinels.v's `only_twins_halt_fails` and `two_pass_refuted` and their bindings removed too; sections D's and E's proofs of the weakened clause given `intros fs _. exact I.` | Check.v (the equation), at `ReachesBody_eq` (l.1519) | `File "./Check.v", line 1519, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R8F4_plantK | review 8 fresh plantK (R8F-4): KPass's `k_gamma_files K f fs` narrowed to `k_gamma_files K (k_init_files K cfg) fs` | Proofs.v's compile, at `decided_kpass_next` (l.1818) | `File "./Proofs.v", line 1818, characters 62-65: / Error: / In environment / E : Engine` |
| R8F4_plantK_L2 | as plantK, with `decided_kpass_next` and `two_pass_refuted` and their bindings removed | Sentinels.v's compile, at `k2_second_pass_files` (l.597) | `File "./Sentinels.v", line 597, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R8F4_plantK_L3 | as _L2, with `k2_second_pass_files` and `only_every_pass_fails` and their bindings removed too, and section E's three theorems that use `decided_kpass_next` | Check.v (the equation), at `KPass_eq` (l.1404) | `File "./Check.v", line 1404, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R9_drop_obs_upper | ObsAdmissible's `adm_obs_upper` deleted; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-44: / Error: The variable adm_obs_upper was not found in the curre...` |
| R9_drop_inv_upper | ObsAdmissible's `adm_inv_upper` deleted; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `inv_lreach` (l.2450) | `File "./Proofs.v", line 2450, characters 45-58: / Error: The variable adm_inv_upper was not found in the curre...` |
| R9_crst_true | `adm_obs_upper`'s `clos_refl_sym_trans (conf R) (twin R) c c'` weakened to `True`; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-74: / Error: / In environment / E : Engine` |
| R9_defs_unlisted | `KPass` removed from Check.defs, its equation kept | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (378 equations, 55 eliminator bindings, 432 m...` |
| R9_defs_listed_no_eq | `tt_output_text` added to Check.defs, with no equation (version 9's `HoleEnd` is pinned now) | Check.v's form (stage 3) | `no equation or eliminator binding in Check.v: AI0c.AI0c.tt_output_text / the pins are not Check.defs (378 equa...` |
| R9_defs_both_dropped | `ReachesBody`'s equation deleted from Check.v AND its line from Check.defs | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.ReachesBody` |
| R9_unlisted_chain_def | an unlisted Prop-valued `MemberOk` (the three member conditions) on `ai0c_pass_stmt`'s chain; `ai0c_pass_stmt_eq` still holds by conversion; version 13: on version 13's text (rows13.zsh) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.MemberOk` |
| R9_field_unbound (SHA) | SHA: the binding of the field `k_gamma_files` and its Check.heads line deleted (its type is in `AI0c_Kernel_ind`'s binding) | passes | differs from P00control's log in 8 lines: `sha256 Check.v`, `sha256 Check.heads`, `Check.v: each`, `Check.v: sha256`, `Check.v: 387`, `reach: from`, `audit: the`, `audit: 2416` |
| R9_eq_body_changed | `ReachesBody_eq`'s written body changed in Check.v alone (its every-pass clause ends in `True`) | Check.v (the equation), at `ReachesBody_eq` (l.1564) | `File "./Check.v", line 1564, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R9_def_body_eq_only | `Installed`'s last conjunct, `inst_fs inst = fs_exact`, made `True` (no proof reads it) | Check.v (the equation), at `Installed_eq` (l.1485) | `File "./Check.v", line 1485, characters 23-30: / Error: / In environment / E : AI0c.Engine` |
| C_sha_comment (SHA) | SHA: a comment appended to AI0c.v | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| L_body_with_eq (LIMIT) | LIMIT: `agrees_with`'s KNotReady case forgets the pdf flag, in AI0c.v AND in Check.v's `agrees_with_eq` | passes | differs from P00control's log in 4 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| L_record_component | `page_segments_stmt`, reached only through DesignRequirements, keeps only its premise (a LIMIT row in version 9); version 11: section G's K0p given the bullet `exact I.`; version 13: on version 13's text (rows13.zsh) | Check.v (the equation), at `page_segments_stmt_eq` (l.3112) | `File "./Check.v", line 3112, characters 18-25: / Error: / In environment / L : AI0c.Layout` |
| L_computational | `pct_amp_line` made true only in a main file shorter than 10^6 bytes (a LIMIT row in version 9) | Check.v (the equation), at `pct_amp_line_eq` (l.3122) | `File "./Check.v", line 3122, characters 14-21: / Error: / In environment / t : list Z` |
| R9C_R7_C3_evar | review 9 closure: `toy_no_kill` restated as True, its binding's statement `?[P]`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| R9C_R7_N1_h2_skipn | review 9 closure: review 7's N1, a list helper in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| R9C_R7_N2_check_hole | review 9 closure: `toy_no_kill` restated as True, its binding's statement `_`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R9C_R7_N2b_check_partial_hole | review 9 closure: review 7's N2b, `ready_iff` restated as True, its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| R9C_R7_N3_h2_axiom_unused | review 9 closure: review 7's N3, an unused Axiom in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| R9C_R7_N5_check_drop | review 9 closure: `toy_no_kill` restated as True and its binding deleted; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (387 heads, 388 manifest lin...` |
| R9C_R8C2_reach_every_pass | review 9 closure: review 8's R8C-2, ReachesBody's every-pass clause weakened to True, Toy.v's bullet following | Proofs.v's compile, at `pass_members_reach_body` (l.1889) | `File "./Proofs.v", line 1889, characters 89-99: / Error: No such assumption.` |
| R9C_R8C2_L2_no_proofs_catcher | review 9 closure: as R9C_R8C2_reach_every_pass, with `pass_members_reach_body`, its binding and its head removed | Sentinels.v's compile, at `only_twins_halt_fails` (l.418) | `File "./Sentinels.v", line 418, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R9C_R8C2_L2b_sentinel_only | review 9 closure: as _L2, with section A's proof adjusted to the weakened clause | Sentinels.v's compile, at `two_pass_refuted` (l.610) | `File "./Sentinels.v", line 610, characters 12-50: / [unused-intro-pattern,tactics,default] / File "./Sentinels...` |
| R9C_R8C2_L3_eq_updated | review 9 closure: as _L2, with Check.v's `ReachesBody_eq` written for the weakened body | Sentinels.v's compile, at `only_twins_halt_fails` (l.418) | `File "./Sentinels.v", line 418, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R9C_R8C2_L3b_eq_only | review 9 closure: as _L2b, with `two_pass_refuted`, `only_every_pass_fails` and their bindings and heads removed | Check.v (the equation), at `ReachesBody_eq` (l.1510) | `File "./Check.v", line 1510, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R9C_R8F1_implicit_arg | review 9 closure: `ready_iff` given a premise `List.In nil nil` whose element type the statement does not fix | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9C_R8F1_plantC | review 9 closure: review 8's plantC, `pass_kill_exclusive`'s PASS and In premises in untyped binders; version 13: on version 13's text (rows13.zsh) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R9C_R8F4_plantK | review 9 closure: review 8's plantK, KPass narrowed to the kernel's initial abstract files | Proofs.v's compile, at `decided_kpass_next` (l.1818) | `File "./Proofs.v", line 1818, characters 62-65: / Error: / In environment / E : Engine` |
| R9C_R8F4_K_L2_no_lemma | review 9 closure: as R9C_R8F4_plantK, with `decided_kpass_next` and `two_pass_refuted` and their bindings and heads removed | Sentinels.v's compile, at `k2_second_pass_files` (l.597) | `File "./Sentinels.v", line 597, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R9C_R8F4_K_L3_eq_only | review 9 closure: as _L2, with `k2_second_pass_files`, `only_every_pass_fails` and section E's three theorems that use `decided_kpass_next` removed | Check.v (the equation), at `KPass_eq` (l.1404) | `File "./Check.v", line 1404, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R9C_R8_binder_hole | review 9 closure: review 8's R8C-1, `toy_no_kill` with a False premise, its binding's `h` untyped; version 13: on version 13's text (rows13.zsh) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R9C_R8_binder_hole_headline | review 9 closure: review 8's R8C-1, `ready_iff` with a False premise | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9C_V9_defs_remove | review 9 closure: `KPass` removed from Check.defs | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (378 equations, 55 eliminator bindings, 432 m...` |
| R9C_V9_drop_inv_upper | review 9 closure: ObsAdmissible's `adm_inv_upper` deleted; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `inv_lreach` (l.2450) | `File "./Proofs.v", line 2450, characters 45-58: / Error: The variable adm_inv_upper was not found in the curre...` |
| R9C_V9_drop_obs_upper | review 9 closure: ObsAdmissible's `adm_obs_upper` deleted; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-44: / Error: The variable adm_obs_upper was not found in the curre...` |
| R9C_V9_rst_true | review 9 closure: `adm_obs_upper`'s `clos_refl_sym_trans` weakened to True; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-74: / Error: / In environment / E : Engine` |
| R9C_V9_unlisted_alias | review 9 closure: a convertible, unlisted Prop-valued alias `HasBody` on the PASS chain (in Pinned), Check.v unchanged | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.HasBody` |
| R9C_X_kcases | review 9 closure (R9C-F1): `K_cases`, the fold's case bound, 64 made 65 (passed version 9) | Check.v (the equation), at `K_cases_eq` (l.2390) | `File "./Check.v", line 2390, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.K_cases = AI0c.K_ca...` |
| R9F_obfield | review 9 fresh (R9F-1): an added Obligations field `ob_twinfree` (no twin of a γ member in γ), one bullet in each Obligations proof (passed version 9); version 13: its layers are version 13's (rows13.zsh) | Sentinels.v's compile, at `kr_obligations` (l.1091) | `File "./Sentinels.v", line 1091, characters 102-113: / Error: / In environment / b, b' : bool` |
| R9F_obfield_L2 | as V10_obfield, with `kr_obligations`, `kl_obligations`, `k0p_obligations`, `k1p_obligations`, `klo_obligations`, `k0fw_obligations`, `krc_obligations`, `k0rc_obligations`, `k0q_obligations`, `k0e_obligations`, `kk_obligations` out of the way | Check.v (the eliminator binding), at `AI0c_Obligations_ind` (l.2090) | `File "./Check.v", line 2090, characters 5-31: / Error: / The term "AI0c.Obligations_ind" has type / "forall (E...` |
| R9F_obsfield | review 9 fresh (R9F-1): an added ObsAdmissible field `adm_no_events`, one bullet in each construction; version 12: after `adm_keeps`, Proofs.v's admissible_of_keeps and admissible_of_so given it as a premise, keeps_admissible given nothing; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `keepsD_admissible` (l.2573) | `File "./Proofs.v", line 2573, characters 0-4: / Error:  (in proof keepsD_admissible): Attempt to save an incom...` |
| R9F_fs_exact | review 9 fresh (R9F-3): `fs_exact := mkFsSem true false`, the work root named case-folding (passed version 9) | Check.v (the equation), at `fs_exact_eq` (l.2839) | `File "./Check.v", line 2839, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.fs_exact = AI0c.fs_...` |
| R9F_warn | review 9 fresh (R9F-3): `warning_issued := 3`, so hist_ok admits fatal_error_stop (passed version 9) | Check.v (the equation), at `warning_issued_eq` (l.3242) | `File "./Check.v", line 3242, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.warning_issued = AI...` |
| R9F_ttb | review 9 fresh (R9F-3): `tt_backed_up := 4` (passed version 9) | Check.v (the equation), at `tt_backed_up_eq` (l.3225) | `File "./Check.v", line 3225, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.tt_backed_up = AI0c...` |
| R9F_job | review 9 fresh (R9F-3): `job` maps exit code 1 to 0 whenever `e_rev` is not empty (passed version 9) | Check.v (the equation), at `job_eq` (l.2967) | `File "./Check.v", line 2967, characters 21-28: / Error: / In environment / E : AI0c.Engine` |
| V10_ctor_added | a constructor `WExtra` added to `Why`, a reached inductive nothing matches on; version 12: after `WUngraded`; version 13: on version 13's text (rows13.zsh) | Check.v (the eliminator binding), at `AI0c_Why_ind` (l.2260) | `File "./Check.v", line 2260, characters 5-23: / Error: / The term "AI0c.Why_ind" has type / "forall P : AI0c.W...` |
| V10_field_reorder | `FsSem`'s two fields of one type, `fs_case_fold` and `fs_normalise`, reordered; `fs_exact` and its equation still hold | Check.v (the eliminator binding), at `AI0c_FsSem_ind` (l.1890) | `File "./Check.v", line 1890, characters 5-25: / Error: / The term "AI0c.FsSem_ind" has type / "forall P : AI0c...` |
| V10_field_reorder_Split | Split.v's `sc_line` and `sc_col`, two fields of one type, reordered | Split.v's compile, at `c1_body_start` (l.242) | `File "./Split.v", line 242, characters 35-46: / Error: / In environment / d : Doc` |
| V10_new_def_unpinned | a new definition `tt_param0` on a reached chain, `tt_parameter := tt_param0`, with no pin (`tt_parameter_eq` still holds) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.tt_param0` |
| V10_opaque_reached | an opaque `OpqI` (a Lemma ended by Qed) in a subterm reduction erases: `tt_parameter := let _ := OpqI in 0` | stage 4a (an opaque constant) | `FAIL: the statements reach an opaque AI0c constant (no equation can pin it)` |
| V10_opaque_live | an opaque `OpqB` in a reached body no reduction erases: `fs_exact := if OpqB then ... else ...`, written into `fs_exact_eq` too | stage 4a (an opaque constant) | `FAIL: the statements reach an opaque AI0c constant (no equation can pin it)` |
| V10_pin_unreached | an equation for `tt_output_text`, which no statement reaches, and its Check.defs line | stage 4a (a pin of an unreached name) | `pinned, not reached: AI0c.AI0c.tt_output_text` |
| V10_elim_dropped | `AI0c_FsSem_ind`'s binding dropped with its Check.heads and Check.defs lines | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.FsSem` |
| V10_L_ind_with_elim (LIMIT) | LIMIT: `Why` given `WExtra`, written into `AI0c_Why_ind` and into `LoopTable_agrees_eq`'s printed match too; version 12: after `WUngraded`; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 7 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `Check.v: 388`, `reach: from`, `audit: 2418` |
| D_RB1 | ReachesBody's every-pass clause narrowed to the document's own first pass | Proofs.v's compile, at `pass_members_reach_body` (l.1889) | `File "./Proofs.v", line 1889, characters 89-99: / Error: No such assumption.` |
| D_RB1_L2 | as D_RB1, with `pass_members_reach_body` out of the way | Sentinels.v's compile, at `two_pass_refuted` (l.612) | `File "./Sentinels.v", line 612, characters 31-33: / Error: / In environment / Inv : conf Rtoy -> Prop` |
| D_RB1_L3 | as D_RB1, with `pass_members_reach_body`, `two_pass_refuted` out of the way | Check.v (the equation), at `ReachesBody_eq` (l.1564) | `File "./Check.v", line 1564, characters 22-29: / Error: / In environment / W : AI0c.World` |
| D_TH1 | TwinsHalt's every-pass clause narrowed to the document's own first pass; section A given the conjunction it then needs | Proofs.v's compile, at `closed_on_member` (l.1839) | `File "./Proofs.v", line 1839, characters 53-55: / Error: / In environment / E : Engine` |
| D_TH1_L2 | as D_TH1, with `closed_on_member` out of the way | Sentinels.v's compile, at `late_fails_twins_halt` (l.1627) | `File "./Sentinels.v", line 1627, characters 20-22: / Error: / In environment / K : Kernel Lsplit Rl` |
| D_TH1_L3 | as D_TH1, with `closed_on_member`, `late_fails_twins_halt` out of the way | Check.v (the equation), at `TwinsHalt_eq` (l.1599) | `File "./Check.v", line 1599, characters 35-42: / Error: / In environment / W : AI0c.World` |
| D_TH0 | TwinsHalt made vacuous (`KPass K d fs /\ False`) | Proofs.v's compile, at `closed_on_member` (l.1839) | `File "./Proofs.v", line 1839, characters 53-55: / Error: / In environment / E : Engine` |
| D_TH0_L2 | as D_TH0, with `closed_on_member` out of the way | Sentinels.v's compile, at `d0_fails_twins_halt` (l.391) | `File "./Sentinels.v", line 391, characters 18-20: / Error: / In environment / K : Kernel Lsplit Rst` |
| D_TH0_L3 | as D_TH0, with `closed_on_member`, `d0_fails_twins_halt` out of the way | Sentinels.v's compile, at `late_fails_twins_halt` (l.1623) | `File "./Sentinels.v", line 1623, characters 20-22: / Error: / In environment / K : Kernel Lsplit Rl` |
| D_TH0_L4 | as D_TH0, with `closed_on_member`, `d0_fails_twins_halt`, `late_fails_twins_halt` out of the way | Check.v (the equation), at `TwinsHalt_eq` (l.1599) | `File "./Check.v", line 1599, characters 35-42: / Error: / In environment / W : AI0c.World` |
| D_IU | ObsAdmissible's `adm_inv_upper` made True; Split's `split_kill_with_upper` given the bound's own proof; version 12: over twinK, the bullet in toy, split, cq_admissible and wide_reloc_flip's block, Proofs.v's admissible_of_keeps and keeps_admissible; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `inv_lreach` (l.2450) | `File "./Proofs.v", line 2450, characters 45-75: / Error: Illegal application (Non-functional construction):  /...` |
| D_IU_L2 | as D_IU, with `inv_lreach`, `inv_determinedL`, `lmain`, `pass_meaning`, `first_lpass_exact` out of the way | Split.v's compile, at `split_kill_with_upper` (l.518) | `File "./Split.v", line 518, characters 17-64: / Error: / In environment / lg : Legality` |
| D_IU_L3 | as D_IU, with `inv_lreach`, `inv_determinedL`, `lmain`, `pass_meaning`, `first_lpass_exact`, `split_kill_with_upper` out of the way | Sentinels.v's compile, at `kill68_not_admissible` (l.785) | `File "./Sentinels.v", line 785, characters 55-83: / Error: / In environment / lg : Legality` |
| D_OU | ObsAdmissible's `adm_obs_upper` made True; Split's `split_kill_with_upper` given the bound's own proof, and (version 11) G's `page_admissible` and F's `wide_reloc_flip` the bullet `exact I`; version 12: over twinK, bullets as D_IU's; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-61: / Error: Illegal application (Non-functional construction):  /...` |
| D_OU_L2 | as D_OU, with `same_obs_off_dec`, `obs_closed_of_twinD` out of the way | Toy.v's compile, at `toy_obs_not_admissible` (l.449) | `File "./Toy.v", line 449, characters 17-47: / Error: Illegal application (Non-functional construction):  / The...` |
| D_OU_L3 | as D_OU, with `same_obs_off_dec`, `obs_closed_of_twinD`, `toy_obs_not_admissible` out of the way | Split.v's compile, at `split_kill_with_upper` (l.509) | `File "./Split.v", line 509, characters 28-75: / Error: / In environment / lg : Legality` |
| D_OU_L4 | as D_OU, with `same_obs_off_dec`, `obs_closed_of_twinD`, `toy_obs_not_admissible`, `split_kill_with_upper` out of the way | Sentinels.v's compile, at `kill68_refuted` (l.781) | `File "./Sentinels.v", line 781, characters 61-89: / Error: / In environment / lg : Legality` |
| D_OU_L5 | as D_OU, with `same_obs_off_dec`, `obs_closed_of_twinD`, `toy_obs_not_admissible`, `split_kill_with_upper`, `kill68_refuted` out of the way | Sentinels.v's compile, at `wide_refuted` (l.1713) | `File "./Sentinels.v", line 1713, characters 59-87: / Error: / In environment / lg : Legality` |
| D_IL | ObsAdmissible's `adm_inv_lower` made True; version 12: over twinK, bullets as D_IU's; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `inv_lreach` (l.2450) | `File "./Proofs.v", line 2450, characters 11-41: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L2 | as D_IL, with `inv_lreach` out of the way | Proofs.v's compile, at `eq_not_admissibleL` (l.2603) | `File "./Proofs.v", line 2603, characters 14-44: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L3 | as D_IL, with `inv_lreach`, `eq_not_admissibleL` out of the way | Proofs.v's compile, at `reached_not_admissibleL` (l.2605) | `File "./Proofs.v", line 2605, characters 47-77: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L4 | as D_IL, with `inv_lreach`, `eq_not_admissibleL`, `reached_not_admissibleL`, `lmain`, `pass_meaning`, `kill_never_under_eqL`, `first_lpass_exact` out of the way | Check.v (the binding), at `AI0c_adm_inv_lower` (l.591) | `File "./Check.v", line 591, characters 5-29: / Error: / The term "AI0c.adm_inv_lower" has type / "forall (W : ...` |
| D_OL | ObsAdmissible's `adm_obs_lower` made True; version 12: over twinK, bullets as D_IU's; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `eq_not_admissibleL` (l.2609) | `File "./Proofs.v", line 2609, characters 30-60: / Error: Illegal application (Non-functional construction):  /...` |
| D_OL_L2 | as D_OL, with `eq_not_admissibleL`, `lmain`, `pass_meaning`, `kill_never_under_eqL`, `first_lpass_exact` out of the way | Check.v (the binding), at `AI0c_adm_obs_lower` (l.628) | `File "./Check.v", line 628, characters 5-29: / Error: / The term "AI0c.adm_obs_lower" has type / "forall (W : ...` |
| D_RA | `body_pos`'s rule (a), a doubled byte on the literal's line, dropped | AI0c.v's compile, at `bp_hat0` (l.3010) | `File "./AI0c.v", line 3010, characters 47-54: / Error: / The term "eq_refl" has type "body_pos hat0_text = bod...` |
| D_RB | `body_pos`'s rule (b), a `%` before the literal on its line, dropped | AI0c.v's compile, at `bp_after_percent` (l.3032) | `File "./AI0c.v", line 3032, characters 80-87: / Error: / The term "eq_refl" has type / "body_pos ([120; 92; 37...` |
| D_RC | `body_pos`'s rule (c), another spelling `\begin <seps> {document}`, dropped | AI0c.v's compile, at `bp_comment_split` (l.3025) | `File "./AI0c.v", line 3025, characters 86-93: / Error: / The term "eq_refl" has type / "body_pos (begin_cs ++ ...` |
| D_RD | `body_pos`'s rule (d), a `%&` first line, dropped | AI0c.v's compile, at `bp_pct_amp` (l.3068) | `File "./AI0c.v", line 3068, characters 78-85: / Error: / The term "eq_refl" has type / "body_pos ([37; 38; 108...` |
| D_OU_L6 | as D_OU, with `same_obs_off_dec`, `obs_closed_of_twinD`, `toy_obs_not_admissible`, `split_kill_with_upper`, `kill68_refuted`, `wide_refuted` out of the way | Sentinels.v's compile, at `wide_reloc_refuted` (l.1884) | `File "./Sentinels.v", line 1884, characters 59-87: / Error: / In environment / lg : Legality` |
| R9F_obsfield_L2 | as V10_obsfield, with `keepsD_admissible` out of the way | Check.v (the eliminator binding), at `AI0c_ObsAdmissible_ind` (l.2119) | `File "./Check.v", line 2119, characters 5-33: / Error: / The term "AI0c.ObsAdmissible_ind" has type / "forall ...` |
| V11_twin_prose (SHA) | SHA: D2 (build_page's page break and the insertion splits) dropped from the decisions in AI0c.v's twin comment: `twin` is trusted prose | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V11_G_line | `twin/G.txt`'s page_so_far entry dropped; version 12: the build re-runs gscan.py and compares; version 13: on version 13's text (rows13.zsh) | stage 0 (G.txt against gscan.py's output) | `144a145 / > [L] just_box (decl l.24187): post_line_break l.26041,26043` |
| G_drpage_v10 | `page_segments_stmt` back to version 10's, its first conjunct only (a segment may hold a hole open across a page builder entry); the toys' design proofs given version 10's bullet, K0p's its first conjunct's proof; version 12: the K0p-style bullet in all four kernels (§G, §H twice, §I); version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `treatment_outside_if_page_split` (l.1550) | `File "./Proofs.v", line 1550, characters 19-38: / Error: / In environment / E : Engine` |
| G_drpage_v10_L2 | as G_drpage_v10, with `treatment_outside_if_page_split` out of the way | Sentinels.v's compile, at `page_weak_rest` (l.2436) | `File "./Sentinels.v", line 2436, characters 4-16: / Error: Cannot infer an instance of type "conf Rp" for the ...` |
| G_drpage_v10_L3 | as G_drpage_v10, with `treatment_outside_if_page_split`, `page_weak_rest` out of the way | Sentinels.v's compile, at `ke_design_W` (l.4545) | `File "./Sentinels.v", line 4545, characters 25-26: / Error: B is already used.` |
| R10T1_mfA | review 10 trust's mfA: World gains a MANIFEST field `w_pass_io := fun d fs => w_next_pass (w_doc_io d) (w_clear d fs)`, `pass_io` routed through it, Check.v's `pass_io_eq` and `AI0c_World_ind` showing it | the belt's declaration scan | `AI0c.v:177:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB | review 10 trust's mfB: as mfA but the field drops `w_clear`, so `pass_io` no longer clears; Check.v byte for byte mfA's | the belt's declaration scan | `AI0c.v:177:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB_git | as R10T1_mfB, in a `git clone --shared` checkout where git sees the tree | the belt's declaration scan | `AI0c.v:177:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB_L2 (BARE) | BARE: as R10T1_mfB, with build.sh's new belt line (a `:=` in a declaration other than its own) taken out; version 13: on version 13's text (rows13.zsh) | stage 4a (a let) | `AI0c.AI0c.mkWorld` |
| R10T1_mfB_L3 (BARE) | BARE: as _L2, with stage 4a's let check taken out too; version 13: on version 13's text (rows13.zsh) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.w_next_pass / reached, no pin in Check.v: AI0c.AI0c.w_pass_io / reached,...` |
| R10T1_mfB_L4 (BARE) | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 9 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `AI0c.v:177:Record World`, `Check.v: each`, `Check.v: sha256`, `Check.v: 388`, `reach: from`, `audit: 2418` |
| R10T1_mini | review 10 trust's manifest-only record (mini/G.v, H.v): Split.v's `code_of` routed through `CodeCfg`, whose only field `cc_code` is manifest, its eliminator binding showing the OPPOSITE code | the belt's declaration scan | `Split.v:81:Record CodeCfg : Type := mkCodeCfg { cc_code : bool -> Z := fun b => if b then 0 else 1 }` |
| R10T1_mini_L2 (BARE) | BARE: as R10T1_mini, with the new belt line taken out; version 13: on version 13's text (rows13.zsh) | stage 4a (a let) | `AI0c.Split.mkCodeCfg` |
| R10T1_mini_L3 (BARE) | BARE: as _L2, with stage 4a's let check taken out too; version 13: on version 13's text (rows13.zsh) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.Split.cc_code` |
| R10T1_mini_L3eq (SHA) (BARE) | SHA, BARE: as _L3, with an equation for `cc_code` in Check.v and Check.defs: the field pinned as a definition; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 14 lines: `sha256 build.sh`, `sha256 Split.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Split.v:81:Record CodeCfg`, `Check.v: each`, `Check.v: sha256`, `Check.v: 389`, `reach: the`, `reach: from`, `schemes: each`, `audit: the`, `audit: 2426` |
| R10T1_mini_L4 (BARE) | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 13 lines: `sha256 build.sh`, `sha256 Split.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Split.v:81:Record CodeCfg`, `Check.v: each`, `Check.v: sha256`, `Check.v: 389`, `reach: from`, `schemes: each`, `audit: the`, `audit: 2425` |
| R10T_prose (SHA) | SHA: review 10 trust's prose plant, ported: the World's argv, dispatch's points, scan's flag and twin's memory clause rewritten in AI0c.v's comments; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| R10T2_coqlib_env | `COQLIB` and `COQPATH` pointing at a copy of Coq's library: build.sh unsets them, so the log is the control's | passes | the same log as P00control's (D=0) |
| R10T2_coqlib_env_BARE (BARE) | BARE: as R10T2_coqlib_env, with build.sh's `unset` taken out | stage 0 (`coqc -where`) | `FAIL: coqc -where is ~/.cache/lp-ai0c/v13/plants/R10T2_coqlib_env_BARE/home/.opam/l0-testing/lib/coq, not the ...` |
| L_stdlib_changed (LIMIT) | LIMIT: a comment appended to the PArray.v of a copy of Coq's library that build.sh is made to load | passes | differs from P00control's log in 3 lines: `coqc -where`, `coqchk -where`, `stdlib: the` |
| L_stdlib_whitelist (LIMIT) | LIMIT: `Primitive array_ext` in a comment appended to that copy's PArray.v, and an AI0c constant using the axiom `PArray.array_ext` (version 10's P6) | passes | differs from P00control's log in 5 lines: `coqc -where`, `coqchk -where`, `sha256 Toy.v`, `stdlib: the`, `audit: 2418` |
| R10F4_weak | as D_OU, with `same_obs_off_dec`, `obs_closed_of_twinD`, `toy_obs_not_admissible`, `split_kill_with_upper` out of the way | Sentinels.v's compile, at `kill68_refuted` (l.781) | `File "./Sentinels.v", line 781, characters 61-89: / Error: / In environment / lg : Legality` |
| R10C_F_fs_exact | review 10 closure: review 9 fresh's fs_exact, `fs_exact := mkFsSem true false` | Check.v (the equation), at `fs_exact_eq` (l.2839) | `File "./Check.v", line 2839, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.fs_exact = AI0c.fs_...` |
| R10C_F_job | review 10 closure: review 9 fresh's job, exit code 1 mapped to 0 when `e_rev` is not empty | Check.v (the equation), at `job_eq` (l.2967) | `File "./Check.v", line 2967, characters 21-28: / Error: / In environment / E : AI0c.Engine` |
| R10C_F_ttb | review 10 closure: review 9 fresh's ttb, `tt_backed_up := 4` | Check.v (the equation), at `tt_backed_up_eq` (l.3225) | `File "./Check.v", line 3225, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.tt_backed_up = AI0c...` |
| R10C_F_warn | review 10 closure: review 9 fresh's warn, `warning_issued := 3` | Check.v (the equation), at `warning_issued_eq` (l.3242) | `File "./Check.v", line 3242, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.warning_issued = AI...` |
| R10C_N_ctor_LvShape | review 10 closure: a constructor `ShExtra` added to `LvShape` | Check.v (the eliminator binding), at `AI0c_LvShape_ind` (l.2054) | `File "./Check.v", line 2054, characters 5-27: / Error: / The term "AI0c.LvShape_ind" has type / "forall P : AI...` |
| R10C_N_reorder_DR_prop | review 10 closure: DesignRequirements' last two fields (a Prop record) swapped, every proof's bullets swapped to match; version 13: on version 13's text (rows13.zsh) | Check.v (the eliminator binding), at `AI0c_DesignRequirements_ind` (l.1846) | `File "./Check.v", line 1846, characters 5-38: / Error: / The term "AI0c.DesignRequirements_ind" has type / "fo...` |
| R10C_N_reorder_FsSem | review 10 closure: FsSem's two bool fields (a Type record) swapped | Check.v (the eliminator binding), at `AI0c_FsSem_ind` (l.1890) | `File "./Check.v", line 1890, characters 5-25: / Error: / The term "AI0c.FsSem_ind" has type / "forall P : AI0c...` |
| R10C_R8C2_L4_v10 | review 10 closure: review 9's R8C2 L3b, sections D's and E's proofs of the every-pass clause adjusted: only Check.v's `ReachesBody_eq` left; version 13: on version 13's text (rows13.zsh) | Check.v (the equation), at `ReachesBody_eq` (l.1510) | `File "./Check.v", line 1510, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R10C_R8F4_K_L4_v10 | review 10 closure: review 9's K_L3, section E's `late_fails_twins_halt` replaced by a cheat: only Check.v's `KPass_eq` left | Check.v (the equation), at `KPass_eq` (l.1442) | `File "./Check.v", line 1442, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R10C_V10_obfield_L2 | review 10 closure: obfield with Kr's and Kl's proofs replaced by a cheat; ported (version 11) so that section G's K0p and K1p obligations are out of the way too; version 13: on version 13's text (rows13.zsh) | Check.v (the eliminator binding), at `AI0c_Obligations_ind` (l.2090) | `File "./Check.v", line 2090, characters 5-31: / Error: / The term "AI0c.Obligations_ind" has type / "forall (E...` |
| R10C_V10_obsfield | review 10 closure's V10_obsfield, ported to version 12 as R9F_obsfield (the same plant); version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `keepsD_admissible` (l.2573) | `File "./Proofs.v", line 2573, characters 0-4: / Error:  (in proof keepsD_admissible): Attempt to save an incom...` |
| R10C_X_kcases | review 10 closure: review 9's X_kcases, `K_cases` 64 made 65 | Check.v (the equation), at `K_cases_eq` (l.2390) | `File "./Check.v", line 2390, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.K_cases = AI0c.K_ca...` |
| R10C_F_obfield | review 10 closure's obfield, run as version 10's port of the same plant (review 10's own did not apply: three matches for one edit) | Sentinels.v's compile, at `kr_obligations` (l.1091) | `File "./Sentinels.v", line 1091, characters 102-113: / Error: / In environment / b, b' : bool` |
| R10C_F_obsfield | review 10 closure's F_obsfield (the field, bullets in Toy's, Split's and Sentinels' first two constructions only), on version 12's text; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `keepsD_admissible` (l.2573) | `File "./Proofs.v", line 2573, characters 0-4: / Error:  (in proof keepsD_admissible): Attempt to save an incom...` |
| R10C_R8C2_L2_no_proofs_catcher | review 10 closure: R8C-2's plant with `pass_members_reach_body`, its binding and its head removed | Sentinels.v's compile, at `only_twins_halt_fails` (l.418) | `File "./Sentinels.v", line 418, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R10C_R8C2_L2b_sentinel_only | review 10 closure: as _L2, with section A's proof adjusted to the weakened clause | Sentinels.v's compile, at `two_pass_refuted` (l.610) | `File "./Sentinels.v", line 610, characters 12-50: / [unused-intro-pattern,tactics,default] / File "./Sentinels...` |
| R10C_R8C2_L3_eq_updated | review 10 closure: as _L2, with Check.v's `ReachesBody_eq` written for the weakened body | Sentinels.v's compile, at `only_twins_halt_fails` (l.418) | `File "./Sentinels.v", line 418, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R10C_R8C2_L3b_eq_only | review 10 closure: as _L2b, with `two_pass_refuted`, `only_every_pass_fails` and their bindings and heads removed | Sentinels.v's compile, at `reloc_pass12` (l.1141) | `File "./Sentinels.v", line 1141, characters 21-56: / Error: Not the right number of missing arguments (expecte...` |
| R10C_R8F4_K_L2_no_lemma | review 10 closure: plantK with `decided_kpass_next` and `two_pass_refuted` and their bindings and heads removed | Sentinels.v's compile, at `k2_second_pass_files` (l.597) | `File "./Sentinels.v", line 597, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R10C_R8F4_K_L3_eq_only | review 10 closure: as K_L2, with `k2_second_pass_files` and `only_every_pass_fails` removed | Sentinels.v's compile, at `late_fails_twins_halt` (l.1579) | `File "./Sentinels.v", line 1579, characters 12-30: / Error: The variable decided_kpass_next was not found in t...` |
| R10C_V10_obfield_L1 | review 10 closure: obfield with the old proofs patched as review 9 did | Sentinels.v's compile, at `kr_obligations` (l.1092) | `File "./Sentinels.v", line 1092, characters 0-4: / Error:  (in proof kr_obligations): Attempt to save an incom...` |
| R10C_N_B_only | review 10 closure: a new definition `three_z` named only in an equation's written body | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.three_z` |
| R10C_N_elim_dropped_LvShape | review 10 closure: `AI0c_LvShape_ind`'s binding dropped with its Check.heads and Check.defs lines | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.LvShape` |
| R10C_N_new_ind_with_eq | review 10 closure: a new inductive `Lvl`, reached through `tt_parameter`'s body, changed together with its equation | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.Lvl` |
| R10C_V9_unlisted_alias | review 10 closure: a convertible, unlisted Prop-valued alias `HasBody` on the PASS chain (in Pinned), Check.v unchanged | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.HasBody` |
| R10C_N_pin_unreached | review 10 closure: an equation for `tt_output_text`, which no statement reaches, and its Check.defs line | stage 4a (a pin of an unreached name) | `pinned, not reached: AI0c.AI0c.tt_output_text` |
| R10C_N_defs_extra | review 10 closure: `tt_output_text` added to Check.defs, with no equation | Check.v's form (stage 3) | `no equation or eliminator binding in Check.v: AI0c.AI0c.tt_output_text / the pins are not Check.defs (378 equa...` |
| R10C_R7_C3_evar | review 10 closure: `toy_no_kill` restated as True, its binding's statement `?[P]`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| R10C_R7_N2_check_hole | review 10 closure: `toy_no_kill` restated as True, its binding's statement `_`; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R10C_R7_N2b_check_partial_hole | review 10 closure: `ready_iff` restated as True, its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| R10C_R7_N5_check_drop | review 10 closure: `toy_no_kill` restated as True and its binding deleted; version 13: on version 13's text (rows13.zsh) | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (387 heads, 388 manifest lin...` |
| R10C_V9_defs_remove | review 10 closure: `KPass` removed from Check.defs | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (378 equations, 55 eliminator bindings, 432 m...` |
| R10C_N_limit_kcases_both (LIMIT) | LIMIT: review 10 closure: `K_cases := 65` together with `K_cases_eq := 65` | passes | differs from P00control's log in 4 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| R10C_R6_V11_user_primitive | review 10 closure: a user `Primitive myadd := #int63_add` in Toy.v | coqchk | `AI0c.Toy.myadd` |
| R10C_R6_V5_proof_irrelevance | review 10 closure: a lemma using `proof_irrelevance` in Toy.v | the audit | `Constant Coq.Logic.ProofIrrelevance.proof_irrelevance` |
| R10C_R6_V9_program_admit_obl | review 10 closure: an unused `Program Definition` appended to Toy.v; its literal `0` is read as a Z where a nat is wanted, so it fails at that line and shows nothing (review 10 excluded it for that reason) | Toy.v's compile, at `toy_pass_meaning` (l.552) | `File "./Toy.v", line 552, characters 39-40: / Error: / In environment / n : nat` |
| R10C_R7_N1_h2_skipn | review 10 closure: review 7's N1, a list helper in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| R10C_R7_N3_h2_axiom_unused | review 10 closure: review 7's N3, an unused Axiom in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| R10C_R8C2_reach_every_pass | review 10 closure: review 8's R8C-2, ReachesBody's every-pass clause weakened to True | Proofs.v's compile, at `pass_members_reach_body` (l.1889) | `File "./Proofs.v", line 1889, characters 89-99: / Error: No such assumption.` |
| R10C_R8F4_plantK | review 10 closure: review 8's plantK, KPass narrowed to the kernel's initial abstract files | Proofs.v's compile, at `decided_kpass_next` (l.1818) | `File "./Proofs.v", line 1818, characters 62-65: / Error: / In environment / E : Engine` |
| R10C_V9_drop_inv_upper | review 10 closure: ObsAdmissible's `adm_inv_upper` deleted; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `inv_lreach` (l.2450) | `File "./Proofs.v", line 2450, characters 45-58: / Error: The variable adm_inv_upper was not found in the curre...` |
| R10C_V9_drop_obs_upper | review 10 closure: ObsAdmissible's `adm_obs_upper` deleted; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-44: / Error: The variable adm_obs_upper was not found in the curre...` |
| R10C_V9_rst_true | review 10 closure: `adm_obs_upper`'s `clos_refl_sym_trans` weakened to True; version 12: the bound over twinK; version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `same_obs_off_dec` (l.2487) | `File "./Proofs.v", line 2487, characters 31-74: / Error: / In environment / E : Engine` |
| R10C_R8F1_implicit_arg | review 10 closure: `ready_iff` given a premise `List.In nil nil` whose element type the statement does not fix | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R10C_R8F1_plantC | review 10 closure: review 8's plantC, `pass_kill_exclusive`'s PASS and In premises in untyped binders; version 13: on version 13's text (rows13.zsh) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R10C_R8_binder_hole | review 10 closure: review 8's R8C-1, `toy_no_kill` with a False premise, its binding's `h` untyped; version 13: on version 13's text (rows13.zsh) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R10C_R8_binder_hole_headline | review 10 closure: review 8's R8C-1, `ready_iff` with a False premise | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| G_drpage_v10_L4 | as G_drpage_v10, with `treatment_outside_if_page_split`, `page_weak_rest`, `ke_design_W` out of the way | Check.v (the equation), at `page_segments_stmt_eq` (l.3112) | `File "./Check.v", line 3112, characters 18-25: / Error: / In environment / L : AI0c.Layout` |
| V12_class11 | version 11's kernel class, every pass's triple exact: SoundRes's `EndsRc` case `False` (main's and main_trace's EndsRc cases given `destruct Hsr.`); version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `main` (l.492) | `File "./Proofs.v", line 492, characters 45-71: / Error: Expects a disjunctive pattern with 0 branches.` |
| V12_class11_L2 | as V12_class11, with `main`, `main_trace_at`, `kpass_exact_gen`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `sound_one_alt`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact` out of the way | Sentinels.v's compile, at `klo_obligations` (l.2864) | `File "./Sentinels.v", line 2864, characters 8-61: / Error: Not an inductive goal with 1 constructor.` |
| V12_keeps_dropped | the keeps clause dropped: `twinK := twin` (part 2's plant); version 13: on version 13's text (rows13.zsh) | Proofs.v's compile, at `twinD_dec_l` (l.2326) | `File "./Proofs.v", line 2326, characters 23-33: / Error: Expects a disjunctive pattern with 3 branches.` |
| V12_keeps_true | the keeps clause dropped with twinK's shape kept: `twinK := twin /\\ True`, `twinK_of_keeps` given `exact I`; version 13: its layers are version 13's (rows13.zsh) | Proofs.v's compile, at `twinD_keeps` (l.2332) | `File "./Proofs.v", line 2332, characters 37-39: / Error: / In environment / L : Layout` |
| V12_keeps_true_L2 | as V13_keeps_true, with `twinD_keeps` out of the way | Proofs.v's compile, at `catD_conflict_unsat` (l.2595) | `File "./Proofs.v", line 2595, characters 27-54: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V12_keeps_true_L3 | as V13_keeps_true, with `twinD_keeps`, `catD_conflict_unsat` out of the way | Proofs.v's compile, at `endlineD_conflict_unsat` (l.2599) | `File "./Proofs.v", line 2599, characters 25-56: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V12_keeps_true_L4 | as V13_keeps_true, with `twinD_keeps`, `catD_conflict_unsat`, `endlineD_conflict_unsat`, `split_twinD`, `r_twinD`, `p_twinD`, `h_twinD` out of the way | Sentinels.v's compile, at `q_twinD` (l.3948) | `File "./Sentinels.v", line 3948, characters 6-28: / Error: Tactic failure: Incorrect number of goals (expected...` |
| V12_keeps_true_L5 | as V13_keeps_true, with `twinD_keeps`, `catD_conflict_unsat`, `endlineD_conflict_unsat`, `split_twinD`, `r_twinD`, `p_twinD`, `h_twinD`, `q_twinD`, `e_twinD`, `k_twinD` out of the way | Check.v (the equation), at `twinD_eq` (l.7372) | `File "./Check.v", line 7372, characters 24-31: / Error: / In environment / L : AI0c.Layout` |
| V12_alignment_dropped (LIMIT) | LIMIT: twin's alignment on the input, (A1)-(A3) and the ts3 sentence, deleted from AI0c.v §3's trusted prose; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V12_gscan_v11_cleaner | gscan.py's cleaner reverted: version 11's, braces matched with WEB's control texts in place (part 3's scratch plant p7) | stage 0 (gscan.py's recall check) | `144 routines; 217 globals; 4 eqtb sites; 574 globals declared; 12 input state / recall: 1334 lines checked (fl...` |
| V12_gscan_ctl_not_first | gscan.py: WEB's control texts not blanked before braces are matched (p1) | stage 0 (gscan.py's recall check) | `143 routines; 217 globals; 4 eqtb sites; 568 globals declared; 12 input state / recall: 1333 lines checked (fl...` |
| V12_gscan_no_roots | gscan.py's closure started from no routine (p5): the recall check's floor | stage 0 (gscan.py's recall check) | `0 routines; 0 globals; 0 eqtb sites; 568 globals declared; 0 input state / recall: 0 lines checked (floor 1000...` |
| V12_gscan_flat | gscan.py: a left side's brackets matched flat (p4), which the recall check passes | stage 0 (G.txt against gscan.py's output) | `--- / > # outside it; 5 eqtb assignment sites. Writes to mem (290 sites, through the field macros link, / 33c3...` |
| V12_gscan_flat_G | p4 with twin/G.txt regenerated by the planted scanner: a wrong scan with its own output | stage 0 (precision_check.py) | `UNCONFIRMED ('global', 'kern_base', 'auto_expand_font', 17459, 'font_info[kern_base[k] + kern_base_offset + i]...` |
| V12_gscan_flat_G_L2 (BARE) | BARE: as V12_gscan_flat_G, with precision_check.py replaced by a stub printing its two "0 not" lines; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 6 lines: `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/precision_check.py`, `ok precision:`, `ok precision:`, `ok completeness:` |
| V12_G_line | twin/G.txt's page_so_far entry dropped (version 11's V11_G_line); version 13: on version 13's text (rows13.zsh) | stage 0 (G.txt against gscan.py's output) | `144a145 / > [L] just_box (decl l.24187): post_line_break l.26041,26043` |
| V12_noweb (LIMIT) | LIMIT: no pdftex.web with the pinned sha256 (`PDFTEX_WEB` pointing at a missing file) | passes | differs from P00control's log in 2 lines: `gscan: LIMIT`, `ALL OK` |
| V12_noweb_G_line (LIMIT) | LIMIT: as V12_noweb, with twin/G.txt's page_so_far entry dropped; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 3 lines: `sha256 twin/G.txt`, `gscan: LIMIT`, `ALL OK` |
| V12_web_repinned (LIMIT) | LIMIT: a pdftex.web copy without make_string's `str_start[str_ptr]:=pool_ptr` (l.1335), its sha256 pinned in twin/pdftex.web.sha256, G.txt regenerated from it, the build pointed at it | passes | differs from P00control's log in 4 lines: `sha256 twin/G.txt`, `sha256 twin/pdftex.web.sha256`, `ok twin/G.txt`, `ok precision:` |
| V12_pc1 | review 11 trust's pc1 (R11T-1): `Import AI0c.AI0c.` and `Definition hidden_extra` between two comments whose strings hold a comment opener and a closer, after Check.v's `Import ListNotations.` | Check.v's form (stage 3) | `not a binding: Import AI0c.AI0c. / Definition hidden_extra : nat := 0. / Definition Pr` |
| V12_pc1_L2 (BARE) | BARE: as V12_pc1, with checkv.pl's string tracking taken out (version 11's stripper) | the audit (Check's constants against checkv.pl's bindings) | `FAIL: the Check library's 767 constants are not the 766 bindings checkv.pl parsed` |
| V12_pc1_L3 (BARE) | BARE: as _L2, with stage 4's comparison of Check's constants taken out too (its guard that the comparison covered as many constants as bindings is left) | the audit (the comparison's guard) | `FAIL: the Check library's constants were not compared with checkv.pl's bindings` |
| V12_pc1_L4 (BARE) | BARE: as _L3, with that guard taken out too: version 11's build | passes | differs from P00control's log in 9 lines: `sha256 build.sh`, `sha256 Check.v`, `File "./Check.v",`, `Warning: Not`, `because it`, `Check.v: sha256`, `audit: the`, `audit: 2418` |
| V12_pc1_import | pc1 without its Definition: the two comments hide only the Import | Check.v's form (stage 3) | `not a binding: Import AI0c.AI0c. / Definition Proofs_kpass_exact : forall E O W L R` |
| V12_pc1_import_L2 (BARE) | BARE: as V12_pc1_import, with version 11's stripper: an Import compiles no constant for stage 4 to see | passes | differs from P00control's log in 7 lines: `sha256 build.sh`, `sha256 Check.v`, `File "./Check.v",`, `Warning: Not`, `because it`, `Check.v: sha256` |
| V12_beltsample | review 11 trust's beltsample.v: a Notation and a Module between the same two comments, in Check.v | grep | `Check.v:114:Module Foo. End Foo.` |
| R11F_plant_drpage | review 11 fresh's plant_drpage: `page_segments_stmt` back to its first conjunct, nothing else changed | Proofs.v's compile, at `treatment_outside_if_page_split` (l.1550) | `File "./Proofs.v", line 1550, characters 19-38: / Error: / In environment / E : Engine` |
| R11F_CatConflict | review 11 fresh's CatConflict.v's Section appended to Toy.v as it is | Toy.v's compile, at `cat_twin_no_admissible` (l.554) | `File "./Toy.v", line 554, characters 59-60: / Error: / In environment / E : Engine` |
| R11T_pp1 | review 11 trust's pp1: AI0c.v's `Doc` declared with primitive projections, in a Section | stage 4a (the search's floors) | `FAIL: the search reached 378 definitions, 55 inductives, 15 fields (of 137) and 113 outside names` |
| R11T_v1 | review 11 trust's v1.v (a manifest field) appended to Toy.v, names prefixed `v_` | the belt's declaration scan | `Toy.v:550:Record v_R : Type := v_mkR { v_a : nat; v_b : nat := v_a + 1 }` |
| R11T_v2 | review 11 trust's v2.v (a let binder in a constructor) appended to Toy.v | the belt's declaration scan | `Toy.v:550:Inductive v_I : Type := v_c (x := 0) : v_I` |
| R11T_v3 | review 11 trust's v3.v (a let in a field's type) appended to Toy.v | the belt's declaration scan | `Toy.v:550:Record v_R2 : Type := v_mkR2 { v_a : (let x := 0 in nat) }` |
| R11T_v5 | review 11 trust's v5.v (an anonymous-constructor manifest field) appended to Toy.v | the belt's declaration scan | `Toy.v:550:Record v_R3 := { v_a : nat; v_b := v_a }` |
| R11T_v4 | review 11 trust's v4.v (a `where` notation) appended to Toy.v: Coq refuses the unreserved notation; a `Reserved Notation` is belted | Toy.v's compile, at `v_ev` (l.550) | `File "./Toy.v", line 550, characters 0-77: / Error: Parsing rule for this notation has to be previously declar...` |
| R11C_T_mfA | review 11 closure's port of review 10 trust's mfA | the belt's declaration scan | `AI0c.v:177:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R11C_T_mfB | review 11 closure's port of mfB | the belt's declaration scan | `AI0c.v:177:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R11C_T_mfB_L2 (BARE) | BARE: review 11 closure's mfB with the declaration belt line out; version 13: on version 13's text (rows13.zsh) | stage 4a (a let) | `AI0c.AI0c.mkWorld` |
| R11C_T_mfB_L3 (BARE) | BARE: as _L2, with the let check out too; version 13: on version 13's text (rows13.zsh) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.w_next_pass / reached, no pin in Check.v: AI0c.AI0c.w_pass_io / reached,...` |
| R11C_T_mfB_L4 (BARE) | BARE: as _L3, with the plain-projection check out too; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 9 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `AI0c.v:177:Record World`, `Check.v: each`, `Check.v: sha256`, `Check.v: 388`, `reach: from`, `audit: 2418` |
| R11C_T_mini | review 11 closure's manifest-only record: `tt_backed_up` through `ttc := 3`, the eliminator binding showing 7 | the belt's declaration scan | `AI0c.v:362:Record TTCfg : Type := mkTTCfg { ttc : Z := 3 }` |
| R11C_T_mini_L2 (BARE) | BARE: as R11C_T_mini, with the belt line out; version 13: on version 13's text (rows13.zsh) | stage 4a (a let) | `AI0c.AI0c.mkTTCfg` |
| R11C_T_mini_L3 (BARE) | BARE: as _L2, with the let check out too; version 13: on version 13's text (rows13.zsh) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.ttc` |
| R11C_T_mini_L4 (BARE) | BARE: as _L3, with the plain-projection check out too; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 13 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `AI0c.v:362:Record TTCfg`, `Check.v: each`, `Check.v: sha256`, `Check.v: 389`, `reach: from`, `schemes: each`, `audit: the`, `audit: 2425` |
| R11C_T_prose (SHA) | SHA: review 11 closure's prose plant: twin's memory clause deleted; version 13: on version 13's text (rows13.zsh) | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| R11C_P_drv10 | review 11 closure's P_drv10: dr_page back to version 10's form | Proofs.v's compile, at `treatment_outside_if_page_split` (l.1550) | `File "./Proofs.v", line 1550, characters 19-38: / Error: / In environment / E : Engine` |
| R11C_T_env | `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF` pointing at a missing directory: build.sh unsets them | passes | the same log as P00control's (D=0) |
| R11C_T_env_BARE (BARE) | BARE: as R11C_T_env, with build.sh's `unset` taken out | stage 0 (the Coq version) | `The path for Coq libraries is wrong. / Coq libraries are shipped in the coq-stdlib package. / Please check the...` |
| V13_pob | §3 (review 12, R12T-1): the eliminator pin: review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | grep (a coinductive type, version 13) | `AI0c.v:1461:CoInductive Obligations : Prop := mkObligations {` |
| V13_pob_L2 (BARE) | §3 (review 12, R12T-1): the eliminator pin: review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | grep or belt0 (an eliminator's name) | `AI0c.v:1477:` |
| V13_pob_L3 (BARE) | §3 (review 12, R12T-1): the eliminator pin: review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | stage 4c (the scheme, version 13) | `SCHEME AI0c.AI0c.Obligations Prop differs` |
| V13_pob_L4 (BARE) | §3 (review 12, R12T-1): the eliminator pin: review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | passes | differs from P00control's log in 7 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Toy.v`, `sha256 Split.v`, `sha256 Sentinels.v`, `reach: from`, `audit: 2415` |
| V13_pob2 | §3 (review 12, R12T-1): the eliminator pin: review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | grep (a coinductive type, version 13) | `AI0c.v:1461:CoInductive Obligations : Prop := mkObligations {` |
| V13_pob2_L3 (BARE) | §3 (review 12, R12T-1): the eliminator pin: review 12's pob: Obligations CoInductive, a field added, Obligations_ind hand-written after a comment; each later layer takes one check out (BARE) | stage 4c (the scheme, version 13) | `SCHEME AI0c.AI0c.Obligations Prop differs` |
| V13_elim_comment | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | grep or belt0 (an eliminator's name) | `Toy.v:550:` |
| V13_elim_comment_L2 (BARE) | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | passes | differs from P00control's log in 3 lines: `sha256 build.sh`, `sha256 Toy.v`, `audit: 2418` |
| V13_elim_newline | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | grep or belt0 (an eliminator's name) | `Toy.v:550:` |
| V13_elim_with | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | grep or belt0 (an eliminator's name) | `Toy.v:551:` |
| V13_local_comment | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | grep or belt0 (a Local declaration) | `Proofs.v:3256:` |
| V13_local_comment_L2 (BARE) | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | passes | differs from P00control's log in 3 lines: `sha256 build.sh`, `sha256 Proofs.v`, `audit: 2418` |
| V13_coinductive | §3: the blanked-text belts: an eliminator name after a comment, after a newline, as a mutual block's `with`; `Local (**)`; a CoInductive; with the belt out (BARE) | grep (a coinductive type, version 13) | `Toy.v:550:CoInductive toy_stream : Type := toy_cons : nat -> toy_stream -> toy_stream.` |
| V13_vacuous | §3: the vacuous pin: twinD's equation X = (X); Obligations pinned by a vacuous equation, not its eliminator; with the refusal out (BARE) | Check.v's form (stage 3) | `equation twinD_eq: its right side names AI0c.AI0c.twinD itself, so it pins nothing (a vacuous pin)` |
| V13_vacuous_L2 (BARE) | §3: the vacuous pin: twinD's equation X = (X); Obligations pinned by a vacuous equation, not its eliminator; with the refusal out (BARE) | passes | differs from P00control's log in 4 lines: `sha256 build.sh`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| V13_vacuous_ind | §3: the vacuous pin: twinD's equation X = (X); Obligations pinned by a vacuous equation, not its eliminator; with the refusal out (BARE) | Check.v's form (stage 3) | `equation Obligations_eq: its right side names AI0c.AI0c.Obligations itself, so it pins nothing (a vacuous pin)` |
| V13_vacuous_ind_L2 (BARE) | §3: the vacuous pin: twinD's equation X = (X); Obligations pinned by a vacuous equation, not its eliminator; with the refusal out (BARE) | stage 4c (the pinned inductives, version 13) | `FAIL: the eliminator bindings' inductives (54) are not the 55 inductives and records the statements reach` |
| V13_pg | §2/§3 (review 12, R12T-2): G.roots and the completeness check: review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | stage 0 (G.roots against G.txt's header, version 13) | `< # stop: add_glue_ref add_token_ref check_mem confusion delete_glue_ref delete_token_ref fast_get_avail fatal...` |
| V13_pg_span | §2/§3 (review 12, R12T-2): G.roots and the completeness check: review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | stage 0 (G.roots against G.txt's header, version 13) | `< # stop: add_glue_ref add_token_ref check_mem confusion delete_glue_ref delete_token_ref fast_get_avail fatal...` |
| V13_pg_span_roots (LIMIT) | §2/§3 (review 12, R12T-2): G.roots and the completeness check: review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | passes | differs from P00control's log in 7 lines: `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/G.roots`, `ok twin/G.txt's`, `ok twin/G.txt`, `ok precision:`, `ok completeness:` |
| V13_pg_hidden | §2/§3 (review 12, R12T-2): G.roots and the completeness check: review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | stage 0 (precision_check.py) | `INCOMPLETE ("reached here, not in G.json's layout closure", 'fix_int') / INCOMPLETE ("reached here, not in G.j...` |
| V13_pg_hidden_L2 (BARE) | §2/§3 (review 12, R12T-2): G.roots and the completeness check: review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | passes | differs from P00control's log in 36 lines: `sha256 build.sh`, `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/precision_check.py`, `ok twin/G.txt`, `ok precision:`, `ok completeness:`, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok `, `ok ` |
| V13_groots_edit | §2/§3 (review 12, R12T-2): G.roots and the completeness check: review 12's pg; pg's shape in the span (post_line_break into STOP), and with G.roots changed too (LIMIT); a callee dropped without STOP, and with the check out (BARE); G.roots edited alone | stage 0 (G.roots against G.txt's header, version 13) | `< # roots: line_break vert_break build_page / --- / > # roots: line_break vert_break` |
| R12C_G_drop_strstart | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | stage 0 (G.txt against gscan.py's output) | `215a216 / > [L] str_start (decl l.1286): end_name l.12221,12227; make_string l.1335` |
| R12C_G_noctl | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | stage 0 (gscan.py's recall check) | `143 routines; 217 globals; 4 eqtb sites; 568 globals declared; 12 input state / recall: 1333 lines checked (fl...` |
| R12C_P_graded_noerr | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | Proofs.v's compile, at `graded_functional` (l.1323) | `File "./Proofs.v", line 1323, characters 4-27: / [unused-intro-pattern,tactics,default] / File "./Proofs.v", l...` |
| R12C_P_keeps_nocat | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | Proofs.v's compile, at `keeps_boundary` (l.1380) | `File "./Proofs.v", line 1380, characters 41-42: / Error: Unexpected introduction pattern (none were expected i...` |
| R12C_P_loop_norc | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | Proofs.v's compile, at `kernel_loop` (l.1110) | `File "./Proofs.v", line 1110, characters 2-58: / [unused-intro-pattern,tactics,default] / File "./Proofs.v", l...` |
| R12C_P_runsas_any | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | Proofs.v's compile, at `kernel_role` (l.1153) | `File "./Proofs.v", line 1153, characters 22-57: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| R12C_P_retry_grades_rc | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | AI0c.v's compile, at `ungraded_last` (l.2744) | `File "./AI0c.v", line 2744, characters 76-83: / Error: / The term "eq_refl" has type / "protocol_loop toy_rc_l...` |
| R12C_P_retry_grades_rc_L2 | review 12's closure plants: G.txt's str_start line dropped; control texts not blanked; the confirming pass's cause dropped from GradedIn; Keeps without \catcode; LoopPass's rc <> 0 dropped; RunsAs' confirming pass from any files; an rc-bit end graded on the last pass (and its test restated) | AI0c.v's compile, at `alt_ungraded_last` (l.2809) | `File "./AI0c.v", line 2809, characters 81-88: / Error: / The term "eq_refl" has type / "protocol_loop toy_alt_...` |
| V13_graded_own | §4 (review 12, R12K-3): GradedIn: its loop case the pass's own comparison, (verdict_of rc pdf, err) on every pass (review 12's plant_own) | Proofs.v's compile, at `graded_functional` (l.1322) | `File "./Proofs.v", line 1322, characters 75-77: / Error: / In environment / E : Engine` |
| V13_graded_own_L2 | §4 (review 12, R12K-3): GradedIn: its loop case the pass's own comparison, (verdict_of rc pdf, err) on every pass (review 12's plant_own); with `graded_functional`, `graded_from_start`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol` out of the way | Sentinels.v's compile, at `fw_split` (l.3162) | `File "./Sentinels.v", line 3162, characters 10-18: / Error: / In environment / lg : Legality` |
| V13_graded_own_L3 | §4 (review 12, R12K-3): GradedIn: its loop case the pass's own comparison, (verdict_of rc pdf, err) on every pass (review 12's plant_own); with `graded_functional`, `graded_from_start`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol`, `fw_split` out of the way | Sentinels.v's compile, at `rc_twins_grade_alike` (l.3468) | `File "./Sentinels.v", line 3468, characters 10-12: / Error: / In environment / Hc : LoopAfter (Pass (Eh out_rc...` |
| V13_graded_own_L4 | §4 (review 12, R12K-3): GradedIn: its loop case the pass's own comparison, (verdict_of rc pdf, err) on every pass (review 12's plant_own); with `graded_functional`, `graded_from_start`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol`, `fw_split`, `rc_twins_grade_alike` out of the way | Check.v (the equation), at `GradedIn_eq` (l.5765) | `File "./Check.v", line 5765, characters 31-38: / Error: / In environment / E : AI0c.Engine` |
| V13_runsas_rloop0 | §4 (review 12, R12K-3): RunsAs: DecisionSplit's passes (LRunsAs) and RunsAs narrowed to the protocol's first pass, RLoop 0 | Proofs.v's compile, at `kernel_role` (l.1147) | `File "./Proofs.v", line 1147, characters 51-56: / Error: / In environment / E : Engine` |
| V13_runsas_rloop0_L2 | §4 (review 12, R12K-3): RunsAs: DecisionSplit's passes (LRunsAs) and RunsAs narrowed to the protocol's first pass, RLoop 0; with `kernel_role`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol`, `runsas_l` out of the way | Split.v's compile, at `split_confirm` (l.446) | `File "./Split.v", line 446, characters 2-54: / Error: Not an inductive goal with 1 constructor.` |
| V13_runsas_rloop0_L3 | §4 (review 12, R12K-3): RunsAs: DecisionSplit's passes (LRunsAs) and RunsAs narrowed to the protocol's first pass, RLoop 0; with `kernel_role`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol`, `runsas_l`, `split_confirm` out of the way | Sentinels.v's compile, at `b_confirm` (l.910) | `File "./Sentinels.v", line 910, characters 12-63: / Error: Not an inductive goal with 1 constructor.` |
| V13_runsas_rloop0_L4 | §4 (review 12, R12K-3): RunsAs: DecisionSplit's passes (LRunsAs) and RunsAs narrowed to the protocol's first pass, RLoop 0; with `kernel_role`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol`, `runsas_l`, `split_confirm`, `b_confirm` out of the way | Sentinels.v's compile, at `fw_split` (l.3171) | `File "./Sentinels.v", line 3171, characters 73-82: / Error: / In environment / lg : Legality` |
| V13_runsas_rloop0_L5 | §4 (review 12, R12K-3): RunsAs: DecisionSplit's passes (LRunsAs) and RunsAs narrowed to the protocol's first pass, RLoop 0; with `kernel_role`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `graded_lprotocol`, `runsas_l`, `split_confirm`, `b_confirm`, `fw_split` out of the way | Check.v (the equation), at `RunsAs_eq` (l.5748) | `File "./Check.v", line 5748, characters 26-33: / Error: / In environment / E : AI0c.Engine` |
| V13_class12 | §1: the kernel class: back to version 12's: SoundRes's EndsAlt case False (a pass ends with one outcome) | Proofs.v's compile, at `main` (l.496) | `File "./Proofs.v", line 496, characters 45-74: / Error: Expects a disjunctive pattern with 0 branches.` |
| V13_class12_L2 | §1: the kernel class: back to version 12's: SoundRes's EndsAlt case False (a pass ends with one outcome); with `main`, `main_trace_at`, `kpass_exact_gen`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `sound_one_alt`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact` out of the way | Sentinels.v's compile, at `krc_obligations` (l.3305) | `File "./Sentinels.v", line 3305, characters 11-42: / Error: Not an inductive goal with 1 constructor.` |
| V13_class12_L3 | §1: the kernel class: back to version 12's: SoundRes's EndsAlt case False (a pass ends with one outcome); with `main`, `main_trace_at`, `kpass_exact_gen`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `sound_one_alt`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact`, `krc_obligations` out of the way | Check.v (the equation), at `SoundRes_eq` (l.2491) | `File "./Check.v", line 2491, characters 20-27: / Error: / In environment / O : AI0c.Observation` |
| V13_split_true | §1: the KILL: its split conjunct made True (version 12's reading), both strengths | Proofs.v's compile, at `kill_iff_decision_split` (l.2946) | `File "./Proofs.v", line 2946, characters 2-3: / Error: [Focus] Wrong bullet -: Current bullet - is not finishe...` |
| V13_split_true_L2 | §1: the KILL: its split conjunct made True (version 12's reading), both strengths; with `kill_iff_decision_split`, `kill_v_iff_decision_split`, `kill_v_killL`, `kill_needs_twinD`, `kill_never_under_eqL`, `pass_excludes_kill` out of the way | Check.v (the equation), at `ai0c_kill_stmt_eq` (l.1631) | `File "./Check.v", line 1631, characters 40-47: / Error: / In environment / E : AI0c.Engine` |
| V13_decret_false | §2: SegEnd: DecRet made False (abstraction forced at page builder entries only, version 12's fold points) | Proofs.v's compile, at `segend_atb` (l.369) | `File "./Proofs.v", line 369, characters 38-40: / Error: / In environment / E : Engine` |
| V13_decret_false_L2 | §2: SegEnd: DecRet made False (abstraction forced at page builder entries only, version 12's fold points); with `segend_atb`, `dec_trace`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact` out of the way | Holes.v's compile, at `emph_execution_hole` (l.305) | `File "./Holes.v", line 305, characters 46-51: / Error: Not an inductive goal with 1 constructor.` |
| V13_decret_false_L3 | §2: SegEnd: DecRet made False (abstraction forced at page builder entries only, version 12's fold points); with `segend_atb`, `dec_trace`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact`, `emph_execution_hole`, `foo_two_holes`, `page_scan_before`, `page_hole_after`, `dodge_v5_rule_admitted`, `dodge_none_refused`, `dodge_hole`, `everyeof_none_refused`, `retoken_right_table_admitted` out of the way | Toy.v's compile, at `toy_obligations` (l.361) | `File "./Toy.v", line 361, characters 58-64: / Error: Expects a disjunctive pattern with 0 branches.` |
| V13_decret_false_L4 | §2: SegEnd: DecRet made False (abstraction forced at page builder entries only, version 12's fold points); with `segend_atb`, `dec_trace`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact`, `emph_execution_hole`, `foo_two_holes`, `page_scan_before`, `page_hole_after`, `dodge_v5_rule_admitted`, `dodge_none_refused`, `dodge_hole`, `everyeof_none_refused`, `retoken_right_table_admitted`, `toy_obligations`, `k2_obligations`, `k0b_obligations`, `k0p_obligations`, `k0q_obligations`, `k0e_obligations` out of the way | Sentinels.v's compile, at `ke_not_sound` (l.4221) | `File "./Sentinels.v", line 4221, characters 36-48: / Error: Not an inductive goal with 1 constructor.` |
| V13_decret_false_L5 | §2: SegEnd: DecRet made False (abstraction forced at page builder entries only, version 12's fold points); with `segend_atb`, `dec_trace`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact`, `emph_execution_hole`, `foo_two_holes`, `page_scan_before`, `page_hole_after`, `dodge_v5_rule_admitted`, `dodge_none_refused`, `dodge_hole`, `everyeof_none_refused`, `retoken_right_table_admitted`, `toy_obligations`, `k2_obligations`, `k0b_obligations`, `k0p_obligations`, `k0q_obligations`, `k0e_obligations`, `ke_not_sound` out of the way | Check.v (the equation), at `SegEnd_eq` (l.2419) | `File "./Check.v", line 2419, characters 33-40: / Error: / In environment / L : AI0c.Layout` |
| V13_drdec_true | §2: dr_dec: DesignRequirements' dr_dec made True (a hole may stay open at a decision return) | Proofs.v's compile, at `pass_meaning` (l.2894) | `File "./Proofs.v", line 2894, characters 56-74: / Error: / In environment / E : Engine` |
| V13_drdec_true_L2 | §2: dr_dec: DesignRequirements' dr_dec made True (a hole may stay open at a decision return); with `pass_meaning`, `first_lpass_exact` out of the way | Toy.v's compile, at `toy_design` (l.390) | `File "./Toy.v", line 390, characters 11-63: / Error: / The term "nodec_dec_segments Ltoy Rtoy Ktoy (fun c : co...` |
| V13_drdec_true_L3 | §2: dr_dec: DesignRequirements' dr_dec made True (a hole may stay open at a decision return); with `pass_meaning`, `first_lpass_exact`, `toy_design`, `k0_design`, `k0s_design`, `k2_design`, `k0b_design`, `kr_design`, `kl_design`, `k0p_design`, `klo_design`, `k0fw_design`, `krc_design`, `k0rc_design`, `k0q_design`, `k0e_design`, `kk_design` out of the way | Check.v (the eliminator binding), at `AI0c_DesignRequirements_ind` (l.1846) | `File "./Check.v", line 1846, characters 5-38: / Error: / The term "AI0c.DesignRequirements_ind" has type / "fo...` |
| V13_keeps_true_split | §2: twinD without Keeps: Keeps made True, twinD's shape kept (version 12's rows, mapped to version 13's chain); with `twinD_keeps`, `catD_conflict_unsat`, `endlineD_conflict_unsat` out of the way | Split.v's compile, at `split_twinD` (l.374) | `File "./Split.v", line 374, characters 20-46: / Error: / In environment / lg : Legality` |
| V13_keeps_true_r | §2: twinD without Keeps: Keeps made True, twinD's shape kept (version 12's rows, mapped to version 13's chain); with `twinD_keeps`, `catD_conflict_unsat`, `endlineD_conflict_unsat`, `split_twinD` out of the way | Sentinels.v's compile, at `r_twinD` (l.1221) | `File "./Sentinels.v", line 1221, characters 20-39: / Error: / In environment / lg : Legality` |
| V13_legal_any | §2: legality: widened to any relation: twinD's twin conjunct made True | Split.v's compile, at `split_twinD` (l.371) | `File "./Split.v", line 371, characters 46-48: / Error: / In environment / lg : Legality` |
| V13_legal_any_L2 | §2: legality: widened to any relation: twinD's twin conjunct made True; with `split_twinD`, `split_lshape`, `split_admissible` out of the way | Sentinels.v's compile, at `r_twinD` (l.1218) | `File "./Sentinels.v", line 1218, characters 46-48: / Error: / In environment / lg : Legality` |
| V13_legal_any_L3 | §2: legality: widened to any relation: twinD's twin conjunct made True; with `split_twinD`, `split_lshape`, `split_admissible`, `r_twinD`, `r_lshape`, `r_admissible`, `rst_twin_io`, `wide_rest`, `rst_twin_io_r`, `p_twinD`, `h_twinD`, `h_rst_io`, `q_twinD`, `e_twinD`, `k_twinD` out of the way | Check.v (the equation), at `twinD_eq` (l.7372) | `File "./Check.v", line 7372, characters 24-31: / Error: / In environment / L : AI0c.Layout` |
| D_IU_L4 | adm_inv_upper: made True; with `inv_lreach`, `inv_determinedL`, `lmain`, `pass_meaning`, `first_lpass_exact`, `split_kill_with_upper`, `kill68_not_admissible` out of the way | Check.v (the binding), at `AI0c_adm_inv_upper` (l.598) | `File "./Check.v", line 598, characters 5-29: / Error: / The term "AI0c.adm_inv_upper" has type / "forall (W : ...` |
| D_OU_L7 | adm_obs_upper: made True; with `same_obs_off_dec`, `obs_closed_of_twinD`, `toy_obs_not_admissible`, `split_kill_with_upper`, `kill68_refuted`, `wide_refuted`, `wide_reloc_refuted` out of the way | Check.v (the binding), at `AI0c_adm_obs_upper` (l.640) | `File "./Check.v", line 640, characters 5-29: / Error: / The term "AI0c.adm_obs_upper" has type / "forall (W : ...` |
| V13_why_confirm_L2 | the confirming pass's Outside reason: forgotten (WNoSummary) in loop_dec's two confirming-pass calls (version 10's V13_why_confirm); with `loop_dec_S` out of the way | LoopTable.v's `loop_table_ok` | `File "./LoopTable.v", line 380, characters 47-54: / Error: / The term "eq_refl" has type "table_failures = tab...` |
| V12_class11_L3 | §1: the kernel class (version 12 row): version 11's: SoundRes's EndsRc and EndsAlt cases False (every pass exact); with `main`, `main_trace_at`, `kpass_exact_gen`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `sound_one_alt`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact`, `klo_obligations` out of the way | Sentinels.v's compile, at `krc_obligations` (l.3253) | `File "./Sentinels.v", line 3253, characters 11-42: / Error: Not an inductive goal with 1 constructor.` |
| V12_class11_L4 | §1: the kernel class (version 12 row): version 11's: SoundRes's EndsRc and EndsAlt cases False (every pass exact); with `main`, `main_trace_at`, `kpass_exact_gen`, `treatment_outside_if_split`, `treatment_outside_if_page_split`, `sound_one_alt`, `lmain`, `dec_fold_state`, `pass_meaning`, `first_lpass_exact`, `klo_obligations`, `krc_obligations` out of the way | Check.v (the equation), at `SoundRes_eq` (l.2491) | `File "./Check.v", line 2491, characters 20-27: / Error: / In environment / O : AI0c.Observation` |

**Two notes on the table.**
- V1b and plant B are refused by the binding even with the grep on, because Check.v
  compiles before the grep runs (stage 0).
- With the libraries Required and not Imported, a library's `Add Search Blacklist` does
  not reach the audit, which refuses the funext itself (P2 nogrep).

**Version 12's run, for comparison** [R: `~/.cache/lp-ai0c/v12/plants/summary.txt`, its last
line: `REV=d793c74c tree=bd00b7b3... rows=287 as-wanted=287 WRONG=0: refused=259, controls ALL
OK=2, SHA rows ALL OK=6, LIMIT rows ALL OK EXCEPT provenance=11, BARE rows=20 of which ALL
OK=8`]. Its per-row table, its discrimination tables, its first run's WRONG rows and its
LIMIT rows' D lines are in `b9a10b55:docs/v27/spike/ai/ai0c/NOTE.md` §7; every one of its
rows but R9F_obsfield_L3 and _L4 (retired) is a row of the table above.

**Version 11's run, for comparison** [R: `~/.cache/lp-ai0c/v11/plants/summary.txt`]. 237 rows
against `8d64bf26`: 219 refused, 2 controls and one environment row, 6 SHA rows, 7 LIMIT rows
and 2 BARE rows ending ALL OK, all as wanted. Its per-row table, its discrimination tables and
its LIMIT rows' D lines are in `ca2b9318:docs/v27/spike/ai/ai0c/NOTE.md` §7.

**Version 10's run, for comparison** [R: `~/.cache/lp-ai0c/v10/plants/summary.txt`]. 166 rows
against `49c0eeba`: 158 refused, 2 controls, 2 SHA rows and 4 LIMIT rows, all as wanted. Its
per-row table, its discrimination tables and its LIMIT rows' D lines are in
`1fa19cc3:docs/v27/spike/ai/ai0c/NOTE.md` §7.

**Version 9's run, for comparison** [R: `~/.cache/lp-ai0c/v9/plants/summary.txt`]. 98 rows
against `70f631a3`: 90 refused, 2 controls, 1 SHA row and 5 LIMIT rows, all as wanted. Its
per-row table and its LIMIT rows' D lines are in `147c9d47:docs/v27/spike/ai/ai0c/NOTE.md`
§7. Against version 8's run, review 8's R8_binder_hole, R8_binder_hole_headline and plantC,
which had ended ALL OK, were refused at stage 3, and R8_reach_every_pass and plantK, which
had left their logs byte for byte the control's, at Proofs.v. Two of its LIMIT rows are
refused in version 10:
- **L_record_component**: `page_segments_stmt`, reached only through DesignRequirements,
  kept only its premise; only AI0c.v's sha256 and the reach LIMIT line differed. Version 10
  refuses it at `page_segments_stmt_eq` [M: the table above].
- **L_computational** (LIMIT in version 9): `pct_amp_line` made true only in a main file
  shorter than 10^6 bytes. Only AI0c.v's sha256 line differs. In version 9 computational
  definitions were pinned only by the Examples, LoopTable.v and the mutants, and none tests
  a text that long; and the fold, kpass and select were pinned by none of those (review 9,
  R9C-F1), nor job, fs_exact, warning_issued and tt_backed_up (R9F-3). **Version 10:** this
  limit is gone. Every definition the Check.v statements reach, these included, has its
  body written out in a Check.v equation, so such a change fails at Check.v unless that
  equation changes with it; what still slips is a body changed TOGETHER with its equation,
  which Check.v's diff and sha256 show [M: version 10's run, and version 12's above:
  L_computational is refused at `pct_amp_line_eq`, and L_body_with_eq and V10_L_ind_with_elim
  pass].

**The reproducers under version 13** (brief §4, review 12's R12C-2) [M:
`~/.cache/lp-ai0c/v13/repro/`]. `rerun13.sh` compiles every file of version 12's `repro/` (113
files, the `_pa_` probes left out, `chk.sh` regenerating them) and review 12's (killmeaning's
Rc.v, twinmeaning's EscapeK.v, closure's Adm612.v, Kill6912.v and CatConflictK.v, trust's
PobProbe.v and Pob2Probe.v) AS THEY ARE against a compiled archive of the candidate:
`asis13.txt`, 21 of 113 compile. The others stop at version 13's interfaces (Resumable's dret
field before twin, twin's and ObsAdmissible's legality, the PASS and KILL over pdfTeX_L, retry's
kverdict_of gone, version 12's statements renamed `*12`). Ported (`v13ports/`, `ports13.txt`):
J9t7.v as a mutation of loop_dec, which the loop table refuses on 14 rows while retry fails on
0, version 8's values; CatConflict13.v (review 11's CatConflict.v on LReached and twinD: no
admissible pair, and the premise unsatisfiable); CatConflictK13.v. Review 12's PobProbe.v,
unchanged, compiles against the BARE plant tree V13_pob_L4 (`planted_fuel_cap`), so the meaning
change the three checks refuse is real there. Their assumptions are primitives only (`chk13.txt`:
2, 2 and 27 names, all among Coq's 59 Primitive declarations; selftest/Neg.v refused). For every
file not ported, `carriers13.txt` gives one line: its first error, the finding whose closure it
carried, and the sentinel or plant row that carries it now (for example R5C-2's Adm6x files:
the adm_obs_upper rows D_OU..D_OU_L7 and Proofs.v's same_obs_off_dec; R8F-2's Kill68/Kill69 and
Upper files: Sentinels.v §C and rows D_OU_L4, D_IU_L3; review 12's Rc.v and Lo0.v: §H (a), (c) and
rows V13_class12_L2, V12_class11_L2; EscapeK.v: §J and V13_decret_false_L4).

**Print Assumptions.** Part 3 adds no theorem; the build's audit covers every constant of the
eight libraries and Check.v's names: "2417 constants in the 8 libraries and Check.v's 984 names,
3401 blocks, 1246 closed; 27 assumptions used, all among the 59 Primitive declarations" [M: the
three build logs].

**The reproducers under version 12** [M: `~/.cache/lp-ai0c/v12/repro/`, `rerun.sh`; version
11's outputs in `v11-results/`]:
- review 11 fresh's `CatConflict.v`, as it is, FAILS against version 12 at l.19, its
  `adm_obs_lower` step: the bound takes a twinK and it has a twin (`r11fresh/`). Its port
  `v12/CatConflict12.v` compiles: the same argument over twinK, and its premise
  unsatisfiable for every Resumable (`cat_twinK_premise_unsat`, from Proofs.v's
  `cat_conflict_unsat`).
- `v12/Lo0.v`, the lo0-shaped toy: `lo_no_kill`, `lo_page_split11`, `lo_no_page_split`,
  `lo_v11_kill`, `lo_treatment` and §H's `fw_*`, bound and printed; it compiles.
- `FlipUnderPlant12.v` (version 11's flip, its ObsAdmissible block version 12's
  `wide_reloc_flip`'s with the `adm_obs_upper` bullet `exact I`) compiles against the
  D_OU_L6 plant's tree and fails against the archive at that bullet (l.33): the weakening
  still turns §D's PASS on d0 into a KILL on the same d0.
- Print Assumptions of CatConflict12 (2 names), Lo0 (27), FlipUnderPlant12 under the plant
  (27) and the ported Reloc (27): all among Coq's 59 Primitive declarations
  (`chk12.txt`).
- Version 11's reproducers re-run as they are: their outputs differ from version 11's only
  in files that version 12's interface reaches, each at its first such line: ObsAdmissible's
  bounds over twinK (part 2), BodySplit's Engine argument and graded outcome (part 1), and
  PassRes's PEndedRc (part 1). The ports (`v12ports/`, `p12.py`): J9t7 compiles with
  version 8's values (14, 0); r9fresh's Reloc compiles; Kill69, Late69 and R6MKeep9 get
  past their ObsAdmissible proofs and stop at a statement about version 11's BodySplit,
  whose version 12 counterpart would be a new proof; RelocKill stops at its own copy of a
  version 11 argument over twin. What those files showed is carried by Sentinels.v and
  the chains above. Every version 11 file that compiles still has only Primitive
  assumptions; Neg is still refused [M: `results12.txt`, `v12.txt`, `v12ports.txt`,
  `chk.txt`, `chk12.txt`].

**The reproducers under version 11** [M: `~/.cache/lp-ai0c/v11/repro/results.txt`, made by
`repro/rerun.sh`; `chk.txt` by `chk.sh`]. The files were compiled against the built archive of
the plant run's control (`8d64bf26`), and the under-plant files against the plant trees
`R9F_obfield`, `D_OU_L3`, `D_OU_L6` and `R10T1_mfB`:
- `asis.txt` is byte for byte version 10's. `v8asis.txt` differs in one line: R6MStuck8,
  which failed in version 10 too, now fails first at l.184, its kernel's `dr_page` bullet,
  which proves version 10's one conjunct.
- `ported.txt` and `r9.txt` differ from version 10's only where a file proves `dr_page`:
  `v9/Kill69` (l.289), `review8/fresh_upper/Kill69` (l.289, so `Upper9`, which Requires it,
  fails at l.14), `r9fresh/Reloc` (l.153) and `r9fresh_underplant/RelocKill` (l.196). `v11ports/` holds those
  files with that one bullet proving the two conjuncts, nothing else changed: every v9 port,
  Kill69, Upper9, Reloc and TwinsHalt1 compile, and under the obfield plant `Reloc` fails at
  l.145 (`kr_obligations`) and `RelocKill` compiles, as in version 10 (`v11ports.txt`).
  BodyPosProbe's 12 values and J9t7's (14, 0) are version 8's.
- Review 10's three (`r10.txt`):
  - `r10fresh/FSame.v` compiles: Split.v's d0 KILL holds under the admissible (`Isplit`,
    `obs_split`) and is refuted under `obs_wide`. That is R10F-4's finding, still true of
    version 10's F, which version 11 keeps with a corrected description.
  - `r10fresh/WeakReloc.v` as it is fails at l.151, its `kr_design`'s `dr_page` bullet. With
    that bullet ported (`r10fresh_underplant/`), it compiles against D_OU_L3's tree
    (`adm_obs_upper := True`, `kill_needs_twin` and `toy_obs_not_admissible` out of the way)
    and proves `weak_kill_on_pass_doc`: the PASS on §D's d0 under (`Ir`, `obs_split`) and the
    KILL on the same d0 under (`Ir`, `obs_wide`).
  - `r10trust/Probe.v` fails against version 11 (`pass_io` still clears), and compiles
    against R10T1_mfB's tree (`r10trust_underplant/`), whose build the belt refuses: the
    manifest field's change of meaning is real there.
- Version 11's own, `v11/FlipUnderPlant.v`: from Sentinels.v's own §D and §F lemmas
  (`reloc_pass`, `wide_reloc_body_split`, the `kr_*` obligations), against D_OU_L6's tree,
  with `wide_reloc_flip`'s `adm_obs_upper` bullet `exact I`, it proves the same two verdicts;
  against the archive (`v11asis/`) it fails at that bullet, l.61. So `adm_obs_upper := True`
  flips d0 under (`Ir`, `obs_wide`) from no KILL (`wide_reloc_refuted`) to a KILL, on a
  document that is a PASS under the admissible `obs_split`.
- Every file that compiles and prints assumptions (WeakReloc under the plant, FlipUnderPlant
  under D_OU_L6, FSame, the `v11ports/` files) uses only Coq's Primitive declarations, so no
  plant axiom `plant_cheat_*` is used; `selftest/Neg.v` (funext and `PArray.array_ext`) is
  refused (`chk.txt`).

**The reproducers under version 10** [R: `~/.cache/lp-ai0c/v10/repro/results.txt`]: version
9's files unchanged against `49c0eeba`'s archive; `v8asis.txt` and `asis.txt` byte for byte
version 9's, every `v9/` port compiling, review 9 fresh's `Reloc.v` and `TwinsHalt1.v`
compiling and `RelocKill.v` proving R9F-1's KILL under the obfield plant, primitives only.

**The reproducers under version 9** [M: `~/.cache/lp-ai0c/v9/repro/results.txt`]. The
files are laid out as follows:
- `v8asis.txt` gives the first error each of version 8's ports gives under version 9.
- `asis.txt` gives the same for version 7's and review 7's originals.
- `v9/` holds the ports.
- `review8/` holds review 8's probes, with their results in `ported.txt`.

They were compiled against a fresh `git archive` of `70f631a3`
(`~/.cache/lp-ai0c/v9/fresh-70f631a3`). Every compiled file uses only Coq's Primitive
declarations [M: `repro/chk.txt`, by `repro/chk.sh`, which refuses `selftest/Neg.v`, a
funext and `PArray.array_ext` file].

| file | finding | as-is under version 9 | version 9 |
|---|---|---|---|
| R7StuckPass8.v | R7C-1 | l.13: needs R6MStuck8, which no longer compiles | `R7StuckPass9.v`: Sentinels.v §A bound at its statements (`d0_fails_twins_halt`, `stuck_pass_refuted` for every battery, `only_twins_halt_fails`); `no_pass_here_kill_there` re-proved |
| R6MStuck8.v | R6M-3 | l.212, where it builds an `ObsAdmissible` (eleven fields since version 9) | `R6MStuck9.v`: `st_no_split` (for any Inv) and `st_no_kill` (under `Ist`), over Sentinels.v's toy |
| R7Fresh8.v | R7F-2 | compiles | unchanged: `pass_under_eq` holds as an implication with a premise false at Split; `eq_reached_admissible_false` |
| Q8.v | (aggregator) | l.6: needs R7StuckPass8 | `Q9.v`: the 10 headline theorems over R7StuckPass9, LateBind7, EofScan7 and R7Fresh8 |
| LateBind7.v | R5M-1, R6C-1 | compiles | unchanged: `k_late_not_pinned` |
| EofScan7.v | R6M-5 | compiles | unchanged (5 theorems) |
| BodyPosProbe.v | R6M-6, R7C-2 | compiles | its 12 values are version 8's |
| Adm68.v | R5C-2 | l.54, where it builds an `ObsAdmissible` | `Adm69.v`: on Holes.v's toy the pointer-forgetting `so_ptr` is admissible for NO Inv (`ptr_not_admissible_v9`), and version 8's `ptr_admissible_v8` is false (below) |
| ArgNone67.v | R6C-4 | compiles | unchanged (8 theorems) |
| EmphN7.v | R5F-1 | compiles | unchanged (2 theorems) |
| ItalEmph8.v | R5F-1 | compiles | unchanged (10 theorems) |
| J9t7.v | J9 | compiles | Evals 14 and 0, as in version 8 |
| Kill68.v | R6C-2, R6C-3 | l.166, where it builds an `ObsAdmissible` | `Kill69.v`: `adm_loose_false` (by `adm_inv_upper`), `obs_upper_loose_false` (by `adm_obs_upper`), `kill_loose_refuted`; `kill_loose_rest`: everything else the KILL used still holds; `adm_reached` and `no_kill_reached` unchanged. The same refutation is Sentinels.v §C, in the build |
| Late68.v | R5M-1 | l.248, where it builds an `ObsAdmissible` | `Late69.v`: `adm_late_v9` over `Ilate`, the runs from reached configurations and their twins; `late_pass_refuted_v8`, `k_late7_pinned`, `split_d0_fails_v7` and `d0_not_reaches_body` unchanged |
| NoSplit7.v | A6-1, R6C-2 | compiles | unchanged (2 theorems) |
| R6MEq8.v | R6M-4 | l.46, where it builds an `ObsAdmissible` | `R6MEq9.v`: `eq_reached_admissible_v9`, with two bullets added (Reached holds only runs from reached configurations; eq lies within the reflexive closure) |
| R6MInv8.v | R6M-4 | compiles | unchanged; `two_invs_two_verdicts` now compares Split.v's determined `Isplit`, under which the KILL fires, with `Inv := Reached`, which is not admissible (§5) |
| R6MKeep8.v | R6M-2 | l.52, where it builds an `ObsAdmissible` | `R6MKeep9.v`: `keep_admissible_v9` over `Ikeep`, `twin0_ikeep`; BodySplit still holds on d0 over an unreached twin (`keep_split_v9`, `keep_twin_unreached`) |
| Reg68.v | R6C-5 | compiles | unchanged (3 theorems) |

**Adm69 changes a verdict.** Review 5's R5C-2 pair forgets a token list's start pointer
(30 against 31). Versions 6 to 8 admitted it, and version 9 refutes it for every Inv. That
is not a regression of R5C-2's answer [I from R: AI0c.v l.444-448, version 11's twin clause]:
- R5C-2 is about configurations whose node lists differ, which `twin` relates with their
  pointers renamed;
- Holes.v's trace has no node lists, so its `twin` is equality;
- forgetting a pointer there forgets state that no layout decides, which `adm_obs_upper`
  now refuses.

**Review 8's probes, re-run** [M: `~/.cache/lp-ai0c/v9/repro/ported.txt`; files under
`repro/review8/`]:

| probe | finding | under version 9 |
|---|---|---|
| closure `probe/BinderHole.v`, `Hole0.v` | R8C-1 | compile: a plain Definition fills an untyped binder from the head's type |
| closure `probe/BinderHoleFix.v`, `Hole1.v` | R8C-1 | fail as intended: the hole's statement alone has an unresolved implicit argument |
| closure `probe/Alone.v` | R8C-1 | fails at l.370, since version 9 restated Toy.v's treatment under `eq`. Against `7cd9f262` it compiles: version 8's 85 statements elaborate alone and bind. Stage 3 does the same for version 9's 183 |
| closure `probe/Extra.v` | R7F-1, R7C-2 | its 14 values, the same as under `7cd9f262` |
| closure `probe/S1.v`, `P00ctl_probe.v`, `Shadow.v` | R7F-3 | compile |
| fresh `standalone/Stand.v`, `StandPlant.v` | R8F-1 | `Stand.v` compiles (version 8's 85 statements alone). `StandPlant.v` fails at l.91 as intended (plantC's statement) |
| fresh `upper/Upper.v` | R8F-2 | cannot load `Kill68.v`, which fails at l.166. `Upper9.v`, with `Kill69.v`, ports its four results to the build's theorems: `kill_never_under_upper` is `Proofs.kill_needs_twin`, `toy_obs_not_upper` is `Toy.toy_obs_not_admissible`, `split_kill_with_upper` is Split.v's; also `kill68_not_admissible_not_upper` and `admissible_upper` |
| fresh `tcx/TcxPos.v` | R8F-3 | its `t2_pos`, `Some (4, 22)`, is false under version 9. `TcxPos9.v` shows `body_pos` None on all five constructed files: `t1`-`t4` begin `%&` (rule (d)), and `t0` has no literal. Its `t2_alt_pos` gives `Some (4, 22)` for `t2` with its first line replaced, so rule (d) alone makes `t2` GRAY. pdflatex was not re-run |

**Not re-run under version 9**:
- the files version 7's NOTE listed as not ported: review 5's HiddenHole.v, HideNone.v,
  R5M3.v, V2a.v and V2b.v;
- review 6's R6M1.v and F62.v, which review 7 found no longer compile against version 7 [R:
  `ai.closure`, `checks_passed`].
