# AI-0c part 1: the Coq statements, mapped and audited (version 12)

**What this is.** Part (1) of the cheap discriminator AI-0c (OPEN-129). The owner chose
"cheap tests first" (decision E16) and approved the PASS and KILL numbers on 2026-11-07
(item 3), replacing the KILL consequence with ruling R1's response.

Part (1) asks for "the Coq statements (no proofs) of `decide` with the protocol's retry loop
and per-pass start states (§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy`
arguments (§2.2), and output-routine summaries keyed by read set (§2.4, §3.3), over
`Interp.v`'s types with `step*` as a parameter" (`b3828c3b:docs/v27/spike/AI-scoping.md`,
row AI-0c of §8.2).

Tags: [R] read at the cited place, [M] measured (a build, a Coq proof that compiles, a log),
[I] inferred. Line numbers are those of the committed files, except in five places of §2:
the review-6 table and the two paragraphs after it give version 7's (`c5ad1b32`), the
review-7 table and the two paragraphs after it give version 8's (`7cd9f262`), the
review-8 table and the two paragraphs after it give version 9's (`70f631a3`), the
review-9 table and the two paragraphs after it give version 10's (`1fa19cc3`), and the
review-10 table and the two paragraphs after it give version 11's (`ca2b9318`). A line
number inside a plant's culprit, or in §7's discrimination tables, is of the planted copy
(§7), whose `.v` files' lines are this commit's. Every pdftex.web line is of
`~/.cache/lp-spike-h1/src/texk/web2c/pdftexdir/pdftex.web` (sha256 `38537f10...`, as
`twin/G.txt`'s first line and `twin/pdftex.web.sha256` give it) [M: `shasum -a 256`].

**Files.**

| file | what it holds |
|---|---|
| [`AI0c.v`](AI0c.v) | the statements, the named protocol tests (16 functional, six of them since version 12 for `PEndedRc` passes, and 9 relational), and 29 tests in §11: 28 of `body_pos` and one of the literal's bytes. Every statement is a `Definition` of a `Prop`. Its records have eliminators (Set Nonrecursive Elimination Schemes), which Check.v binds, as Holes.v's and Split.v's do. Version 12: a pass may end with only what the protocol consumes (`EndsRc`, `PEndedRc`, `WUngraded`); the splits compare the GRADED outcome (`LoopAfter`, `PassRole`, `LoopPass`, `RunsAs`, `GradedIn`); `twin` is aligned on the input (§3, trusted prose); and the bounds use `twinK`, the twins that keep what `same_obs` must keep (`Keeps`, `twinK`) |
| [`Proofs.v`](Proofs.v) | §10's theorems, proved from the Obligations for every Engine, Observation, World, Layout, Resumable and Kernel. Also: the loop agreement; the fold's trace form (`main_trace`, version 11), since version 12 for every pass the fold ends, `PEnded` or `PEndedRc` (`EndsAs`); that the kernel's loop gives one (verdict, cause) for every outcome its pass result allows (`cont_uniform`, `retry_uniform`) and follows the protocol to every pass it runs (`kernel_loop`, `kernel_role`); that the graded outcome is unique and, from a pass's start, the protocol's (`graded_functional`, `graded_protocol`); what closure does to a treatment's verdict, over twins of part (3)'s invariant, by a split in the graded outcome at every NotLate boundary (`kill_of_split`) or at one page builder entry (`kill_of_page_split`), on any pass the protocol runs; that `Keeps` holds along every chain of `twinK`, so the bounds can always be met together (`keeps_chain`, `keeps_admissible`, version 12) and review 11's CatConflict premise is unsatisfiable (`cat_conflict_unsat`, `endline_conflict_unsat`); that PASS and KILL graded under one (Inv, same_obs) exclude each other; that an admissible Inv is the one AI-7's twin relation determines; that no KILL holds where `twinK` is equality; that PASS and KILL speak only of documents the model decides; that a kernel which decides a document runs its second pass; that on a PASS member, whose twins halt, the closure is unrestricted and every pass reaches the body start; when equality, or the reached configurations, are not admissible |
| [`Holes.v`](Holes.v) | eight situations: the scoping's holes stated; `\emph` and `\textbf` in the order LaTeX runs them; version 5's None dodge refused; a scan delimited by `\everyeof`'s list (test 7); and `Some n` naming a token-list re-scan (test 8). Its twin relation is equality, since a trace has no node lists: its own instance of the abstract relation, not pdfTeX_L's twin. It states no observer equivalence |
| [`Toy.v`](Toy.v) | a toy on which every Obligation, every DesignRequirement and the Treatment hold together, with the body start pinned and every PASS member's twins halting. Its twin relation is equality (the toy's own instance, not pdfTeX_L's twin), so its one admissible pair is the reached configurations with equality |
| [`Split.v`](Split.v) | a toy whose io keeps the main file's text, as pdfTeX's does. The KILL fires on it because what the observer equivalence forgets decides the outcome, over a twin no run reaches, with both upper bounds holding. It does not fire under equality. Equality and the reached configurations are not admissible there. Its `bit_twin` is the toy's own instance of the abstract relation |
| [`Sentinels.v`](Sentinels.v) | nine sections proved in the build (§1.7, §7). A: TwinsHalt refutes review 7's Stuck-twin PASS, on the first pass. B: ReachesBody's every-pass clause refutes a two-pass PASS whose second pass misses the body start. C: either upper bound refutes review 6's no-layout KILL (Kill68), where `twin` is equality. D (version 10): a PASS, and no KILL, where a distinct twin of the reached body start halts. E (version 10): TwinsHalt's every-pass clause refutes a PASS whose Stuck twin appears only on the second pass. F (version 10, rebuilt in version 11): `adm_obs_upper` refutes the KILL under a wider `same_obs`, on Split.v's d0 (whose KILL holds under `obs_split` too) and on §D's d0, which is a PASS under `obs_split`: weakening the bound flips that verdict. G (version 11): BodySplit fails at the first boundary, PageSplit holds at a later page builder entry and the KILL follows through `kill_of_page_split`; with version 10's `page_segments_stmt` a kernel holding a hole open across the entry is a treatment and the KILL is lost. H (version 12): (a) lo0's shape, where the twins differ only in an ungraded first-pass error: no graded PageSplit, a treatment that ends that pass with `EndsRc` decides d0, so no KILL, while under version 11's class the KILL holds; (b) a split shown only through the second pass's files: the graded PageSplit and the KILL hold, version 11's first-pass split fails. I (version 12): review 11's CatConflict.v under version 11's bounds (one reached configuration with a twin of another `\catcode` leaves no admissible pair, so no PASS and no KILL anywhere), its premise unsatisfiable over `twinK`, and cq0's shape: no admissible pair under version 11's bounds, and under version 12's no twin but itself after the output routine's `\catcode` assignment, a twin at the page builder entry before it, and the KILL from there. In C, F and G the split is on the confirming pass (version 12). Each toy's twin is its own instance of the abstract relation. Which weakening each section catches is measured (§7's discrimination tables) |
| [`LoopTable.v`](LoopTable.v) | the protocol loop on all 340 pass sequences of length 1 to 4. The expected values were generated by [`gen_loop_table.py`](gen_loop_table.py), which runs the oracle's own code, held verbatim in [`oracle_excerpt.py`](oracle_excerpt.py) |
| [`mutants/`](mutants/) | eleven wrong protocol loops, each refused at the expected check; version 12 gives j2's pattern `retry`'s `PEndedRc` case and RefuteM1-3 `loop_rel_agrees_stmt`'s new premise (`mutants.sh` l.27-30) |
| [`Check.v`](Check.v) | every theorem the answers cite, bound to its full statement by its fully qualified name; the record fields the statements use, with their types; the eliminator of every inductive and record the statements reach (47), with its full type; and a definitional equation for every definition they reach (303), computational ones and the toys' included, Coq's Print turned into Check.v's form by `~/.cache/lp-ai0c/v10/tools/gen10.py`, `~/.cache/lp-ai0c/v11/tools/gen11.py`, `~/.cache/lp-ai0c/v12/p1/gen/gen12.py` (version 12's new and reprinted ones) and `~/.cache/lp-ai0c/v9/tools/mkeq.py`. 240 bindings and 303 equations: 543 statements [M: build log] |
| [`Check.heads`](Check.heads) | the sorted heads of Check.v's bindings, one per line, which stage 3 compares exactly |
| [`Check.defs`](Check.defs) | the sorted names Check.v pins, each definition's equation and each inductive's or record's eliminator binding (350), one per line, which stage 3 compares exactly. Stage 4a checks they are exactly what the statements reach |
| [`h2.sha256`](h2.sha256) | the sha256 of `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v`, checked before they are compiled |
| [`build.sh`](build.sh) | builds everything with Coq's library taken from the opam switch only; where pdftex.web with the pinned sha256 is found, re-runs `twin/gscan.py` (its recall check), compares `twin/G.txt` byte for byte and runs the precision check, and prints the scan's change-file LIMIT line (version 12); elaborates each Check.v statement alone, reading its comments as Coq lexes them (version 12); computes in Coq what the statements reach and fails on a reached object without its pin, a pin of an unreached one, a let in a reached inductive's type or a reached field that is not a plain projection; prints one sha256 over the standard library's files the statements reach; and runs the audit, which requires the Check library's constants to be exactly the bindings it parsed (version 12) (§7). Its log opens with `coqc -where`, `coqchk -where` and the sha256 of every source file it reads |
| [`twin/gscan.py`](twin/gscan.py) | version 12: reads pdftex.web as TANGLE does (control texts blanked before braces, macros expanded) and writes G, the globals and eqtb entries the layout routines and every routine they call assign, outside allocation, with its input state marked; fails on its own RECALL check; method in its header (§5) |
| [`twin/G.txt`](twin/G.txt) | version 12: gscan.py's output, each global with its declaration and assignment lines; build.sh re-runs the scan and compares this file byte for byte where pdftex.web with the pinned sha256 is found, else prints a LIMIT line [M: `~/.cache/lp-ai0c/v12/build-worktree-p2.out`] |
| [`twin/precision_check.py`](twin/precision_check.py) | version 12: a second check, sharing no code with gscan.py, that every entry G.txt prints is an assignment of that global in that routine's body and not a local's; build.sh runs it beside the scan |
| [`twin/pdftex.web.sha256`](twin/pdftex.web.sha256) | version 12: the sha256 of the pdftex.web the scan reads (not in the repository) |

The branch is `spike/v27165-ai-0c-statements`, cut from `spike/v27165-engine-translation` at
`f4f50725`. Nothing was graded, and no pdflatex was run on any corpus: grading waits for
OPEN-128's fixed clock (owner ruling of 2026-11-07, item 3). Reviews 4 to 11, version
11's part 1 (`ov3`-`ov5`) and version 12's parts 1 and 2 (lo0/lo1 and pt0/pt1 by the protocol's
loop, `cqo0`/`cqo1`; §6) ran the local TL2026 pdflatex on tiny test files of their own.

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
- **Version 12 answers all 5** (§2). It is machine-checked with the spike's pinned Coq 8.18.0
  by `./build.sh` (§7), in three copies of this commit's tree but NOTE.md (tree `25aa5419`)
  [M: `~/.cache/lp-ai0c/v12/`, rc=0 in each]:
  - the worktree: `build-worktree-8417be88.out`, `ALL OK`;
  - a fresh `git archive`: `build-fresh-archive-8417be88.out`, `ALL OK EXCEPT h2.sha256's
    provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot
    see 15c59737 here`;
  - a `git clone --shared` checkout: `build-clone-shared-8417be88.out`, `ALL OK`.

  What the build proves and checks:
  - §10's theorems hold for every instantiation that meets the Obligations. The headline
    corollaries take ADR-015's world premise (`Proofs.v`).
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
  - **The kernel class states only what the protocol consumes** (version 12; §1.7). A
    summary may end a pass with `EndsRc`: the job halts, whether rc is 0, and the files,
    with nothing said of rc's value, the PDF or the error. The fold ends such a pass with
    `PEndedRc`, and `retry` makes the job Outside (`WUngraded`) only where the protocol
    would grade that pass. `kpass_exact_stmt` asks the triple to be exact only where the
    kernel states it. `retry_sound`, `decider_exact` and the corollaries are re-proved.
  - **The KILL's splits compare the GRADED outcome** (version 12; §1.7). That is the
    (verdict, cause) the protocol reaches from a configuration's halt, the later passes
    pdfTeX's own from the files the run leaves (`GradedIn`), on any pass the protocol runs,
    in its role (`RunsAs`). Every treatment is Outside on d, and the KILL fires, where every
    NotLate boundary of such a pass is split (`treatment_outside_if_split`, `kill_of_split`)
    or where one page builder entry after a statement body start is
    (`treatment_outside_if_page_split`, `kill_of_page_split`, given `page_segments_stmt`'s
    second conjunct: no hole open or resumed at an entry). No Obligation was added. A split
    that shows only through a later pass's `.aux` is now counted.
  - **PASS (3)'s member conditions** are checked on every pass the protocol may run on a
    member for its kernel. The member must reach its body start and its twins must halt
    wherever its passes halt (`TwinsHalt`). There the closure is unrestricted. A kernel
    that decides a document runs its second pass (`decided_kpass_next`).
  - **`ObsAdmissible`'s four bounds are fields Coq checks**, all relative to `twinK`
    (version 12): AI-7's trusted twin relation, restricted to the pairs that keep what
    `same_obs` must keep (`Keeps`). They are Inv's lower and upper bounds (`adm_inv_lower`,
    `adm_inv_upper`) and `same_obs`'s (`adm_obs_lower`, `adm_obs_upper`).
    - So an admissible Inv is the one `twinK` determines (`inv_determined`). The trust for
      PASS and KILL alike rests on `twin` and scan's flag (§5).
    - The bounds can always be met together: `Keeps` holds along every chain of `twinK`
      (`keeps_chain`), so wherever Inv meets its own bounds the closure of `twinK` is an
      admissible `same_obs` (`keeps_admissible`). Review 11's CatConflict premise is
      unsatisfiable (`cat_conflict_unsat`, `endline_conflict_unsat`).
    - Where `twinK` is equality, no KILL holds (`kill_needs_twin`).
    - Equality is not admissible wherever a reached configuration has a twin other than
      itself. The reached configurations are not admissible wherever one has a twin no run
      reaches.
  - **`twin`** (versions 11 and 12). A twin is a configuration of a pdfTeX_L run, pdfTeX
    with layout's decisions free (line_break's breakpoints, build_page's page break and
    insertion splits, vsplit's split point) and every value downstream computed by pdfTeX's
    own code. It is at the same program point and, since version 12, ALIGNED with c on the
    input: it has consumed the same input ((A1)-(A3) of AI0c.v §3). It differs from c only
    in node lists and allocation, in G less the input state (the globals and eqtb entries
    those routines assign, generated by `twin/gscan.py`) and in O_L (what ship_out and the
    output routine write). §5 cites each decision and lists G in full against pdftex.web
    [R]. Its size is the owner's decision (§6).
  - **G's scan checks its own recall, and the build checks G** (version 12). `gscan.py`
    reads pdftex.web as TANGLE does and fails on a `:=` of a scanned body that it blanks
    without cause or leaves unparsed. Where a pdftex.web with the pinned sha256 is found,
    build.sh re-runs it, compares `twin/G.txt` byte for byte, and runs a second, independent
    precision check: 3209 of 3209 entries and 84 of 84 eqtb sites confirmed [M: build log].
    Elsewhere it prints a LIMIT line. It reads pdftex.web alone, not web2c's change files: a
    LIMIT every build prints.
  - **The sentinels discriminate** (Sentinels.v, §7). Nine sections are proved in the build:
    - three refuted PASSes: a Stuck twin on the first pass (A); a second pass that misses
      the body start (B); a Stuck twin only on the second pass (E);
    - refuted KILLs: where `twin` is equality (C); where it is not (F, whose rebuilt part
      refutes a KILL on a document that is a PASS under the admissible `obs_split`); and on
      lo0's shape, where the twins differ only in an ungraded first-pass error (H (a));
    - one PASS over a non-trivial halting twin (D);
    - KILLs through a page split where BodySplit fails, lost under version 10's
      `page_segments_stmt` (G); through the second pass's files, which version 11's
      first-pass split misses (H (b)); and, on cq0's shape, from the page builder entry
      before an output routine's `\catcode` assignment (I);
    - and review 11's refutation of admissibility under version 11's bounds, whose premise
      is unsatisfiable under version 12's (I).

    For every conjunct and bound added since version 7, for rules (a)-(d), and for version
    12's kernel class and keeps clause, the measured discrimination table names the theorem
    that fails under its weakening alone, layer by layer down to Check.v.
  - PASS and KILL graded under one (Inv, same_obs) exclude each other. Under equality the
    KILL never fires. Neither PASS nor KILL speaks of a document the model has no verdict
    on (`Proofs.v`).
  - On a toy whose io keeps the text, the KILL fires exactly because the forgotten part
    decides the outcome. It fires over a twin no run reaches, on its confirming pass, and
    both upper bounds hold (`Split.v`).
  - The relational protocol loop agrees with the functional one, for every pass function
    that states every triple. The functional one matches the oracle's own code on 340
    sequences, the confirming pass's Outside reason included. Eleven wrong loops are
    refused, each at the expected check (`mutants/`).
  - The scoping's holes can be stated, in LaTeX's measured order. Version 5's None dodge,
    the `\everyeof` escape and the `Some n` re-scan dodge are refused (`Holes.v` tests 6-8).
  - The Obligations, the DesignRequirements and the Treatment can hold together, with every
    PASS member's twins halting. They hold under the toy's one admissible pair (`Toy.v`).
  - **What the build pins** [M: build log]:
    - Coq's library is the opam switch's: `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH`
      and `OCAMLFIND_CONF` are unset, and `coqc -where` and `coqchk -where` must be the
      switch's `lib/coq`, which the log prints.
    - `h2/coq`'s three files are pinned by sha256 before they compile. Where git sees
      `f4f50725`, the pin is checked against that commit. coqchk re-checks every library.
    - No Record, Structure, Class, Inductive, CoInductive or Variant command in any library
      holds a `:=` but its own (the belt).
    - `Check.v` binds 240 heads: cited theorems, tests, sentinels, record fields, and 47
      eliminators. With its 303 definitional equations, each of its 543 statements is first
      elaborated ALONE, with no head in sight, so no hole, untyped binder or unfixed
      implicit argument can be filled from the head's type. Its comments are read as Coq
      lexes them, a string inside a comment included (version 12). The heads must be
      exactly `Check.heads`, and the 350 pinned names exactly `Check.defs`.
    - Coq then computes what the statements mean (stage 4a): from Check.v's 193 statements
      but its pins, its search reaches 303 AI0c definitions and fixpoints and 47 inductives
      and records (113 constructors, 88 record fields, each a plain projection, no let in
      their types), none opaque. Those are exactly the 350 pins: every reached definition
      has its equation, every reached inductive and record its eliminator binding, and every
      pin is reached. From the pins' own statements it reaches no AI0c object more.
    - Stage 4b prints one sha256 over the standard library's files that the 65 Coq names
      the search stops at come from (13 libraries, which load 214 `.vo` files), and the
      three `.v` files the primitive whitelist is read from. Nothing compares it: a LIMIT.
    - The log opens with the sha256 of every source file, the four files of `twin/` among
      them.
    - The audit runs Print Assumptions on each of the 1844 constants Coq lists and on
      Check.v's 741 names, by fully qualified name. Every assumption used is one of the
      names Coq's three primitive files declare with `Primitive` (27 of their 59). The Check
      library's 543 constants must be exactly the bindings checkv.pl parsed (version 12).
  - **287 planted rows ended as wanted** (§7) [M: `~/.cache/lp-ai0c/v12/plants/summary.txt`]:
    - 259 were refused at the stage meant to catch them (12 of them BARE rows, refused by
      the checks left in build.sh);
    - two controls passed, and two rows whose environment build.sh now clears left the
      control's log byte for byte (`R10T2_coqlib_env`, `R11C_T_env`);
    - six SHA rows and eleven LIMIT rows show what the checks cannot see;
    - seven BARE rows, with the checks they name taken out of build.sh, end ALL OK, as the
      build they answer did (version 10's on review 10's manifest-field plants, version 11's
      on review 11's pc1, and a wrong scan with its own G.txt once the precision check is
      stubbed too).

    Review 11's pc1, which ended ALL OK on version 11, is refused at Check.v's form with its
    culprit named.
- **Not claimed.**
  - That a kernel for pdfTeX meeting the Obligations exists.
  - That a real AI-7 `step*` can meet `ai7_agrees_stmt` and `lev_coherent_stmt`, or define
    scan's flag and the twin relation as stated.
  - Which `same_obs` the Treatment uses. Inv is determined by `twinK`, but part (3) must
    commit to one `same_obs` before any battery is graded. That the KILL is about LAYOUT
    rests on `twin` meaning what AI0c.v §3 and §5's lists D, G and O_L say (§1.7, §5).
  - That D4's search finds every place a layout routine chooses by cost or badness, and
    that `twin/gscan.py`'s G misses no global a layout routine assigns: both are readings of
    pdftex.web, not proofs [I]. The scan's recall and precision checks bound how it can be
    wrong, but it reads pdftex.web without web2c's change files, which the built pdfTeX ties
    in (a LIMIT, §5, §7). G holds no copy of a layout value made by other code (pdfTeX's
    `\pdflastobj` and its kin, the document's own assignments), so after such a copy a
    configuration has no twin of another layout; whether G should hold them is part of the
    owner's decision on twin's size (§5, §6).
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
  - Version 12 has not been reviewed yet.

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
   - **The tokenization-time table** (`args_scanned_stmt`, AI0c.v l.1307). AI-7's `scan`
     carries a flag: TRUE iff some token of this argument was TOKENIZED during this scan,
     that is, get_next made it from a file or terminal line (state ≠ token_list), not from
     a token-list level (AI0c.v l.417-424). The flag is trusted, like `scan` itself (§5). A
     scan in the segment whose flag is true and whose tokens decode to the argument's is a
     `TokScan` (l.1076), and the table is stated there: all 256 catcodes and `\endlinechar`
     are the ones the kernel declared (`env_holds`). It is read at the scan's end, which is
     exact for catcodes, since macro_call scans without expansion.
   - **Arguments scanned in their own segment** (`arg_scan = Some n`): the n-th scan after
     the segment's start stores tokens that decode to the kernel's (`ArgScanned`, l.1063),
     AND every scan in the segment that tokenized these tokens meets the declared table
     (`TokScansHold`, l.1081). Version 6 checked the table only at the scan `Some n` names.
     Naming a later token-list re-scan of equal tokens, which every
     `\DeclareTextFontCommand` command makes through `\text@command`, then left the file
     scan's table unstated (review 6, R6C-4). `Holes.v` test 8 refuses that declaration
     with a wrong table and admits it with the right one (l.664, l.685).
   - **Arguments declared scanned before the segment** (`arg_scan = None`): admissible only
     if no scan in the segment that stores those tokens tokenized any of them (`NoTokScan`,
     AI0c.v l.1089). So a kernel cannot declare None for an argument whose tokens the engine
     tokenizes during a scan in the segment; a token tokenized in the segment BEFORE the
     scan that stores it does not count (exception 1 below; AI0c.v l.1285-1291; review 7,
     R7C-4 (b)). Version 6 asked instead whether a FILE level was on top at the scan's end.
     A scan delimited by a token of `\everyeof`'s list, which next_line pushes above the
     file when it ends (catchfile's `\CatchFileDef` pattern), escaped that test (review 6,
     R6M-5); `Holes.v` test 7 refuses it now (l.611). Version 5's dodge, an earlier push of
     equal tokens, stays refused (test 6).
   - Both rules tie by tokens, so they also refuse a truthful declaration when another
     argument with equal tokens is tokenized in the same segment under another table; the
     kernel then cuts the segment there (completeness only).
   - **What the table rule does not state** (AI0c.v l.1295-1306):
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
     (`lev_coherent_stmt`, AI0c.v l.1230). The step condition is `HeightStep` (l.672), which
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
     R6M-8). Version 7 dropped it (AI0c.v l.294-305), so `FaithfulEngine` is
     `OracleAgreesAt` at every document (`faithful_agrees_at`, Proofs.v l.1003-1005,
     `exact (H d)`), and for such a relation it says nothing about a document nobody ran.
7. **A treatment starts its body no later than the statement says, and cannot tell apart
   what part (3)'s observers relate. A PASS member's passes reach its body start, and its
   twins halt.** A treatment (`Treatment Inv same_obs K`, AI0c.v l.2000) is a kernel that
   meets the Obligations and the DesignRequirements and is pinned. Its γ, occurrence
   predicate and cached keys are closed under `same_obs` on `Inv`, toward every twin from
   which the model halts. PASS (3) adds two conditions on each member it lists, on the
   member's own passes (below).
   - **The pin** (`Pinned`, l.1921; F9). The statement's body start (`BodyStart`, l.1908)
     holds at any configuration where the main file's level is at or past the END of the
     unique literal `\begin{document}` of `d_main` (`body_pos`, l.1843). The main file's
     level is the file level DIRECTLY over the terminal, under ANY levels above it, and
     "at or past" compares (line, column). A run's first such configuration is the one
     produced by the step that reads the literal's `}`, while `\begin`'s argument is
     scanned. So the latest pinned body start is the last boundary before that step:
     - at the latest, the pop of a backed-up `\begin` level, when a preamble command's
       `\@ifnextchar` peeked it (as `\@fileswith@ptions` does after a package's name,
       latex.ltx l.19421-19424);
     - otherwise, the dispatch point before `\begin` is fetched.

     Either one comes before `\begin`'s body, `env/document/before`, `\document`, the .aux
     read and every `begindocument` hook (scoping §2.4 (i)) [R: AI0c.v l.1482-1493;
     review 6, F6-2; review 7, R7F-5, R7C-4 (c)].
     - **Why the two wordings agree.** AI0c.v l.1488 says "the last boundary up to that
       configuration". That agrees, because the configuration is no boundary [I from R].
       A boundary (`AtBoundary`, AI0c.v l.649-651) is a dispatch point (`Bnd`, `BndTok`),
       a configuration whose producing step has a stack event (`lev`), or one with a
       page-builder event (`pb`). The step that reads the `}` fails all three:
       - it runs inside macro_call's argument scan, so it is not a dispatch point;
       - it reads a byte of the line the main file's level holds, so it neither pushes
         nor pops a level (the literal has no line end, AI0c.v l.1834-1836);
       - it is neither build_page's entry nor its return.

       Version 8 gave only the first reason; boundaries also include lev and pb events
       (review 8's closure lens, its R7C-4 check).
     - Version 7 named only the dispatch before `\begin` is fetched, which is wrong after
       such a peek (R7F-5).

     A pinned kernel's body start comes no later than that on every pass its abstract
     files allow (`NotLate`, l.1915). It may come earlier, so a document that fails in its
     preamble can still be decided from a preamble boundary.
   - **No page-builder clause.** Version 6 also forbade a page builder entry before the body
     start. Every standard class enters build_page while it loads, so that clause put every
     pinned kernel inside `\documentclass` (review 6, R6C-1, R6M-1, F6-1; F9). It is gone.
     The literal alone stops review 5's late start (R5M-1). Every page builder entry after
     the body start is a segment end (SegEnd), so it passes through a closed γ; since
     version 11 it is also a top-level boundary, with no hole open or resumed there
     (`page_segments_stmt`'s second conjunct; AI0c.v l.1498-1513; "What closure buys"
     below).
   - **The literal's column** (review 7, R7F-1; review 8, R8F-3; AI0c.v l.1514-1569).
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
       format and its identity xord [R: AI0c.v l.1523-1540 cites each of these]:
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
       (AI0c.v l.1532-1535; review 8, R8F-3).

     So `body_pos` is None (GRAY) when any of four rules applies:
     - (a) the literal's line, from its start up to and including the literal's first
       byte, holds two consecutive equal bytes. This is exact for the shift and
       conservative otherwise (`has_pair`, l.1786; l.1847).
     - (b) a `%` byte comes before the literal on its line. Then the literal is in a
       comment, or follows `\%`; it is GRAY either way, which is conservative (l.1847).
     - (c) `d_main` also holds another spelling of the environment's start: `\begin`, then
       one or more spaces, tabs, CRs, LFs or `%`-comments to their line's end, then
       `{document}` (`other_begin`, l.1808; review 7, R7C-2, R7F-6). `\begin{ document}` is
       not one: its argument is ` document`, another environment.
     - (d) `d_main`'s first line begins with `%&` (`first_line`, l.1822; `pct_amp_line`,
       l.1832; l.1844; review 8, R8F-3).
       - **When texmfmp.c parses it.** It runs parse_first_line on the main input file
         when texmf.cnf's parse_first_line is set and the command line names no format or
         no TCX (texmfmp.c l.984-987). The local TL2026's texmf.cnf sets it at l.746, and
         unsets it only for tex and initex [R: AI0c.v l.1550-1569, from the texk/web2c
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
     `d_main` or occurs in it twice or more (AI0c.v l.1570-1575). Then no pinned kernel
     decides the document, by Pinned's first conjunct, which `pinned_needs_body_start`
     (Proofs.v l.1413) restates. Without a page-builder clause, that conjunct is what keeps
     such a document from taking a late start: with no BodyStart, Pinned's Until bounds
     nothing [I from R: AI0c.v l.1908-1926].
   - **PASS members reach their body on every pass** (`KPass`, l.1931; `ReachesBody`,
     l.1939).
     - **The definitions.** `KPass K d fs` is Pinned's antecedent without the Until: K
       parses d, some abstract file state of K's describes fs, and K has a start state
       there, so the protocol may run a pass of d from fs. `ReachesBody K d` asks for a
       BodyStart on d's first pass, as version 7 did, AND on every KPass pass. So a later
       pass whose files (written by pass 1) hold the body is no longer outside the pin
       (review 7, R7C-2, R7F-7). Pinned is unchanged. It is written without KPass because
       its Until needs K's configuration and body (l.1922-1926).
     - **The second pass is always covered.** A kernel that decides d runs d's second pass,
       from the abstract files its first pass ends with: after rc 0 a confirming pass,
       otherwise a retry, and a pass without a start state is Outside. So KPass holds on a
       file system that only a NON-initial abstract file state may describe
       (`decided_kpass_next`, Proofs.v l.1480; review 8, R8F-4).
       `pass_members_reach_body` (Proofs.v l.1564) writes the every-pass clause out where
       Check.v binds it (Check.v l.349; review 8, R8C-2's fix).
     - **The clause bites** (Sentinels.v §B, l.395-612). Take a two-pass toy whose first
       pass reaches its body start and whose twins halt. Its second pass, from the one file
       its first pass writes, never reaches a BodyStart.
       - Its PASS is refuted for every Inv, `same_obs` and battery (`two_pass_refuted`,
         Sentinels.v l.574).
       - Its kernel K2 is a treatment that decides it, under an admissible pair, and only
         the every-pass clause fails (`only_every_pass_fails`, l.590).
       - Under review 8's plantK (KPass narrowed to the kernel's initial abstract files),
         `decided_kpass_next` no longer compiles. With it removed, a scratch file proves
         that toy's PASS on Coq's primitives only [M: `~/.cache/lp-ai0c/v9/narrow/`:
         `plantK.out`, `FAIL Proofs.v`; `pass/docs/v27/spike/ai/ai0c/Narrow.v`,
         `pass_under_narrowing`, and `Narrow.out`'s Print Assumptions]. So the refutation
         rests on the every-pass clause.
     - **The residuals.** A body begun before its literal is reached leaves the pin loose.
       That residual is F9's and §6's, and so is the early-literal one.
   - (Version 12, replaced in version 13, part 2a, by "`twin` is the alternative decision"
     below.) **AI-7's twin relation** (`twin`, a field of `Resumable`, AI0c.v l.427-571; review 7,
     R7F-2; review 8, R8F-5; version 11: review 10, R10F-1, R10F-2, R10F-5, R10F-6).
     - **The definition** (version 11). `twin` is GENERATED by the DECISIONS layout makes,
       with every value downstream computed by pdfTeX's own code. pdfTeX_L (trusted prose,
       AI0c.v l.431-461) is pdfTeX in which these decisions are free and every other step is
       pdfTeX's own:
       - (D1) line_break's breakpoints: any sequence of the legal breakpoints of the list it
         is given, every forced one among them, through to the paragraph's end, with or
         without the discretionaries hyphenate inserts (either of line_break's passes);
       - (D2) build_page's page break: any legal page breakpoint of the contributions, and
         for each insertion any split vert_break can make there;
       - (D3) vsplit's split point: any legal breakpoint of the box's list;
       - (D4) no other place where a layout routine chooses by cost or badness.

       §5 cites each with its pdftex.web lines. `twin c c'` holds iff c' is a configuration of
       a pdfTeX_L run from the same pass start as c's (pdfTeX's own decisions are one choice),
       at the same program point, ALIGNED with c on the input (version 12: it has consumed
       the same input, (A1)-(A3) of AI0c.v l.473-492, below), agreeing with c up to renamed
       pointers on everything except (i) node-list contents and allocation effects; (ii) G,
       the globals and eqtb entries that the routines of D1-D3 and of the downstream list
       assign, less the input state (§5 lists G in full, from `twin/G.txt`); and (iii) O_L, what ship_out writes (the PDF bytes, the
       expansions of deferred `\write`, `\special` and pdfTeX whatsits into their files),
       with the transcript those routines and the output routine's run print. c' is coherent
       and well-formed, and no run from c' exceeds AI-5's proved bound on main memory.
     - **What follows** [I from R: AI0c.v l.462-470]. A box packed `to 10pt` is 10pt wide on
       the same material, since hpack copies the spec (pdftex.web l.21135-21136; R10F-2).
       Page and contribution-list totals and word counts (§3.1's node-list observers),
       marks, `\prevgraf`, `\topskip` glue and the display parameters are what pdfTeX
       computes on the twin's layout, so twins may differ in them (R10F-1, R10F-6), and never
       in a free value (R10F-5). A deferred `\openout`'s file name, a `\write`'s stream and
       tokens, and a mark's tokens and class are input, which a twin shares (R9F-2).
     - **Version 10's wording** tabulated `twin` field by field, each field "kept" or "may
       differ". Three reviews in a row found a wrong row: R9F-2's whatsit fields, R10F-2's
       `to` width, R10F-1's observers, R10F-6's glue, `cur_mark`, display parameters and
       xform dimensions. And a "may differ" bounded no value, so a twin with extreme widths
       could make the model overflow where no layout does (R10F-5). The class was that each
       field was a separate judgment and nothing tied a may-differ value to material.
       Version 11 replaces the table by the three lists of §5.
     - **Version 9's wording** kept only the TOKEN LISTS of whatsit and mark nodes, so a
       twin could differ in a deferred `\openout`'s file name, a `\write`'s stream or a
       mark's class, none of which layout computes, and the name decides rc at ship_out
       [M: review 9's constructed `w1.tex` and `w2.tex`, which differ only in
       `\openout5=okname.txt` and `=/okname.txt`, end rc 0 and rc 1,
       `~/.cache/lp-ai0c/review9/fresh/tex/`] (R9F-2).
     - **The memory clause** (l.480-489). AI-5 is the capacities milestone. Its
       fragmentation lemma bounds `lo_mem_max` by a function of `var_used`'s peak and the
       finitely many node sizes [R: `b3828c3b:docs/v27/spike/AI-scoping.md` l.649-652 and
       row AI-5 of §8.3, l.1446, as AI0c.v l.539-543 cites them]. Nothing there puts that
       bound BELOW main memory's size with a margin [I]. So a configuration from which some
       run exhausts main memory, where c's run does not, is not a twin of c. Such
       memory-exhaustion splits are trusted OUT by this definition, and no Coq check
       excludes them (§5).
     - **Version 8's wording.** Version 8 asked only that memory use be within the bound at
       c' itself. A twin at the bound then has a successor past it, which `adm_inv_lower`
       and `adm_step` force into every admissible Inv. So Inv's prose upper bound could not
       hold as worded (R8F-5).
     - **Trusted.** Like scan's flag, `twin` is TRUSTED: AI-7 defines it against the
       program text (§5). How large it is, the free decisions or only those pdfTeX's code
       makes for some values of the layout parameters, is the owner's decision (§6).
     - **Why on `Resumable`.** It relates configurations, which may hold control state
       outside the PS store, and `conf` exists only there; the Layout reads PS states.
   - **`same_obs` is the one parameter part (3) fixes; `Inv` is determined.** `ObsAdmissible`
     (l.1970) is a Record of eleven fields:
     - **`Inv` is an INVARIANT.** Every pass starts in it (`adm_start`), step keeps it
       (`adm_step`), and on every step from it the stack's height is coherent (`adm_height`,
       by `HeightStep`). So every configuration some pass reaches is in Inv (`reached_inv`,
       Proofs.v l.1057), and Proofs.v's run lemmas hold from any configuration of Inv.
       Section Compose runs over any set G that step keeps and on whose steps heights are
       coherent (Proofs.v l.207-209). It is instantiated with one job's reached
       configurations for `kpass_exact` (l.645), and with Inv for the treatment theorems.
     - **Inv's two bounds.** Inv contains every twin of a reached configuration that keeps
       what `same_obs` must keep (`twinK`, version 12; `adm_inv_lower`, AI0c.v l.1974). And it
       holds nothing else: every configuration of Inv is reached by a run from a reached
       configuration or from one of those twins (`adm_inv_upper`, l.1975-1976; review 8,
       R8F-2).
     - **So Inv is NOT a free parameter.** `inv_determined` (Proofs.v l.1067) proves that an
       admissible Inv is exactly that set. adm_start, adm_step and adm_inv_lower give one
       inclusion, and adm_inv_upper the other. Inv is fixed by `twin`, and part (3) chooses
       only `same_obs` (AI0c.v l.1630-1644).
     - **`same_obs`'s first bounds.** `same_obs` is an equivalence (`adm_refl`, `adm_sym`,
       `adm_trans`; review 5, R5M-7). It relates every two twins in Inv that keep
       (`adm_obs_lower`, l.1980, over `twinK`). It relates two configurations of Inv only if a
       chain of such twins joins them (`adm_obs_upper`, l.1981-1982: the reflexive, symmetric
       and transitive closure of `twinK`, Coq's `clos_refl_sym_trans`; review 8, R8F-2).
     - **What `same_obs` keeps** (`Keeps`, AI0c.v l.1882-1890; `adm_keeps`, l.1983): what the Obligations read at a
       configuration of γ, and what the Layout names outside node lists. That is:
       - the dispatch SHAPE: big_switch or reswitch, and the reswitch's cmd, but not chr
         or cs, which with e-TeX's sparse registers can be a mem pointer (`disp_shape`,
         l.1870);
       - lev's shape (push or pop, and the depth);
       - pb's VALUE (an entry and a return are not related; review 6, R6M-7);
       - the input stack's shape (level kinds, token types, height);
       - whether history lets the run go on (`hist_ok`);
       - every `\catcode` and `\endlinechar`, eqtb entries that node lists do not change
         (review 6, R6C-5).
     - **What it need NOT keep:** pointers, positions, unread tokens, level labels, scan's
       pointer or history's value (review 5, R5C-2). Those differ between configurations
       whose node lists differ, since tokens and character nodes share one free list
       (pdftex.web l.3117-3157, l.9100, l.28850), and box warnings change history.
       `admissible_boundary` (Proofs.v l.1157) still holds: an admissible `same_obs` keeps
       boundaries.
     - **Where the bounds came from.** The two lower bounds are review 7's R7F-2. Without
       them `same_obs := eq`, or `Inv := Reached`, met every bound and gave review 1's
       trivial PASS (review 7's `pass_under_eq`). The two upper bounds are review 8's
       R8F-2. Version 8 stated them in prose only ("they need a Layout reader for node
       lists"). But `twin`'s trusted meaning is exactly what that prose said, so they need
       no reader: what layout decides is what `twin` relates (AI0c.v l.1701-1708).
     - **The bounds can be met together**, since version 12 for every Inv that meets its
       own bounds: the closure of `twinK` is then admissible (`keeps_admissible`, Proofs.v
       l.1641), since `Keeps` holds along every chain of `twinK` (`keeps_chain`, l.1629).
       Version 11 claimed it only "wherever `twin` keeps what `adm_keeps` keeps" [I], and
       review 11 showed a twin that does not (R11F-2; below, and §6). Split.v's `obs_split` equals its
       `bit_twin` (`obs_split_twin`, Split.v l.370) and is admissible with both upper bounds
       (`split_admissible`, l.373).
   - **Why the twins are unreached.** io_fs never changes along a run: Values.v defines no
     setter for it (l.192-204) [R: review 6, F6-3, A6-1].
     - So a reached twin of c that shares c's io lies on c's own deterministic run, and ends
       the same way.
     - Version 6's split asked for a reached twin, so for pdfTeX it could not hold under any
       io-keeping `same_obs` [M: review 6's `review6/audit/NoSplit.v`, `no_reached_split`,
       under its premises keep_fs, fs_const and io_of_fs]. Its port
       `~/.cache/lp-ai0c/v7/repro/v7/NoSplit7.v` compiles unchanged under version 9 [M:
       `~/.cache/lp-ai0c/v9/repro/asis.txt`].
     - In this model, reached twins that differ only in node lists never share an io across
       documents or passes [I from R: `review6/sound.md`, faith lens]. So closing over
       reached configurations alone would bind nothing.
     - The twins the closure ranges over are therefore configurations of Inv that no run
       need reach. Since version 9 they are exactly the runs from twins of reached
       configurations (`inv_determined`).
   - **Closure toward halting twins, and halting twins on each PASS member** (`ObsClosed`,
     AI0c.v l.1988; `Halts`, l.1947; `TwinsHalt`, l.1995; l.1645-1662).
     - **KILL side.** A twin from which the model is Stuck, or never halts, binds nothing in
       ObsClosed. `BodySplit` asks both runs to halt, so a Stuck twin cannot split a class.
       In version 6 a Stuck twin satisfied the split's negated conjunction trivially, and a
       KILL followed (review 6, R6M-3) [M: `~/.cache/lp-ai0c/v9/repro/v9/R6MStuck9.v`:
       `st_no_split`, `st_no_kill`].
     - **PASS side** (review 7, R7C-1). That restriction alone let a treatment read
       forgotten state wherever the twins that would tell it apart are Stuck or diverge.
       Review 7 built a variant of Split.v's toy in which the run from d0's body-start twin
       is Stuck. On its d0 it proved PASS (2) and (3), with a kernel whose γ reads the bit
       `same_obs` forgets. It did so under the very (Inv, same_obs) for which Split.v's
       KILL fires on d0, where that twin halts [M: review 7,
       `review7/closure/repro/r7/R7StuckPass.v`, `stuck_pass`, `pass_here_kill_there`].
       So `ai0c_pass_stmt` asks `TwinsHalt K d` of each member: on every KPass pass, every
       Inv twin, related by `same_obs`, of a reached configuration from which the model
       halts, halts too.
     - **What TwinsHalt buys.** There ObsClosed is the unrestricted closure
       (`closed_on_member`, Proofs.v l.1515). So a PASS treatment's γ, occurrence predicate
       and cached keys cannot tell a member's halting configuration from any of its Inv
       twins, Stuck ones included (`pass_closed_on_members`, l.1539). The unrestricted
       closure always implies ObsClosed (`obs_closed_weaker`, l.1530). So the restriction
       only ADDS treatments, and the KILL side stays conservative toward Stuck twins. A
       kernel that decides d runs d's first pass (`decided_kpass`, l.1459) and its second
       (`decided_kpass_next`, l.1480), so TwinsHalt always covers both.
     - **Review 7's PASS is refuted in the build** (Sentinels.v §A, l.105-394). Review 7's d0
       fails TwinsHalt for every kernel that meets the Obligations and decides it
       (`d0_fails_twins_halt`, Sentinels.v l.354). So its PASS is refuted, for every battery
       (`stuck_pass_refuted`, l.367). Review 7's kernel K0s is still a treatment that
       decides d0, under an admissible pair, and d0 reaches its body on every pass: only
       TwinsHalt fails (`only_twins_halt_fails`, l.378). The Inv there is the one
       `bit_twin` determines (`Ist`, l.294). Version 8's port used Inv := every
       configuration, which adm_inv_upper refuses [R: Sentinels.v l.60-62]. Review 7's
       `pass_here_kill_there` becomes `no_pass_here_kill_there` [M:
       `~/.cache/lp-ai0c/v9/repro/v9/R7StuckPass9.v`].
     - **The every-pass clause bites** (Sentinels.v §E, l.1153-1465; version 10; review 9,
       R9F-4). §A's Stuck twin is on the first pass, so §A survives a TwinsHalt narrowed to
       that pass (review 9's `TwinsHalt1.v`). In §E's toy, every configuration of d0's
       first pass, twins included, halts; on its second pass, from the file §B's first pass
       writes, the body start's twin is in the determined Inv, related by `same_obs`, and
       Stuck (`late_twin_stuck`, l.1407). A kernel that decides d0 runs that pass, so
       TwinsHalt fails (`late_fails_twins_halt`, l.1420) and the PASS is refuted
       (`late_pass_refuted`, l.1434). The kernel Kl is a treatment that decides d0, d0
       reaches its body start on every pass, and the first-pass TwinsHalt holds: only the
       every-pass clause fails (`only_late_twins_fail`, l.1445).
     - **A PASS over a non-trivial twin** (Sentinels.v §D, l.904-1151; version 10; review 9,
       R9F-1). Ported from review 9's `Reloc.v`: Split.v's configurations, but the bit is an
       allocation effect that decides nothing. `twin` is `bit_twin`, and a distinct twin of
       the reached body start, in Inv and related by `same_obs`, halts
       (`r_nontrivial_twin`, l.1120); no run reaches it [I: as Split.v's `twin_unreached`
       for the same configurations]. PASS
       holds on d0 under the determined Inv (`reloc_pass`, l.1130), so the KILL does not
       (`reloc_no_kill`, l.1147). So the eleven fields of ObsAdmissible do not make PASS
       impossible where `twin` is not equality, and an Obligations field that would (review
       9's obfield) breaks this section's `kr_obligations` (§7).
     - **Per member.** TwinsHalt is per member and on the member's own passes, where the
       kernel decides it; it is not global. A layout-dependent loop in one document forbids
       no other document's PASS. It is F21's grading precondition as a Coq obligation on
       each member (§4 F21, §6).
   - **The kernel class is the alternative-outcome class** (version 13; review 12, R12K-1,
     HIGH). The protocol GRADES one pass's (rc, pdf), the cause reported beside it: the
     confirming pass, after a pass with rc 0, or the loop's last pass when it fails
     (LoopRel, AI0c.v l.215-225). From every other pass it reads only whether rc is 0 and the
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
     - **The class** (AI0c.v §7, §8). A summary may end a pass with `EndsAlt alts` (l.827): a
       finite set of ALTERNATIVES, each an `Alt` (l.810) that is an exact end `AExact rc pdf
       err w` (what `Ends` states) or an rc-bit end `ARc rc0 w` (what `EndsRc` states), each
       with its own write set. Its `SoundRes` case (l.1290) says the job halts inside the
       segment and its outcome satisfies ONE alternative, with that alternative's files in
       γ (`AltHolds`, l.1262): the real outcome lies in one alternative's γ. The fold ends
       such a pass with `PEndedAlt` (`PassRes`, l.910; `res`, l.1156). So per alternative a
       kernel states only what LoopRel consumes from the pass in its role: at a pass the
       loop may retry or confirm from, the rc bit and the files (`ARc`); where the loop
       grades it, the exact triple (`AExact`). That triple is exactly what the graded
       (verdict, cause) needs, since `verdict_of` is injective [R: AI0c.v l.201-202:
       `VCompiles` only for (0, true), `VFails rc pdf` otherwise]. An alternative always
       carries files, also at the confirming pass, whose files no pass reads; a kernel
       that states nothing there uses an abstract file value whose `k_gamma_files` holds of
       every file system, since `kF` is its own type [I].
     - **The loop** (`loop_dec`, l.1036; `retry`, l.1069, is its verdict). The loop now
       computes a `Decision` (l.927): the graded (verdict, cause), or Outside with a reason.
       At each pass it takes every END of the pass result (`over_alts`, l.1008: the one end
       of a `PEnded` or `PEndedRc` pass, each alternative of a `PEndedAlt` set), continues
       from it as version 12 did (an exact end as version 11's `PEnded`, an rc-bit end as
       version 12's `PEndedRc`, Outside `WUngraded` where the loop would grade it), and
       combines the continuations with `agree` (l.981): their common (verdict, cause) where
       every one is decided and they are equal, else Outside (the first Outside
       alternative's reason, or the new `WAlternatives`, l.904, where two decided ones
       differ or the set is empty). The confirming pass is read the same way: each of its
       ends is graded, and they must agree. The comparison is on the verdict AND the cause
       (`dec_eqb`, l.971): `KReady` drops the cause, so the loop's decision carries it, and a
       kernel that decides gives one cause too. `over_alts_iff` and `loop_dec_S` (Proofs.v
       l.841, l.807) prove it: a set decides (v, e) iff it is nonempty and every
       alternative's continuation decides (v, e).
     - **Tests** (AI0c.v §11, l.2427-2473): `alt_agree` (review 12's Rc.v shape, two rc-bit
       alternatives, KReady), `alt_exact_agree` (the same, two exact ones), `alt_files_agree`
       (rg0/rg1's shape: the alternatives' files differ too, KReady), `alt_split` (the
       continuations' verdicts differ: Outside `WAlternatives`), `alt_cause` (two compiling
       ends of the confirming pass with different causes: Outside), `alt_empty`,
       `alt_ungraded_last` and `alt_one` (a set of one exact end decides what toy_fail's
       `PEnded` passes do). `loop_rel_agrees_stmt` (l.2510) now quantifies over pass
       functions that state every triple (`StatesTriple`, l.2502), since `rel_of` relates no
       set of alternatives to an outcome either; mutants/RefuteM1-3 discharge it so.
     - **Version 12's ends are the one-alternative cases** (Proofs.v l.2143-2177): rewriting
       every `PEnded` and `PEndedRc` pass as its set of one end (`one_alt`, AI0c.v l.1018)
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
     - **Re-proved with nothing admitted** (Proofs.v). `main` and `main_trace` (l.415, l.528)
       for every pass the fold ends, through `EndsAs` (l.405: ONE of the pass result's ends
       holds); `kpass_exact_gen` and `kpass_exact` (l.641, l.664), whose statement
       `kpass_exact_stmt` (AI0c.v l.1535) gains a third conjunct for `PEndedAlt`;
       `cont_uniform` (l.958), now on the loop's DECISION: one (verdict, cause) is the
       protocol's continuation after every outcome the pass result allows, each alternative
       included, since `agree` decides only where all do (`agree_decided`,
       `over_alts_decided`, `confirm_after`, l.758, l.775, l.935); `retry_uniform`,
       `retry_sound` and `decider_exact` (l.1000, l.1012, l.1027); `kernel_loop` (l.1055: at
       the loop's pass k the kernel is in the files of the end the real run's outcome lies
       in, with the same decision); `kernel_role` (l.1089); `decided_kpass_next` (l.1743).
       `graded_functional`, `graded_from_start` and `graded_protocol` do not read the class
       and compile unchanged. No Obligation was added. Print Assumptions on `rc_summary`,
       `kill_iff_split` and `decider_exact`: primitives only; `loop_one_alt` is closed [M:
       `~/.cache/lp-ai0c/v13/p1/pa/PA.v`].
   - **A KILL means a split, by definition** (version 13, part 1; review 12, R12K-1). Part 1
     made the KILL hold its split as a conjunct, then version 12's `BodySplit` \/ `PageSplit`,
     with the every-treatment-Outside conjunct a theorem of the others (`kill_of_splits`,
     `kill_iff_split`), so that a KILL can never hold without a layout split, whatever the
     kernel class misses. Since part 2a that KILL is `ai0c_kill12_stmt` (and `kill_of_splits`
     and its siblings are about it), and `ai0c_kill_stmt` is over `DecisionSplit` (below,
     "The two meanings").
   - **Two strengths of the KILL** (version 13; review 12, R12K-2, LOW). The oracle grades
     (rc, PDF written) and reports the cause beside it (`_oracle.py` l.2290-2311,
     first_error_block: "A DIAGNOSTIC, NOT EVIDENCE"), while a split as stated counts a
     difference in the cause alone. Both strengths are stated: part 1's `BodySplitV`,
     `PageSplitV` and `ai0c_kill12_v_stmt` (version 12's splits), and part 2a's
     `DecisionSplitV` and `ai0c_kill_v_stmt` (below), each implying its KILL. Which strength
     a KILL may rest on is the owner's decision (§6); every KILL is to be reported with its
     strength.
   - **Sentinels.v §H (c)** (l.2967-3504) ports review 12's Rc.v. On `out_rc` (l.2991), a
     pass from no files ends rc 0 with a PDF or rc 1 with an error by the bit layout sets,
     writes the aux file either way, and every pass from the aux file compiles.
     - Neither version 12 split holds: every configuration of every pass the protocol runs,
       in either role, grades VCompiles with no cause (`rc_no_page_split`,
       `rc_no_body_split`, l.3038, l.3051), so part 1's KILL fails by its split conjunct
       alone (`rc_no_kill_split`, l.3071). Since part 2a these theorems are about version 12's
       statements under their *12 names (`ai0c_kill12_stmt`, `Treatment12`,
       `ai0c_pass12_stmt`); the next part ports §H (c) to DecisionSplit.
     - `Krc` (l.3078) ends the first pass with TWO exact alternatives and never reads the
       bit. It is a treatment that decides d0, outside version 12's class (`rc_treatment`,
       l.3185), so the KILL also fails by its last conjunct (`rc_no_kill`, l.3202), and PASS
       holds on [d0] (`rc_pass`, l.3219).
     - Under version 12's class (no set of alternatives, the premise) and version 12's KILL
       (no split conjunct), the weakening, the KILL holds (`rc_kill12`, l.3444, through
       `rc_v12_outside`, l.3366, review 12's proof, and `K0rc`, l.3238, the pinned kernel that
       reads the bit). `rc_summary` (l.3487) collects all of it. So each weakening has a
       sentinel: the split conjunct dropped breaks `rc_no_kill_split`, version 12's class
       breaks `Krc` and with it `rc_treatment`, `rc_no_kill` and `rc_pass` [I: by the proofs;
       the plant rows are version 13's evidence part].
   - **The two meanings, stated directly** (version 13, part 2a; review 12, R12C-1 = R12W-1,
     R12W-2..6, R12C-3, R12T-2; brief §0, §2). Reviews 10, 11 and 12 each found the next gap
     between a hand-made approximation and what PASS and KILL are meant to say. Version 13
     fixes the class: it states the two meanings in Coq (AI0c.v §10c) and proves the rest.
     - **PASS(d)**: some treatment decides d, and then EVERY pdfTeX_L run of d's protocol (any
       legal decision at every decision call, on every pass, with LoopRel's continuation) has
       the graded outcome the treatment gives. `pass_meaning_stmt` (AI0c.v l.2583)
       says it: where K decides d, d's pdfTeX_L protocol (`LProtocol`, l.2551: the oracle's
       loop over `LPass`, l.2545, a pdfTeX_L run of a pass that halts) has an outcome, every
       run of it has K's (the verdict, and for KNotReady the cause, `graded_as`, l.2570),
       and all of them have ONE (verdict, cause). `pass_meaning` (Proofs.v l.2876)
       proves it of every treatment, under every admissible (Inv, same_obs), at every
       legality, with nothing admitted and no Obligation added; `ai0c_pass_meaning`
       (l.2899) gives it for every member a PASS lists. pdfTeX's own protocol is
       one of the runs (`protocol_lprotocol`, l.2818).
     - **KILL(d)**: d's graded outcome DEPENDS on a layout decision. `DecisionSplit` (AI0c.v
       l.2599): on a pass d's pdfTeX_L protocol runs, in its role (`LRunsAs`,
       l.2562, over `LLoopPass`, l.2556), a configuration c that a pdfTeX_L run of
       the pass reaches and a twinD c' of c have different graded outcomes (`GradedIn`:
       pdfTeX's own continuation from each, the protocol going on from the files it leaves).
       `ai0c_kill_stmt` (l.2615) is `ObsAdmissible` /\ the K0 conjunct /\
       `DecisionSplit` d /\ every treatment Outside, and the last conjunct is a theorem of the
       others (`kill_of_decision_split`, `kill_iff_decision_split`, Proofs.v
       l.2915, l.2929): a DecisionSplit is two pdfTeX_L
       protocol runs with different outcomes (`graded_lprotocol`, `split_runs`,
       l.2836, l.2855), which `pass_meaning` forbids wherever a treatment
       decides d. The verdict-only strength (R12K-2) is `DecisionSplitV` (l.2606) and
       `ai0c_kill_v_stmt` (l.2624), with `decision_split_of_v`,
       `kill_v_iff_decision_split` and `kill_v_killL` (l.2942, l.2949,
       l.2962).
     - Where this departs from the brief: the brief's DecisionSplit takes the twin "in Inv,
       related by same_obs" and the pass by `RunsAs`. Here the split names no observer
       equivalence and no body start, and the pass is one the pdfTeX_L protocol runs: it is a
       property of d and pdfTeX_L alone [R: AI0c.v l.2599]. ObsAdmissible, which the
       KILL asks, puts c' in Inv and in c's same_obs class (`adm_inv_lower`,
       `adm_obs_lower`); every decision return a pass reaches is at or after a treatment's
       body start (`DecAfterBody`, below); and `RunsAs`'s passes are pdfTeX_L passes
       (`pass_lpass`, l.2788), so the brief's form is a special case, and the KILL
       also counts a dependence that shows only after an earlier alternative decision.
       Whether every two pdfTeX_L protocol runs with different outcomes give a
       DecisionSplit (the converse of `split_runs`) is not proved [I: by a hybrid of the two
       runs, jump by jump; not needed by any theorem here].
   - **`twin` is the alternative decision** (AI0c.v §3, the `twin` field l.594).
     `twin lg c c'` holds iff c and c' are RETURNS OF THE SAME CALL of the same D_i FROM ONE
     CONFIGURATION, under two decisions legal by lg. Nothing else: version 12's alignment
     (A1)-(A3), G as a definition ("agreeing outside node lists, G and O_L") and the copies
     axis are gone, because everything downstream of a return is the twin's own run, and
     every return is a fold state of every treatment (below). A new trusted field `dret`
     (l.492, beside `pb`) marks the returns [R: pdftex.web]: D1 (`DLine`), line_break's
     return to end_graf or init_math (l.24203; callers l.29990, l.30616), its span "Find
     optimal breakpoints" and post_line_break (l.24200, l.25767); D2 (`DPage`), inside
     build_page, the test at each legal page breakpoint (l.28253-28277, entered where
     pi < inf_penalty, l.28254), returning at fire_up(p)'s call (l.28274) where it fires and
     at l.28155 where it does not, and the choice for one insertion between the whole and a
     split (l.28317-28322, vert_break at l.28371); D3 (`DSplit`), vert_break's return to
     vsplit (l.27742). Coq sees one part of `twin`: `twinD` (l.2184) = `twin` /\ the same
     decision kind (both configurations decision returns) /\ `Keeps`, which since version 13
     also keeps `dret`'s value (l.2136). `DecRet` (l.675) is a boundary (`AtBoundary`'s
     last disjunct, l.679).
   - **Legality is a parameter** (`Legality`, AI0c.v l.428): `LegalAll`, any legal
     decision (version 11's D list), and `LegalChosen`, a decision pdfTeX's own code takes
     at that call for some values of the layout parameters it reads (which parameters, is
     the owner's to name, §6). `twin` takes it as its first argument, and every version 13
     definition that reads twin takes it. No proof inspects it, so every theorem holds for
     whatever relation `twin` gives at a legality; the two instances are stated
     (`pass_meaning_all`, `pass_meaning_chosen`, `kill_of_decision_split_all`,
     `kill_of_decision_split_chosen`, Proofs.v l.3031-l.3047). The owner's
     decision selects an instance and redesigns nothing.
   - **Abstraction is forced at every decision** (R12C-1 = R12W-1). `SegEnd` lists `DecRet`
     (l.1277), so no Post, Hole push or end of a summary runs past a decision return, and
     `dec_segments_stmt` (l.1567, a DesignRequirement, `dr_dec`, beside `dr_page`)
     says no hole is open at one. So the fold resumes every decision return that a pass
     reaches after its start at a top-level boundary (`dec_trace` and `dec_no_frames`,
     Proofs.v l.661, l.2632; `main_trace_at`, l.529, is main_trace for any
     forced end, and main_trace is its PageStart instance). The page-builder segment rule
     is kept, not restated: the triggering summary stops at build_page's entry; D2's
     returns are inside build_page, so the segment from the entry ends at the first one if
     it comes before the return, and the segments from there (fire_up's packaging and the
     output routine's tokens among them) are the kernel's.
   - **Decisions before a kernel's body start cannot escape** (brief §2). A treatment's
     body start comes no later than the first decision return of each of its passes
     (`DecAfterBody`, AI0c.v l.2507, a Treatment conjunct, l.2516), so a pdfTeX_L run
     cannot leave pdfTeX's run before the fold begins (`lpath_reroot`, l.2367). That is
     proved, not left as a LIMIT: an \sbox of a \parbox in the preamble is either after the
     body start, where the fold stops at its return, or the kernel is not a treatment.
     Every kernel can meet it by starting its body at a boundary before its passes' first
     decision return (Toy.v's does, `nodec_after_body`, l.2415); the KILL's K0 need
     not. The sentinel that shows the clause discriminates (a kernel that computes a
     preamble paragraph's layout in k_a0) is the next part's.
   - **Reached, Inv and the bounds are under pdfTeX_L.** `LStep` (pdfTeX's step or the jump
     to a twinD), `LReach` (its reflexive and transitive closure), `LHalts` and `LReached`
     (AI0c.v l.2191, l.2194, l.2197, l.2464). `ObsAdmissible` (l.2474) keeps
     version 12's eleven fields with Reached and `twinK` replaced by `LReached` and `twinD`:
     `adm_inv_upper` allows any number of jumps, so the later decisions of an alternative run
     get twins too. Then:
     - Inv is exactly what pdfTeX_L reaches (`inv_determinedL`, Proofs.v l.2455);
     - ObsAdmissible is satisfiable: (LReached, the closure of twinD) meets every field
       wherever the stack's height is coherent on pdfTeX_L's configurations
       (`lreached_admissible`, l.2570), and the closure of twinD meets them with any
       Inv that meets its own five (`keepsD_admissible`, l.2550, keeps_admissible's
       analogue);
     - review 11's CatConflict premise stays unsatisfiable: no twinD pair differs in a
       \catcode or \endlinechar (`catD_conflict_unsat`, `endlineD_conflict_unsat`,
       l.2584, l.2588);
     - every admissible same_obs relates a configuration that is no decision return to itself
       alone (`same_obs_off_dec`, l.2475), and equality, or pdfTeX's own reached set,
       is not admissible wherever a twinD exists that is another configuration, or one pdfTeX
       does not reach (`eq_not_admissibleL`, `reached_not_admissibleL`).
     `ObsClosed` (l.2493) binds toward twins from which SOME pdfTeX_L run halts (`LHalts`),
     which pass_meaning needs at every jump (a twin's own pdfTeX run need not halt where the
     rest of a pdfTeX_L run does); it binds at least toward the twins version 12's does
     (`obs_closed_of_halts`, l.2524). A PASS member's pdfTeX_L configurations halt
     (`LTwinsHalt`, l.2527, in `ai0c_pass_stmt`, l.2535, in place of `TwinsHalt`).
   - **How pass_meaning is proved** (Proofs.v §"version 13: pdfTeX_L"). A halting pdfTeX_L
     path is counted by its jumps (`LPath`, l.2275; `lreach_lpath`, l.2294). With no jump,
     `main` and pdfTeX's step being a function give the fold's end; at the first jump, at y,
     the fold has a state at y (`dec_trace`) with no frame (`dec_no_frames`), the twin y' is
     in Inv and same_obs (`adm_inv_lower`, `adm_obs_lower`), the rest of the run halts from
     it, so γ holds y' (`ObsClosed`), y' is a boundary (`Keeps`), and the same fold decides
     the rest (`lmain`, l.2651). One pass from the kernel's body start, through `a0_sound` and
     `lpath_reroot` (`lpass_exact`, l.2682); the loop by induction on LoopRel over pdfTeX_L
     passes, each pass's outcome in one of its result's ends and every end's continuation
     deciding the loop's (v, e) (`lloop_sound`, l.2709). No case failed, so no escape class
     is named for it [M: the build; Print Assumptions on `pass_meaning`,
     `kill_of_decision_split`, `kill_iff_decision_split`, `lreached_admissible` and
     `ai0c_pass_meaning`: PrimInt63, PrimFloat and PArray only, `~/.cache/lp-ai0c/v13/p2a/pa/`].
   - **BodySplit and PageSplit are retired from the KILL.** Under version 13's bounds a
     PageSplit needs a page builder entry that is also a decision return, and a BodySplit
     needs every boundary of its pass where a body could start to be one
     (`page_split_needs_dec`, `body_split_needs_dec`, Proofs.v l.2489, l.2505);
     pdfTeX's `dret` marks neither, since build_page's entry precedes every D2 test and a
     pass's first boundary precedes every decision [R: dret's prose]. Both lose their
     meaning. Their definitions stay, with version 12's statements that use them, under *12
     names (`ObsAdmissible12`, `ObsClosed12`, `Treatment12`, `ai0c_pass12_stmt`,
     `ai0c_kill12_stmt`, `ai0c_kill12_v_stmt`, AI0c.v §10b), and version 12's theorems
     (`kill_of_split`, `kill_of_page_split`, `kill_iff_split`, ...) are about those. Their
     sentinels are ported to DecisionSplit by the next part.
   - **What a decision span writes of a kept item** (brief §2; AI0c.v, twinD's comment
     l.2184) [R: pdftex.web, with twin/G.txt as the evidence of what the spans assign]. At
     every return both configurations are inside one caller, at no dispatch point, with no
     stack event and `pb` None, and no span pushes or pops an input level: the dispatch
     shape, lev's shape, pb and the stack's shape agree. No span assigns a \catcode or
     \endlinechar (G.txt's eqtb sites in the spans: line_break's \leftskip and \rightskip,
     l.24481, made finite whatever the decision; vsplit's box, l.27748, after the return).
     history: begin_diagnostic sets history:=warning_issued from spotless (l.6214-6216),
     reached from hpack's overfull and underfull reports inside post_line_break and from
     the page builder's tracing (l.28263); `hist_ok` compares history <= warning_issued, so
     it does NOT see that change. An error inside a span does change `hist_ok`:
     line_break's "Infinite glue shrinkage found in a paragraph" (l.24465, through
     check_shrinkage at l.24481 and l.25605) is raised whatever the decision [R/I: the scan is
     pdfTeX's own and the glue is made finite at its first report]; vert_break's "Infinite
     glue shrinkage found in box being split" (l.27695-27697) is raised by the scan up to
     the split point, so a D3 or D2 insertion-split pair whose decision decides whether that
     error is reported is NOT twinD. That is what Keeps excludes: neither PASS nor KILL sees
     such a split (§6). The page builder's own errors (l.28239-28246, l.28341-28350) come
     after the test returns or before the insertion's choice, outside the spans.
   - **The toys.** Every toy's Resumable has `dret` None, so twinD is empty and pdfTeX_L is
     the toy's own step (`nodec_twinD`, `nodec_lreach`, Proofs.v l.2387, l.2390). Toy.v
     is ported: its kernel is a version 13 treatment at either legality (`toy_treatment`,
     Toy.v l.455), PASS holds (`toy_pass`, l.509), no KILL (`toy_no_kill`, l.529) and
     `toy_pass_meaning` (l.544): version 13's statements are satisfiable together, which
     shows they are not contradictory, not that they discriminate. Split.v, Holes.v and
     Sentinels.v prove version 12's statements under their *12 names (their twins are not at
     decision returns, and their Resumables got `dret` None, twin's legality argument and
     `dr_dec`, nothing else); the next part ports them, with review 12's EscapeK.v and
     cp0/cp1 shape, review 11's cq0, and the sentinel for DecAfterBody.
   - **What closure buys** (VERSION 12's, kept under *12 names since version 13, part 2a;
     `treatment_outside_if_split`, Proofs.v l.1233). A treatment is
     Outside on d whenever, on some pass the protocol runs on d (`RunsAs`, AI0c.v l.2044),
     every NotLate boundary of that pass has a twin in Inv that `same_obs` relates to it,
     and the two have different GRADED outcomes (`BodySplit`, l.2071). Then the KILL fires
     (`kill_of_split`, Proofs.v l.1272).
     - **The graded outcome** (`GradedIn`, AI0c.v l.2059; version 12, review 11, R11F-1).
       The run from the configuration halts with (rc, st), and the protocol goes on exactly
       as LoopRel does. After the loop's pass k (role `RLoop k`, `PassRole` l.1898) it goes
       on by `LoopAfter` (l.223) from the files st leaves: the confirming pass if rc = 0,
       another pass while passes remain, else the verdict with this pass's error. As the
       confirming pass (role `RConfirm`), its own (rc, pdf) is the verdict and its error the
       cause. The passes after it are pdfTeX's own (`Pass`). `LoopPass` (l.2036) is the
       loop's pass k from its files; `RunsAs` adds the confirming pass. On a pass's real run,
       from its start, the graded outcome is the protocol's (`graded_from_start`,
       `graded_protocol`, Proofs.v l.1109, l.1125); it is unique (`graded_functional`,
       l.1096); and `looprel_after` (l.661) proves LoopAfter is LoopRel after a pass.
     - **Why any pass, in its role** [I from R; a deviation from the brief, which defined the
       outcome after a pass of the loop and kept the splits on the first pass]. Where no
       pass writes a file, every pass of d is the same run. A first-pass twin, whatever its
       rc, is then followed by passes that behave as d's own, and gets d's graded outcome.
       So with the first pass alone, the splits of Split.v and of Sentinels.v §C, §F and §G
       (none writes a file) were no splits, and their KILLs could not be re-proved. The
       confirming pass is graded, and it has twins like every pass, so a treatment must be
       closed there too. Each of those toys is now split on its CONFIRMING pass
       (`split_confirm`, Split.v l.395; `b_confirm`, Sentinels.v l.870), where the twin's
       rc 1 is the verdict.
     - **The proof** uses `kernel_role` (Proofs.v l.911). A kernel that decides d follows the
       protocol to that pass (`kernel_loop`, l.875), in an abstract file state that describes
       the pass's files; its pass there is not Outside; and ONE (verdict, cause) is the graded
       outcome after every outcome its pass result allows (`cont_uniform`). The proof also
       uses the closure of γ toward the halting twin, the pin, `admissible_boundary`, `main`
       on Inv at both configurations, and `graded_functional`. No Obligation was added: a
       twin's later passes start from the files its run leaves, which γ_files of the kernel's
       abstract files then holds (`EndsAs`), and `kpass_exact_stmt` quantifies over every file
       system those allow [R: Proofs.v l.762-817].
     - **The conservative direction** (review 6, R6M-2). Version 11 said that a split that
       shows only through a later pass's .aux is outside BodySplit and PageSplit. Under the
       graded outcome it is COUNTED, since a twin hands on the files it leaves. Sentinels.v
       §H (b) proves such a KILL (`fw_page_split`, `fw_kill`, l.2916, l.2939) where version
       11's first-pass split fails (`fw_no_split11`, l.2948).
     - `Split.v` builds a split over a twin that no run reaches (`twin_unreached`, Split.v
       l.324).
     - **On real LaTeX `BodySplit` fails** (review 10, R10F-3) [I from M: review 10's
       constructed `review10/fresh/tex/startstate.tex` and `box27.log` found one non-void box
       before `\documentclass`, box 27, LaTeX's `\@arstrutbox`]. Under version 11's twin, as
       under version 10's, the twins of a pass's first boundary differ only in what layout
       has done before it; since version 12 that follows from the definition, which aligns
       twins on the input (they have consumed the same bytes, §5), where version 11 assumed
       it. So on a document that does not read that box before a tabular,
       the first boundary has no split, and `kill_of_split` cannot fire.
     - **A split at one page builder entry** (version 11; graded since version 12).
       `PageSplit` (AI0c.v l.2088) asks for one configuration c_s on a pass the protocol
       runs, reached after a statement body start, at build_page's entry, with a twin in Inv
       that `same_obs` relates to it and a different graded outcome. A treatment is then
       Outside on d (`treatment_outside_if_page_split`, Proofs.v l.1291), and the KILL fires
       (`kill_of_page_split`, l.1353), both proved with no Admitted. The proof uses
       `kernel_role`, the pinned body start (the kernel's is at or before c_b), `main_trace`
       (Proofs.v l.512: the fold resumes c_s in a state a' with γ a' c_s and the pass's own
       value from there), page_segments_stmt's second conjunct (no hole is open there, so no
       frame), the closure of γ toward the halting twin, `admissible_boundary`, `main` at
       both configurations, and `graded_functional`. Sentinels.v §G builds one, on d0's
       confirming pass, where `BodySplit` fails at the first boundary of every pass
       (`page_no_body_split`, `page_split`, `page_kill`, Sentinels.v l.1959, l.1988).
     - **Why `dr_page` was strengthened, and how** [R]. AI0c.v's claim that every page
       builder entry after the body start is a segment end (AI0c.v l.1503-1504) holds by SegEnd's
       second disjunct, not by page_segments_stmt, whose version 10 form only said that a
       segment STARTING at a PageStart ends at a PageEnd: every Post's Until, every Hole's
       push and every Ends's or EndsRc's HaltsBefore stops at the first entry (`strict_split`,
       `hb_strict`, Proofs.v l.174, l.187). What it lacked was that the entry is a TOP-LEVEL
       boundary: a hole open across it leaves a frame whose continuation is sound only on its
       own push's run, so the twin's run is decided by nothing. Version 11 strengthens
       page_segments_stmt (it did not add a DesignRequirements field) with a second conjunct:
       where γ describes an entry, `k_open` is empty and `k_popped` is None (AI0c.v
       l.1342-1344). Under version 10's form, Sentinels.v §G's K1p, which holds a hole open
       across its split entry, is a treatment that decides the document
       (`page_weak_rest`, `page_v10_kill_refuted`). What a kernel gives up is [I]: it can
       run such an argument inline and cut at its push and its pop.
     - `treatment_case_blind` (Proofs.v l.1188) is the per-case fact behind it (R5M-5).
   - (Version 12, replaced in version 13, part 2a, by "`twin` is the alternative decision"
     below.) **`twin` is aligned on the input, and the bounds use only twins that keep** (version 12,
     part 2; review 11, R11F-2, R11X-1). Two things combined. Version 11's `twin` said what may
     differ but not which configurations correspond: G held the input state and all of eqtb,
     so two configurations of ONE run at two input positions met its literal definition
     (review 11's ts3, the 2nd and 3rd `\par` of `x\par x\par\catcode64=11 x\par`). And
     `ObsAdmissible` ranges over every reached configuration of EVERY document, while
     `adm_keeps` forces `same_obs`, and with it every pair `adm_obs_lower` relates, to agree
     on the kept items. So one twin pair anywhere that differs in a kept item refutes
     admissibility everywhere: under version 11's bounds, one reached configuration with a
     twin of another `\catcode` leaves no admissible (Inv, `same_obs`), and PASS and KILL are
     false for every battery and document (review 11's CatConflict.v, ported: Sentinels.v §I,
     `cat_conflict11`, `cat_conflict11_no_pass_no_kill`, l.3033, l.3044, with one reached
     configuration where review 11 asked two). That is not a question of measurement
     (R11X-1): one constructed document suffices, and an output routine that assigns a
     `\catcode` by layout is one (§6) [M: `~/.cache/lp-ai0c/v12/p2/tex/cqo0.log`, `cqo1.log`].
     Version 12:
     - **The alignment is part of `twin`'s definition** (trusted prose, AI0c.v l.473-492): c'
       has consumed the same input as c. (A1) the same files open, in order (`in_open`,
       `open_parens`, `input_file`, the file levels of `input_stack` and `cur_input`, e-TeX's
       `grp_stack`, `if_stack`, `eof_seen` and `\scantokens`' `pseudo_files`), a level's
       `name` compared as the STRING it numbers (corrected in part 4 of version 12: start_input
       sets `name` to a new string, pdftex.web l.12566, and font expansion's instances make
       strings, l.1335, so a file opened after a paragraph whose layouts expand fonts
       differently has another string number in each twin); (A2) in each,
       the same line and read position (`line`, `line_stack`, the buffer from each level's
       start to its limit with its loc, `first`, `last`, `force_eof`); (A3) the same `\openin`
       and `\read` positions (`read_open`, `read_file`). These are the 16 globals
       `twin/G.txt` marks <A> and its two file variables, taken out of G's may-differ set
       (§5). The input stack's token-list levels are not input: `Keeps` fixes their kind
       and token type, and their contents may differ where they come from G.
     - **`twinK` in Coq** (AI0c.v l.1882-1893). `Keeps L R c c'` is the conjunction
       `adm_keeps` states (the dispatch and level shapes, pb, the stack's shape, `hist_ok`,
       every `l_cat` byte and `l_endlinechar`), and `twinK L R c c' := twin R c c' /\ Keeps L
       R c c'`. All four bounds use it (`adm_inv_lower`, `adm_inv_upper`, `adm_obs_lower`,
       `adm_obs_upper`, l.1974-1982), and `adm_keeps` is `same_obs c c' -> Keeps L R c c'`.
       Not a field of `Resumable`, the brief's alternative: `Keeps` reads the Layout, which
       `Resumable` does not have [R].
     - **Proved** (Proofs.v §Keeping, l.1608-1740): `Keeps` is an equivalence and holds on
       every chain of `twinK` (`keeps_chain`), so for every Inv that meets its five own
       fields the closure of `twinK` is an admissible `same_obs` (`keeps_admissible`): the
       lower bounds cannot conflict with `adm_keeps`. Review 11's premise is unsatisfiable on
       `twinK` (`cat_conflict_unsat`, `endline_conflict_unsat`, l.1660, l.1664;
       Sentinels.v's `cat_conflict12_unsat`). `inv_determined`, `eq_not_admissible`,
       `reached_not_admissible` and `kill_needs_twin` are restated on `twinK`
       (`kill_needs_twin`'s premise is weaker, so it is stronger). Where every twin keeps (every
       toy here: their Layouts read nothing a twin changes), version 11's eleven fields give
       `ObsAdmissible` (`admissible_of_keeps`, `admissible_of_so`), and the toys' proofs and
       bound sentinels (Split.v's `split_kill_with_upper`, Sentinels.v §C's and §F's) are
       stated over `twinK`. Nothing is admitted; Print Assumptions shows primitives only [M].
     - **The meaning** (§6). Where layout changes a kept item, the configurations after the
       change have no twin the bounds use that differs in it; abstraction is forced at the
       last aligned point before the change, through ObsClosed and the kernel's soundness from
       there. Sentinels.v §I builds cq0's shape: under version 11's bounds no pair is
       admissible (`cq_no_admissible11`, `cq_no_pass_no_kill11`, l.3291, l.3301); under
       version 12's the configuration after the output routine's `\catcode` assignment has no
       twin but itself (`cq_no_twin_after`, l.3364), the page builder entry before it has one
       (`cq_twin_before`, l.3371), and the KILL follows from that entry (`cq_admissible`,
       `cq_page_split`, `cq_kill`, l.3339, l.3384, l.3401).
   - **What the KILL measures is what `same_obs` forgets, on `Inv`** (R5M-2). Since version 9
     both are bounded in Coq, above and below, by `twin` (since version 12 by `twinK`). So the KILL is about LAYOUT
     exactly as far as `twin` relates only configurations that differ in what layout
     decides (§5). Version 8 said these upper bounds "cannot be stated here"; relative to
     `twin` they can (review 8, R8F-2).
   - **The one grading** (review 6, R6C-3, R6M-4; AI0c.v l.1694-1700). PASS and KILL are
     claims about ONE (Inv, same_obs), which part (3) commits before any battery is graded.
     Since Inv is determined by `twin` (`inv_determined`), what part (3) commits is
     `same_obs`. The commitment is protocol, not Coq: each statement can still be
     instantiated with its own `same_obs`. What one pair buys:
     - `pass_kill_exclusive` (Proofs.v l.1365): a listed PASS member is never a KILL
       witness;
     - `kill_never_under_eq` (l.1379): under equality the KILL's own K0 is a treatment, so
       the KILL never fires, whatever Inv;
     - `kill_needs_twin` (Proofs.v l.1397): wherever `twinK` (since version 12; before,
       `twin`) is contained in equality, no KILL holds, whatever Inv and `same_obs`. `adm_obs_upper` then makes `same_obs` equality on Inv
       (by `rst_eq`, l.1035; review 8's `kill_never_under_upper`).

     So the KILL is entirely about what `same_obs` forgets, between the bounds `twin` sets.
     Plainly:
     - **`same_obs := eq`** makes the KILL impossible (proved). It is not admissible
       wherever a reached configuration has a twin other than itself, whatever Inv
       (`eq_not_admissible`, Proofs.v l.1584). Split.v has one (`split_eq_not_admissible`,
       Split.v l.466). So review 7's trivial PASS under equality, `pass_under_eq`, has a
       false premise there and gives no PASS (`split_no_pass_under_eq`, l.474). Review 7's
       file, as ported by version 8, compiles unchanged under version 9 [M:
       `~/.cache/lp-ai0c/v9/repro/ported.txt`, `v9/R7Fresh8`: `pass_under_eq` holds as an
       implication, and `pass_under_eq_void_at_split`].
     - **`Inv := Reached`** is not admissible wherever a reached configuration has a twin no
       run reaches, whatever `same_obs` (`reached_not_admissible`, Proofs.v l.1593;
       `split_reached_not_admissible`, Split.v l.479).
       - For pdfTeX the premise holds [I] at every reached configuration whose node lists
         could be otherwise, since a reached twin that shares c's io lies on c's own run.
       - Version 7's `eq_reached_admissible` is false [M: `R7Fresh8.v`,
         `eq_reached_admissible_false`].
       - On Split.v's io-keeping toy, the KILL under `Inv := Reached` fails at its first
         conjunct [M: `~/.cache/lp-ai0c/v9/repro/v8asis.txt`: version 8's `R6MInv8.v`,
         `no_kill_over_reached`, compiles under version 9].
       - Where `twin` is equality, Reached is the only admissible Inv: Toy.v's `Itoy` (Toy.v
         l.400), by `inv_determined`.
     - **`Inv := True`** is not admissible wherever some configuration is neither reached
       nor run from a twin of a reached one (`adm_inv_upper`). Review 6's no-layout toy has
       a forgotten bit that is control state, so its twin relation is equality. Its KILL
       under Inv := True still fired in version 8 (Kill68's `kill_fires_loose`). It is now
       refuted in the build (Sentinels.v §C, l.613-902) [M: build;
       `~/.cache/lp-ai0c/v9/repro/v9/Kill69.v`]:
       - its `same_obs` relates configurations no chain of twins joins
         (`kill68_obs_upper_fails`, l.727);
       - its Inv holds configurations no run from a reached one or a twin reaches
         (`kill68_inv_upper_fails`, l.739);
       - either one refutes the KILL (`kill68_refuted`, l.752; `kill68_not_admissible`,
         l.756);
       - everything else the old KILL used still holds (`kill68_rest`, l.895).

       Split.v's KILL, which is about a forgotten node list, survives both upper bounds
       (`split_kill_with_upper`, Split.v l.434).
     - **Where `twin` is not equality** (Sentinels.v §F; version 10; review 9, R9F-4;
       corrected in version 11, review 10, R10F-4). §C's twin is equality, so
       `kill_needs_twin` refutes its KILL too. §F takes Split.v's toy, whose twin is
       `bit_twin` and not equality (`split_twin_nontrivial`), with a `same_obs` that forgets
       the io as well as the bit. It relates d0's body start to d1's, which no chain of twins
       joins (`wide_obs_upper_fails`), so the KILL under that pair is refuted
       (`wide_refuted`). But that d0's KILL HOLDS under the admissible `obs_split`
       (`split_kill`; review 10's `review10/fresh/frepro/FSame.v`), and `wide_rest`'s last
       conjunct is `split_kill` moved to `obs_wide`. So weakening `adm_obs_upper` changes no
       verdict there: version 10's "the KILL would fire for a difference between documents
       that no layout computes" was more than §F showed.
     - **F rebuilt on §D's relocation** (Sentinels.v l.1567-1659; version 11). On §D's `Rr`,
       whose bit decides nothing, d0 is a PASS under (`Ir`, `obs_split`) (`reloc_pass`).
       `obs_wide` relates d0's body start to d1's, documents that differ only in their io,
       which no chain of twins joins (`wide_reloc_upper_fails`, l.1592). Every other field
       of ObsAdmissible holds for (`Ir`, `obs_wide`), BodySplit holds on d0 under it, and
       `Kr` decides d0. So with the upper bound as a premise the KILL fires on the very d0
       that is a PASS under `obs_split`, through `kill_of_split` (`wide_reloc_flip`,
       l.1629), and in the build `adm_obs_upper` refutes it (`wide_reloc_refuted`, l.1602).
       Review 10's `review10/fresh/weak/repro/WeakReloc.v` is the measurement under the plant
       `adm_obs_upper := True`: it proves both the PASS and that KILL.
   - **PASS (2) and (3)** (`ai0c_pass_stmt`, AI0c.v l.2011) are about ONE treatment, all inside
     `exists K`, with `ObsAdmissible` outside. PASS (2) is no contradiction on the battery.
     PASS (3) asks, for each listed member, `ReachesBody K d`, `TwinsHalt K d` and a
     verdict. `pass_kill_exclusive` and `pass_member_has_verdict` (Proofs.v l.1365, l.1443)
     are proved for these member conditions.
   - **The KILL** (`ai0c_kill_stmt`, AI0c.v l.2300): some pinned kernel with no observer
     restriction decides the document, the document is split (since version 13 a
     conjunct; above), and every treatment is Outside on it. So the KILL
     fires neither because the model has no verdict on d, nor because of where the body
     starts. `kill_has_verdict` covers d only; a Stuck TWIN is excluded by `ObsClosed` and
     `BodySplit`.
   - **GRAY by construction** (R5C-6). Two kinds of document are neither PASS members nor
     KILL witnesses:
     - one the model is Stuck on (`pass_member_has_verdict`, `kill_has_verdict`);
     - one whose `body_pos` is None (`pinned_needs_body_start`).

     Nor is a PASS member a document with a halting configuration, on a pass its kernel
     may run, that has an Inv twin from which the model does not halt (TwinsHalt).

Exactness comes from the run semantics alone. Some conjuncts only decide which summaries
are **admissible** (completeness and reuse), and no theorem uses them. `AI0c.v` marks them
`[admission]`, and `Proofs.v` shows which parts it discards. These conjuncts are:
- the hole's push count and tokens;
- `hist_ok` on the way;
- `caps_within` and `caps_end`;
- `Ends`'s "before the segment's end".

Three of `ai7_agrees_stmt`'s four parts are likewise used by no theorem: the start store,
"the engine halts ⇒ R halts", and the Stuck clause. They state what AI-7 must build.
PASS (3)'s member conditions are not admission: `pass_closed_on_members` uses TwinsHalt,
and `pass_members_reach_body` uses ReachesBody.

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
are under `~/.cache/lp-ai0c/`; the `where` column gives this commit's lines.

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

## 3. Map: each definition to its section of AI-scoping.md

| `AI0c.v` (§) | definitions | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 ∃ fuel and fuel monotonicity |
| §1 | `Doc`, `World`, `pass_io`, `Pass`, `Verdict`, `LoopRel`, `LoopAfter` (version 12), `Protocol`, `protocol_functional_stmt` | §2.3 protocol; §2.4 passes |
| §1 | `OracleOut`, `FsSem`, `Installation`, `Installed`, `FaithfulEngine`, `FaithfulCause`, `OracleAgreesAt`, `CauseAgreesAt` | §2.1 world premise; ADR-014 §4.2; ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1; §3.1; §3.5 |
| §3 | `LevelEvent`, `Resumable` (`step*`, `dispatch`, `lev`, `scan` with its tokenized flag, `pb`, `twin`), `Reach`, `Until`, `NthAfter`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7; §4.3 I_heap (twins) |
| §4 | `Bnd`, `BndTok`, `AtBoundary`, `PageStart`, `PageEnd`, `HoleEnd`, `HeightStep` | §2.1 boundaries; §2.4, §3.3 |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2); §2.2 (three uses; Copy) |
| §6 | `obsloc`, `obs_agree`, `Key` | §4.1 (M3) |
| §7 | `Delta`, `Res` (`EndsRc` since version 12), `Seg`, `Summary`, `K_cases`, `CutRes` | §2.2; §8 K = 64 |
| §8 | `Kernel`, `Why` (`WUngraded`, version 12), `PassRes` (`PEndedRc`, version 12), `retry`, `protocol_loop`, `lookup`, `select`, `fold`/`res`, `kpass`, `decide`, `decide_doc` | §2.3; §2.4 |
| §9 | `env_holds`, `ArgScanned`, `TokScan`, `TokScansHold`, `NoTokScan`, `SegEnd`, `PushOf`, `SoundRes`, `SoundEntry`, the 14 `Obligations`, the 5 `DesignRequirements` | §2.1-§2.4; §3.3; §4.1, §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt`, the three pdflatex corollaries and their `*_at` forms, `ai0c_no_contradiction_stmt` | §2.3; §8.2 AI-0c PASS (2) |
| §10b | `begin_document`, `begin_cs`, `env_document`, `is_prefix`, `locate`, `has_pair`, `is_blank`, `seps_then_document`, `other_begin`, `first_line`, `pct_amp_line`, `body_pos`, `disp_shape`, `BodyStart`, `NotLate`, `Pinned`, `KPass`, `ReachesBody`, `Reached`, `Halts`, `ObsAdmissible`, `ObsClosed`, `TwinsHalt`, `Treatment`, `ai0c_pass_stmt`, `ai0c_kill_stmt`, `RunEnds`, `Keeps`, `twinK`, `PassRole`, `LoopPass`, `RunsAs`, `GradedIn` (version 12), `BodySplit`, `PageSplit` (version 11; both graded since version 12) | §8.2 AI-0c PASS (2), (3) and KILL; §2.4 (i) the body start; §3.1 observers; §4.3 I_heap |
| §11 | 16 functional (six since version 12) and 9 relational named tests; `loop_rel_agrees_stmt`; 28 tests of `body_pos` and one of its literal's bytes; `LoopTable.v`'s 340 rows | §2.4 witness h1; run_to_fixpoint's branches; §2.4 (i) |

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
    is read.** The statement fixes it (`BodyStart`, AI0c.v l.1908). It is any
    configuration at which the main file's level is at or past the END of the unique
    literal `\begin{document}` in `d_main` (`body_pos`, l.1843). The main file's level is
    the file level directly over the terminal, under any levels above it.
    - **Its first occurrence in a run** is the configuration produced by the step that
      reads the literal's `}`, inside `\begin`'s argument scan. `\begin` is
      `\protected\def\begin#1` (latex.ltx l.15951), and get_x_token calls macro_call before
      it returns (pdftex.web l.9192-9205) [R: review 6, F6-2; AI0c.v l.1484-1488].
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
      overlap (AI0c.v l.1749-1751) [I from R].
  - **The literal's column** (review 7, R7F-1; review 8, R8F-3).
    - **Where it can differ.** The column `body_pos` counts in bytes is the column
      BodyStart reads in TeX's buffer, with one exception. On the literal's line, an
      expanded code in or just after a control-sequence name is reduced in place and shifts
      the rest of the line (pdftex.web l.8675-8678, l.8700-8726, l.8728-8737) [R]. Review
      7's `hat1.tex` showed it [M: review 7, `review7/fresh/tex/hat1.log` l.29, l.60]. The
      reduction needs two consecutive equal bytes of catcode 7.
    - **What holds otherwise.** Nothing else moves a position before the literal on its
      line, given the pinned format and its identity xord [R: AI0c.v l.1523-1540]. Those
      hold only without a `%&` first line, which can load another format and a TCX [R:
      AI0c.v l.1532-1535, l.1550-1569].
    - **So `body_pos` is None** on:
      - (a) two consecutive equal bytes on the literal's line, up to and including its
        first byte;
      - (b) a `%` before it on its line;
      - (c) another spelling `\begin`, separators, `{document}` anywhere in `d_main`;
      - (d) a first line that parse_first_line reads as `%&` (§1.7).
  - **Evaluated in Coq** [M: AI0c.v l.2376-2455: 29 `Example`s, 28 of `body_pos`, checked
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
    - or falls under (a), (b), (c) or (d) (AI0c.v l.1540-1575).

    `\begin {document}` compiles [M: review 6, `review6/meaning/tex1/sp.log` l.66, `Output
    written on sp.pdf (1 page`]. How often real documents fall in these classes is
    unmeasured (§6).
  - **The late-literal residual** (AI0c.v l.1576-1592). A body begun before its literal is
    reached leaves the pin loose on that document, since no configuration before the body
    is a BodyStart. Examples: a body begun by `\csname document\endcsname`, or by a
    `\begin{document}` in an `\input` file, with the unique literal later in `d_main`,
    after `\end{document}`, never executed.
    - **KILL side: conservative.** A loose pin only admits more treatments, so it makes the
      KILL, which quantifies over every treatment, harder to fire [I from R: AI0c.v
      l.2024].
    - **PASS side.** `ai0c_pass_stmt` asks `ReachesBody` of every listed member: a
      BodyStart on its first pass and on every pass its kernel may run (l.1939). A kernel
      that decides the member runs its second pass (`decided_kpass_next`), and Sentinels.v
      §B shows the clause refuting a PASS whose second pass misses the body.
    - **What ReachesBody misses.** It does not exclude a literal the run passes only AFTER
      the real body began: one skipped inside `\iffalse`, after a body begun by `\csname`
      [I]. There the pin is loose up to that literal, and part (3) must keep such documents
      out of PASS (3)'s members (§6).
    - Version 7's other example, the real begin written `\begin {document}` with the unique
      literal in a later comment (review 7, R7C-2), is GRAY by (c) since version 8.
  - **The early-literal residual** (AI0c.v l.1593-1603; review 7, R7F-6). A unique literal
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
    - **KILL side: NOT conservative.** Fewer kernels are Pinned, so fewer treatments need be
      Outside, and the KILL is graded over preamble twins [I].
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
  - both are stated over a `Treatment`, pinned to the statement's body start and closed
    under `same_obs` on part (3)'s invariant `Inv`, toward halting twins (`ai0c_pass_stmt`,
    `ai0c_kill_stmt`);
  - PASS (3) asks of each member that its passes reach its body start and that its twins
    halt where its passes do, so there the closure is unrestricted (`ReachesBody`,
    `TwinsHalt`, `pass_closed_on_members`);
  - a treatment is Outside wherever the body-start class is split over Inv twins whose
    GRADED outcomes differ (since version 12; before, whose first-pass (rc, pdf, err)
    differed), and the KILL then fires (`treatment_outside_if_split`, `kill_of_split`,
    `Split.v`); since version 11 also wherever one page builder entry after the body start
    is (`treatment_outside_if_page_split`, `kill_of_page_split`, Sentinels.v §G), the route
    that can fire on real LaTeX, where a pass's first boundary has no split (§6); since
    version 12 on any pass the protocol runs;
  - under one (Inv, same_obs) PASS and KILL exclude each other (`pass_kill_exclusive`),
    under equality the KILL never fires (`kill_never_under_eq`), and equality and
    `Inv := Reached` are not admissible wherever AI-7's twin relation relates a reached
    configuration to another, resp. an unreached, one (`eq_not_admissible`,
    `reached_not_admissible`);
  - since version 9 `ObsAdmissible` bounds Inv and `same_obs` from below AND from above by
    AI-7's `twin` (since version 12 by `twinK`, its pairs that keep what `same_obs` must
    keep, so the bounds can always be met together, `keeps_admissible`), so Inv is
    determined (`inv_determined`) and no KILL holds where `twinK` is equality
    (`kill_needs_twin`); and Sentinels.v proves in the build that the member conditions and
    the upper bounds refute what they were added to refute.
  **Open:**
  - one `same_obs` must be fixed from §3.1 and committed before grading (Inv is fixed by
    `twin`), or PASS and KILL can be graded under different ones;
  - AI-7's `twin` must mean what AI0c.v §3 says, or the four bounds bind other than meant
    (§5);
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
  - **KILL side** (since version 7): a Stuck TWIN binds no treatment and cannot split a
    class (`ObsClosed`, `BodySplit`, `PageSplit`; review 6, R6M-3).
  - **PASS side** (since version 8; review 7, R7C-1): Inv twins are unreached, so running
    the battery cannot measure whether they reach these sites, and twins (configurations
    of pdfTeX_L runs that differ in layout's decisions, §5's lists D, G and O_L) can reach `pdfshipout`,
    `makeover` or `doextension` [I: review 6, R6M-3 vote 0, as
    `ai.closure` R7C-1 reports]. The grading precondition is therefore a Coq obligation on
    each member, `TwinsHalt` (AI0c.v l.1995): every Inv twin, related by `same_obs`, of a
    halting configuration of a pass its kernel may run on the member, halts. Part (3)
    must discharge it for every member it lists (§6). Review 7's PASS through a Stuck twin
    is refuted in the build (Sentinels.v §A).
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
The argv is `-interaction=nonstopmode -halt-on-error main.tex` (AI0c.v l.156-159), as
`_oracle.py` l.1666 passes it. A wrong one makes the world premise false, which only AI-0c
part (2)'s differential can detect. The argv names no format, so a `%&` first line can
still select one (§6).

**The cause.** `FaithfulCause` relates the model's `ErrInfo` to the oracle's
`first_error_block` by a TRUSTED mapping, which is not the identity (AI0c.v l.307-314;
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
- **scan's flag** (AI0c.v l.417-424). It is TRUE iff get_next produced some token of this
  argument from a file or terminal line during this scan (state ≠ token_list), not from a
  token-list level. Like `scan`, it is trusted until AI-7 defines it against the program
  text. A flag that is false where a token was tokenized lets a `None` declaration and a
  wrong table through. It cannot make a verdict wrong, since the table is admission.
- **AI-7's `twin`** (AI0c.v l.427-571), below: pdfTeX_L's decisions D, the globals G, what
  ship_out writes O_L.
- **`d_main`'s binding** (AI0c.v l.145-150; review 6, F6-4). `d_main` is the bytes of the
  file the engine opens for the toplevel name the World's argv gives.
  - Only `body_pos` reads it, so it affects the pin, not the verdict.
  - Nothing in the statements ties it to what kpathsea's lookup of the toplevel name
    opens, which may be a case-folded match (F23).
  - The toys bind it to the engine's stdin, which pdfTeX never reads for its main file
    (Toy.v l.34-38).
- **The Layout's readers,** among them the main file's level and position, which
  `BodyStart` reads.
- **R's `step` and `store` between a job's start and its outcome.** `ai7_agrees_stmt` pins
  only the start state and the outcome. A step* with no intermediate states meets it for
  every engine, and under it every configuration looks alike (`Toy.v`). So the meaning of
  these claims rests on AI-7's step* being pdfTeX's program, statement by statement.

**What PASS and KILL mean, version 13** (part 2a; review 12, R12C-1 = R12W-1, R12W-2..6,
R12C-3, R12T-2; brief §2). The paragraphs after this one, from "What PASS and KILL mean, for
part (3)'s `same_obs`" to "One grading, by protocol", describe VERSION 12's definitions
(`twinK`, the alignment (A1)-(A3), G as the list of what a twin may differ in), which version
13 keeps only under *12 names for the sentinels; they no longer define `twin`. Version 13's,
in what is trusted and what Coq checks:
- **Trusted: what `twin` is** (AI0c.v l.594). `twin lg c c'` holds iff c and c' are
  returns of THE SAME CALL of the same D_i FROM ONE CONFIGURATION under two decisions legal
  by lg. D is version 11's list (D1 line_break's breakpoints, D2 build_page's page break and
  insertion splits, D3 vsplit's split point; (D4) none other, with the badness calls and
  "least" and "best" choices searched [R, and [I] that the search is complete]). Everything
  downstream of a return is the twin's own run, computed by pdfTeX's code, copies and kept
  items included. AI-7 defines it against the program text; nothing here checks it.
- **Trusted: where the returns are** (`dret`, AI0c.v l.492, beside `pb`): D1 at line_break's
  return to end_graf or init_math (pdftex.web l.24203; l.29990, l.30616); D2 inside build_page,
  at the test of each legal page breakpoint (l.28253-28277, entered where pi < inf_penalty,
  l.28254), returning at fire_up(p)'s call (l.28274) or at l.28155, and at the end of one
  insertion's whole-or-split choice (l.28317-28322, vert_break l.28371); D3 at vert_break's
  return to vsplit (l.27742) [R]. The span of D2 is the test and the choice, not fire_up or
  the output routine, which are downstream: so a twin pair at a D2 return differs in what is
  on the page and on the contributions, not yet in box255 or \outputpenalty.
- **Trusted: the two legalities** (`Legality`, AI0c.v l.428). LegalAll is version 11's D
  list; LegalChosen is a decision pdfTeX's own code takes at that call for some values of
  the layout parameters it reads, the rest of the configuration the call's. That every
  LegalChosen twin is a LegalAll twin is prose, not a Coq check. Which instance PASS and KILL
  are graded at is the owner's decision (§6); every theorem holds at both
  (`pass_meaning_all`, `pass_meaning_chosen`, `kill_of_decision_split_all`,
  `kill_of_decision_split_chosen`, Proofs.v l.3031-l.3047).
- **Trusted: capacities** (AI-5's precedent, applied, brief §2). A twin is not one where its
  decision makes some run from it exceed AI-5's proved bound on main memory, or font_max
  (auto_expand_font's overflow, l.17419-17420), or font_mem_size (l.17446-17447), or the
  string pool (expand_font_name's strings, l.17399), where the run from c does not. Font
  expansion makes a new font instance per new ratio inside hpack, which post_line_break calls
  inside D1's span, so a decision can exhaust font_max. As for memory, nothing puts a proved
  bound below the capacity with a margin, so such splits are trusted OUT by the definition.
- **Checked by Coq** (AI0c.v §10c; Proofs.v, "version 13: pdfTeX_L"):
  - `twinD` (l.2184) = `twin` /\ both configurations decision returns of one kind /\ `Keeps`
    (which also keeps `dret`'s value since version 13, l.2136); the bounds of `ObsAdmissible`
    (l.2474) are over twinD under pdfTeX_L (`LReached`, l.2464; `LReach`, l.2194), so Inv is
    exactly what pdfTeX_L reaches (`inv_determinedL`, l.2455) and same_obs lies between
    twinD and its closure; every admissible same_obs relates a configuration that is no
    decision return to itself alone (`same_obs_off_dec`, l.2475);
  - ObsAdmissible is satisfiable (`lreached_admissible`, l.2570; `keepsD_admissible`,
    l.2550) and review 11's CatConflict premise unsatisfiable (`catD_conflict_unsat`,
    l.2584);
  - every decision return a pass reaches after the body start is a fold state of every
    kernel run (`SegEnd`'s DecRet, l.1277; `dec_segments_stmt`, l.1567; `dec_trace`,
    l.661), and a treatment's body start precedes every decision return of its passes
    (`DecAfterBody`, l.2507);
  - PASS means every pdfTeX_L run of a member's protocol grades as the treatment says
    (`pass_meaning`, l.2876), and the KILL's last conjunct follows from DecisionSplit
    (`kill_of_decision_split`, l.2915).
  So what PASS and KILL mean now rests on four trusted pieces: `twin` (one prose definition,
  per legality), `dret`, the D list's completeness, and the capacities clause; and on what it
  rested on before (scan's flag, the step's granularity, the Layout's readers).
- **G is evidence, not a definition.** `twin/gscan.py` and `twin/G.txt` (unchanged in this
  part) list what the layout routines and the routines they call may assign. Version 13 uses
  them only to argue Keeps: that no decision span assigns a \catcode or \endlinechar, and
  which spans can change `hist_ok` (AI0c.v, twinD's comment, l.2184; §1.7). G.txt's header
  spoke of "the twin's alignment" and of "a twin may differ from c in G", version 12's text;
  part 2b corrected it and re-ran the scan narrowed to the decision spans as a measurement
  (below). Pinning its ROOTS, STOP and INPUT in a committed manifest, a call-graph completeness
  check and review 12's pg plant are still open (brief §2, R12T-2); done in part 3 (§7).
- **Review 12's twin findings under version 13**, one line each:
  - R12C-1 = R12W-1 (a decision copied before the next page builder entry escapes): closed
    in Coq by DecRet in SegEnd, `dec_segments_stmt`, `DecAfterBody` and `pass_meaning`; the
    sentinels (EscapeK.v's shape, cp0/cp1) are Sentinels.v §J (part 2b, below).
  - R12C-3 (G.txt's input-state list against (A1)): moot for the definition, since there is
    no alignment; G.txt's header text was corrected in part 2b (below).
  - R12W-2 (token-list contents, the copies axis): moot; twin lists no state, and an \edef
    of a layout value after a return is the twin's own run.
  - R12W-3 (pdf_char_used written from C): applies to G as evidence only; since part 2b the
    LIMIT row names C-side state (below).
  - R12W-4 (font and string numbers shift): moot; later font and string numbers are each
    twin's own run's, compared nowhere. font_max is now in the capacities clause.
  - R12W-5 (iterations of a tail-recursive loop are twins): moot; two iterations are two
    calls from two configurations, never two returns of one call.
  - R12W-6 (init_math's copies in G by name, \pdfobj's out): moot; both are downstream
    computation in the twin's own run, and G defines nothing.
  - R12T-2 (the scan's roots are self-consistency only): applies to G as evidence; the
    manifest and check are the next part's (done in part 3: twin/G.roots and
    precision_check.py's completeness check, §7).
- **The owner's twin-size decision has one axis now** (legality). The copies axis is gone:
  every copy is downstream of a decision return, where every treatment's fold stops and its
  γ holds every twin, which is what reviews 10-12 asked; R10F-1 and R12C-1 were findings
  exactly because a copy let exact layout be read. Version 12's owner items "mem out of G",
  "param_stack not input state" and the scan's reading choices are moot with it (G defines
  nothing). Part 2b's block opens §6.

**Version 13, part 2b: the sentinels, and what the decision spans write** (review 12, R12C-1 =
R12W-1, R12C-3, R12W-3, R12K-3; brief §2). Line numbers are this commit's.
- **The sentinels under pdfTeX_L.** Every toy marks its decision return with `dret` where its
  layout sets the bit, and every statement is for every legality `lg`. A KILL is proved through
  `kill_iff_decision_split` (no treatment examined); a PASS through version 13's `Treatment`
  (closures by `obs_closed_of_twinD`, Proofs.v l.3080; `DecAfterBody`; `dr_dec`), and its "no
  KILL" through `pass_excludes_kill` (l.3114: no KILL under ANY pair). Where the old
  discrimination no longer holds, the column says what replaced it.

  | Section | Version 13 result | Weakening, and what it gives | Replaces |
  |---|---|---|---|
  | Split.v | `split_decision` l.455, `split_kill` l.490 (both strengths), `split_no_pass` l.501 | under `eq`: `no_kill_under_eq` l.541; `split_eq_not_admissible` l.548, `split_reached_not_admissible` l.562 | same discrimination, over twinD and LReached |
  | C (Kill68) | refuted by `adm_obs_upper` (`kill68_refuted` l.780), by `adm_inv_upper` (`kill68_not_admissible` l.784) and by the split conjunct (`kill68_no_split` l.790); `kill68_rest` l.933 | either upper bound alone made `True` no longer gives the KILL | the split conjunct: a toy with no decision return has no twinD [R: `kill68_no_split`] |
  | D (relocation) | `kr_treatment` l.1278, `reloc_pass` l.1292, `reloc_no_kill` l.1309 (any pair); **the pass meaning sentinel** `reloc_meaning` l.1319: two different pdfTeX_L runs of d0's first pass (pdfTeX's own, and the jump to twin0, which pdfTeX never reaches), `pass_meaning` applied | its weakenings are in §J and §K, where the alternatives disagree | version 12's `reloc_pass12`, `reloc_no_kill12` kept |
  | F (wider equivalence) | Split.v's toy: `wide_refuted` l.1718, `wide_rest` l.1732 (changes no verdict, as in version 11); D's toy: `wide_reloc_refuted` l.1890 and `wide_reloc_no_flip` l.1893 | `adm_obs_upper := True` flips NOTHING: d0 is a PASS member, so it has no DecisionSplit and is a KILL under no pair (`pass_excludes_kill`, whose proof does not use `adm_obs_upper` [M: `~/.cache/lp-ai0c/v13/p2b/plant_obsup/result.txt`]); the version-12 flip needs version 12's split conjunct as well (`wide_reloc_flip12` l.1825) | NOT kept: brief §2 asked that the weakening still flip a verdict; under version 13 it cannot (§6) |
  | G (page split) | `page_first_boundary` l.2336 (the body start has no twinD), `page_split` l.2357 (DecisionSplit at the entry), `page_kill` l.2375 | `page_weak_rest` l.2401, `page_dec_kill_refuted` l.2447: with `dr_page` at version 10's AND `dr_dec` dropped, K1p (a hole open across the entry) decides d0 and `pass_meaning` is false for it | dr_page alone no longer flips: `pass_meaning` rests on `dr_dec` (Proofs.v `lmain`), and here the decision return is the entry, so either catches K1p |
  | H (a) lo0 | `lo_treatment` l.2940, `lo_pass` l.2959, `lo_no_kill` l.2967 | version 11's class: every such treatment Outside (`lo_v11_outside` l.2975, via `outside_if_first_triple_differs`), so the PASS is lost (`lo_v11_no_pass` l.2987); with version 12's KILL form, a KILL (`lo_v11_kill` l.2996) | the flip is now PASS to none (version 13's KILL holds DecisionSplit, which fails) |
  | H (b) second pass | `fw_split` l.3151 (RLoop 0), `fw_kill` l.3182 | version 11's first-pass split misses it (`fw_no_split11` l.3201, over the canonical pair) | same |
  | H (c) Rc.v | `rc_treatment` l.3518, `rc_pass` l.3538, `rc_no_kill` l.3546 | version 12's class: Outside (`rc_v12_outside` l.3554, via `outside_if_first_rc_differs`); both weakenings: the KILL (`rc_kill12` l.3566); `rc_summary` l.3584 | version 12's `rc_kill12` restated over version 13's Treatment with the class as a premise |
  | I (cq0) | `cq_admissible` l.3976, `cq_no_twin_after` l.3979 (no twinD after the \catcode change), `cq_twin_before` l.3982, `cq_page_split` l.3990, `cq_kill` l.4013 (KILL, no PASS) | version 11's bounds: nothing admissible (`cq_no_admissible11`, unchanged); `cat_conflictD_unsat` l.3698 | "abstraction at the last aligned point before the change" is no longer needed: the decision return is a forced fold and the change is downstream of it |
  | J (EscapeK.v, cp0/cp1) | `e_split` l.4248, `e_kill` l.4387, `e_no_pass` l.4404; review 12's Ke fails the Obligations (`ke_not_sound` l.4438: its Post must stop at the decision return) | version 12's fold points (`SegEndW` l.4465 to `ai0c_killW_stmt` l.4515: DecRet out of SegEnd, no `dr_dec`): Ke is a treatment, `e_pass_W` l.4621, `e_no_kill_W` l.4636, and `pass_meaning` is false for it (`e_meaning_fails_W` l.4645); without γ's closure: `e_meaning_needs_closed` l.4659 | new (R12C-1 = R12W-1) |
  | K (decision before the body) | `k_split` l.4900, `k_kill` l.4923 | without `DecAfterBody`: Kk meets everything else and decides d0 (`k_weak_rest` l.4934), and `pass_meaning` is false for it (`k_meaning_fails` l.4972) | new (part 2a's DecAfterBody) |

  The toy of §J realizes both of review 12's shapes: from build_page's entry on the store holds
  a copy of the bit (cp0's `\count9=\prevgraf`) and the kept `\catcode64` shows it (ka0's
  `\global\catcode64` in a display inside the `\vbox`). Re-run with this pdflatex under the
  protocol's flags: cp0 `[prevgraf=4]` rc 0 against cp1 `[prevgraf=5]`,
  `! the box has more than four lines.`, rc 1; ka0 `[catcode64=12]`, no pages, rc 0, against ka1
  `[catcode64=11]`, 1 page, rc 0 [M: `~/.cache/lp-ai0c/v13/p2b/tex/`, as review 12 measured].
  §A, §B and §E are still on version 12's statements (they refute PASSes by TwinsHalt and
  ReachesBody, which version 13 keeps as LTwinsHalt and ReachesBody); they are not ported here.
- **What a decision span writes of a kept item** (brief §2; AI0c.v, twinD's comment, l.2170).
  Evidence: gscan.py re-run with ROOTS narrowed to `line_break` (its span includes
  `post_line_break`) and `vert_break`: 143 routines, 223 globals, 4 eqtb sites, recall check
  passed [M: `~/.cache/lp-ai0c/v13/p2b/gnarrow/`]; D2's test (pdftex.web l.28253-28277) and
  insertion choice (l.28361-28380) read by hand [R]. What each kept item excludes:
  - `history`: `begin_diagnostic`'s `warning_issued` (l.6214), reached from hpack's box reports
    (l.21178-21211), `\tracingparagraphs` and `\tracingpages` (l.28263), is invisible to
    `hist_ok` (≤ warning_issued): it excludes nothing. `finite_shrink`'s error (l.24465) is
    raised by line_break's own scan, common to every decision: it excludes nothing.
    `vert_break`'s infinite-shrink error (l.27695-27697) can depend on the decision (its scan's
    stop, l.27671, moves with `\splitmaxdepth`, l.27588, and under LegalAll with a split point
    past pdfTeX's stop), and under `-halt-on-error` it halts the run INSIDE the span: that
    decision has no return and no twin. Part 2a said Keeps excludes such a pair by hist_ok; that
    was wrong (corrected in AI0c.v): it is the halting-span LIMIT (§6).
  - the input stack: written only on `error`'s interaction branch (l.2030) and by
    `show_context`'s save and restore, not taken under `-interaction=nonstopmode`
    (15c59737:scripts/tools/_oracle.py l.102) [R/I]: it excludes nothing.
  - `\catcode`, `\endlinechar`: no site; the eqtb sites are `\leftskip`, `\rightskip` (l.24481)
    and `\newlinechar`, `\tracingonline` saved and restored (l.1674, l.1680, l.13543, l.13550)
    [M]: they exclude nothing.
  - capacities: font expansion's instances can exhaust font_max (l.17419-17420),
    font_mem_size (l.17446-17447) and the pool (l.17408) inside post_line_break's hpack,
    depending on the decision: the capacities clause, with AI-5's precedent applied (§6).
- **G as evidence, review 12's findings on it.** R12C-3: gscan.py's header text now says G is
  evidence and that `<A>` was version 12's alignment (twin/gscan.py l.806-813, l.843); G.txt is
  regenerated from it, recall and precision checks passing [M: build log]. R12W-3: the LIMIT row
  now names the C library (build.sh l.192-195); `pdf_char_used` is written by `pdf_mark_char`
  from `pdf_print_char` (pdftex.web l.15708), ship_out's, downstream of every decision return and
  outside the narrowed closure [M], so it is the twin's own run's, never compared. R12T-2 (a
  committed ROOTS/STOP/INPUT manifest, a call-graph completeness check) and review 12's pg plant
  are not done here; part 3 does them (§7).

**What PASS and KILL mean, for part (3)'s `same_obs`** (AI0c.v l.1694-1732; review 6,
R6C-3, R6M-4; review 7, R7F-2; review 8, R8F-2, R8F-5).
- **Checked by Coq: both bounds of both parameters, relative to `twinK`** (`ObsAdmissible`,
  AI0c.v l.1970-1983; since version 12 the twins that keep what `same_obs` must keep, `Keeps`,
  l.1882, `twinK`, l.1892).
  - **Inv.** Inv contains every pass start, is closed under step, and has coherent heights
    on every step from it, so it contains every reached configuration. It contains every
    `twinK` of a reached configuration (`adm_inv_lower`). Every configuration in it is reached
    by a run from a reached configuration or from a `twinK` of one (`adm_inv_upper`). So Inv
    is determined (`inv_determined`, Proofs.v l.1067): two admissible invariants hold the
    same configurations, and part (3) chooses only `same_obs`.
  - **`same_obs`.** It is an equivalence. It relates every two `twinK`s in Inv
    (`adm_obs_lower`). It relates two configurations of Inv only if a chain of `twinK`s joins
    them (`adm_obs_upper`). And it keeps the items of §1.7 (`adm_keeps`, `Keeps`).
  - **How little room that leaves.** On pairs of Inv, `same_obs` contains the equivalence
    closure of `twinK` restricted to Inv, and lies within `twinK`'s closure over all
    configurations. The only freedom left is chains of twins that leave Inv. Outside Inv
    only `adm_keeps` binds it [I from R: AI0c.v l.1977-1983]. And the bounds can always be
    met together (`keeps_admissible`, Proofs.v l.1641).
  - **What follows.**
    - Equality is not admissible wherever a reached configuration has a twin other than
      itself (`eq_not_admissible`).
    - `Inv := Reached` is not admissible wherever one has a twin no run reaches
      (`reached_not_admissible`). Split.v proves both at its d0 (Split.v l.466, l.479).
    - Wherever `twinK` (since version 12; `twin` before) is contained in equality, no KILL
      holds (`kill_needs_twin`, Proofs.v l.1397).
    - Review 6's no-layout KILL is refuted by either upper bound (Sentinels.v §C).
    - Toy.v's `obs_toy` is not admissible for any Inv (Toy.v l.433).
- **Trusted, not checked: what `twin` is** (AI0c.v l.427-572; versions 11 and 12; review 10, R10F-1,
  R10F-2, R10F-5, R10F-6). Every line number in this item is of
  `~/.cache/lp-spike-h1/src/texk/web2c/pdftexdir/pdftex.web` [R] unless it names a file.
  - **The definition.** `twin c c'` holds iff c' is a configuration of a pdfTeX_L run from
    the same pass start as c's (pdfTeX's own decisions are one choice), at the same program
    point, ALIGNED with c on the input (version 12; review 11, R11F-2: c' has consumed the
    same input, (A1) the same files open, (A2) in each the same line and read position, (A3)
    the same `\openin`/`\read` positions; AI0c.v l.473-492 cites pdftex.web's input state
    and `twin/G.txt` marks it <A>; a file level's `name`, `cur_input`'s name field, l.7711,
    is compared as the string it numbers, since start_input makes it a new string, l.12566,
    and G's strings, font expansion's among them, l.1335, shift later string numbers),
    agreeing with c up to renamed pointers on everything
    except (i) node-list contents and allocation effects (which mem cells hold the nodes, the
    allocator's free lists, memory statistics), (ii) G less the input state and (iii) O_L
    below. Since version 12 the bounds use only the twins that also keep what `same_obs`
    must keep (`twinK`, in Coq; §1.7). c' is coherent and well-formed,
    and no run from c' exceeds AI-5's proved bound on main memory. pdfTeX_L is pdfTeX in
    which the decisions D are free and every other step is pdfTeX's own (trusted prose).
    Version 10's node-field table, which classified every field of every node type by hand,
    is gone: three reviews in a row found a wrong row in it, and a "may differ" bounded no
    value (§1.7).
  - **D, the decisions** [R].
    - **(D1) line_break's breakpoints** (l.24195; "Find optimal breakpoints",
      l.25445-25490): any sequence of the legal breakpoints of the list it is given (a glue
      after a non-discardable node, a kern or a math node followed by glue, a penalty below
      inf_penalty, a discretionary: l.25530-25568, l.25603-25608; `try_break` l.24705),
      every forced one (a penalty at or below eject_penalty, l.24753, l.25223) among them,
      through to the paragraph's final break (l.25718-25719), with or without the
      discretionaries hyphenate (l.26189) inserts, which only line_break's second pass tries
      ("Initialize for hyphenating" l.26142, "Try to hyphenate the following word" l.25545).
    - **(D2) build_page's page break** (l.28104): at which legal page breakpoint of the
      contributions fire_up runs (a glue after a non-discardable node, a kern followed by
      glue, a penalty below inf_penalty: l.28196-28203; the call, l.28273) and at which
      legal breakpoint of the current page it breaks (`best_page_break`, l.28264-28265),
      every forced break firing (l.28258, l.28273); and for each insertion whether it is
      split and where ("Find the best way to split the insertion", l.28365-28379), any split
      `vert_break` (l.27588; its breakpoints, l.27622-27652) can make there.
    - **(D3) vsplit's split point** (l.27727, l.27742): any legal breakpoint of the box's
      list (`vert_break`'s).
    - **(D4) none other.** The search: every call of `badness` (l.21175, l.21257, l.21364,
      l.21417, l.25257, l.25270, l.27678, l.27680, l.28298, l.28300, l.40113, l.40123) and
      every "least" or "best" choice (l.24786, l.25307-25309, l.25742, l.27667-27669,
      l.28264-28266). hpack's and vpackage's badness only reports (`\badness`, the box
      warnings); e-TeX's `\lastlinefit` (l.40083-40167) is part of D1's cost. The other places
      a layout routine picks among alternatives pick by rule from the material and are
      computed: append_to_vlist's `\baselineskip` or `\lineskip` by `\lineskiplimit`
      (l.21428), var_delimiter's first variant large enough (l.22025), where after_math
      puts a display's equation number (l.31396-31446), hyphenate's positions (its
      patterns'). That this search finds every such choice is [I].
  - **Downstream, computed by pdfTeX's code** from what the decisions produced: hpack
    (l.20909), vpackage (l.21274), append_to_vlist (l.21428), post_line_break (l.25781),
    font expansion and protrusion (`do_subst_font` l.20808, `char_pw` l.20862,
    `new_margin_kern` l.20894), mlist_to_hlist (l.22398), app_display (l.38380), fin_align
    (l.23880), fire_up (l.28410), the output routine's run (from `output_active:=true`,
    l.28633, to "Resume the page builder", l.28645-28650) and ship_out (l.19817).
  - **G, in full** (`twin/gscan.py`; its output `twin/G.txt`, both in this directory;
    version 12, review 11's R11F-3).
    - **The method,** so that a reader can redo it (`gscan.py`'s header, l.1-61, says it in
      full). pdftex.web is read as TANGLE reads it: WEB's control texts (`@:..@>`, `@^..@>`,
      `@...@>`, `@t..@>`, `@=..@>`) and module names are blanked BEFORE braces are matched
      (version 11 matched braces first, so an index entry such as `@:TeX capacity
      exceeded...}{...@>` opened a comment that never closed and blanked make_string's
      `str_start[str_ptr]:=pool_ptr`, l.1335, and fin_align's `unsave`, l.23889: R11F-3);
      `{...}` comments follow TANGLE's skip rule, `"..."` and `'...'` strings are numbers,
      `@{...@}` and `debug...gubed` are dead code (web2c does not define TEXMF_DEBUG), and
      `stat...tats` and `init...tini` are kept (splitup.c defines STAT and INITEX). Every
      `@d` macro is expanded at its uses, so `link(p):=`, `font_id_text(k):=` (which writes
      `hash`, l.17422) and `incr(x)` are assignments; left sides are parsed over nested
      `[...]`, `.field` and `^`, and a routine's locals, parameters and function result are
      not globals of the same name. The roots are line_break, build_page, fire_up, vsplit,
      vert_break, prune_page_top, freeze_page_specs, hpack, vpackage, append_to_vlist,
      mlist_to_hlist, app_display, fin_align and the alignment routines, and ship_out; the
      closure adds every routine a body names, but the allocator's (clause (i)) and the
      scanner's and expander's, which it reaches only through fin_align's display end and
      ship_out's expansion of `\write`, `\special` and late literals: their closure, the
      INPUT SIDE, is reported apart. A `var` parameter counts where the callee changes it,
      Pascal I/O on a file is file state (listed apart, not in G), and eqtb sites are
      `eq_define` and its kin, eqtb left sides and e-TeX's `sa_def` family.
    - **The recall check** (`gscan.py` §6). Every `:=` of every line of every scanned body
      is either kept by the cleaner and parsed, or blanked; a blanked one must also be
      non-code for a second, independent lexer, the two lexers must agree on every `:=` of
      the file, every module reference must resolve, and at least 1000 lines must be
      checked, so a scan that matched nothing cannot pass [M: `twin/G.txt` l.23-24: 4354 body
      lines with `:=` checked, 5786 `:=`, 5766 kept and parsed, 20 blanked (7 in comments,
      11 in module names, 2 in total_pw's dead code), lexers agreeing on all 8012 `:=` of the
      file]. **The precision check** (`twin/precision_check.py`, a line-local regex method
      sharing no code with `gscan.py`) confirms every printed (global, routine, line) entry
      and eqtb site: in that routine's body, an assignment of that global after macro
      expansion, and not a local of that routine [M: 3209 of 3209 entries on 2400 lines, 84
      of 84 eqtb entries]. Recall alone does not catch a wrong head on a bracketed left side,
      so both run (the scan's own plants, `~/.cache/lp-ai0c/v12/gscan/plants/summary.txt`).
    - **In the build** (version 12). `twin/pdftex.web.sha256` pins pdftex.web's sha256.
      Where a file with that hash is found (`$PDFTEX_WEB`, else the spike's source tree),
      build.sh re-runs `gscan.py` (its recall check must pass), compares `G.txt` byte for
      byte, and runs the precision check; elsewhere it prints a LIMIT line and the last line
      names it [M: `~/.cache/lp-ai0c/v12/build-worktree-p2.out`, the `ok twin/G.txt` and
      `ok precision` lines]. LIMIT: pdftex.web alone is not the program built: pdfTeX is
      pdftex.web tied with web2c's change files (pdftexdir/change-files.txt), whose changes
      are outside the scan; three sites use names only tex.ch defines (`orig_char_info`,
      l.17262; `expand_depth_count`, l.38960, l.38963), which `gscan.py` names with their
      tex.ch citations [R].
    - **The count** [M: `twin/G.txt` l.19-22]: of the 568 globals declared (pdftex.web's
      567 outside debug code and tex.ch's `expand_depth_count`), 453 are assigned here,
      410 by the layout closure ([L]) and 43 by its input side only ([I]); 16 of them
      are input state, which the alignment fixes (AI0c.v §3, (A1)-(A3)), so 437 may differ;
      38 eqtb assignment sites. Version 11's scan found 409 of 564 [M: version 11's
      `G.txt`]: it missed eight declarations and five of its 564 were debug code's; it missed
      47 globals (among them `str_start`, `hash`, `cur_level`, `cur_group`, `cur_boundary`,
      `align_ptr`, `sa_chain`, `input_ptr`, `param_stack`, `line_stack` and the font
      expansion's), and its 116 entries for `f`, `g`, `old_setting`, `prev_p`, `bchar`,
      `max_h`, `LR_ptr` and `best_place` were locals; `mem` (1168 writes, node-list and token-
      list contents) and `panicking` (debug code only) are no longer listed
      (`~/.cache/lp-ai0c/v12/gscan/gdiff.txt`).
    - **Font expansion's instances are G, not clause (i)** [R]. hpack (l.21072) calls
      do_subst_font, which reaches expand_font (l.20841), get_expand_font (l.17609) and
      load_expand_font (l.17591), which calls auto_expand_font (l.17539) or read_font_info
      (l.17541): a new font's arrays (l.17420-17449), `hash` through `font_id_text(k)`
      (l.17422), `fmem_ptr` (l.17450), `font_info` (l.17453-17459), the strings
      expand_font_name prints into (`str_pool`, `pool_ptr`, `str_ptr`, `str_start`, l.1335)
      and `pdf_font_elink` (l.17592-17593). An instance's widths, italics and kerns are scaled
      by the line's ratio (l.17452-17460), so two twins hold different instances, not a
      renaming of the same ones; instances are never freed, are reused later (l.17578-17590)
      and shift later `\font` and string numbers. They are globals the closure assigns, so
      the scan's rule puts them in G; clause (i) is which mem cells hold nodes, free lists and
      statistics. So twins may reach `font_max` (l.17419), `font_mem_size` (l.17445) or the
      string limits (l.1332-1333) at different points, and no clause excludes those splits,
      unlike AI-5's for main memory: they count toward a KILL, which only makes PASS harder.
      Whether to add a capacity clause like AI-5's is the owner's decision (§6) [I].
    - **Why too large a G is harmless, now that twins are aligned** [I from R: AI0c.v §3]. A
      twin is a configuration of a pdfTeX_L run from the same pass start, at the same
      program point, that has consumed the same input (A1)-(A3). So a global in G that no
      decision changes is equal in it anyway, by the run, not by a clause. Version 11 said the
      same with no alignment stated, and two configurations of ONE run at two input positions
      met its literal definition (review 11's ts3); since version 12 they are not twins. What G
      must not do is miss a global a decision can change, which would make `twin` too small:
      that is what the recall check is for.
    - **The input state** [M: `twin/G.txt`, "input state <A>"]: `buffer`, `cur_input`, `eof_seen`, `first`, `force_eof`, `grp_stack`, `if_stack`, `in_open`, `input_ptr`, `input_stack`, `last`, `line`, `line_stack`, `open_parens`, `pseudo_files`, `read_open` are in G and fixed by
      the alignment; `input_file` and `read_file` are file state, fixed by it too. The input
      stack's token-list levels are not input: `param_stack` and `param_ptr` stay in G (a
      macro's parameters come from G where its meaning does), and Keeps fixes those levels'
      kind and token type in Coq. Left in G, and free to differ between aligned twins: the
      max statistics (`max_buf_stack`, `max_in_stack`, `max_param_stack`), the scanner's state
      (`cur_cmd`, `cur_chr`, `cur_cs`, `cur_tok`, `scanner_status`, `warning_index`, `def_ref`,
      `align_state`, `long_state`), `name_in_progress` and the conditional stack (`cond_ptr`,
      `if_limit`, `cur_if`, `if_line`) [I].
    - **The entries the brief names, checked** [R]: `page_so_far` (l.27918; build_page
      l.28220-28237); the page builder's state, `page_contents`, `page_max_depth`,
      `best_page_break`, `least_page_cost`, `best_size` and the page insertion nodes
      (l.27836-27840, l.28007-28010, l.28264-28266); `last_glue`, `last_penalty`,
      `last_kern`, `last_node_type` (l.27919-27922; build_page l.28130-28137, and the module
      "Start a new current page", l.28060-28063, which fire_up runs at l.28523);
      `insert_penalties` (l.27923; l.28311, l.28378-28379, l.28457); `cur_mark` (l.9245;
      fire_up l.28424-28433, l.28491-28495; vsplit l.27738-27780) and e-TeX's mark classes
      (`sa_mark`, under `sa_root` l.39496, from fire_up l.28421, l.28431 and vsplit l.27736,
      with the class nodes' `sa_top_mark` .. `sa_split_bot_mark`, l.39747-39751, which
      `do_marks` l.39754 sets: mem-resident, so in G by name, not by the scan); the nest's
      `prev_graf` and `prev_depth` (`cur_list`, l.4991; post_line_break l.25810,
      append_to_vlist l.21439); `dead_cycles` (l.14099; fire_up l.28634, ship_out l.19147);
      `\outputpenalty` (eqtb; fire_up l.28444, l.28447); `\badness` (`last_badness`,
      l.20584; hpack l.21175-21257, vpackage l.21364-21417); `\predisplaysize`,
      `\predisplaydirection`, `\displaywidth`, `\displayindent` (eqtb; init_math
      l.30626-30630, from line_break's last line `just_box`, l.24187, and `prev_graf`:
      init_math is not a root, so these four are in G by name); `history` (begin_diagnostic
      l.6214, which the box warnings call); pdfTeX's position registers (`pdf_last_x_pos`,
      `pdf_last_y_pos`, l.35180-35181; the module "Save current position", l.37057-37064,
      which ship_out's vlist and hlist walks run at a `\pdfsavepos` whatsit, l.37031-37032,
      l.37118-37119) and object numbering (`obj_ptr`, l.16743; `pdf_create_obj` l.16822,
      which ship_out calls for each page's resources, l.19167, and each link piece,
      l.36524); the expanded fonts hpack makes (above).
    - **G's eqtb part, stated once** (version 12; AI0c.v §3 (ii), `twin/G.txt`'s header
      l.12-15). G holds (a) the entries the layout routines' RUNS assign at the 38 sites
      `twin/G.txt` lists (fire_up's `\vbadness` and `\vfuzz` and box registers, line_break's
      `\leftskip` and `\rightskip`, print's `\newlinechar`, char_warning's `\tracingonline`,
      pdfTeX's parameters, ...; where the location comes from the document's tokens,
      `eq_define`'s p in prefixed_command reached through fin_align's do_assignments, the
      entries THAT run assigns), and (b), as a class, every global and eqtb entry the output
      routine's run assigns (l.28633-28650), since that run is TeX code on a layout's
      material. It does NOT hold (c), the document's own copies of a layout value made by
      other code (below). Twin's size along this axis is the owner's decision (§6); this is
      the current choice, and §6's keeps item and `twin/G.txt` say the same.
    - **What G does not contain, by its method** [R, and I where marked]. A value computed
      from G by any OTHER code is not in it:
      - pdfTeX's own commands: `\pdfobj` sets `pdf_last_obj := obj_ptr` (l.34321),
        `\pdfxform`, `\pdfannot` and `\pdfstartlink` set `pdf_last_xform` (l.34434),
        `pdf_last_annot` (l.34896) and `pdf_last_link` (l.34928) from the object numbering,
        which ship_out advances by page and by link piece (above); none of the four is in
        G [M: `twin/G.txt`];
      - the document's TeX outside the output routine and outside the layout routines' own
        runs: `\count1=\prevgraf`, an `\edef` of `\the\pagetotal`, a branch on
        `\ifdim\wd0` or on `\ifdim\pagetotal` (review 11's cq0), run by main_control,
        prefixed_command, scan_toks and conditional at top level.

      So after such a copy, a pdfTeX_L configuration whose layout differs from c's differs
      from c outside node lists, G and O_L too, and is NOT a twin of c by (ii) [I from R]. It
      is in Inv only as a run from an earlier twin, and `same_obs` may tell it from c: a
      treatment may read the copy there, R10F-1's class (exact layout values readable)
      through a copy. That is not a trivial PASS: at the last aligned point BEFORE the copy
      the twins still differ only in G, and ObsClosed and the kernel's soundness from there
      force the abstraction (§6, the keeps clause; Sentinels.v §I is the same argument for a
      kept item). Making G closed under such copies would bring every eqtb entry a document
      can assign into G, `\catcode` included; since version 12 that no longer threatens
      admissibility (the bounds use twinK, §1.7), so it is purely the owner's decision on
      twin's size (§6) [I].
    - **The globals, by name** (`twin/G.txt` gives each one's assignment lines; the line
      here is its declaration; "<A>" items are listed above):
      [L] 410: LR_problems (l.37905), LR_ptr (l.37904), OK_to_interrupt (l.2264),
      active_node_size (l.40040), active_width (l.24382), actual_looseness (l.25713),
      adjust_tail (l.20592), adv_char_width_s (l.15805), adv_char_width_s_out (l.15806),
      align_ptr (l.23394), align_state (l.7993), area_delimiter (l.12173), arith_error
      (l.2396), auto_breaking (l.24388), background (l.24385), base_ptr (l.8004),
      bchar_label (l.12921), before_rejected_cur_p (l.24400), best_bet (l.25710),
      best_height_plus_depth (l.27615), best_line (l.25712), best_page_break (l.27838),
      best_pl_glue (l.40045), best_pl_line (l.24788), best_pl_short (l.40043), best_place
      (l.24786), best_size (l.27840), breadth_max (l.4254), break_width (l.24386), buffer
      (l.1039), c (l.14102), char_base (l.12939), count_do_snapy (l.35184), cur_active_width
      (l.24384), cur_align (l.23391), cur_area (l.12158), cur_boundary (l.7083), cur_c
      (l.22367), cur_chr (l.7601), cur_cmd (l.7600), cur_cs (l.7602), cur_dir (l.37906),
      cur_ext (l.12159), cur_f (l.22366), cur_font_step (l.24404), cur_group (l.7082), cur_h
      (l.14558), cur_h_offset (l.36278), cur_head (l.23395), cur_i (l.22368), cur_input
      (l.7700), cur_l (l.26460), cur_lang (l.26161), cur_level (l.7081), cur_list (l.4991),
      cur_loop (l.23393), cur_mark (l.9245), cur_mlist (l.22276), cur_mu (l.22279), cur_name
      (l.12157), cur_p (l.24520), cur_page_height (l.36277), cur_page_width (l.36276),
      cur_pre_head (l.23396), cur_pre_tail (l.23396), cur_ptr (l.39497), cur_q (l.26461),
      cur_r (l.26460), cur_s (l.14560), cur_size (l.22278), cur_span (l.23392), cur_style
      (l.22277), cur_tail (l.23395), cur_tok (l.7603), cur_v (l.14558), cur_v_offset
      (l.36279), cur_val (l.9700), dead_cycles (l.14099), deletions_allowed (l.1942),
      depth_base (l.12945), depth_threshold (l.4253), dest_names (l.36307), dest_names_size
      (l.36306), dig (l.1570), disc_ptr (l.40250), disc_width (l.24937), do_last_line_fit
      (l.40039), doing_leaders (l.14100), down_ptr (l.14307), dvi_buf (l.14142), dvi_f
      (l.14559), dvi_gone (l.14148), dvi_h (l.14557), dvi_limit (l.14144), dvi_offset
      (l.14146), dvi_ptr (l.14145), dvi_v (l.14557), easy_line (l.25109), eof_seen
      (l.37297), eqtb (l.6465), error_count (l.1945), ext_delimiter (l.12174), exten_base
      (l.12953), f (l.14102), fewest_demerits (l.25711), ff (l.16753), file_offset (l.1574),
      fill_width (l.40041), final_pass (l.24522), first (l.1040), first_count (l.1579),
      first_indent (l.25115), first_p (l.24390), first_width (l.25112), fixed_decimal_digits
      (l.15995), fixed_gamma (l.15414), fixed_image_apply_gamma (l.15417), fixed_image_gamma
      (l.15415), fixed_image_hicolor (l.15416), fixed_inclusion_copy_font (l.15997),
      fixed_pdf_draftmode (l.15420), fixed_pdf_draftmode_set (l.15421),
      fixed_pdf_major_version (l.15408), fixed_pdf_minor_version (l.15409),
      fixed_pdf_objcompresslevel (l.15410), fixed_pdfoutput (l.15412), fixed_pdfoutput_set
      (l.15413), fixed_pk_resolution (l.15994), fmem_ptr (l.12900), font_area (l.12908),
      font_bc (l.12909), font_bchar (l.12924), font_check (l.12902), font_dsize (l.12904),
      font_ec (l.12911), font_expand_ratio (l.20613), font_false_bchar (l.12926), font_glue
      (l.12913), font_in_short_display (l.4098), font_info (l.12898), font_name (l.12907),
      font_params (l.12905), font_ptr (l.12901), font_size (l.12903), font_used (l.12915), g
      (l.14104), gen_faked_interword_space (l.36312), gen_running_link (l.36313), grp_stack
      (l.38782), ha (l.26157), hash (l.6513), hb (l.26157), hc (l.26154), head_tab
      (l.16741), height_base (l.12943), help_line (l.1998), help_ptr (l.1999), hf (l.26158),
      history (l.1944), hlist_stack (l.20616), hlist_stack_level (l.20617), hn (l.26155), hu
      (l.26159), hyf (l.26295), hyf_bchar (l.26163), hyf_char (l.26160), hyf_distance
      (l.26767), hyf_next (l.26769), hyf_num (l.26768), hyph_index (l.40239), hyph_start
      (l.40238), hyphen_char (l.12917), hyphen_passed (l.26419), if_stack (l.38783), in_open
      (l.7801), init_cur_lang (l.26161), init_l_hyf (l.26162), init_lft (l.26298), init_lig
      (l.26297), init_list (l.26296), init_pdf_output (l.15804), init_r_hyf (l.26162),
      input_ptr (l.7698), input_stack (l.7697), insert_penalties (l.27923), interaction
      (l.1901), interrupt (l.2263), is_shipping_page (l.37055), italic_base (l.12947),
      job_name (l.12411), just_box (l.24187), kern_base (l.12951), l_hyf (l.26162), last
      (l.1041), last_badness (l.20584), last_bop (l.14098), last_glue (l.27919), last_kern
      (l.27921), last_leftmost_char (l.20614), last_line_fill (l.40038), last_node_type
      (l.27922), last_penalty (l.27920), last_rightmost_char (l.20615), last_special_line
      (l.25110), last_thread (l.36283), last_tokens_string (l.17958), least_page_cost
      (l.27839), lft_hit (l.26464), lig_kern_base (l.12949), lig_stack (l.26462),
      ligature_present (l.26463), line (l.7804), line_diff (l.25715), line_stack (l.7805),
      log_name (l.12484), log_opened (l.12412), lq (l.14105), lr (l.14105), mag_set
      (l.7341), max_buf_stack (l.1042), max_h (l.14096), max_in_stack (l.7699),
      max_nest_stack (l.4990), max_push (l.14097), max_save_stack (l.7080), max_shrink_ratio
      (l.24403), max_stretch_ratio (l.24402), max_v (l.14095), min_bp_val (l.15992),
      minimal_demerits (l.24782), minimum_demerits (l.24784), mlist_penalties (l.22280),
      name_length (l.941), name_of_file (l.939), nest (l.4988), nest_ptr (l.4989),
      no_shrink_error_yet (l.24457), obj_ptr (l.16743), obj_tab (l.16740), obj_tab_size
      (l.16739), old_selector_ignored_err (l.6230), old_setting (l.6229), op_start
      (l.26770), output_active (l.28051), output_file_name (l.12483), pack_begin_line
      (l.21192), page_contents (l.27836), page_max_depth (l.27837), page_so_far (l.27918),
      page_tail (l.27835), param_base (l.12955), pass_number (l.24335), passive (l.24333),
      pdf_annot_list (l.36289), pdf_append_list_arg (l.16752), pdf_bead_list (l.36292),
      pdf_buf (l.15390), pdf_buf_size (l.15391), pdf_cur_Tm_a (l.16003), pdf_cur_form
      (l.36296), pdf_delta_h (l.15987), pdf_dest_list (l.36291), pdf_dest_names_ptr
      (l.36305), pdf_doing_string (l.15990), pdf_doing_text (l.15991), pdf_dummy_font
      (l.16007), pdf_f (l.15982), pdf_font_auto_expand (l.20604), pdf_font_blink (l.20597),
      pdf_font_ef_base (l.20607), pdf_font_elink (l.20598), pdf_font_expand_ratio (l.20603),
      pdf_font_has_space_char (l.20599), pdf_font_kn_ac_base (l.20612), pdf_font_kn_bc_base
      (l.20611), pdf_font_kn_bs_base (l.20608), pdf_font_list (l.17956), pdf_font_lp_base
      (l.20605), pdf_font_map (l.17955), pdf_font_num (l.17953), pdf_font_rp_base (l.20606),
      pdf_font_sh_bs_base (l.20610), pdf_font_shrink (l.20601), pdf_font_size (l.17952),
      pdf_font_st_bs_base (l.20609), pdf_font_step (l.20602), pdf_font_stretch (l.20600),
      pdf_font_type (l.17215), pdf_gone (l.15405), pdf_h (l.15983), pdf_image_procset
      (l.17057), pdf_last_byte (l.16751), pdf_last_f (l.16005), pdf_last_fs (l.16006),
      pdf_last_page (l.16746), pdf_last_pages (l.16745), pdf_last_stream (l.16747),
      pdf_last_thread_id (l.36286), pdf_last_thread_named_id (l.36287), pdf_last_x_pos
      (l.35180), pdf_last_y_pos (l.35181), pdf_link_list (l.36290), pdf_link_stack
      (l.36493), pdf_link_stack_ptr (l.36494), pdf_mem (l.15313), pdf_mem_ptr (l.15314),
      pdf_mem_size (l.15312), pdf_obj_list (l.36280), pdf_op_ptr (l.15400), pdf_origin_h
      (l.15988), pdf_origin_v (l.15989), pdf_os_buf (l.15394), pdf_os_buf_size (l.15395),
      pdf_os_cntr (l.15399), pdf_os_cur_objnum (l.15404), pdf_os_enable (l.15403),
      pdf_os_mode (l.15402), pdf_os_objidx (l.15398), pdf_os_objnum (l.15396), pdf_os_objoff
      (l.15397), pdf_os_ptr (l.15401), pdf_page_group_val (l.15422), pdf_ptr (l.15392),
      pdf_resname_prefix (l.17957), pdf_save_offset (l.15406), pdf_seek_write_length
      (l.16750), pdf_snapx_refpos (l.35182), pdf_snapy_refpos (l.35183), pdf_stream_length
      (l.16748), pdf_stream_length_offset (l.16749), pdf_text_procset (l.17058),
      pdf_thread_dp (l.36284), pdf_thread_ht (l.36284), pdf_thread_level (l.36288),
      pdf_thread_wd (l.36284), pdf_tj_start_h (l.15985), pdf_v (l.15984),
      pdf_version_written (l.15411), pdf_xform_depth (l.36300), pdf_xform_height (l.36299),
      pdf_xform_list (l.36281), pdf_xform_width (l.36298), pdf_ximage_list (l.36282),
      pk_scale_factor (l.15998), pool_ptr (l.1287), pre_adjust_tail (l.21090), prev_char_p
      (l.24391), prev_legal (l.24395), prev_p (l.24389), prev_tail (l.4995), printed_node
      (l.24334), pseudo_files (l.38485), r_hyf (l.26162), rejected_cur_p (l.24399),
      remainder (l.2397), right_ptr (l.14307), rt_hit (l.26464), rule_dp (l.14103), rule_ht
      (l.14103), rule_wd (l.14103), sa_chain (l.39889), sa_level (l.39890), sa_root
      (l.39496), save_ptr (l.7079), save_stack (l.7078), saved_pdf_cur_form (l.19518),
      scaled_out (l.15802), second_indent (l.25116), second_pass (l.24521), second_width
      (l.25114), selector (l.1569), skew_char (l.12919), str_pool (l.1285), str_ptr
      (l.1288), str_start (l.1286), sys_obj_ptr (l.16744), tally (l.1571), temp_ptr
      (l.3039), term_offset (l.1572), threshold (l.24523), tmp_w (l.17993), total_pages
      (l.14094), total_shrink (l.20582), total_stretch (l.20582), trick_buf (l.1576),
      trick_count (l.1578), trie (l.26766), trie_hash (l.27145), trie_l (l.27140), trie_max
      (l.27226), trie_min (l.27224), trie_not_ready (l.27227), trie_op_hash (l.27044),
      trie_r (l.27142), trie_taken (l.27222), try_prev_break (l.24394), use_err_help
      (l.2000), vf_cur_s (l.18362), vf_default_font (l.17986), vf_e_fnts (l.17991),
      vf_i_fnts (l.17992), vf_local_font_num (l.17987), vf_nf (l.17990), vf_packet_base
      (l.17985), vf_stack (l.18363), vf_stack_ptr (l.18364), width_base (l.12941),
      write_open (l.33754), xeq_level (l.6466), zip_write_state (l.15407)
      [I] 43: after_token (l.32470), cond_ptr (l.11778), cs_count (l.6517), cur_box
      (l.29643), cur_if (l.11780), cur_order (l.10382), cur_val_level (l.9701), def_ref
      (l.7846), expand_depth_count (tex.ch l.4782), force_eof (l.8825), hash_used (l.6515),
      hyph_count (l.26830), hyph_list (l.26829), hyph_word (l.26828), if_limit (l.11779),
      if_line (l.11781), is_in_csname (l.8970), j_random (l.2553), long_state (l.9299),
      max_param_stack (l.7979), name_in_progress (l.12410), no_new_control_sequence
      (l.6516), open_parens (l.7802), param_ptr (l.7978), param_stack (l.7976), prim
      (l.6536), prim_used (l.6537), pstack (l.9310), radix (l.10244), randoms (l.2552),
      read_open (l.11582), scanner_status (l.7844), set_box_allowed (l.1943), shown_mode
      (l.4992), skip_line (l.11804), trie_c (l.27136), trie_o (l.27138), trie_op_lang
      (l.27048), trie_op_ptr (l.27052), trie_op_val (l.27050), trie_ptr (l.27144), trie_used
      (l.27046), warning_index (l.7845)
  - **O_L, what ship_out writes** [R]: the PDF bytes; the expansions of deferred `\write`,
    `\special` and pdfTeX whatsits into their files (`write_out` l.36094, `out_what`
    l.36149, which opens and closes them, l.36180-36195); and, beyond the brief's list
    (version 11's deviation: hpack's box warnings and ship_out's page markers write the
    log during layout, so a twin that left them out would be too small), the transcript
    those routines and the output routine's run print (the box warnings, `\tracingparagraphs`
    and `\tracingpages`, ship_out's page markers l.19132-19146) and whatever the output
    routine's run writes. In the model these are `io_out`'s entries and `io_next_handle`
    [I from R: Values.v l.160-165].
    - **A deferred `\write18`** (version 11's part 3) is not pdftex.web's: web2c's tex.ch
      makes write_out run its expansion as a shell command when shell escape allows it, and
      log `runsystem(...)` with the outcome (tex.ch l.4468-4525) [R]. The log line is O_L's.
      What the command itself does reaches the model only through the engine's externals
      (`e_ext`), which are trusted (above), so it is outside O_L as stated; whether the
      oracle's installation allows any command is not read here [I].
  - **Checked against pdftex.web again** (version 12, part 4) [M: every pdftex.web line this
    item and AI0c.v's twin comment cite, printed into `~/.cache/lp-ai0c/v12/p4/webcheck.txt`,
    192 lines; R: each read against its claim]. D1-D3's breakpoints, D4's twelve calls of
    `badness` (all of pdftex.web's: `grep -n 'badness('` lists no other call) and its
    "least" and "best" choices, the downstream routines, the entries G names, font
    expansion's path from hpack to make_string, O_L's routines and the alignment's
    declarations (l.7697-7805, l.1039-1041, l.8825, l.11581-11582, l.37297, l.38485,
    l.38782-38783) are where they are cited. One correction, to the alignment: a file
    level's `name` is a string number that start_input makes (l.12566), and the strings G's
    routines make (font expansion's instance names, l.1335, l.17420) shift later string
    numbers, so (A1) now compares `name` as the string it numbers (AI0c.v l.478-480, §1.7).
    Read literally, version 12's part 2 wording made a twin whose layouts expanded fonts
    differently, then opened a file, no twin at all: too small [I from R]. Two items the
    alignment fixes record state at a file's opening that G may hold: `grp_stack` the save
    stack's boundary and `if_stack` the conditional (l.38782-38783, set by
    begin_file_reading, l.8326). So a twin that opened a file inside a group or a
    conditional the other did not open is not aligned [I]; for twins that have consumed the
    same input that needs an output routine's run to leave a group or a conditional open,
    which LaTeX's output routine does not do [I].
  - **What follows, as illustration only** [I from R: the lines cited]. Not a definition:
    | Value | In a twin | Why |
    |---|---|---|
    | §3.1's node-list observers: page and contribution-list totals, word counts | may differ | page_so_far is build_page's (l.28220), a list's word count line_break's; review 10's pt0 and pt1 differ only in `\looseness` and end with `\pagetotal` 34pt and 46pt (R10F-1) |
    | a box packed `to` a size | the spec's | hpack copies it, `if m=additional then w:=x+w; width(r):=w` (l.21135-21136); review 10's `to10pt` ends `[wd0=10.0pt]` with an overfull box (R10F-2) |
    | a box's natural width, height, depth, glue setting | pdfTeX's on the twin's material | hpack, vpackage, fin_align |
    | `cur_mark`, e-TeX's mark classes | fire_up's and vsplit's choice | l.28424-28433, l.39754 (R10F-6) |
    | `\topskip` and `\splittopskip` glue, `\parfillskip` under `\lastlinefit`, display cancel glue | computed | l.28214-28215, l.27565-27566, l.40164-40167, l.38439 (R10F-6) |
    | `\prevgraf`, the display parameters | computed | post_line_break l.25810; init_math l.30626-30630 (R10F-6) |
    | a `\pdfrefxform`'s dimensions | the form's, computed when the form was made | `\pdfxform` copies a box's width (l.34429, l.34444) (R10F-6) |
    | a deferred `\openout`'s name, a `\write`'s stream and tokens, a mark's tokens and class | the input's, shared | no decision changes them (R9F-2's w1 and w2) |
    | a sum of widths past int32 | only where some pdfTeX_L layout of the same material overflows | twins' values are computed on real material (R10F-5; §6) |
  - **It is AI-7's to define.** It must be defined against the program text, like scan's
    flag.
  - **Where the trust now lies.** The four bounds bind exactly as far as `twin` relates. So
    the trust that version 7 placed in a per-grading choice of Inv's and `same_obs`'s
    bounds, and version 8 in two prose upper bounds, is now in this one definition, with
    scan's flag and the other bindings above. PASS and KILL alike rest on it.
  - **Too small** (equality where node lists could differ): the bounds bind less.
    - `same_obs := eq` is then admissible and makes the KILL impossible
      (`kill_never_under_eq`; `kill_needs_twin`, whatever `same_obs`).
    - Review 7's trivial PASS under equality is back wherever layout matters, since
      `pass_under_eq` holds as an implication [M: `~/.cache/lp-ai0c/v9/repro/ported.txt`,
      `v9/R7Fresh8`].
    - Toy.v and Holes.v take `twin := eq` because they have no node lists (Toy.v l.13-15,
      l.76; Holes.v l.62-65, l.112).
    - So does review 6's no-layout toy, whose bit is control state. There both upper bounds
      refute its KILL (Sentinels.v §C, l.613-902).
  - **Too large**: what happens depends on what it relates.
    - If `twin` relates configurations that differ in an item `adm_keeps` keeps (an output
      routine's `\catcode` by layout does), version 11's bounds admitted no pair, and
      neither PASS nor KILL could hold anywhere (Sentinels.v §I, `cat_conflict11`). Since
      version 12 the bounds use `twinK`, which leaves such a pair out in Coq, so this is no
      longer a way for `twin` to be too large (`keeps_admissible`).
    - It might relate configurations that differ in something no decision of D changes:
      input (a deferred `\openout`'s file name, a `\write`'s stream or tokens, a mark's
      tokens or class, a `to` width), anything outside node lists, G and O_L, or whether a
      run exhausts main memory. Then `adm_obs_lower` would force `same_obs` to relate them,
      and the KILL could fire for that [I from R: AI0c.v §3's twin comment and §10b's "WHAT
      IS TRUSTED"]. A node-list observer's value is not such a thing: it is layout's, and
      version 11's twin may differ in it (R10F-1). The `\openout` name is such a field: review 9's constructed `w1.tex` and
      `w2.tex`, which differ only in it, end rc 0 and rc 1 [M: review 9,
      `~/.cache/lp-ai0c/review9/fresh/tex/w1.log`, `w2.log`]; version 9's wording, which
      kept only whatsits' and marks' token lists, related them (R9F-2).
  - **Memory** (review 8, R8F-5).
    - **The clause.** `twin` holds only when no run from c' exceeds AI-5's proved bound on
      main memory (AI0c.v l.538-547). AI-5's fragmentation lemma bounds `lo_mem_max` by a
      function of `var_used`'s peak and the node sizes. But nothing puts that bound below
      main memory's size with a margin [I from R: AI0c.v l.539-546, citing
      `b3828c3b:docs/v27/spike/AI-scoping.md` §3.5 and §8.3's row AI-5].
    - **What that trusts out.** Take a split in which one twin's run exhausts main memory
      (rc 1) and the other's does not. It is trusted out by `twin`'s definition, and no Coq
      check excludes it. Main-memory overflow depends on the allocator's state (pdftex.web
      l.3117-3127, l.3214-3224) [R: as version 8 cited them].
    - **Version 8's prose bound is gone.** It said "every configuration Inv adds stays
      within AI-5's memory bound", which could not hold together with `adm_inv_lower` and
      `adm_step`. `adm_inv_upper` replaces it.
- **One grading, by protocol.** PASS and KILL are claims about ONE `same_obs`, committed
  before any battery is graded; Inv follows from `twin`. Coq cannot force one `same_obs`.
  - **The old route is closed.** Review 6's verifier proved both statements on one
    document, on version 6, with one `same_obs`: PASS under Inv := Reached and the KILL
    under Inv := True [M: `review6/verify/completeness-R6C-3-matter/m/Both6.v`,
    `pass_and_kill_at_once`, as `review6/confirmed.md` R6C-3 vote 1 reports]. Two different
    invariants can no longer both be admissible (`inv_determined`).
  - **What R6MInv8 now shows.** Version 8's `R6MInv8.v` compiles unchanged under version 9
    [M: `~/.cache/lp-ai0c/v9/repro/v8asis.txt`]. Its `two_invs_two_verdicts` now compares
    Split.v's determined `Isplit`, under which the KILL fires, with `Inv := Reached`, which
    is not admissible there.
  - Under one `same_obs`, `pass_kill_exclusive` holds.

AI-7's criteria should therefore say, as a definition the size of `Interp.v`, that R's
stores are a subsequence of an instrumented exec's trace, at labelled program points.
Every `push_input`/`pop_input` must be its own event, and every argument scan's
tokenization must be recorded. With those labels, `dispatch`, `scan` (its flag included),
`pb`, `lev` and `twin` could be defined rather than trusted. Review 4's faithfulness lens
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
  of what the statements mean, and nothing pins them [R: build.sh l.751-762].
  - build.sh unsets `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF`,
    points the XDG data directories (which coqc adds to its load path) at an empty
    directory, and fails unless `coqc -where` and `coqchk -where` are the opam switch's
    `lib/coq`, which it prints (build.sh l.46-70) [R].
  - Stage 4b prints one sha256 over the sorted (path, sha256) of every `.vo` file of the
    libraries the reached `Coq.*` names come from and of every library they load, and of the
    three `.v` files the primitive whitelist is read from (build.sh l.751-795) [R]. Nothing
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
    l.72-86, l.101-139).
  - A copy where git cannot see `f4f50725` trusts `h2.sha256` itself, and its last line
    says so (plant H2_both, §7).
  - The grep belt reads only the ai0c files: a change in `h2/coq` fails at the pin first.
- **Stage 4a.** The search trusts Ltac2's `Constr.Unsafe.kind` to list the constants,
  inductives and constructors an elaborated term names, `Std.eval_cbv` with one constant to
  unfold and every other reduction off to give that constant's body, `Ind.data` to list an
  inductive's constructors, and Coq's `Search is:Field` to tell record fields from other
  constants (build.sh l.535-749) [I]. A field `Search is:Field` lists is exempt from an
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
- **The sha256 lines** use perl's Digest::SHA.

**Checked.**
- `lev`'s depths against the stack's height: `lev_coherent_stmt`, and `HeightStep` on every
  step from Inv.
- The kernel's pops against `lev` (`popped_exact_stmt`).
- `ObsAdmissible`'s four bounds relative to `twinK`, and that they can be met together
  (`keeps_admissible`).
- Each PASS member's body start on every pass (`ReachesBody`) and halting twins
  (`TwinsHalt`).
- In the build: what each of these refutes (Sentinels.v), and everything §10 needs.
- That a kernel states a pass's triple exactly where it states it, and whether rc is 0
  where it ends the pass with `EndsRc` (`kpass_exact_stmt`), and that `retry` reads such a
  pass as LoopRel does (`retry_sound`).
- Where pdftex.web with the pinned sha256 is found: that `twin/G.txt` is `gscan.py`'s
  output, that the scan's recall check passes, and that the precision check confirms every
  entry (§7). Not that the scan reads the program pdfTeX is built from (a LIMIT).
- That the Check library's constants are exactly the bindings checkv.pl parsed.
- That each Check.v statement elaborates alone.
- That every AI0c object any Check.v statement reaches, through bodies, types,
  constructors and fields, is pinned: each definition, computational or Prop-valued, by
  its equation, and each inductive and record by its eliminator binding; and that every
  pin is reached (stage 4a, §7). The eliminator binding pins a record's fields because no
  reached inductive's or constructor's type holds a let, and each reached field the
  exemption covers is a plain projection: both checked by stage 4a since version 11, and
  the belt refuses a `:=` in a record, class or inductive declaration other than its own
  (build.sh l.224-259). A reached field that is not a plain projection needs its own
  equation.

## 6. What remains open in these statements

**Version 13, part 2b: what is open after the sentinels** (review 12; brief §2). The bullets
after this block are version 12's text.
- **`adm_obs_upper` no longer guards a verdict** [M+R]. Version 13's KILL holds DecisionSplit,
  which names no observer equivalence, and `pass_meaning` does not use the bound (with it made
  `True`, Proofs.v compiles but for the six theorems that read or build it:
  `~/.cache/lp-ai0c/v13/p2b/plant_obsup/result.txt`). So a PASS member is a KILL under no pair
  (`pass_excludes_kill`), and a wider `same_obs` only makes a treatment harder to meet. Brief §2
  asked that §F's relocation toy and the weakening still flip a verdict; under version 13 they
  cannot, and §F proves that instead (`wide_reloc_no_flip`; the version-12 flip needs version
  12's split conjunct too, `wide_reloc_flip12`). The bound still says what `same_obs` may be,
  and `obs_closed_of_twinD` uses it to make closure along twinD enough. Recommendation for the
  owner: keep it as the statement's range of `same_obs`, and say it decides no verdict.
- **No-layout KILLs** (§C): refuted by each upper bound and by the split conjunct
  (`kill68_no_split`): a weakening of one upper bound no longer lets one through.
- **Legality (axis 1)**: every sentinel theorem is stated for every `lg`, so each holds at
  LegalAll and at LegalChosen; the toys' `twin` ignores the legality.
- **Font-expansion capacity: AI-5's main-memory precedent, applied** (AI0c.v §3 l.572, the
  capacities paragraph) [R+I]. A decision can exhaust font_max, font_mem_size or the pool
  inside its own span (post_line_break's hpack makes a new instance per new ratio). But the
  number of instances has a bound no decision moves: `fix_expand_value` clamps a ratio to the
  font's stretch and shrink limits in steps (pdftex.web l.17548-17576) and `get_expand_font`
  makes one only for a ratio not yet loaded (l.17578-17595), so a font has at most
  stretch/step + shrink/step instances, each nw+ni+nk words of font memory (l.17442-17447) and
  one name string (l.17398-17408). As for main memory, the tier admits a document only where
  that bound, compared with the limit itself, fits; then no legal decision overflows, and a
  document past it is outside the tier, never READY. That check is AI-5's to add; nothing here
  makes it, so the capacities clause still trusts it out.
- **The halting-span LIMIT** (new, [R/I]). A decision whose span halts the run for some legal
  decision has no return for that decision, so `twin`, a relation between returns, has nothing
  to relate: the KILL cannot fire through it, and `pass_meaning`'s "every pdfTeX_L run"
  does not include that run. Two cases: `vert_break`'s infinite-shrink error (l.27695-27697)
  under `-halt-on-error`, in D3 and D2's insertion splits, where the scan's stop moves with
  `\splitmaxdepth` or, under LegalAll, with a split point past pdfTeX's own stop; and a
  capacity overflow inside D1's span (the bullet above). PASS's meaning is therefore "every
  legal layout whose decisions all return gives the treatment's verdict". No Coq sentinel: a
  toy cannot state a decision that has no return, since twin relates configurations.
- **Not shown here**: `dr_dec`'s weakening ALONE (§G shows it with `dr_page`'s, and §J the
  other half of the forced fold, SegEnd's DecRet; a toy whose hole spans a decision return but
  no page builder entry is needed); §A, §B and §E on version 13's statements; the plant rows
  for each weakening (brief §4).
- **R12K-2 (cause-only splits)**: unchanged, the owner's. Every KILL sentinel here proves both
  strengths, since its split is in the verdict.

- **The observer equivalence.** Part (3) must fix one `same_obs` from §3.1's observers and
  commit it before any battery is graded.
  - Inv is no longer part (3)'s choice: it is the set `twinK` determines (`inv_determined`).
    So §4.3's I_heap and AI-7's stack coherence enter through `twin` and step.
  - `same_obs` must be admissible.
  - Equality is admissible only where every reached configuration's only twin is itself
    (`eq_not_admissible`), and then the KILL cannot fire (`kill_never_under_eq`,
    `kill_needs_twin`).
  - `Toy.v` shows that with a coarse step*, even its one admissible pair admits a kernel
    with an empty read set.
- **AI-7's twin relation.** All four bounds bind only as far as `twinK`, `twin`'s pairs that
  keep what `same_obs` must keep, relates (§5).
  - Too small, and the trivial PASS returns where layout matters.
  - Too large, and a KILL can fire for a reason other than layout.
  - AI-7 must define it against the program text. Until then, part (3)'s commitment can be
    checked against its stated meaning only by hand.
  - Memory-exhaustion splits are trusted out by its definition, unless AI-5 proves its bound
    below main memory's size with a margin (§5).
  - §5's lists are a reading of pdftex.web, not a proof: that D4's search finds every place
    a layout routine chooses by cost or badness, and that `twin/gscan.py` misses no global
    a decision can change (version 12's recall and precision checks bound how it can be
    wrong, §5: what is left is pdftex.web read without web2c's change files, and the [I]
    classes), are judgments [I]. A G larger than needed is harmless because twins are
    aligned on the input (§5).
    Version 10's node-field table, and with it the question which globals a twin keeps, is
    gone: G is generated (§5).
  - **The keeps clause and its meaning** (version 12; review 11, R11F-2, R11X-1). Version 11
    said here that the `adm_keeps` conflict was a question of measurement ("whether any
    document does this is unmeasured"). It was not: `ObsAdmissible` quantifies over EVERY
    document, so one constructed document refutes it everywhere, and review 11 proved the
    refutation (CatConflict.v; ported as Sentinels.v §I's `cat_conflict11`). Corrected:
    - **Two routes to a kept item that layout changes, both constructed** [M: local TL2026
      pdflatex on my constructed `~/.cache/lp-ai0c/v12/p2/tex/cqo0.tex` and `cqo1.tex`; and
      review 11's `~/.cache/lp-ai0c/review11/fresh/tex/cq0.tex`, `cq1.tex`].
      - The document's own TeX: review 11's cq0/cq1 differ only in `\looseness=0` against
        `=1` and run `\ifdim\pagetotal>40pt \catcode64=11 \fi` after the paragraph; they
        end `[catcode64=12]` and `[catcode64=11]` (cq0.log, cq1.log l.47), rc 0 each. Since
        version 12 this is route (c) of §5's "G's eqtb part": a copy of a layout value made by
        other code, not in G, so the configurations after it with the other layout are not
        twins by (ii) at all [I from R].
      - The output routine's run: `cqo0.tex` and `cqo1.tex` set `\textheight=40pt`, a
        `shipout/before` hook (run inside LaTeX's output routine) that does
        `\global\catcode64=11`, the same paragraph with `\looseness=0` against `=1`, and
        `\par\penalty0\message{...}`. cqo0 prints `[catcode64=12][pagetotal=34.0pt][page=1]`
        and cqo1 `[catcode64=11][pagetotal=10.0pt][page=2]` at the same input position: on
        the 4-line layout the page builder fired at the `\penalty0` and the output routine
        assigned the `\catcode`; both rc 0, 2 pages (cqo0.log l.47, cqo1.log l.49-50, l.66 each). That
        is in G as a class ((b)), so under version 11's bounds the 3-line document's
        configuration there and its twin with the 4-line layout [I: approximated by cqo1's
        run, as §6 argues for pt0] differ in a kept item and no pair is admissible.
    - **Version 12, in Coq.** The bounds use `twinK` (§1.7), so such a pair is not one they
      relate: `cat_conflict12_unsat` (Sentinels.v l.3056) and `keeps_admissible` (Proofs.v
      l.1641). `twin`'s trusted meaning is unchanged; `twinK` is what the bounds read.
    - **What that means** [I, and Sentinels.v §I for the toy]. Where layout changes a kept
      item, the configurations AFTER the change have no twin the bounds use that differs in
      it, so a treatment is not made to forget the difference there and may read it. That is
      no trivial PASS, because the change itself is downstream of a decision the twins at an
      earlier point already differ in: at the last aligned point before the change (cqo0's
      build_page entry at the `\penalty0`, where `\catcode64` is 12 under both layouts)
      the twins differ only in G, ObsClosed puts both in the kernel's γ, and the kernel's
      soundness from there must cover both runs, through the output routine's assignment and
      what the document does after it. So the abstraction is forced at that point, and no
      kernel PASSes by observing layout through a `\catcode`. Where the two runs' graded
      outcomes differ, PageSplit holds at that entry and the KILL follows (or every
      treatment is Outside): Sentinels.v §I proves exactly this on cq0's shape (`cq_kill`
      from `cq_page_split` at the entry before the change, `cq_no_twin_after` after it),
      where version 11's bounds admitted no pair (`cq_no_admissible11`). On cqo0 itself the
      outcomes do not differ (both compile), so it is no KILL witness [M: the two logs].
    - **What G holds of eqtb** is stated once, in §5 ("G's eqtb part"): the layout routines'
      runs' sites, and the output routine's run as a class; not the document's own copies.
- **The size of `twin` is the owner's decision** (version 11; brief §1). Not settled here.
  - **The large twin** (the one stated). D1-D3 are FREE: they include layouts pdfTeX would
    not choose under the document's own `\tolerance`, `\looseness`, `\vsize` and so on. The
    KILL counts a split that only such a layout produces, and PASS must cover such layouts.
  - **The smaller alternative.** Limit D1-D3 to the choices pdfTeX's code makes for SOME
    values of the eqtb layout parameters, every value downstream still computed with the
    document's own. That makes the KILL fire less often and PASS easier. Which parameters
    may vary is part of the decision: the cost parameters (`\pretolerance`, `\tolerance`,
    `\looseness`, `\linepenalty`, `\hyphenpenalty`, `\exhyphenpenalty`, `\adjdemerits`,
    `\doublehyphendemerits`, `\finalhyphendemerits`, `\emergencystretch`, `\lastlinefit`,
    the page builder's penalties), or the dimensions too (`\hsize`, `\parshape`,
    `\vsize`); with the dimensions it comes close to the large one.
  - **A split only an unchosen layout gives** [M: my constructed
    `~/.cache/lp-ai0c/v11/p1/tex/ov3.tex`, `ov4.tex`, `ov5.tex` and their logs, local
    TL2026 pdflatex]. ov3 sets `\hsize` to the width of `aaaa`, `\rightskip=0pt plus 1fil`,
    and sets the paragraph `aaaa aaa`, then `\ifnum\prevgraf=1 \errmessage{one line}\fi`.
    pdfTeX breaks it into two lines: `[prevgraf=2]`, rc 0, a PDF. ov4 adds `\tolerance=10000
    \looseness=-1 \linepenalty=10000 \emergencystretch=100pt`, every cost parameter pushed
    toward fewer lines: still `[prevgraf=2]`, rc 0. ov5 widens `\hsize` by 30pt instead:
    `[prevgraf=1]`, `! one line.`, rc 1. The one-line layout of ov3's paragraph (no break
    but the final one) is a legal D1 sequence, so its build_page-entry configuration is a
    twin of ov3's under the large twin, and its run ends with rc 1 [I: its `\prevgraf` is
    1, post_line_break l.25810, and nothing else after the paragraph differs]. pdfTeX's
    code chooses that line for no value of the cost parameters [I from R: `try_break`
    l.25223 deactivates a line whose badness exceeds inf_bad, and takes one only as
    `artificial_demerits` when no active node is left; ov4 measures one setting], so the
    smaller twin with cost parameters only has no such split; with `\hsize` among the
    parameters, ov5's choice puts it back.
  - **A second axis: copies of G** (version 11's part 3; §5, "What G does not contain" and
    "G's eqtb part", the current choice) [I from R]. A twin agrees with c outside node lists,
    G and O_L, and G holds only what the layout routines' runs and the output routine's run
    assign. Where other code copies a G
    value (pdfTeX's `\pdfobj`, `\pdfxform`, `\pdfannot` and `\pdfstartlink` numbers after a
    ship_out, l.34321-34928; a document's `\count1=\prevgraf` or `\edef` of
    `\the\pagetotal`), the configurations after the copy have no twin whose layout differs,
    so a treatment may read the copy there. The KILL is unaffected at a split point reached
    before any such copy: ov3's and pt0's build_page entries are, since no code between
    their paragraph's line_break and that entry copies a value line_break's choice changes
    [I from R: `ov3.tex`, `pt0.tex`]. Closing G under copies would make `twin` larger; since
    version 12 a copied `\catcode` would no longer refute admissibility (the bounds use
    `twinK`, above), so this axis is purely one of size. Which of the two, or another bound,
    is the owner's to say with the size, as is a capacity clause for font expansion's
    instances like AI-5's for main memory (§5).
  - **The other choices version 12 makes for the owner to confirm** (parts 2 and 3; §2,
    "Where version 12 departs").
    - A capacity clause for font expansion's instances, like AI-5's for main memory: without
      one, twins that reach `font_max`, `font_mem_size` or the string limits at different
      points split, and the split counts toward a KILL (§5) [I].
    - `mem` out of G's list: its 1168 writes are node-list and token-list contents, clause
      (i); e-TeX's sparse registers, which live in mem, stay G's as eqtb sites (§5).
    - `param_stack` and `param_ptr` in G, not input state: a macro's parameters come from G
      where its meaning does, and `Keeps` fixes the token-list levels' kind and type.
    - The scan's reading of pdftex.web: debug code dead, `stat` and `init` code kept, file
      variables apart from G, and the allocator's and termination macros' own bodies out.
    - The change files: G is pdftex.web's, not the built program's (a LIMIT, §5, §7).
- **What the KILL's split asks of real documents** [I].
  - `kill_of_split` is proved over Inv twins that no run need reach. For a pdfTeX document
    it needs, on one pass the protocol runs, a twin with another GRADED outcome at EVERY
    NotLate boundary of that pass (version 12; version 11: of the first pass). That runs
    from the pass's start to the last boundary before the literal's `}` is read.
  - **Corrected in version 11** (review 10, R10F-3). Version 10 said here that before the
    body such twins "differ from reached configurations in node lists the document has not
    built yet". Its own twin did not allow that, and version 11's does not either: a twin
    is a configuration at the same program point that, since version 12, has consumed the
    same input (the alignment, §5), so the twins of a boundary differ only in
    what layout has done BEFORE it. Before `\documentclass` that is little: review 10's
    constructed `startstate.tex` found one non-void box register there, box 27, and
    `box27.log` shows it is `\hbox(0.0+0.0)x0.0`, LaTeX's `\@arstrutbox` [M: review 10,
    `~/.cache/lp-ai0c/review10/fresh/tex/startstate.log`, `box27.log`].
  - **So `BodySplit` fails on real LaTeX** [I]. For a document that does not read box 27
    before a tabular, the twins of its first boundary end alike, `BodySplit` fails there,
    and `kill_of_split`, version 10's only proved route to a KILL, cannot fire on it.
  - **Version 11's route: `PageSplit`** (AI0c.v l.2088; Proofs.v
    `treatment_outside_if_page_split` l.1291, `kill_of_page_split` l.1353; §1.7). A split at
    ONE page builder entry after a statement body start makes every treatment Outside,
    given page_segments_stmt's second conjunct (no hole open there). Since version 12 the
    entry may be on any pass the protocol runs, and the split is in the GRADED outcome
    (§1.7). Sentinels.v §G proves such a KILL where `BodySplit` fails at the first
    boundary, and that it is lost with version 10's page_segments_stmt.
  - **The first real-LaTeX `PageSplit` candidate** [I from M: review 10's constructed
    `~/.cache/lp-ai0c/review10/fresh/tex/pt0.tex` and `pt1.tex`, which differ only in
    `\tolerance=9999 \looseness=0` against `\looseness=1`]. pt0's paragraph breaks into 3
    lines (`[pagetotal=34.0pt][prevgraf=3]`, rc 0, a PDF); pt1's same paragraph into 4
    (`[pagetotal=46.0pt][prevgraf=4]`, `! page total over 40pt.`, rc 1, no PDF) [M:
    `pt0.log` l.47, `pt1.log` l.47-48, l.65]. Neither log shows a box warning. `\looseness`
    is read by line_break alone (pdftex.web l.25132, l.25722-25751) and reset to 0 by
    normal_paragraph (l.29526) before `\par`'s build_page runs, so the list line_break is
    given is the same in both, and the 4-line layout is a legal D1 choice for pt0's
    paragraph [I from R]. So the configuration at that build_page entry holding the 4 lines,
    with pt0's own `\looseness=0`, is a twin of pt0's there under §1's twin; and its run
    halts with rc 1 [I: inferred from pt1's run, whose remaining input after `\par` is the
    same bytes, and in which nothing reads `\looseness` after line_break]. Whether a pinned
    kernel decides pt0, and whether `same_obs` relates the two, is part (3)'s. Under the
    smaller twin of the owner decision above, the 4-line layout is pdfTeX's own choice under
    `\looseness=1` (pt1), so the candidate survives it.
  - **pt0 re-checked under the graded outcome** (version 12; review 11, R11F-1) [M: the
    oracle's loop by hand on review 10's `pt0.tex` and `pt1.tex`, a twin's pass
    approximated by pt1's file on that pass as review 10 argued, main.pdf, .log, .fls and
    .fmt removed before every pass, local TL2026 pdflatex;
    `~/.cache/lp-ai0c/v12/p1/tex/run.sh`, directories `own`, `t1`, `t2`].
    - pt0's own protocol: pass 1 rc 0 with a PDF, so the confirming pass 2 runs: rc 0 with
      a PDF. VCompiles, no cause.
    - The twin on the FIRST pass (role `RLoop 0`, directory `t1`): pass 1 rc 1, no PDF,
      `! page total over 40pt.`, and its .aux holds `\relax` only where pt0's also holds
      `\gdef \@abspage@last{1}`. The loop retries: pass 2 rc 0 with a PDF, the confirming
      pass 3 rc 0 with a PDF. VCompiles, no cause: the same graded outcome as pt0's, though
      the first pass's (rc, pdf, err) and files differ. So version 11's first-pass split was
      one the protocol throws away, of lo0's kind.
    - The twin on the CONFIRMING pass (role `RConfirm`, directory `t2`): pass 1 (pt0's) rc 0
      with a PDF; pass 2 rc 1, no PDF, `! page total over 40pt.`. The graded outcome is
      VFails 1 false against pt0's VCompiles. So pt0 stays a PageSplit candidate under
      version 12, on its confirming pass [I: that pt1's pass 2, from pt0's pass-1 files, is
      the twin's run there; review 10 argued it for the first pass, and pass 2 differs from
      pass 1 only in the .aux it reads].
  - **lo0 and lo1** (review 11, R11F-1) [M: review 11's constructed
    `~/.cache/lp-ai0c/review11/fresh/tex/e1/lo0/main.tex` and `lo1/main.tex`, which differ
    only in `\looseness=0` against `\looseness=1`, and their `pass1.log`..`pass3.log`; re-run
    here, `~/.cache/lp-ai0c/v12/p1/tex/`, directories `lo_own`, `lo_t1`, `lo_t2`, `lo_t3`].
    Each sets `\textheight=40pt`, a footer that raises `! no aux yet.` while `\seen` is
    undefined, and an `\immediate\write` of `\gdef\seen{}` to the .aux.
    - Pass 1 of each: rc 1, no PDF, `! no aux yet.`, with context `l.17 T` (lo0) and
      `l.15 S` (lo1); both leave the .aux `\relax`, `\gdef \seen{}`. Passes 2 and 3 of each:
      rc 0, `main.pdf (2 pages)`. Both are VCompiles with no cause.
    - With lo1's pass in place of lo0's on pass 1 (`lo_t1`), on pass 2 (`lo_t2`) or on the
      confirming pass 3 (`lo_t3`), the protocol still ends VCompiles with no cause [M]. So
      from these twins lo0 has no split in the graded outcome, on any pass, and is not a KILL
      witness by `PageSplit` [I: the twin's run approximated by lo1's pass].
    - Version 11 counted it: its PageSplit compared the first pass's (rc, pdf, err), which
      differ in the error alone, and its class let no treatment state less than that error,
      so every treatment was Outside on lo0 (review 11's R11F-1). Sentinels.v §H (a) is the
      toy of this shape (§1.7).
  - **A split that shows only through a later pass's `.aux`** was outside both `BodySplit`
    and `PageSplit` through version 11 (review 6, R6M-2). Since version 12 it is counted:
    the graded outcome goes on from the files the twin's run leaves (§1.7; Sentinels.v
    §H (b)).
- **No-layout KILLs.** Version 8 admitted them by design: under `Inv := True` a KILL fired
  on a toy with no layout at all. Since version 9 that KILL is refuted by either upper bound
  (Sentinels.v §C; `~/.cache/lp-ai0c/v9/repro/v9/Kill69.v`). A KILL for a reason other than
  layout now needs a `twin` that relates configurations differing outside node lists. That
  is `twin`'s trust (§5), not a per-grading choice.
- **TwinsHalt, F21's precondition** (F21; review 7, R7C-1). Part (3) must prove TwinsHalt
  for every member it lists: every Inv twin of a halting configuration of a member's pass
  must halt. Whether node-list twins of ordinary papers reach F21's Stuck sites
  (`pdfshipout`, `makeover`, `doextension`, microtype's line-breaking sites) is
  unmeasured, and it bounds which members can be listed.
  - **Overflow** (review 10, R10F-5). The model is Stuck where an int32 sum overflows
    (h2/coq Values.v l.324-345), and pdfTeX leaves some sums unchecked (hpack's
    `x:=x+width(p)`, pdftex.web l.21050) [R]. Version 10's twin bounded no may-differ value,
    so a twin with a box at `\maxdimen` made TwinsHalt fail where no layout overflows
    [M: review 10's constructed `ovf.tex`, `[wd2=-16384.00005pt]`, rc 0]. Version 11's
    twin is a configuration of a pdfTeX_L run, its values computed on real material, so
    TwinsHalt fails on overflow only where some pdfTeX_L layout of the same material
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
    BodySplit fails, while the late PASS is still refuted by ReachesBody, for every kernel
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
    l.1847].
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
  first, since a document the model is Stuck on is GRAY; and, for PASS members, their
  twins' reach (TwinsHalt, above).
- **Satisfiability for pdfTeX.** Nothing here shows that a real AI-7 step* and a real
  kernel meet the Obligations. The toys show less:
  - `Toy.v`, only that the Obligations are not contradictory;
  - `Holes.v`, that the scoping's holes can be stated;
  - `Split.v`, that the KILL can fire for the reason it is meant to, over an unreached
    twin, with all four bounds holding.

  The KILL needs a pinned kernel that decides the document to exist.
- **The seal.** A review-8 measurement that read sealed held-out documents was discarded;
  no number from it is used.

## 7. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

**Version 13, part 3: the trust holes closed, and the evidence measured** (review 12, R12T-1,
R12T-2, R12C-2, R12K-3; brief §3, §4). Line numbers are this commit's. What build.sh checks
since this part:
- **Stage 4c, the eliminator pin made mechanical** (build.sh l.864-914; R12T-1). The inductives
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
- **The belts on Coq's lexing** (build.sh l.254-258, l.268-319; R12T-1). A coinductive type or
  a cofixpoint is refused in every file, comments included (none is used). decl.pl writes each
  file with its comments and strings blanked, newlines kept, and the eliminator-name belt
  (with `with`, a mutual block's second name, among its keywords) and the Local belt run again
  on that text with a regex that may span lines (`belt0`): so `Definition (**) X_ind`,
  `Local (**) Definition` and a newline after the keyword are refused, which the line-based
  grep, needing `[[:space:]]+` on one line, did not see. The messages are the grep's.
- **checkv.pl refuses a vacuous equation** (build.sh l.473-478; review 12's trust inventory,
  item 8): an equation whose right side names the pinned constant itself pins nothing (`X =
  (X)` holds of every X by `eq_refl`, and so do `X = (fun a => X a)` and the like). None of
  the 378 equations' right sides names its own constant [M: a scan of Check.v]; a fixpoint's
  body names its fix-bound variable, which Coq prints unqualified.
- **G's roots pinned, its closure checked complete** (build.sh l.170-205; twin/G.roots;
  twin/gscan.py l.507-516; twin/precision_check.py l.1-14, l.227-314; R12T-2). The committed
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
  twinD's comment, l.2170-2173, which now cites twin/G.txt): 143 routines, 223 globals (208
  [L], 15 [I]), 4 eqtb sites, recall check passing with 1333 lines checked, precision 926 of
  926 entries and 6 of 6 eqtb sites confirmed [M]. §7's sentence above that the precision check
  refuses "a wrong scan shipped with its own G.txt" held for wrong ADDITIONS only (review 12,
  R12T-2): a scan that omits is refused since this part by the G.roots comparison (a routine
  moved into STOP or out of ROOTS) and by the completeness check (a callee dropped any other
  way).
- **The LIMIT lines** (build.sh l.218-219): the scan reads pdftex.web alone, not web2c's change
  files nor the C library its routines call (pdf_char_used, vf_packet_length: C-side state G
  does not list; part 2b's R12W-3 line), and twin/G.roots, twin/gscan.py and twin/G.txt changed
  together pass (co-located pins; their sha256 lines show it).

**Where part 3 ran.** Every log below is of the candidate `dbd5f468`, a commit object made for the
run (not on any branch), whose tree `5071ec61` is this commit's but for NOTE.md, which the build does
not read [M: `git diff --stat`]. Under `~/.cache/lp-ai0c/v13/` (`p3/build3.sh`, one after
another, the machine loaded by the plant run):
- `build-worktree-dbd5f468.out`: in the worktree, where git sees `f4f50725` and `15c59737`: `ALL OK`, rc 0, 14 min 41 s;
- `build-fresh-archive-dbd5f468.out`: from a fresh `git archive` of the candidate's `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-dbd5f468/`): `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git cannot see 15c59737 here`, rc 0, 15 min 13 s;
- `build-clone-shared-dbd5f468.out`: from a `git clone --shared` checkout of the candidate, sparse to those two directories (`clone-dbd5f468/`): `ALL OK`, rc 0, 11 min 57 s; its log is the worktree's but for the time line [M: `diff` of the two without it].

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
[M: the summary's D= fields]. The candidate's tree is this commit's but NOTE.md, so every line a
culprit or the table gives for a `.v` file is this commit's, except where the plant itself
added lines above it.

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

**Not done in part 3** (brief §5's NOTE regeneration is the next part's): the status line, files
table, review 12 table, §3 map and the rest of §7 below are version 12's or parts 1-2b's, and
their counts of G (453 globals, 19 roots) are version 12's scan's. belt0 prints `file:line:` but
not the matched text (its line count's regex resets `$&` before the print), a cosmetic defect in
this commit's build.sh, left so the plant evidence stays on this tree [M: V13_elim_comment's
culprit `Toy.v:550: `].

The rest of §7, from "Where it ran", is version 12's run (part 4).

**Where it ran.** The build was run on this commit's tree before the commit was made: tree
`25aa5419`, the tree of the commit object `8417be88` made for the run (not on any branch),
which is this commit's but for NOTE.md, which the build does not read [M: `git diff --stat`
of the two trees]. Coq is 8.18.0, from the opam switch `l0-testing`. There are three full
outputs, run at once on this machine, under `~/.cache/lp-ai0c/v12/` (made by
`p4/build3.sh`):
- `build-worktree-8417be88.out`, in the worktree, where git sees `f4f50725` and `15c59737`;
- `build-fresh-archive-8417be88.out`, from a fresh `git archive` of `8417be88`'s
  `docs/v27/spike/ai/ai0c` and `docs/v27/spike/h2` (`fresh-8417be88/`);
- `build-clone-shared-8417be88.out`, from a `git clone --shared` checkout of `8417be88`,
  sparse to those two directories (`clone-8417be88/`).

Each ends rc 0 and took 4 min 36 s [M: the time lines]. Re-run in the worktree with this
NOTE in place, the output is the worktree log above but for its time line [M:
`~/.cache/lp-ai0c/v12/build-worktree-p4.out`, `ALL OK`, rc 0; its `diff` with
`build-worktree-8417be88.out` is the time line only].

**Against part 3's run** (`364c3f83`, `build-worktree-364c3f83.out`) the worktree log
differs in five lines and the time line: the sha256 of AI0c.v, Proofs.v, Holes.v, Toy.v
and Split.v, whose comments changed with their line counts kept (their headers say
version 12; AI0c.v's twin comment compares a file level's `name` as a string; AI0c.v's
and Proofs.v's version 11 sentences on the bounds and the split say twinK and the graded
outcome) [M: `diff`]. Stand.v's sha256 and every count are the same. Against version 11's
worktree log (`~/.cache/lp-ai0c/v11/build-worktree-a1759151.out`) it adds the sha256 lines of
`twin/precision_check.py` and `twin/pdftex.web.sha256`, the G check's three lines, the
change-file LIMIT line and the constants' comparison line; every count line changes, and
RefuteM3.v now fails at its line 19 (17), its premise added (the sha256 values aside) [M:
`diff`].

**The worktree run**, with the compile and mutant lines condensed and the `-where`, `ok
twin/G.txt`, `Check.v:`, `reach:`, `stdlib:` and `audit:` lines in full [M:
`~/.cache/lp-ai0c/v12/p4/log_condensed.txt`, made from the log by `p4/condense.py`]:

```
The Coq Proof Assistant, version 8.18.0
coqc -where /Users/dylanpossamai/.opam/l0-testing/lib/coq
The Coq Proof Checker, version 8.18.0
coqchk -where /Users/dylanpossamai/.opam/l0-testing/lib/coq
sha256 build.sh 55905b627a35c68702df4c41aa0ebab67ea6ddb437d008d511302650fa476bd7
sha256 AI0c.v 2ce7a17288771e168a42443e6c7b29bc6f7db516bdfe30e18f3c6dbdbeb19d78
sha256 Proofs.v 1c0df236eddbd44db722ad653e4b6ce46133b5bdeb3a3ab0ccd07c3bfaa513f8
sha256 Holes.v 5783116fe204f171912d93d224583e2dc422bc5256e5e58a91c8095c9dc14eb4
sha256 Toy.v 62686b331b3d2b616433a7c4b8f83cc0f60cbbd08b81193fb44f0fa9f8aa6ea1
sha256 Split.v d335dbdb13259da03e021c784578c8363c534187bd89916f96a5b7cab91bba66
sha256 Sentinels.v 6ba81f8e64dc393ff711b7f254d488593b4ced90ee7ec28bc2327f47eaff9a1e
sha256 LoopTable.v b13d16f2173856c8d21552ea0291067d934710f5c989bcef08d18fe0fc6af58c
sha256 Check.v 8cb7086575b5306236cd65662931639e42307790d1dfa65507b362e68df32cdc
sha256 Check.heads b91f499ff949427ef4aa0b384c1d613d63bee9238e9d8030a3a2deb9254beedf
sha256 Check.defs f76ebfae5e0b87b089e948ef15d8c8a57f6c8446a44934f00b425b2611eb6212
sha256 h2.sha256 2ceeb85163369aafd64d0c8d4dc48ad0bf524d56ba9c39734bb3fd7c650819b7
sha256 gen_loop_table.py b1ec16e7c867f2180c7f37c0ae3ea42418a2a84137327fac4ccfe6732bcd0518
sha256 oracle_excerpt.py fc87aae3dd67372b295650228582e793375843a8ea428ff186117b432006e0c5
sha256 mutants/mutants.sh b5048bafbd91812769f5f91052d2916e8e81fa4784123ba932a1166b3a15be5d
sha256 mutants/RefuteM1.v 92fcb6edddb7cb8c751cef4bfed44f597e66408ab848eae8549f06cad04ab91e
sha256 mutants/RefuteM2.v 47a16c3d9206ef781d0ca40ce9dfc80734aa804309b916e9d5966f641c476633
sha256 mutants/RefuteM3.v d1055aced4bc0a3a334796aadc7969e30f40e91dc180c34d054503268289ed0d
sha256 twin/gscan.py 273aaeedde0c6e16b3de073a316fcd2e266eaec1b26377a950a45c9c5b43e223
sha256 twin/G.txt 9592eb4957b7d200d0faace06554307e04d4f6b6c0fa980183d1c7acaafb919b
sha256 twin/precision_check.py bf31d8e9ffaa563fc8e9e89b8f4b8fbc3935ca22bb24f86f0a8c731e67c71327
sha256 twin/pdftex.web.sha256 08f231b687d1a6f2da5c9b6e1c091834c467ffef5f354fc3343bde4b142c0ae5
pin Syntax.v e9de774caae72b4836608b464515e169f6eb060fd608677c72b2d887d2d01d24
pin Values.v f6ad28e1b08f70d0b6d55863f47ffa057d630de802454440f2e6221f344d4b79
pin Interp.v 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1
ok h2.sha256 is f4f50725's; git diff f4f50725 -- h2/coq is empty over its 10 tracked files
ok ../../h2/coq/Syntax.v, Values.v, Interp.v  (one warning: abstract-large-number, Interp.v:698)
ok LoopTable.v is gen_loop_table.py's output; oracle_excerpt.py is 15c59737:scripts/tools/_oracle.py's code
ok twin/G.txt is gscan.py's output on pdftex.web (38537f10300d66d790a39ed3e55bda01fb5daf1155c2ed6d5925e7983a419c07); recall: 4354 lines checked (floor 1000); 5786 ":=": 5766 kept and parsed, 20 blanked {'comment': 7, 'modname': 11, 'meta': 2}; lexer disagreements 0; blanked-but-code 0; kept-but-unparsed 0; unparsed 0; unresolved module refs 0
ok precision: 3209 (global, routine, line) entries on 2400 lines: 3209 confirmed, 0 not
ok precision: 84 eqtb site entries: 84 confirmed, 0 not
gscan: LIMIT (NOTE §7): the scan reads pdftex.web alone, not web2c's change files tied into the built pdfTeX (three tex.ch names taken by hand)
ok AI0c.v  Proofs.v  Holes.v  Toy.v  Split.v  Sentinels.v  LoopTable.v  Check.v
grep: 11 files, no assumption, checker-weakening, hiding, local, loading, notation, hint, class or coercion command, no := in a record, class or inductive declaration but its own
coqchk: libraries re-checked; 126 axioms in their closure, all in Coq's standard library
Check.v: each of the 543 statements elaborates alone (Stand.v sha256 85ea808d8074ced7be72bc2eb0259e8027f9128301ea3321dd722ed4edcd9f77): 526 Props, 17 Types (AI0c_conf AI0c_store AI0c_start AI0c_step AI0c_scan AI0c_twin AI0c_k_parse AI0c_k_init_files AI0c_k_a0 AI0c_k_gamma_files AI0c_k_body_start AI0c_k_gamma AI0c_k_occurs AI0c_k_cache AI0c_k_av_gamma AI0c_k_gmean AI0c_k_segend)
Check.v: sha256 8cb7086575b5306236cd65662931639e42307790d1dfa65507b362e68df32cdc; Check.heads: sha256 b91f499ff949427ef4aa0b384c1d613d63bee9238e9d8030a3a2deb9254beedf, 240 heads, exactly Check.v's
Check.v: 240 bindings, each head a Constant, 47 of them eliminators; 303 definitional equations; the 350 names they pin are exactly Check.defs's; 501 more AI0c names in their statements, each a Constant, Inductive or Constructor
reach: from Check.v's 193 statements but its pins, Coq's search reaches 303 AI0c definitions and fixpoints, 47 inductives and records (113 constructors, 88 of the 124 record fields, each a plain projection; no let in their types), none opaque, and stops at 110 names of h2/coq and Coq's library; the 350 definitions, inductives and records are exactly Check.defs's 350 pins (each definition its equation, each inductive and record its eliminator binding, which pins its plain-projection fields); from the 350 pins' own statements it reaches 0 AI0c objects more
reach: LIMIT (NOTE §7): an object changed TOGETHER with its pin passes this stage; Check.v's sha256 line above shows it
stdlib: the search stops at 65 of Coq's names, from 13 libraries, which load 214; sha256 74a7a92b468da67ec66273e70eaabb1dfde7afb3d60d2ec54450bbf3b46edbf6 over the sorted (path, sha256) of their 214 .vo files and the 3 .v files the primitive whitelist is read from, paths relative to coqc -where
stdlib: LIMIT (NOTE §7): nothing compares this sha256; a changed library file shows only in it
audit: the Check library's 543 constants are exactly the bindings checkv.pl parsed
audit: 1844 constants in the 8 libraries and Check.v's 741 names, 2585 blocks, 1056 closed; 27 assumptions used, all among the 59 Primitive declarations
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

**What `build.sh` checks**, each stage failing closed:
- **Stage 0, before the numbered stages** (build.sh l.41-193).
  - **Coq's library** (l.45-60; version 11; review 10, R10T-2). `COQLIB`, `COQCORELIB`,
    `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF` are unset, and `XDG_DATA_HOME` and
    `XDG_DATA_DIRS` point at an empty directory, since coqc adds their `coq/` to its load
    path.
  - **The Coq version and library** (l.61-69). coqc and coqchk must be 8.18.0, and their
    `-where` must be the opam switch's `lib/coq`, with nothing on stderr; both are printed.
    With the unset taken out, a `COQLIB` pointing at a copy of the library is refused here
    (row R10T2_coqlib_env_BARE); with it in, the same environment leaves the log the
    control's (R10T2_coqlib_env).
  - **Every source's sha256** (l.87-100; review 8, R8C-2, R8F-4). The log opens with one
    `sha256 <file>` line for each of the 22 source files the build reads in the ai0c
    directory: build.sh, the seven libraries' `.v` files, Check.v, Check.heads, Check.defs,
    h2.sha256, the generator, the oracle excerpt, `mutants/mutants.sh`, the three
    `RefuteM*.v`, and the four files of `twin/` (`gscan.py` and `G.txt` since version 11,
    `precision_check.py` and `pdftex.web.sha256` since version 12). A missing one fails. So
    no change to a source leaves the log byte for byte the same (plant C_sha_comment).
  - **The h2 pin** (l.72-86, l.101-139; review 7, R7F-3).
    - The sha256 of `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v` are computed with
      perl's Digest::SHA. They must be byte for byte the committed `h2.sha256`, before any
      of the three is compiled, and the three hashes are printed.
    - Wherever git can see `f4f50725`, `h2.sha256` must equal the hashes of that commit's
      three blobs.
    - In the repository's own checkout of `docs/v27/spike/ai/ai0c`, the three files must be
      tracked and `git diff --quiet f4f50725 -- h2/coq` must succeed.
    - What a copy cannot check is named on the last line.
  - **The generator** (l.140-155). `LoopTable.v` must be exactly what `gen_loop_table.py`
    makes from `oracle_excerpt.py`. Wherever git can see 15c59737, `oracle_excerpt.py` must
    be exactly that revision's code.
  - **G** (l.156-189; version 12; review 11, R11F-3). The pdftex.web read is `$PDFTEX_WEB`,
    else the spike's source tree's. Where its sha256 is `twin/pdftex.web.sha256`'s (and
    `twin/G.txt`'s first line names it), gscan.py is re-run into the temporary directory: its
    recall check must pass, `twin/G.txt` must be its output byte for byte, and
    precision_check.py must confirm every entry it prints. Elsewhere the log prints a LIMIT
    line and the last line names `twin/G.txt's provenance` (rows V12_noweb,
    V12_noweb_G_line). Every build then prints (l.185-189) `gscan: LIMIT (NOTE §7): the scan
    reads pdftex.web alone, not web2c's change files tied into the built pdfTeX (three tex.ch
    names taken by hand)`. pdfTeX is built from pdftex.web with 23 change files tied in, in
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
    G.roots comparison and the completeness check (V13_pg, V13_pg_span, V13_pg_hidden; §7's
    part 3 block); a planted pdftex.web whose
    sha256 is re-pinned beside it is a LIMIT (V12_web_repinned).
  - **Every file compiles**, `Check.v` included (build.sh l.190-193). So Check.v's bindings are
    checked before the grep runs.
- **Stage 1: a grep belt** (build.sh l.195-259). It forbids these words in any ai0c file,
  comments included:
  - `Admitted`, `admit`, `Admit`, `Axiom`(s), `Parameter`(s), `Conjecture`(s), `Module`,
    `Unset`, `bypass_check`, `Blacklist`, `Strategy`, `Opaque` and `Transparent`;
  - `Load`, `Include`, `Declare`, `Notation`, `Infix`, `Hint`, `Class`, `Instance`,
    `Existing`, `Canonical` and `Coercion` (`Import ListNotations` stays legal);
  - any attribute (`#[`) and any `Local` declaration;
  - `Hypothesis` and `Context` in `AI0c.v`;
  - since version 10, any `Scheme` command, and any declaration in an AI0c library of a
    name ending in `_ind`, `_rect`, `_rec` or `_sind` (build.sh l.214-220): Check.v pins each
    inductive and record by the eliminator Coq generates.

  A section variable elsewhere becomes a premise when its Section closes, and Check.v's
  bindings catch that. grep's exit status is checked.
  - **Since version 11, a declaration scan** (l.224-258; review 10, R10T-1). A Record,
    Structure, Class, Inductive, CoInductive or Variant command, in any library, must hold
    exactly one `:=`, its own. A manifest field `f : T := t`, a let parameter `(x := t)`, a
    let among a constructor's binders, a `where` notation and a mutual `with` are refused.
    Comments and string literals are skipped as Coq lexes them, and the scan prints
    `file:line:command`. Review 10's mfA, mfB (in an archive and in a git-visible clone) and
    the manifest-only record are refused here (rows R10T1_mfA, _mfB, _mfB_git, _mini).
- **Stage 2: coqchk** (build.sh l.261-288), Coq's independent kernel checker, re-checks every
  library, Check.v's included.
  - Its summary is parsed by a strict grammar. It must have exactly one `* Axioms:` header
    and at least 100 axiom lines, every one fully qualified under `Coq.`, and no line but
    the summary's own.
  - It must report nothing relying on type-in-type, unsafe fixpoints or assumed positivity.
- **Stage 3: Check.v** (build.sh l.290-533; review 6, A6-2, A6-3, R6C-6; review 7, R7C-3,
  R7F-4; review 8, R8C-1, R8F-1, R8C-2; review 9, R9F-1, R9F-3, R9C-F1).
  - **Its comments** (l.340-367; version 12; review 11, R11T-1). checkv.pl strips comments as
    Coq lexes them: comments nest, and a string literal is lexed inside a comment as outside
    one, as decl.pl does, so `(* "(*" *) ... (* "*)" *)` is two comments with code between
    them. A string outside every comment is still refused, and an unclosed one fails. Against
    Coq 8.18.0's own lexer (coqc, then `Search _ inside`) on 1300 random files of definitions
    and comment blobs, the loop sees the same definitions wherever Coq accepts the file; the
    three files that differ are refused by Coq for a `0.(` token, which checkv.pl's statement
    grammar refuses too [M: `~/.cache/lp-ai0c/v12/p3/lex/RESULTS.txt`, `fuzz2.py`, `L1.v`].
    Review 11's pc1 is refused here, its culprit named (row V12_pc1).
  - **Its form is parsed** (checkv.pl, l.347-481). It must be three preamble lines that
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
  - **Each statement elaborated alone** (l.460-471, l.507-531; R8C-1, R8F-1). checkv.pl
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
- **Stage 4a: what the statements reach** (build.sh l.535-749; version 10, review 9, R9F-1,
  R9F-3, R9C-F1; version 9's search, from three statements through Prop-valued definitions
  only, is replaced; version 11, review 10, R10T-1, R10T-3). This stage is computed by Coq.
  - **The search.** An Ltac2 search (Reach.v) starts from the statement of every Check.v
    binding that is not a pin: the theorems', the sentinels' and the field bindings'
    (checkv.pl's `T` lines). It follows every AI0c object it meets: a constant's type and
    its body, an inductive's or record's arity and constructors, and a constructor's type,
    so a record's fields. It stops at h2/coq (PS, pinned by h2.sha256) and Coq's library;
    any other name fails.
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
      .. xn => xj end` (`plain_proj`, l.644-660); a field that is not needs its own equation,
      and the log names it (`reach: the field ... is not a plain projection`, l.734).
    - Since version 11, no reached inductive's or constructor's type holds a let (`has_let`,
      l.620-635; the check, l.720-721). A manifest field is such a let, which conversion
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
    libraries, and were it reached it would stop the search with an error (l.568-574,
    l.689). Version 10's log check for it, which could not fire, is gone.
- **Stage 4b: Coq's standard library** (build.sh l.751-795; version 11; review 10, R10T-2).
  The 65 Coq names stage 4a stops at come from 13 libraries, which load 214 `.vo` files. One
  sha256 is printed over the sorted (path relative to `coqc -where`, sha256) of those 214 and
  of the three `.v` files the primitive whitelist is read from. Nothing compares it, which
  the LIMIT line says: a changed library file shows only in it and in the two `-where`
  lines, since the planted copy lives at another path (rows L_stdlib_changed,
  L_stdlib_whitelist).
- **Stage 4: the audit** (build.sh l.797-877). The eight libraries, Check.v's included, are
  Required and not Imported. For each of them:
  - Coq's search blacklist is emptied, and checked empty.
  - `Search _ inside` lists the library's constants. Every entry must have the form
    `<File>.<name>`, so an entry under a nested module fails instead of being truncated to a
    namesake (review 6, A6-4).
  - Each of these constants, and each name Check.v mentions, gets `Print Assumptions` by its
    fully qualified name.
  - Every assumption used must be, by `About`'s "Expands to", one of the names the installed
    `PrimInt63.v`, `PrimFloat.v` and `PArray.v` declare with `Primitive`.
  - **Check's constants** (l.806-808, l.836-852; version 12; review 11, R11T-1). Stage 4's
    audit compares the Check library's `Search _ inside AI0c.Check` entries with the bindings
    checkv.pl parsed (its T and P lines), both ways, and names a constant that is only one of
    them. The log line is `audit: the Check library's 543 constants are exactly the bindings
    checkv.pl parsed`. A guard checks that the comparison covered as many constants as there
    are bindings (l.851). With checkv.pl's version 11 stripper back, pc1 is refused here
    (V12_pc1_L2), and with the comparison out, by the guard (V12_pc1_L3).
- **Stage 5: the mutation check** (`mutants/mutants.sh`, build.sh l.879-881).
  - Three wrong LoopRels are proved wrong, each refutation failing inside its proof against
    the real file.
  - Eight wrong `retry`s, each well-typed, are refused by the loop table at `loop_table_ok`
    with `eq_refl`'s unification error. j8 (review 6, A6-5) loses an Outside confirming
    pass's reason.

**Version 12's planted violations** [M: `~/.cache/lp-ai0c/v12/plants/summary.txt`, made by
`plants/plant.sh` with `plants/rows10.zsh`, `rows11.zsh` and `rows12.zsh`; one `.diff` and one
`.out` per row beside it, and for a Coq-stage FAIL `[at <declaration>, l.<n> of <file>]` in the
planted copy]. They were planted in fresh copies of `d793c74c`, a commit object made for the
run (not on any branch) whose tree `bd00b7b3` is part 3's (`364c3f83`) but for NOTE.md. This
commit's tree differs from it in NOTE.md and in comments of AI0c.v, Proofs.v, Holes.v, Toy.v
and Split.v, each with its line count kept [M: `git diff --stat`; the controls, below]. So
every line a culprit or the discrimination tables give for a `.v` file is this commit's.
There are 287 rows:
- **Version 11's 237**, 40 of them changed by `rows12.zsh` (its comments say how):
  - 34 did not apply to version 12's text as they were, and are the same plants with their
    patterns moved: the upper-bound and discrimination rows (the bounds over `twinK`, the
    bullet in each field-by-field construction and in Proofs.v's `admissible_of_keeps` and
    `keeps_admissible`), the obsfield rows, `V10_ctor_added` and `V10_L_ind_with_elim`
    (after `WUngraded`), and the `G_drpage_v10` chain (the bullet in all four kernels that
    prove `dr_page`'s second conjunct);
  - four were ported after the first run (below), and the two standard-library LIMIT rows
    were given the spike's pdftex.web (`PDFTEX_WEB`), since they run the build under a
    HOME where it is not;
  - and `V11_G_line`, its plant unchanged, is now wanted refused at the G check.
- **Review 11's 21**: the closure lens's 13 (`R11C_`, its scripts in `plants/scripts/r11c/`:
  P_drv10, its ports of review 10 trust's mfA, mfB and manifest-only record with their BARE
  layers, the prose plant, and T_env with its BARE layer); the fresh lens's plant_drpage and
  CatConflict.v (`R11F_`); the trust lens's pp1 and v1-v5 (`R11T_`).
- **Version 12's 29**: three new layers of version 11's chains (`R9F_obsfield_L3`, `_L4`,
  `G_drpage_v10_L4`) and the 26 `V12_` rows of brief §1-§4: version 11's kernel class
  (`V12_class11`, `_L2`); the keeps clause dropped, and with twinK's shape kept
  (`V12_keeps_dropped`, `V12_keeps_true` and its four layers); the alignment dropped
  (LIMIT); gscan's recall check defeated three ways, a wrong scan the recall check passes
  with and without its own G.txt and with the precision check stubbed (BARE), G.txt edited
  (`V12_G_line`), no pdftex.web with and without an edited G.txt (LIMIT), a planted
  pdftex.web re-pinned (LIMIT); review 11's pc1 with its three BARE layers, pc1 without its
  Definition with one, and beltsample.

The last line of the summary is:

```
REV=d793c74c tree=bd00b7b3d12baae36c6b77322f85be65d72bccea rows=287 as-wanted=287 WRONG=0: refused=259, controls ALL OK=2, SHA rows ALL OK=6, LIMIT rows ALL OK EXCEPT provenance=11, BARE rows=20 of which ALL OK=8
```

That is 259 rows refused at the stage meant to catch them (12 of them BARE), two controls
(`P00control`, `G0_control_git`), two rows whose environment build.sh now clears and which
leave the control's log byte for byte (`R10T2_coqlib_env`, `R11C_T_env`), six SHA rows
(`R10T1_mini_L3eq` also BARE), eleven LIMIT rows, and seven more BARE rows that end ALL OK
with the checks they name out of build.sh [M: the summary's rows, counted by outcome].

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

**A BARE row** takes one of the checks versions 11 and 12 add out of build.sh itself, its
plant saying which: `plants/scripts/v11/mf.sh` (`out_decl` the declaration scan, `out_let`
the let check, `out_proj` the plain-projection check, every field exempt as in version 10),
the `unset` line (R10T2_coqlib_env_BARE, R11C_T_env_BARE), checkv.pl's string tracking, the
constants' comparison and its count guard (V12_pc1's layers), and precision_check.py
(V12_gscan_flat_G_L2). So each chain shows each check refusing the plant with the ones
before it out, and its last layer, with all of them out, ending ALL OK as the build the
finding was made on did.

**What the first run found** [M: `~/.cache/lp-ai0c/v12/plants/summary-first.txt`, 286 rows,
279 as wanted, 7 WRONG; `run2.log`, the seven re-run]. Six were version 11 scripts that
version 12 broke before their stage: V13_why_confirm at Proofs.v's `kernel_role`, which
writes the confirming pass's match out; L_record_component at §H's `klo_design`, and
R9F_obfield_L2 and R10C_V10_obfield_L2 at §H's `klo_obligations`, kernels version 12 adds;
L_stdlib_changed and L_stdlib_whitelist, which ran where the spike's pdftex.web is not and
also named G.txt's provenance. The seventh, V12_pc1_L3, was refused by stage 4's count
guard, which its prediction had not named, so V12_pc1_L4 takes the guard out too. With
their ports all 287 ended as wanted.

**What changed against version 11's run** [M: the summary against
`~/.cache/lp-ai0c/v11/plants/summary.txt`]. Every version 11 row ends at the stage where it
ended in version 11, at its version 12 line, but seven:
- `V11_G_line`, a SHA row in version 11 (G.txt was read by nothing), is refused at the G
  check: `FAIL: twin/G.txt is not gscan.py's output`;
- R9F_obsfield, R10C_V10_obsfield and R10C_F_obsfield are refused first at Proofs.v's
  `keeps_admissible`, which no five bounds let give an added field; R9F_obsfield_L2 at
  §G's `page_admissible`, version 11's first catcher, and the chain gains `_L3` (§I's
  `cq_admissible`) and `_L4` (Check.v's eliminator binding);
- G_drpage_v10_L3 at §H's `v11_outside_if_page_split11`, version 11's PageSplit route
  stated as a weakening, and the chain gains `_L4` (Check.v's `page_segments_stmt_eq`);
- R7_compose_hyp at Proofs.v's `kpass_exact_gen`, from which `kpass_exact` now follows.

**The LIMIT rows** [M: each row's `.out` against P00control's]:
- **H2_both**: N1's helper in Interp.v AND `h2.sha256` re-hashed to match, in a copy without
  git. Two lines differ: h2.sha256's sha256 and `pin Interp.v`. Where git sees `f4f50725`
  it is refused (G1_h2_both_git).
- **C3_both_dropped**: `toy_no_kill` restated as True, its binding AND its Check.heads line
  deleted. Nine lines differ: the sha256 of Toy.v, Check.v and Check.heads; 542 statements;
  239 heads; 239 bindings; the search from 192 statements; 542 constants compared; 1843
  constants in the audit. Otherwise only the committed diff shows it.
- **L_body_with_eq**: `agrees_with`'s KNotReady case forgets the pdf flag, in AI0c.v AND in
  `agrees_with_eq`. Four lines differ: AI0c.v's and Check.v's sha256, and Stand.v's and
  Check.v's sha256 in the two `Check.v:` lines.
- **V10_L_ind_with_elim**: `Why` gets a constructor `WExtra` after `WUngraded`, written into
  `AI0c_Why_ind` and into `LoopTable_agrees_eq`'s printed match too. Seven lines differ:
  AI0c.v's and Check.v's sha256, the two `Check.v:` lines with them, 502 names in the
  statements, 114 constructors reached, 1845 constants in the audit.
- **R10C_N_limit_kcases_both** (review 10's closure lens): `K_cases := 65` with
  `K_cases_eq := 65`. Four lines differ, as for L_body_with_eq.
- **L_stdlib_changed**: a comment appended to the PArray.v of a copy of Coq's library that
  build.sh is made to load. Three lines differ: the two `-where` lines, which name the
  copy's path, and stage 4b's sha256.
- **L_stdlib_whitelist**: `Primitive array_ext` in a comment appended to that copy's
  PArray.v, and an AI0c constant using the axiom `PArray.array_ext`. Five lines differ: the
  two `-where` lines, Toy.v's sha256, stage 4b's sha256, and the audit's, which counts 28
  assumptions among 60 Primitive declarations: the axiom passes.
- **V12_alignment_dropped** (version 12): twin's alignment, (A1)-(A3) and the ts3 sentence,
  deleted from AI0c.v §3's trusted prose. One line differs: AI0c.v's sha256. The alignment
  is prose, like the rest of twin's meaning.
- **V12_noweb** (version 12): no pdftex.web with the pinned sha256. Two lines differ: the
  G check's LIMIT line, and the last line, which adds `twin/G.txt's provenance: no
  pdftex.web with the pinned sha256 here`. **V12_noweb_G_line**: the same with G.txt's
  page_so_far entry dropped; G.txt's sha256 differs too.
- **V12_web_repinned** (version 12): make_string's `str_start` assignment (pdftex.web
  l.1335) deleted from a copy of pdftex.web, its sha256 written into
  `twin/pdftex.web.sha256` and G.txt regenerated from it. Four lines differ: the sha256 of
  G.txt and of the pin, and the G check's two lines (4353 lines checked, 3208 entries
  confirmed). What G is computed from is pinned only by a file in the same tree.

**The SHA rows** (ALL OK; only sha256 and count lines differ): **C_sha_comment** (a comment
appended to AI0c.v; its sha256); **R9_field_unbound** (eight lines: Check.v's and
Check.heads' sha256, 542 statements of which 16 Types, 239 heads and bindings, the search
from 192 statements, the constants' comparison, the audit's counts); **V11_twin_prose**,
**R10T_prose** and **R11C_T_prose** (AI0c.v's sha256: `twin`'s decisions, the argv,
dispatch, scan's flag and the memory clause are prose); **R10T1_mini_L3eq** (also BARE:
twelve lines, with the manifest field pinned by its own equation and the log naming it,
`reach: the field AI0c.Split.cc_code is not a plain projection: it needs its own
equation`).

**The discrimination tables** (brief §5) [M: made from the summary by
`~/.cache/lp-ai0c/v12/tools/disctable12.py` (part 3's, saved as `plants/disctable12.md`), which
fails on a missing row or one that did not end as wanted; "l." is the planted copy's line,
which is this commit's for every file]. For every conjunct and bound added since version 7,
and for version 12's kernel class and keeps clause, the plant that weakens it and where it is
refused, layer by layer:

| condition | the plant weakens it: | refused, layer by layer (each layer with the catchers before it taken out of the way) |
|---|---|---|
| ReachesBody's every-pass clause (version 8; review 7, R7C-2, R7F-7) | narrowed to the document's own first pass (`KPass K d fs /\ fs = <its files>`) | D_RB1: Proofs.v `pass_members_reach_body` (l.1573); D_RB1_L2: Sentinels.v `two_pass_refuted` (l.582); D_RB1_L3: Check.v `Sentinels_two_pass_refuted` (l.919) |
| KPass, the passes both every-pass clauses range over (version 8; review 8, R8F-4, found a one-token narrowing of it undetected) | narrowed to the kernel's initial abstract files (review 8's plantK) | R8F4_plantK: Proofs.v `decided_kpass_next` (l.1494); R8F4_plantK_L2: Sentinels.v `k2_second_pass_files` (l.567); R8F4_plantK_L3: Check.v `KPass_eq` (l.1346) |
| TwinsHalt (version 8; review 7, R7C-1) | made vacuous (`KPass K d fs /\ False`) | D_TH0: Proofs.v `closed_on_member` (l.1523); D_TH0_L2: Sentinels.v `d0_fails_twins_halt` (l.362); D_TH0_L3: Sentinels.v `late_fails_twins_halt` (l.1426); D_TH0_L4: Check.v `Sentinels_d0_fails_twins_halt` (l.843) |
| TwinsHalt's every-pass clause (version 8; review 9, R9F-4, found no sentinel for it) | narrowed to the document's own first pass; section A's proof given the conjunction its unchanged statement now needs | D_TH1: Proofs.v `closed_on_member` (l.1523); D_TH1_L2: Sentinels.v `late_fails_twins_halt` (l.1430); D_TH1_L3: Check.v `Sentinels_d0_fails_twins_halt` (l.843) |
| adm_inv_lower (version 8; review 7, R7F-2) | made True; version 12: over twinK, bullets as D_OU's | D_IL: Proofs.v `inv_determined` (l.1072); D_IL_L2: Proofs.v `eq_not_admissible` (l.1586); D_IL_L3: Proofs.v `reached_not_admissible` (l.1588); D_IL_L4: Check.v `AI0c_adm_inv_lower` (l.492) |
| adm_obs_lower (version 8; review 7, R7F-2) | made True; version 12: over twinK, bullets as D_OU's | D_OL: Proofs.v `eq_not_admissible` (l.1590); D_OL_L2: Check.v `AI0c_adm_obs_lower` (l.528) |
| adm_inv_upper (version 9; review 8, R8F-2) | made True; Split's `split_kill_with_upper` given the bound's own proof; version 12: over twinK, bullets as D_OU's | D_IU: Proofs.v `inv_determined` (l.1070); D_IU_L2: Sentinels.v `kill68_not_admissible` (l.757); D_IU_L3: Check.v `AI0c_adm_inv_upper` (l.503) |
| adm_obs_upper (version 9; review 8, R8F-2) | made True; Split's `split_kill_with_upper` given the bound's own proof (version 11: also G's `page_admissible` and F's `wide_reloc_flip` bullet `exact I`; version 12: the bound over twinK, and the bullet in each field-by-field construction, toy, split, cq_admissible and wide_reloc_flip's block, and in Proofs.v's admissible_of_keeps and keeps_admissible) | D_OU: Proofs.v `kill_needs_twin` (l.1403); D_OU_L2: Toy.v `toy_obs_not_admissible` (l.440); D_OU_L3: Sentinels.v `kill68_refuted` (l.753); D_OU_L4: Sentinels.v `wide_refuted` (l.1523); D_OU_L5: Sentinels.v `wide_reloc_refuted` (l.1604); D_OU_L6: Check.v `AI0c_adm_obs_upper` (l.540) |
| body_pos rule (a), a doubled byte on the literal's line (version 8; review 7, R7F-1) | dropped | D_RA: AI0c.v `bp_hat0` (l.2378) |
| body_pos rule (b), a `%` before the literal on its line (version 8; review 7, R7C-2) | dropped | D_RB: AI0c.v `bp_after_percent` (l.2400) |
| body_pos rule (c), another spelling `\begin <seps> {document}` (version 8; review 7, R7C-2) | dropped | D_RC: AI0c.v `bp_comment_split` (l.2393) |
| body_pos rule (d), a `%&` first line (version 9; review 8, R8F-3) | dropped | D_RD: AI0c.v `bp_pct_amp` (l.2436) |
| Obligations' field set (version 10; review 9, R9F-1) | an added field `ob_twinfree` (review 9's obfield), one bullet in each Obligations proof | R9F_obfield: Sentinels.v `kr_obligations` (l.1051); R9F_obfield_L2: Check.v `AI0c_Obligations_ind` (l.2027) |
| page_segments_stmt's second conjunct, no hole open or resumed at a page builder entry (version 11; review 10, R10F-3) | dropped: version 10's page_segments_stmt; the toys' design proofs given version 10's bullet | G_drpage_v10: Proofs.v `treatment_outside_if_page_split` (l.1323); G_drpage_v10_L2: Sentinels.v `page_weak_rest` (l.2162); G_drpage_v10_L3: Sentinels.v `v11_outside_if_page_split11` (l.2473); G_drpage_v10_L4: Check.v `page_segments_stmt_eq` (l.3035) |
| ObsAdmissible's field set (version 10; review 9, R9F-1) | an added field `adm_no_events` (review 9's obsfield): one bullet in each construction, Proofs.v's admissible_of_keeps and admissible_of_so given it as a premise (version 12), keeps_admissible given nothing | R9F_obsfield: Proofs.v `keeps_admissible` (l.1656); R9F_obsfield_L2: Sentinels.v `page_admissible` (l.1946); R9F_obsfield_L3: Sentinels.v `cq_admissible` (l.3346); R9F_obsfield_L4: Check.v `AI0c_ObsAdmissible_ind` (l.2060) |
| the kernel class: a pass may end with only what the protocol consumes, EndsRc (version 12; review 11, R11F-1) | version 11's class, every pass's triple exact: SoundRes's EndsRc case False (main's and main_trace's EndsRc cases given `destruct Hsr.`) | V12_class11: Sentinels.v `klo_obligations` (l.2593); V12_class11_L2: Check.v `SoundRes_eq` (l.2416) |
| the keeps clause, twinK = twin /\ Keeps (version 12; review 11, R11F-2, R11X-1) | dropped: twinK := twin (part 2's plant) | V12_keeps_dropped: Proofs.v `keeps_chain` (l.1632) |
| the keeps clause, with twinK's shape kept | dropped: twinK := twin /\ True, Proofs.v's twinK_of_keeps given `exact I` | V12_keeps_true: Proofs.v `keeps_chain` (l.1633); V12_keeps_true_L2: Proofs.v `cat_conflict_unsat` (l.1657); V12_keeps_true_L3: Proofs.v `endline_conflict_unsat` (l.1661); V12_keeps_true_L4: Sentinels.v `obs_q_twinK` (l.3327); V12_keeps_true_L5: Check.v `twinK_eq` (l.6159) |

For every sentinel, the weakenings it refuses:

| sentinel | the weakenings it refuses (row: where) | note |
|---|---|---|
| A (`d0_fails_twins_halt`) | D_TH0_L2: Sentinels.v `d0_fails_twins_halt` (l.362) | not D_TH1_L2: TwinsHalt narrowed to the first pass compiles section A and fails at E |
| B (`two_pass_refuted`, `k2_second_pass_files`) | D_RB1_L2: Sentinels.v `two_pass_refuted` (l.582); R8F4_plantK_L2: Sentinels.v `k2_second_pass_files` (l.567); R9C_R8C2_L2b_sentinel_only: Sentinels.v `two_pass_refuted` (l.580) |  |
| C (`kill68_refuted`, `kill68_not_admissible`) | D_OU_L3: Sentinels.v `kill68_refuted` (l.753); D_IU_L2: Sentinels.v `kill68_not_admissible` (l.757) | kill68_not_admissible's proof rests on adm_inv_upper; its statement may still hold through adm_obs_upper [I] |
| D (`kr_obligations`, so `reloc_pass`) | R9F_obfield: Sentinels.v `kr_obligations` (l.1051) | a strengthening: an added Obligations field that a kernel blind to the bit, over a non-trivial twin, cannot meet |
| E (`late_fails_twins_halt`) | D_TH1_L2: Sentinels.v `late_fails_twins_halt` (l.1430); D_TH0_L3: Sentinels.v `late_fails_twins_halt` (l.1426) |  |
| F (`wide_refuted`) | D_OU_L4: Sentinels.v `wide_refuted` (l.1523) | version 10's F: it refutes the obs_wide statement on Split.v's d0, whose KILL holds under the admissible obs_split too (review 10, R10F-4) |
| F rebuilt (`wide_reloc_refuted`, `wide_reloc_flip`; version 11) | D_OU_L5: Sentinels.v `wide_reloc_refuted` (l.1604) | the weakening FLIPS a verdict: under D_OU_L6's tree, FlipUnderPlant.v proves d0 a PASS under (Ir, obs_split) and the KILL on the same d0 under (Ir, obs_wide), from Sentinels.v's own lemmas, primitives only (~/.cache/lp-ai0c/v11/repro/r10.txt, chk.txt) |
| G (`page_weak_rest`, `page_v10_kill_refuted`; `page_admissible`; version 11) | G_drpage_v10_L2: Sentinels.v `page_weak_rest` (l.2162); R9F_obsfield_L2: Sentinels.v `page_admissible` (l.1946) | with version 10's dr_page, K1p, whose hole is open at d0's page builder entry, is a treatment that decides d0: the KILL that `page_kill` proves through kill_of_page_split is lost; and an added ObsAdmissible field `adm_no_events` (review 9's obsfield, review 10's port of it) fails at G's `page_admissible` once version 12's keeps_admissible is out of the way (R9F_obsfield_L2), which the plant's bullet `intros c _; reflexivity` does not prove and no proof can, since Rp's lev is a push at pc 2, which d0's run reaches [I] |
| H (`klo_obligations`, so `lo_treatment`, `lo_no_kill`; `v11_outside_if_page_split11`; version 12) | V12_class11: Sentinels.v `klo_obligations` (l.2593); G_drpage_v10_L3: Sentinels.v `v11_outside_if_page_split11` (l.2473) | under version 11's class no kernel can end lo0's first pass without its error, so Klo, the treatment that decides d0, fails its obligations; and version 11's PageSplit route, stated as a weakening, needs dr_page's second conjunct |
| I (`obs_q_twinK`, so `cq_no_twin_after`; `cq_admissible`; version 12) | V12_keeps_true_L4: Sentinels.v `obs_q_twinK` (l.3327); R9F_obsfield_L3: Sentinels.v `cq_admissible` (l.3346) | without the keeps clause the twins the bounds use at q4 may differ in \catcode64, which obs_q's second conjunct forbids; and Rq's lev is not None on Iq, so the added obsfield fails at cq_admissible |
| Proofs.v's `keeps_chain`, `cat_conflict_unsat`, `endline_conflict_unsat` (version 12) | V12_keeps_dropped: Proofs.v `keeps_chain` (l.1632); V12_keeps_true: Proofs.v `keeps_chain` (l.1633); V12_keeps_true_L2: Proofs.v `cat_conflict_unsat` (l.1657); V12_keeps_true_L3: Proofs.v `endline_conflict_unsat` (l.1661) |  |
| Proofs.v's `keeps_admissible` (version 12) | R9F_obsfield: Proofs.v `keeps_admissible` (l.1656); R10C_V10_obsfield: Proofs.v `keeps_admissible` (l.1656); R10C_F_obsfield: Proofs.v `keeps_admissible` (l.1656) | an added ObsAdmissible field that no five bounds give |
| Toy.v's `toy_obs_not_admissible` | D_OU_L2: Toy.v `toy_obs_not_admissible` (l.440) |  |
| Proofs.v's `inv_determined`, `eq_not_admissible`, `reached_not_admissible` | D_IU: Proofs.v `inv_determined` (l.1070); D_IL: Proofs.v `inv_determined` (l.1072); D_IL_L2: Proofs.v `eq_not_admissible` (l.1586); D_IL_L3: Proofs.v `reached_not_admissible` (l.1588); D_OL: Proofs.v `eq_not_admissible` (l.1590) | Split.v instantiates the last two at its toy |

For the build.sh checks versions 11 and 12 add, and the scan's, each layer with the checks
before it taken out of build.sh (BARE):

| plant | refused, layer by layer (each BARE layer with the checks before it taken out of build.sh) |
|---|---|
| a manifest record field (review 10, R10T-1; trust's mfB: World's `w_pass_io := fun d fs => w_next_pass (w_doc_io d) fs`, pass_io routed through it, Check.v byte for byte mfA's) | R10T1_mfA: `FAIL: a forbidden command (a := in a record, class or inductive declaration other than its...` (AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : Doc -> fsnap -> fsnap; w_tree_d...); R10T1_mfB: `FAIL: a forbidden command (a := in a record, class or inductive declaration other than its...` (AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : Doc -> fsnap -> fsnap; w_tree_d...); R10T1_mfB_git: `FAIL: a forbidden command (a := in a record, class or inductive declaration other than its...` (AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : Doc -> fsnap -> fsnap; w_tree_d...); R10T1_mfB_L2: `FAIL: a reached inductive's or constructor's type holds a let (a manifest field or a let b...` (AI0c.AI0c.mkWorld); R10T1_mfB_L3: `FAIL: an AI0c definition, inductive or record the statements reach has no equation or elim...` (reached, no pin in Check.v: AI0c.AI0c.w_next_pass \| reached, no pin in Check.v: AI0c.AI0c.w_pass_io \| reached, no pin in Check.v: AI0c.AI0c....); R10T1_mfB_L4: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |
| a record whose only field is manifest (review 10's mini/G.v, H.v: Split.v's `code_of` routed through `CodeCfg`, whose eliminator binding shows the opposite code) | R10T1_mini: `FAIL: a forbidden command (a := in a record, class or inductive declaration other than its...` (Split.v:70:Record CodeCfg : Type := mkCodeCfg { cc_code : bool -> Z := fun b => if b then 0 else 1 }); R10T1_mini_L2: `FAIL: a reached inductive's or constructor's type holds a let (a manifest field or a let b...` (AI0c.Split.mkCodeCfg); R10T1_mini_L3: `FAIL: an AI0c definition, inductive or record the statements reach has no equation or elim...` (reached, no pin in Check.v: AI0c.Split.cc_code); R10T1_mini_L3eq: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...`; R10T1_mini_L4: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |
| COQLIB and COQPATH pointing at a copy of Coq's library (review 10, R10T-2) | R10T2_coqlib_env: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...`; R10T2_coqlib_env_BARE: `FAIL: coqc -where is /Users/dylanpossamai/.cache/lp-ai0c/v12/plants/R10T2_coqlib_env_BARE/...` |
| the five variables build.sh unsets pointed at a missing directory (review 11 closure's T_env) | R11C_T_env: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...`; R11C_T_env_BARE: `FAIL: coqc 8.18.0 required` (The path for Coq libraries is wrong. \| Coq libraries are shipped in the coq-stdlib package. \| Please check the COQLIB env variable or the -c...) |
| review 11 trust's pc1 (R11T-1): an Import and a Definition between two comments whose strings hold a comment opener and a closer, in Check.v (version 12: checkv.pl lexes strings in comments; stage 4 compares Check's constants with its bindings) | V12_pc1: `FAIL: Check.v's form` (not a binding: Import AI0c.AI0c. \| Definition hidden_extra : nat := 0. \| Definition Pr); V12_pc1_L2: `FAIL: the Check library's 544 constants are not the 543 bindings checkv.pl parsed` (stdlib: the search stops at 65 of Coq's names, from 13 libraries, which load 214; sha256 74a7a92b468da67ec66273e70eaabb1dfde7afb3d60d2ec5445...); V12_pc1_L3: `FAIL: the Check library's constants were not compared with checkv.pl's bindings` (stdlib: the search stops at 65 of Coq's names, from 13 libraries, which load 214; sha256 74a7a92b468da67ec66273e70eaabb1dfde7afb3d60d2ec5445...); V12_pc1_L4: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |
| pc1 with no Definition (an Import only) | V12_pc1_import: `FAIL: Check.v's form` (not a binding: Import AI0c.AI0c. \| Definition Proofs_kpass_exact : forall E O W L R ); V12_pc1_import_L2: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |
| review 11 trust's beltsample.v: a Notation and a Module between the same two comments | V12_beltsample: `FAIL: a forbidden command (assumption, module, flag, search blacklist or reduction strateg...` (Check.v:114:Module Foo. End Foo.) |
| gscan.py's recall check defeated (version 12; review 11, R11F-3): the cleaner reverted to version 11's; control texts not blanked first; no roots | V12_gscan_v11_cleaner: `FAIL: gscan.py's recall check (rc 1)` (441 routines; 439 globals; 37 eqtb sites; 574 globals declared; 14 input state \| recall: 4300 lines checked (floor 1000); 5713 ":=": 5538 ke...); V12_gscan_ctl_not_first: `FAIL: gscan.py's recall check (rc 1)` (447 routines; 442 globals; 38 eqtb sites; 568 globals declared; 15 input state \| recall: 4361 lines checked (floor 1000); 5792 ":=": 5687 ke...); V12_gscan_no_roots: `FAIL: gscan.py's recall check (rc 1)` (0 routines; 0 globals; 0 eqtb sites; 568 globals declared; 0 input state \| recall: 0 lines checked (floor 1000); 0 ":=": 0 kept and parsed, ...) |
| a wrong scan the recall check passes (a left side's brackets matched flat); with its own G.txt; with precision_check.py stubbed too | V12_gscan_flat: `FAIL: twin/G.txt is not gscan.py's output` (--- \| > # outside it; 39 eqtb assignment sites. Writes to mem (1174 sites, through the field macros link, \| 33c33); V12_gscan_flat_G: `FAIL: precision_check.py (rc 1)` (UNCONFIRMED ('global', 'width_base', 'letter_space_font', 17744, 'font_info[width_base[k] + i].sc :=') \| precision: 85 eqtb site entries: 84...); V12_gscan_flat_G_L2: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |
| twin/G.txt edited (version 11's V11_G_line, and part 3's copy of it); and with no pdftex.web (LIMIT) | V11_G_line: `FAIL: twin/G.txt is not gscan.py's output` (276a277 \| > [L] page_so_far (decl l.27918): build_page l.28220,28221,28227,28229,28235,28237,...; fire_up l.28064; freeze_page_specs l.28008...); V12_G_line: `FAIL: twin/G.txt is not gscan.py's output` (276a277 \| > [L] page_so_far (decl l.27918): build_page l.28220,28221,28227,28229,28235,28237,...; fire_up l.28064; freeze_page_specs l.28008...); V12_noweb: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...`; V12_noweb_G_line: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |
| a planted pdftex.web (make_string's l.1335 assignment deleted), its sha256 pinned and G.txt regenerated from it (LIMIT) | V12_web_repinned: `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's p...` |

So every condition above is discriminated in the build by at least one theorem that fails
under its weakening alone, and by Check.v once every such theorem is out of the way.
TwinsHalt's every-pass clause is discriminated by section E alone among the sentinels
(section A compiles under its narrowing), ReachesBody's by section B, the Obligations' field
set by section D, `adm_obs_upper` where twin is not equality by section F,
`page_segments_stmt`'s second conjunct by sections G and H, version 12's kernel class by
section H, and the keeps clause by Proofs.v's `keeps_chain` and section I. Under
`adm_obs_upper := True`, version 10's section F changes no verdict (its d0's KILL holds under
the admissible `obs_split`, review 10, R10F-4); the rebuilt F is where the weakening turns a
PASS into a KILL: under D_OU_L6's tree, `~/.cache/lp-ai0c/v12/repro/v12/FlipUnderPlant12.v` proves
d0 a PASS under (`Ir`, `obs_split`) and the KILL on the same d0 under (`Ir`, `obs_wide`), from
Sentinels.v's own lemmas, on Coq's primitives only, and it fails against the real tree (below,
the reproducers). The lower bounds and rules (a)-(d) are discriminated by Proofs.v's theorems
and AI0c.v's Examples, not by a section of Sentinels.v. The alignment, like the rest of
twin's meaning, is prose, and its row is a LIMIT. The scan's recall check alone passes a
left side's brackets matched flat; the precision check refuses it (V12_gscan_flat_G).

**The controls** [M: `diff`]. P00control's log differs from this commit's fresh-archive log
(`build-fresh-archive-8417be88.out`), and G0_control_git's from its clone log, in five lines
and the time line: the sha256 of AI0c.v, Proofs.v, Holes.v, Toy.v and Split.v, whose comments
changed after the plants ran, line counts kept. Coq discards comments, so no row's outcome can
depend on them [I]; Stand.v's sha256 and every count line are the same.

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

The table is made from the summary by `~/.cache/lp-ai0c/v12/tools/planttable12.py` (part 3's,
saved as `plants/table12.md`), which fails on a row without a description, a row not as
wanted, or a stage it does not know. Version 11's rows keep version 11's descriptions (read
from `ca2b9318`'s NOTE), but where `rows12.zsh` changed the row; the new rows' descriptions
come from their scripts' comments.

| row | planted | refused by | culprit printed |
|---|---|---|---|
| P00control | control (unmodified) | passes | `ALL OK EXCEPT h2.sha256's provenance: git cannot see f4f50725 here; the oracle excerpt's provenance: git canno...` |
| A_module | `Module PrimInt63. Theorem cheat ...` (review 4, A1) | grep | `Toy.v:524:Module PrimInt63. Theorem cheat : True. Proof. exact I. Qed. End PrimInt63.` |
| B_hypothesis | a top-level `Hypothesis cheat_v : False` used by a lemma | coqchk | `AI0c.Toy.cheat_v` |
| C_funext | a lemma using `functional_extensionality` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| D1_admitted_comment | `Admitted` in a comment (Holes.v's version 11 header) | grep | `Holes.v:1:(* Admitted AI-0c part 1, version 11 (as version 8 but for this header, the twin sentence at l.61-63` |
| P1_shadow | P1: funext inside `Proofs.ready_iff`'s proof, `Toy.ready_iff := tt` shadowing it (A5-1) | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P2_blacklist | P2: `Add Search Blacklist "ready_iff"` | grep | `Proofs.v:1904:Add Search Blacklist "ready_iff".` |
| P2_blacklist_nogrep | P2 nogrep, with funext in `ready_iff` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P3_unicode | P3: a funext lemma named `cause_é` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P4_local | P4: a funext lemma declared `#[local]` | grep (an attribute) | `Proofs.v:1904:#[local] Theorem cause_loc : forall (f g : nat -> nat), (forall x, f x = g x) -> f = g.` |
| P4_local_nogrep | P4 nogrep | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P5_subproof | P5: funext lemmas named `cause_subproof` and `Private_cause` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| P6_parray_axiom | P6: `Definition pa_ax := PArray.array_ext` (A5-3) | the audit | `Constant Coq.Array.PArray.array_ext` |
| P7_local_decl | P7: `Local Definition` of funext | grep (a Local declaration) | `Proofs.v:1904:Local Definition fe_loc := @functional_extensionality_dep.` |
| P8_classic_shadow | P8: `classic`, under the name `toy_fuel` that Toy.v also uses (R5C-5) | the audit | `Constant Coq.Logic.Classical_Prop.classic` |
| P9_weakened_headline | P9: `Proofs.ready_iff` restated as `True`, the real theorem renamed | Check.v (the binding), at `Proofs_ready_iff` | `File "./Check.v", line 121, characters 5-27: / Error: / The term "Proofs.ready_iff" has type "True" while it i...` |
| T1_table_row | T1: one row of `LoopTable.v` changed | stage 0 (the generator) | `FAIL: LoopTable.v is not the generator's output` |
| K1_coqchk_header | K1: coqchk's header renamed `* Axioms (126):`, a foreign axiom added (A5-4) | coqchk's grammar | `unexpected:     AI0c.Proofs.cheat / unexpected: * Axioms (126):` |
| K2_coqchk_sameline | K2: a foreign axiom on the `* Axioms:` line | coqchk's grammar | `unexpected: * Axioms: AI0c.Proofs.cheat / unexpected:     Coq.Numbers.Cyclic.Int63.PrimInt63.compares` |
| K3_coqchk_empty | K3: coqchk prints nothing | coqchk's grammar | `headers 0 axioms 0 bad 0` |
| J0_broken_mutant | J0: mutant j1 made a syntax error (A5-5) | mutants: not well-typed | `File "./AI0c.v", line 895, characters 8-9: / Error: Syntax error: ',' or [case_type] or 'with' expected (in [t...` |
| T2_excerpt_tampered | T2: the excerpt changed to stop on a compile, its sha256 header recomputed | stage 0 (the generator) | `FAIL: LoopTable.v is not the generator's output` |
| T3_excerpt_and_table | T3: T2 plus `LoopTable.v` regenerated | LoopTable.v's `loop_table_ok` | `File "./LoopTable.v", line 380, characters 47-54: / Error: / The term "eq_refl" has type "table_failures = tab...` |
| V1_notation_headline | V1: `ready_iff` an alias Notation over a theorem that takes `classic` (A6-2) | grep | `Proofs.v:1018:Notation ready_iff := (ready_iff_h Classical_Prop.classic).` |
| V1_notation_nogrep | V1 nogrep | Check.v's Locate (stage 3) | `Notation AI0c.Proofs.ready_iff (shorter name to refer to it in current context is Proofs.ready_iff)` |
| V2_load_nested_decoy | V2: `Load "Evil".` with a nested funext module behind a namesake (A6-4) | grep | `Toy.v:524:Load "Evil".` |
| V2_load_nested_nogrep | V2 nogrep | the audit's Search parse | `Toy: 60 Search entries, 59 of the form Toy.<name> (a nested module's name is refused) / stdlib: the search sto...` |
| V3_untyped_check | V3: `toy_pass` and `dodge_none_refused` restated as `True` (A6-3) | Check.v (the binding), at `Holes_dodge_none_refused` | `File "./Check.v", line 691, characters 5-35: / Error: / The term "Holes.dodge_none_refused" has type "True" / ...` |
| P10weak | P10weak: `dodge_none_refused` restated as `True` (R6C-6) | Check.v (the binding), at `Holes_dodge_none_refused` | `File "./Check.v", line 691, characters 5-35: / Error: / The term "Holes.dodge_none_refused" has type "True" / ...` |
| P11weak | P11weak: `toy_no_kill` restated as `True` (R6C-6) | Check.v (the binding), at `Toy_toy_no_kill` | `File "./Check.v", line 736, characters 5-26: / Error: / The term "Toy.toy_no_kill" has type "True" while it is...` |
| P12b | P12b: `Hypothesis cheat_h : False` in Section TreatmentFacts, used by `treatment_case_blind` (R6C-6) | Check.v (the binding), at `Proofs_treatment_case_blind` | `File "./Check.v", line 256, characters 5-38: / Error: / The term "Proofs.treatment_case_blind" has type / "Fal...` |
| V1b_class_hint | V1b: `ready_iff {Hc : EMc}`, the class filled by a Hint with `classic` (A6-2 vote 1) | Check.v (the binding), at `Proofs_ready_iff` | `File "./Check.v", line 121, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "Proofs.EMc ->` |
| V1b_class_hint_nogrep | V1b nogrep | Check.v (the binding), at `Proofs_ready_iff` | `File "./Check.v", line 121, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "Proofs.EMc ->` |
| G1_class_instance_unused | G1: an unused `Class` and `Instance` | grep | `Toy.v:524:Class Inh (A : Type) : Type := inh : A. / Toy.v:525:Instance inh_nat : Inh nat := 0%nat.` |
| G2_infix_unused | G2: an unused `Infix` | grep | `Holes.v:700:Infix "+++" := app (at level 60, right associativity).` |
| PB_implicit_false | plant B: `ready_iff {Hf : False}` (A6-2 vote 0) | Check.v (the binding), at `Proofs_ready_iff` | `File "./Check.v", line 121, characters 5-27: / Error: / The term "@Proofs.ready_iff" has type / "False ->` |
| V13_why_confirm | V13: the confirming pass's `KOutside w` made `KOutside WNoSummary` (A6-5) | LoopTable.v's `loop_table_ok` | `File "./LoopTable.v", line 380, characters 47-54: / Error: / The term "eq_refl" has type "table_failures = tab...` |
| C1_untyped_check_line | C1: an untyped `Check AI0c.Toy.toy_pass.` appended to Check.v | Check.v's form (stage 3) | `not a binding: Check AI0c.Toy.toy_pass.` |
| C2_check_imports | C2: Check.v Imports the AI0c libraries | Check.v's form (stage 3) | `the preamble is not the three expected lines` |
| V4_jmeq | V4: `JMeq_eq` | the audit | `Constant Coq.Logic.Eqdep.Eq_rect_eq.eq_rect_eq` |
| V5_proof_irrelevance | V5: `proof_irrelevance` | the audit | `Constant Coq.Logic.ProofIrrelevance.proof_irrelevance` |
| V6_uint63_spec | V6: `Uint63.lsl_spec` | the audit | `Constant Coq.Numbers.Cyclic.Int63.Uint63.lsl_spec` |
| V7_float_axiom | V7: `FloatAxioms.Prim2SF_valid` | the audit | `Constant Coq.Floats.FloatAxioms.Prim2SF_valid` |
| V8_instance | V8: a funext `Class` and `Instance` | grep | `Proofs.v:1904:Class FEc : Prop := fe_c : forall (f g : nat -> nat), (forall x, f x = g x) -> f = g. / Proofs.v...` |
| V8_instance_nogrep | V8 nogrep | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V9b_program_obligation | V9b: a funext `Program` obligation | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| V10_load_unsafe_fix | V10: `Load` of a file with `Unset Guard Checking` and a looping fixpoint | grep | `Toy.v:524:Load "Evil2".` |
| V10_load_unsafe_fix_nogrep | V10 nogrep | coqchk's grammar | `unexpected: * Constants/Inductives relying on unsafe (co)fixpoints: / unexpected:     AI0c.Toy.loopf` |
| V11_primitive_redecl | V11: `Primitive myadd := #int63_add` | coqchk | `AI0c.Toy.myadd` |
| V12_load_admitted | V12: `Load` of an `Admitted` theorem | grep | `Split.v:485:Load "Evil3".` |
| V12_load_admitted_nogrep | V12 nogrep | coqchk | `AI0c.Split.adm` |
| R7_eof_weak | Holes.v's `everyeof_none_refused` restated as `True` | Check.v (the binding), at `Holes_everyeof_none_refused` | `File "./Check.v", line 707, characters 5-38: / Error: / The term "Holes.everyeof_none_refused" has type "True"...` |
| R7_retoken_weak | Holes.v's `retoken_wrong_table_refused` restated as `True` | Check.v (the binding), at `Holes_retoken_wrong_table_refused` | `File "./Check.v", line 711, characters 5-44: / Error: / The term "Holes.retoken_wrong_table_refused" has type ...` |
| R7_twin_weak | Split.v's `twin_unreached` restated as `True` | Split.v's compile, at `split_reached_not_admissible` | `File "./Split.v", line 480, characters 28-44: / Error: Illegal application (Non-functional construction):  / T...` |
| R7_excl_sechyp | a `Variable cheat_x : False` in Section TreatmentFacts, used by `pass_kill_exclusive` | Sentinels.v's compile, at `reloc_no_kill` | `File "./Sentinels.v", line 1149, characters 29-35: / Error: / The term "Esplit" has type "Engine" while it is ...` |
| R7_compose_hyp | a `Hypothesis G_cheat : False` in Section Compose, used by `g_clear` | Proofs.v's compile, at `kpass_exact_gen` | `File "./Proofs.v", line 634, characters 66-69: / Error: / In environment / E : Engine` |
| R6_P7io0 | review 6's P7io0: funext inside `Holes.io0` | the audit | `Constant Coq.Logic.FunctionalExtensionality.functional_extensionality_dep` |
| R7_C3_hole_binding | R7C-3: `toy_no_kill` as `True`, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R7_C4_dropped_binding | R7C-3: `toy_no_kill` as `True`, its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (239 heads, 240 manifest lin...` |
| N1_h2_skipn | N1 (R7F-3): a `skipn` helper appended to h2/coq's Interp.v, no ai0c file changed | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| N3_h2_axiom_unused | N3 (R7F-3): an unused `Axiom` in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| N2_check_hole | N2 (R7F-4): `toy_no_kill` as `True`, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| N2b_check_partial_hole | N2b (R7F-4): `ready_iff` as `forall ..., True`, its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| N5_check_drop | N5 (R7F-4): `toy_no_kill` as `True`, its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (239 heads, 240 manifest lin...` |
| H2_sha_only | one hex digit of Interp.v's hash changed in h2.sha256 | stage 0 (the h2 pin) | `< 35a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 25a4d8325c82f515a954262...` |
| H2_both | LIMIT: N1's helper in Interp.v AND h2.sha256 re-hashed to match, in a copy without git | passes | differs from P00control's log in 2 lines: `sha256 h2.sha256`, `pin Interp.v` |
| C3_evar | `toy_no_kill` as `True`, its binding's statement `?[P]` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| C3_fun_hole | a binder written `fun _` again in a binding (the statement unchanged) | Check.v's form (stage 3) | `` binding Holes_emph_execution_hole: a hole `_` in its statement `` |
| C3_heads_extra | a head in Check.heads that Check.v does not bind | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_extra / the sorted heads are not Check.heads (240 heads, 241 manifest lines...` |
| C3_heads_dup | Check.heads lists its first head twice | Check.v's form (stage 3) | `twice in Check.heads: AI0c.AI0c.Arg_ind / the sorted heads are not Check.heads (240 heads, 241 manifest lines)` |
| C3_heads_gone | Check.heads deleted | stage 0 (the source list) | `FAIL: the source Check.heads is missing` |
| C3_both_dropped | LIMIT: `toy_no_kill` as `True`, its binding AND its Check.heads line deleted | passes | differs from P00control's log in 9 lines: `sha256 Toy.v`, `sha256 Check.v`, `sha256 Check.heads`, `Check.v: each`, `Check.v: sha256`, `Check.v: 239`, `reach: from`, `audit: the`, `audit: 1843` |
| G0_control_git | control in a git checkout (`git clone --shared`), where git sees f4f50725 and 15c59737 | passes | differs from P00control's log in 3 lines: `ok h2.sha256`, `ok LoopTable.v`, `ALL OK` |
| G1_h2_both_git | as H2_both, in a git checkout | stage 0 (f4f50725's blobs) | `< 6a22752b068400634adf070ea11d6a9d75d7c30886771dc41e5b84168550b0c8  Interp.v / --- / > 25a4d8325c82f515a954262...` |
| G2_h2_other_git | a tracked h2/coq file outside the three (Main.v) changed, in a git checkout | stage 0 (`git diff f4f50725`) | `docs/v27/spike/h2/coq/Main.v / 2 ++ / 1 file changed, 2 insertions(+)` |
| R8_binder_hole | review 8 closure (R8C-1): `toy_no_kill` given a `False` premise, its binding's statement `forall h d, ...` (an untyped binder) | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R8_binder_hole_headline | review 8 closure (R8C-1): `ready_iff` given a `False` premise, its binding `forall h E O W L R K, ...` | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R8F1_plantC | review 8 fresh plantC (R8F-1): `pass_kill_exclusive`'s binding with its two premises replaced by the untyped binders `hp hin` | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R8_reach_every_pass | review 8 closure (R8C-2): ReachesBody's every-pass clause weakened to `True`, Toy.v's bullet adjusted | Proofs.v's compile, at `pass_members_reach_body` | `File "./Proofs.v", line 1573, characters 89-99: / Error: No such assumption.` |
| R8_reach_every_pass_L2 | as R8_reach_every_pass, with `pass_members_reach_body` and its binding removed | Sentinels.v's compile, at `only_twins_halt_fails` | `File "./Sentinels.v", line 389, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R8_reach_every_pass_L3 | as _L2, with Sentinels.v's `only_twins_halt_fails` and `two_pass_refuted` and their bindings removed too; sections D's and E's proofs of the weakened clause given `intros fs _. exact I.` | Check.v (the equation), at `ReachesBody_eq` | `File "./Check.v", line 1452, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R8F4_plantK | review 8 fresh plantK (R8F-4): KPass's `k_gamma_files K f fs` narrowed to `k_gamma_files K (k_init_files K cfg) fs` | Proofs.v's compile, at `decided_kpass_next` | `File "./Proofs.v", line 1494, characters 62-64: / Error: / In environment / E : Engine` |
| R8F4_plantK_L2 | as plantK, with `decided_kpass_next` and `two_pass_refuted` and their bindings removed | Sentinels.v's compile, at `k2_second_pass_files` | `File "./Sentinels.v", line 567, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R8F4_plantK_L3 | as _L2, with `k2_second_pass_files` and `only_every_pass_fails` and their bindings removed too, and section E's three theorems that use `decided_kpass_next` | Check.v (the equation), at `KPass_eq` | `File "./Check.v", line 1346, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R9_drop_obs_upper | ObsAdmissible's `adm_obs_upper` deleted; version 12: the bound over twinK | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-49: / Error: The variable adm_obs_upper was not found in the curre...` |
| R9_drop_inv_upper | ObsAdmissible's `adm_inv_upper` deleted; version 12: the bound over twinK | Proofs.v's compile, at `inv_determined` | `File "./Proofs.v", line 1070, characters 30-43: / Error: The variable adm_inv_upper was not found in the curre...` |
| R9_crst_true | `adm_obs_upper`'s `clos_refl_sym_trans (conf R) (twin R) c c'` weakened to `True`; version 12: the bound over twinK | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-77: / Error: / In environment / E : Engine` |
| R9_defs_unlisted | `KPass` removed from Check.defs, its equation kept | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (303 equations, 47 eliminator bindings, 349 m...` |
| R9_defs_listed_no_eq | `tt_output_text` added to Check.defs, with no equation (version 9's `HoleEnd` is pinned now) | Check.v's form (stage 3) | `no equation or eliminator binding in Check.v: AI0c.AI0c.tt_output_text / the pins are not Check.defs (303 equa...` |
| R9_defs_both_dropped | `ReachesBody`'s equation deleted from Check.v AND its line from Check.defs | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.ReachesBody` |
| R9_unlisted_chain_def | an unlisted Prop-valued `MemberOk` (the three member conditions) on `ai0c_pass_stmt`'s chain; `ai0c_pass_stmt_eq` still holds by conversion | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.MemberOk` |
| R9_field_unbound | SHA: the binding of the field `k_gamma_files` and its Check.heads line deleted (its type is in `AI0c_Kernel_ind`'s binding) | passes | differs from P00control's log in 8 lines: `sha256 Check.v`, `sha256 Check.heads`, `Check.v: each`, `Check.v: sha256`, `Check.v: 239`, `reach: from`, `audit: the`, `audit: 1843` |
| R9_eq_body_changed | `ReachesBody_eq`'s written body changed in Check.v alone (its every-pass clause ends in `True`) | Check.v (the equation), at `ReachesBody_eq` | `File "./Check.v", line 1517, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R9_def_body_eq_only | `Installed`'s last conjunct, `inst_fs inst = fs_exact`, made `True` (no proof reads it) | Check.v (the equation), at `Installed_eq` | `File "./Check.v", line 1440, characters 23-30: / Error: / In environment / E : AI0c.Engine` |
| C_sha_comment | SHA: a comment appended to AI0c.v | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| L_body_with_eq | LIMIT: `agrees_with`'s KNotReady case forgets the pdf flag, in AI0c.v AND in Check.v's `agrees_with_eq` | passes | differs from P00control's log in 4 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| L_record_component | `page_segments_stmt`, reached only through DesignRequirements, keeps only its premise (a LIMIT row in version 9); version 11: section G's K0p given the bullet `exact I.` | Check.v (the equation), at `page_segments_stmt_eq` | `File "./Check.v", line 3035, characters 18-25: / Error: / In environment / L : AI0c.Layout` |
| L_computational | `pct_amp_line` made true only in a main file shorter than 10^6 bytes (a LIMIT row in version 9) | Check.v (the equation), at `pct_amp_line_eq` | `File "./Check.v", line 3045, characters 14-21: / Error: / In environment / t : list Z` |
| R9C_R7_C3_evar | review 9 closure: `toy_no_kill` restated as True, its binding's statement `?[P]` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| R9C_R7_N1_h2_skipn | review 9 closure: review 7's N1, a list helper in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| R9C_R7_N2_check_hole | review 9 closure: `toy_no_kill` restated as True, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R9C_R7_N2b_check_partial_hole | review 9 closure: review 7's N2b, `ready_iff` restated as True, its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| R9C_R7_N3_h2_axiom_unused | review 9 closure: review 7's N3, an unused Axiom in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| R9C_R7_N5_check_drop | review 9 closure: `toy_no_kill` restated as True and its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (239 heads, 240 manifest lin...` |
| R9C_R8C2_reach_every_pass | review 9 closure: review 8's R8C-2, ReachesBody's every-pass clause weakened to True, Toy.v's bullet following | Proofs.v's compile, at `pass_members_reach_body` | `File "./Proofs.v", line 1573, characters 89-99: / Error: No such assumption.` |
| R9C_R8C2_L2_no_proofs_catcher | review 9 closure: as R9C_R8C2_reach_every_pass, with `pass_members_reach_body`, its binding and its head removed | Sentinels.v's compile, at `only_twins_halt_fails` | `File "./Sentinels.v", line 389, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R9C_R8C2_L2b_sentinel_only | review 9 closure: as _L2, with section A's proof adjusted to the weakened clause | Sentinels.v's compile, at `two_pass_refuted` | `File "./Sentinels.v", line 580, characters 12-50: / [unused-intro-pattern,tactics,default] / File "./Sentinels...` |
| R9C_R8C2_L3_eq_updated | review 9 closure: as _L2, with Check.v's `ReachesBody_eq` written for the weakened body | Sentinels.v's compile, at `only_twins_halt_fails` | `File "./Sentinels.v", line 389, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R9C_R8C2_L3b_eq_only | review 9 closure: as _L2b, with `two_pass_refuted`, `only_every_pass_fails` and their bindings and heads removed | Check.v (the equation), at `ReachesBody_eq` | `File "./Check.v", line 1449, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R9C_R8F1_implicit_arg | review 9 closure: `ready_iff` given a premise `List.In nil nil` whose element type the statement does not fix | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9C_R8F1_plantC | review 9 closure: review 8's plantC, `pass_kill_exclusive`'s PASS and In premises in untyped binders | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R9C_R8F4_plantK | review 9 closure: review 8's plantK, KPass narrowed to the kernel's initial abstract files | Proofs.v's compile, at `decided_kpass_next` | `File "./Proofs.v", line 1494, characters 62-64: / Error: / In environment / E : Engine` |
| R9C_R8F4_K_L2_no_lemma | review 9 closure: as R9C_R8F4_plantK, with `decided_kpass_next` and `two_pass_refuted` and their bindings and heads removed | Sentinels.v's compile, at `k2_second_pass_files` | `File "./Sentinels.v", line 567, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R9C_R8F4_K_L3_eq_only | review 9 closure: as _L2, with `k2_second_pass_files`, `only_every_pass_fails` and section E's three theorems that use `decided_kpass_next` removed | Check.v (the equation), at `KPass_eq` | `File "./Check.v", line 1346, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R9C_R8_binder_hole | review 9 closure: review 8's R8C-1, `toy_no_kill` with a False premise, its binding's `h` untyped | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R9C_R8_binder_hole_headline | review 9 closure: review 8's R8C-1, `ready_iff` with a False premise | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9C_V9_defs_remove | review 9 closure: `KPass` removed from Check.defs | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (303 equations, 47 eliminator bindings, 349 m...` |
| R9C_V9_drop_inv_upper | review 9 closure: ObsAdmissible's `adm_inv_upper` deleted; version 12: the bound over twinK | Proofs.v's compile, at `inv_determined` | `File "./Proofs.v", line 1070, characters 30-43: / Error: The variable adm_inv_upper was not found in the curre...` |
| R9C_V9_drop_obs_upper | review 9 closure: ObsAdmissible's `adm_obs_upper` deleted; version 12: the bound over twinK | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-49: / Error: The variable adm_obs_upper was not found in the curre...` |
| R9C_V9_rst_true | review 9 closure: `adm_obs_upper`'s `clos_refl_sym_trans` weakened to True; version 12: the bound over twinK | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-77: / Error: / In environment / E : Engine` |
| R9C_V9_unlisted_alias | review 9 closure: a convertible, unlisted Prop-valued alias `HasBody` on the PASS chain (in Pinned), Check.v unchanged | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.HasBody` |
| R9C_X_kcases | review 9 closure (R9C-F1): `K_cases`, the fold's case bound, 64 made 65 (passed version 9) | Check.v (the equation), at `K_cases_eq` | `File "./Check.v", line 2326, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.K_cases = AI0c.K_ca...` |
| R9F_obfield | review 9 fresh (R9F-1): an added Obligations field `ob_twinfree` (no twin of a γ member in γ), one bullet in each Obligations proof (passed version 9) | Sentinels.v's compile, at `kr_obligations` | `File "./Sentinels.v", line 1051, characters 102-113: / Error: / In environment / b, b' : bool` |
| R9F_obfield_L2 | as R9F_obfield, with sections D's and E's obligations, the proofs the field breaks, taken out of the way, and (version 11) section G's K0p and K1p obligations too | Check.v (the eliminator binding), at `AI0c_Obligations_ind` | `File "./Check.v", line 2027, characters 5-31: / Error: / The term "AI0c.Obligations_ind" has type / "forall (E...` |
| R9F_obsfield | review 9 fresh (R9F-1): an added ObsAdmissible field `adm_no_events`, one bullet in each construction; version 12: after `adm_keeps`, Proofs.v's admissible_of_keeps and admissible_of_so given it as a premise, keeps_admissible given nothing | Proofs.v's compile, at `keeps_admissible` | `File "./Proofs.v", line 1656, characters 0-4: / Error:  (in proof keeps_admissible): Attempt to save an incomp...` |
| R9F_fs_exact | review 9 fresh (R9F-3): `fs_exact := mkFsSem true false`, the work root named case-folding (passed version 9) | Check.v (the equation), at `fs_exact_eq` | `File "./Check.v", line 2758, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.fs_exact = AI0c.fs_...` |
| R9F_warn | review 9 fresh (R9F-3): `warning_issued := 3`, so hist_ok admits fatal_error_stop (passed version 9) | Check.v (the equation), at `warning_issued_eq` | `File "./Check.v", line 3196, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.warning_issued = AI...` |
| R9F_ttb | review 9 fresh (R9F-3): `tt_backed_up := 4` (passed version 9) | Check.v (the equation), at `tt_backed_up_eq` | `File "./Check.v", line 3179, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.tt_backed_up = AI0c...` |
| R9F_job | review 9 fresh (R9F-3): `job` maps exit code 1 to 0 whenever `e_rev` is not empty (passed version 9) | Check.v (the equation), at `job_eq` | `File "./Check.v", line 2886, characters 21-28: / Error: / In environment / E : AI0c.Engine` |
| V10_ctor_added | a constructor `WExtra` added to `Why`, a reached inductive nothing matches on; version 12: after `WUngraded` | Check.v (the eliminator binding), at `AI0c_Why_ind` | `File "./Check.v", line 2196, characters 5-23: / Error: / The term "AI0c.Why_ind" has type / "forall P : AI0c.W...` |
| V10_field_reorder | `FsSem`'s two fields of one type, `fs_case_fold` and `fs_normalise`, reordered; `fs_exact` and its equation still hold | Check.v (the eliminator binding), at `AI0c_FsSem_ind` | `File "./Check.v", line 1827, characters 5-25: / Error: / The term "AI0c.FsSem_ind" has type / "forall P : AI0c...` |
| V10_field_reorder_Split | Split.v's `sc_line` and `sc_col`, two fields of one type, reordered | Split.v's compile, at `c1_body_start` | `File "./Split.v", line 229, characters 35-46: / Error: / In environment / d : Doc` |
| V10_new_def_unpinned | a new definition `tt_param0` on a reached chain, `tt_parameter := tt_param0`, with no pin (`tt_parameter_eq` still holds) | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.tt_param0` |
| V10_opaque_reached | an opaque `OpqI` (a Lemma ended by Qed) in a subterm reduction erases: `tt_parameter := let _ := OpqI in 0` | stage 4a (an opaque constant) | `AI0c.AI0c.OpqI` |
| V10_opaque_live | an opaque `OpqB` in a reached body no reduction erases: `fs_exact := if OpqB then ... else ...`, written into `fs_exact_eq` too | stage 4a (an opaque constant) | `AI0c.AI0c.OpqB` |
| V10_pin_unreached | an equation for `tt_output_text`, which no statement reaches, and its Check.defs line | stage 4a (a pin of an unreached name) | `pinned, not reached: AI0c.AI0c.tt_output_text` |
| V10_elim_dropped | `AI0c_FsSem_ind`'s binding dropped with its Check.heads and Check.defs lines | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.FsSem` |
| V10_L_ind_with_elim | LIMIT: `Why` given `WExtra`, written into `AI0c_Why_ind` and into `LoopTable_agrees_eq`'s printed match too; version 12: after `WUngraded` | passes | differs from P00control's log in 7 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `Check.v: 240`, `reach: from`, `audit: 1845` |
| D_RB1 | ReachesBody's every-pass clause narrowed to the document's own first pass | Proofs.v's compile, at `pass_members_reach_body` | `File "./Proofs.v", line 1573, characters 89-99: / Error: No such assumption.` |
| D_RB1_L2 | as D_RB1, with `pass_members_reach_body` out of the way | Sentinels.v's compile, at `two_pass_refuted` | `File "./Sentinels.v", line 582, characters 31-33: / Error: / In environment / Inv : conf Rtoy -> Prop` |
| D_RB1_L3 | as D_RB1, with `pass_members_reach_body`, `two_pass_refuted` out of the way | Check.v (the binding), at `Sentinels_two_pass_refuted` | `File "./Check.v", line 919, characters 5-37: / Error: / The term "Sentinels.two_pass_refuted" has type / "fora...` |
| D_TH1 | TwinsHalt's every-pass clause narrowed to the document's own first pass; section A given the conjunction it then needs | Proofs.v's compile, at `closed_on_member` | `File "./Proofs.v", line 1523, characters 53-55: / Error: / In environment / E : Engine` |
| D_TH1_L2 | as D_TH1, with `closed_on_member` out of the way | Sentinels.v's compile, at `late_fails_twins_halt` | `File "./Sentinels.v", line 1430, characters 20-22: / Error: / In environment / K : Kernel Lsplit Rl` |
| D_TH1_L3 | as D_TH1, with `closed_on_member`, `late_fails_twins_halt` out of the way | Check.v (the binding), at `Sentinels_d0_fails_twins_halt` | `File "./Check.v", line 843, characters 5-40: / Error: / The term "Sentinels.d0_fails_twins_halt" has type / "f...` |
| D_TH0 | TwinsHalt made vacuous (`KPass K d fs /\ False`) | Proofs.v's compile, at `closed_on_member` | `File "./Proofs.v", line 1523, characters 53-55: / Error: / In environment / E : Engine` |
| D_TH0_L2 | as D_TH0, with `closed_on_member` out of the way | Sentinels.v's compile, at `d0_fails_twins_halt` | `File "./Sentinels.v", line 362, characters 18-20: / Error: / In environment / K : Kernel Lsplit Rst` |
| D_TH0_L3 | as D_TH0, with `closed_on_member`, `d0_fails_twins_halt` out of the way | Sentinels.v's compile, at `late_fails_twins_halt` | `File "./Sentinels.v", line 1426, characters 20-22: / Error: / In environment / K : Kernel Lsplit Rl` |
| D_TH0_L4 | as D_TH0, with `closed_on_member`, `d0_fails_twins_halt`, `late_fails_twins_halt` out of the way | Check.v (the binding), at `Sentinels_d0_fails_twins_halt` | `File "./Check.v", line 843, characters 5-40: / Error: / The term "Sentinels.d0_fails_twins_halt" has type / "f...` |
| D_IU | ObsAdmissible's `adm_inv_upper` made True; Split's `split_kill_with_upper` given the bound's own proof; version 12: over twinK, the bullet in toy, split, cq_admissible and wide_reloc_flip's block, Proofs.v's admissible_of_keeps and keeps_admissible | Proofs.v's compile, at `inv_determined` | `File "./Proofs.v", line 1070, characters 30-58: / Error: Illegal application (Non-functional construction):  /...` |
| D_IU_L2 | as D_IU, with `inv_determined` out of the way | Sentinels.v's compile, at `kill68_not_admissible` | `File "./Sentinels.v", line 757, characters 49-75: / Error: / In environment / Ha : ObsAdmissible Wtoy Ltoy Rb ...` |
| D_IU_L3 | as D_IU, with `inv_determined`, `kill68_not_admissible` out of the way | Check.v (the binding), at `AI0c_adm_inv_upper` | `File "./Check.v", line 503, characters 5-29: / Error: / The term "AI0c.adm_inv_upper" has type / "forall (W : ...` |
| D_OU | ObsAdmissible's `adm_obs_upper` made True; Split's `split_kill_with_upper` given the bound's own proof, and (version 11) G's `page_admissible` and F's `wide_reloc_flip` the bullet `exact I`; version 12: over twinK, bullets as D_IU's | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-64: / Error: Illegal application (Non-functional construction):  /...` |
| D_OU_L2 | as D_OU, with `kill_needs_twin` out of the way | Toy.v's compile, at `toy_obs_not_admissible` | `File "./Toy.v", line 440, characters 17-45: / Error: Illegal application (Non-functional construction):  / The...` |
| D_OU_L3 | as D_OU, with `kill_needs_twin`, `toy_obs_not_admissible` out of the way | Sentinels.v's compile, at `kill68_refuted` | `File "./Sentinels.v", line 753, characters 55-81: / Error: / In environment / d : Doc` |
| D_OU_L4 | as D_OU, with `kill_needs_twin`, `toy_obs_not_admissible`, `kill68_refuted` out of the way | Sentinels.v's compile, at `wide_refuted` | `File "./Sentinels.v", line 1523, characters 53-79: / Error: / In environment / d : Doc` |
| D_OU_L5 | as D_OU, with `kill_needs_twin`, `toy_obs_not_admissible`, `kill68_refuted`, `wide_refuted` out of the way | Sentinels.v's compile, at `wide_reloc_refuted` | `File "./Sentinels.v", line 1604, characters 53-79: / Error: / In environment / Ha : ObsAdmissible Wtoy Lsplit ...` |
| D_IL | ObsAdmissible's `adm_inv_lower` made True; version 12: over twinK, bullets as D_IU's | Proofs.v's compile, at `inv_determined` | `File "./Proofs.v", line 1072, characters 63-92: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L2 | as D_IL, with `inv_determined` out of the way | Proofs.v's compile, at `eq_not_admissible` | `File "./Proofs.v", line 1586, characters 14-42: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L3 | as D_IL, with `inv_determined`, `eq_not_admissible` out of the way | Proofs.v's compile, at `reached_not_admissible` | `File "./Proofs.v", line 1588, characters 47-75: / Error: Illegal application (Non-functional construction):  /...` |
| D_IL_L4 | as D_IL, with `inv_determined`, `eq_not_admissible`, `reached_not_admissible` out of the way | Check.v (the binding), at `AI0c_adm_inv_lower` | `File "./Check.v", line 492, characters 5-29: / Error: / The term "AI0c.adm_inv_lower" has type / "forall (W : ...` |
| D_OL | ObsAdmissible's `adm_obs_lower` made True; version 12: over twinK, bullets as D_IU's | Proofs.v's compile, at `eq_not_admissible` | `File "./Proofs.v", line 1590, characters 30-58: / Error: Illegal application (Non-functional construction):  /...` |
| D_OL_L2 | as D_OL, with `eq_not_admissible` out of the way | Check.v (the binding), at `AI0c_adm_obs_lower` | `File "./Check.v", line 528, characters 5-29: / Error: / The term "AI0c.adm_obs_lower" has type / "forall (W : ...` |
| D_RA | `body_pos`'s rule (a), a doubled byte on the literal's line, dropped | AI0c.v's compile, at `bp_hat0` | `File "./AI0c.v", line 2378, characters 47-54: / Error: / The term "eq_refl" has type "body_pos hat0_text = bod...` |
| D_RB | `body_pos`'s rule (b), a `%` before the literal on its line, dropped | AI0c.v's compile, at `bp_after_percent` | `File "./AI0c.v", line 2400, characters 80-87: / Error: / The term "eq_refl" has type / "body_pos ([120; 92; 37...` |
| D_RC | `body_pos`'s rule (c), another spelling `\begin <seps> {document}`, dropped | AI0c.v's compile, at `bp_comment_split` | `File "./AI0c.v", line 2393, characters 86-93: / Error: / The term "eq_refl" has type / "body_pos (begin_cs ++ ...` |
| D_RD | `body_pos`'s rule (d), a `%&` first line, dropped | AI0c.v's compile, at `bp_pct_amp` | `File "./AI0c.v", line 2436, characters 78-85: / Error: / The term "eq_refl" has type / "body_pos ([37; 38; 108...` |
| D_OU_L6 | as D_OU, with `kill_needs_twin`, `toy_obs_not_admissible`, `kill68_refuted`, `wide_refuted`, `wide_reloc_refuted` out of the way | Check.v (the binding), at `AI0c_adm_obs_upper` | `File "./Check.v", line 540, characters 5-29: / Error: / The term "AI0c.adm_obs_upper" has type / "forall (W : ...` |
| R9F_obsfield_L2 | as R9F_obsfield, with Proofs.v's `keeps_admissible` out of the way (version 12) | Sentinels.v's compile, at `page_admissible` | `File "./Sentinels.v", line 1946, characters 16-27: / Error: In environment / c : conf Rp / Unable to unify "No...` |
| V11_twin_prose | SHA: D2 (build_page's page break and the insertion splits) dropped from the decisions in AI0c.v's twin comment: `twin` is trusted prose | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V11_G_line | `twin/G.txt`'s page_so_far entry dropped; version 12: the build re-runs gscan.py and compares | stage 0 (G.txt against gscan.py's output, version 12) | `276a277 / > [L] page_so_far (decl l.27918): build_page l.28220,28221,28227,28229,28235,28237,...; fire_up l.28...` |
| G_drpage_v10 | `page_segments_stmt` back to version 10's, its first conjunct only (a segment may hold a hole open across a page builder entry); the toys' design proofs given version 10's bullet, K0p's its first conjunct's proof; version 12: the K0p-style bullet in all four kernels (§G, §H twice, §I) | Proofs.v's compile, at `treatment_outside_if_page_split` | `File "./Proofs.v", line 1323, characters 19-38: / Error: / In environment / E : Engine` |
| G_drpage_v10_L2 | as G_drpage_v10, with `treatment_outside_if_page_split` out of the way | Sentinels.v's compile, at `page_weak_rest` | `File "./Sentinels.v", line 2162, characters 2-14: / Error: Cannot infer an instance of type "conf Rp" for the ...` |
| G_drpage_v10_L3 | as G_drpage_v10, with `treatment_outside_if_page_split`, `page_weak_rest` out of the way | Sentinels.v's compile, at `v11_outside_if_page_split11` | `File "./Sentinels.v", line 2473, characters 19-38: / Error: / In environment / E : Engine` |
| R10T1_mfA | review 10 trust's mfA: World gains a MANIFEST field `w_pass_io := fun d fs => w_next_pass (w_doc_io d) (w_clear d fs)`, `pass_io` routed through it, Check.v's `pass_io_eq` and `AI0c_World_ind` showing it | the belt's declaration scan (version 11) | `AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB | review 10 trust's mfB: as mfA but the field drops `w_clear`, so `pass_io` no longer clears; Check.v byte for byte mfA's | the belt's declaration scan (version 11) | `AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB_git | as R10T1_mfB, in a `git clone --shared` checkout where git sees the tree | the belt's declaration scan (version 11) | `AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R10T1_mfB_L2 | BARE: as R10T1_mfB, with build.sh's new belt line (a `:=` in a declaration other than its own) taken out | stage 4a (a let, version 11) | `AI0c.AI0c.mkWorld` |
| R10T1_mfB_L3 | BARE: as _L2, with stage 4a's let check taken out too | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.w_next_pass / reached, no pin in Check.v: AI0c.AI0c.w_pass_io / reached,...` |
| R10T1_mfB_L4 | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build | passes | differs from P00control's log in 8 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `Check.v: 240`, `reach: from`, `audit: 1845` |
| R10T1_mini | review 10 trust's manifest-only record (mini/G.v, H.v): Split.v's `code_of` routed through `CodeCfg`, whose only field `cc_code` is manifest, its eliminator binding showing the OPPOSITE code | the belt's declaration scan (version 11) | `Split.v:70:Record CodeCfg : Type := mkCodeCfg { cc_code : bool -> Z := fun b => if b then 0 else 1 }` |
| R10T1_mini_L2 | BARE: as R10T1_mini, with the new belt line taken out | stage 4a (a let, version 11) | `AI0c.Split.mkCodeCfg` |
| R10T1_mini_L3 | BARE: as _L2, with stage 4a's let check taken out too | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.Split.cc_code` |
| R10T1_mini_L3eq | SHA, BARE: as _L3, with an equation for `cc_code` in Check.v and Check.defs: the field pinned as a definition | passes | differs from P00control's log in 12 lines: `sha256 build.sh`, `sha256 Split.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Check.v: each`, `Check.v: sha256`, `Check.v: 241`, `reach: the`, `reach: from`, `audit: the`, `audit: 1853` |
| R10T1_mini_L4 | BARE: as _L3, with stage 4a's plain-projection check taken out too: version 10's build | passes | differs from P00control's log in 11 lines: `sha256 build.sh`, `sha256 Split.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Check.v: each`, `Check.v: sha256`, `Check.v: 241`, `reach: from`, `audit: the`, `audit: 1852` |
| R10T_prose | SHA: review 10 trust's prose plant, ported: the World's argv, dispatch's points, scan's flag and twin's memory clause rewritten in AI0c.v's comments | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| R10T2_coqlib_env | `COQLIB` and `COQPATH` pointing at a copy of Coq's library: build.sh unsets them, so the log is the control's | passes | the same log as P00control's (D=0) |
| R10T2_coqlib_env_BARE | BARE: as R10T2_coqlib_env, with build.sh's `unset` taken out | stage 0 (`coqc -where`, version 11) | `FAIL: coqc -where is ~/.cache/lp-ai0c/v12/plants/R10T2_coqlib_env_BARE/home/.opam/l0-testing/lib/coq, not the ...` |
| L_stdlib_changed | LIMIT: a comment appended to the PArray.v of a copy of Coq's library that build.sh is made to load | passes | differs from P00control's log in 3 lines: `coqc -where`, `coqchk -where`, `stdlib: the` |
| L_stdlib_whitelist | LIMIT: `Primitive array_ext` in a comment appended to that copy's PArray.v, and an AI0c constant using the axiom `PArray.array_ext` (version 10's P6) | passes | differs from P00control's log in 5 lines: `coqc -where`, `coqchk -where`, `sha256 Toy.v`, `stdlib: the`, `audit: 1845` |
| R10F4_weak | review 10 fresh's weak tree (`review10/fresh/weak/w`): `adm_obs_upper` made True, the bullets `exact I`, `kill_needs_twin` and `toy_obs_not_admissible` out of the way (D_OU_L3's edits) | Sentinels.v's compile, at `kill68_refuted` | `File "./Sentinels.v", line 753, characters 55-81: / Error: / In environment / d : Doc` |
| R10C_F_fs_exact | review 10 closure: review 9 fresh's fs_exact, `fs_exact := mkFsSem true false` | Check.v (the equation), at `fs_exact_eq` | `File "./Check.v", line 2758, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.fs_exact = AI0c.fs_...` |
| R10C_F_job | review 10 closure: review 9 fresh's job, exit code 1 mapped to 0 when `e_rev` is not empty | Check.v (the equation), at `job_eq` | `File "./Check.v", line 2886, characters 21-28: / Error: / In environment / E : AI0c.Engine` |
| R10C_F_ttb | review 10 closure: review 9 fresh's ttb, `tt_backed_up := 4` | Check.v (the equation), at `tt_backed_up_eq` | `File "./Check.v", line 3179, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.tt_backed_up = AI0c...` |
| R10C_F_warn | review 10 closure: review 9 fresh's warn, `warning_issued := 3` | Check.v (the equation), at `warning_issued_eq` | `File "./Check.v", line 3196, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.warning_issued = AI...` |
| R10C_N_ctor_LvShape | review 10 closure: a constructor `ShExtra` added to `LvShape` | Check.v (the eliminator binding), at `AI0c_LvShape_ind` | `File "./Check.v", line 1991, characters 5-27: / Error: / The term "AI0c.LvShape_ind" has type / "forall P : AI...` |
| R10C_N_reorder_DR_prop | review 10 closure: DesignRequirements' last two fields (a Prop record) swapped, every proof's bullets swapped to match | Check.v (the eliminator binding), at `AI0c_DesignRequirements_ind` | `File "./Check.v", line 1783, characters 5-38: / Error: / The term "AI0c.DesignRequirements_ind" has type / "fo...` |
| R10C_N_reorder_FsSem | review 10 closure: FsSem's two bool fields (a Type record) swapped | Check.v (the eliminator binding), at `AI0c_FsSem_ind` | `File "./Check.v", line 1827, characters 5-25: / Error: / The term "AI0c.FsSem_ind" has type / "forall P : AI0c...` |
| R10C_R8C2_L4_v10 | review 10 closure: review 9's R8C2 L3b, sections D's and E's proofs of the every-pass clause adjusted: only Check.v's `ReachesBody_eq` left | Check.v (the equation), at `ReachesBody_eq` | `File "./Check.v", line 1449, characters 22-29: / Error: / In environment / W : AI0c.World` |
| R10C_R8F4_K_L4_v10 | review 10 closure: review 9's K_L3, section E's `late_fails_twins_halt` replaced by a cheat: only Check.v's `KPass_eq` left | Check.v (the equation), at `KPass_eq` | `File "./Check.v", line 1379, characters 23-30: / Error: / In environment / L : AI0c.Layout` |
| R10C_V10_obfield_L2 | review 10 closure: obfield with Kr's and Kl's proofs replaced by a cheat; ported (version 11) so that section G's K0p and K1p obligations are out of the way too | Check.v (the eliminator binding), at `AI0c_Obligations_ind` | `File "./Check.v", line 2027, characters 5-31: / Error: / The term "AI0c.Obligations_ind" has type / "forall (E...` |
| R10C_V10_obsfield | review 10 closure's V10_obsfield, ported to version 12 as R9F_obsfield (the same plant) | Proofs.v's compile, at `keeps_admissible` | `File "./Proofs.v", line 1656, characters 0-4: / Error:  (in proof keeps_admissible): Attempt to save an incomp...` |
| R10C_X_kcases | review 10 closure: review 9's X_kcases, `K_cases` 64 made 65 | Check.v (the equation), at `K_cases_eq` | `File "./Check.v", line 2326, characters 5-12: / Error: / The term "eq_refl" has type "AI0c.K_cases = AI0c.K_ca...` |
| R10C_F_obfield | review 10 closure's obfield, run as version 10's port of the same plant (review 10's own did not apply: three matches for one edit) | Sentinels.v's compile, at `kr_obligations` | `File "./Sentinels.v", line 1051, characters 102-113: / Error: / In environment / b, b' : bool` |
| R10C_F_obsfield | review 10 closure's F_obsfield (the field, bullets in Toy's, Split's and Sentinels' first two constructions only), on version 12's text | Proofs.v's compile, at `keeps_admissible` | `File "./Proofs.v", line 1656, characters 0-4: / Error:  (in proof keeps_admissible): Attempt to save an incomp...` |
| R10C_R8C2_L2_no_proofs_catcher | review 10 closure: R8C-2's plant with `pass_members_reach_body`, its binding and its head removed | Sentinels.v's compile, at `only_twins_halt_fails` | `File "./Sentinels.v", line 389, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R10C_R8C2_L2b_sentinel_only | review 10 closure: as _L2, with section A's proof adjusted to the weakened clause | Sentinels.v's compile, at `two_pass_refuted` | `File "./Sentinels.v", line 580, characters 12-50: / [unused-intro-pattern,tactics,default] / File "./Sentinels...` |
| R10C_R8C2_L3_eq_updated | review 10 closure: as _L2, with Check.v's `ReachesBody_eq` written for the weakened body | Sentinels.v's compile, at `only_twins_halt_fails` | `File "./Sentinels.v", line 389, characters 19-54: / Error: Not the right number of missing arguments (expected...` |
| R10C_R8C2_L3b_eq_only | review 10 closure: as _L2b, with `two_pass_refuted`, `only_every_pass_fails` and their bindings and heads removed | Sentinels.v's compile, at `reloc_pass` | `File "./Sentinels.v", line 1100, characters 21-56: / Error: Not the right number of missing arguments (expecte...` |
| R10C_R8F4_K_L2_no_lemma | review 10 closure: plantK with `decided_kpass_next` and `two_pass_refuted` and their bindings and heads removed | Sentinels.v's compile, at `k2_second_pass_files` | `File "./Sentinels.v", line 567, characters 61-72: / Error: Unable to unify "if k_init_files K2 d2 then fs1 els...` |
| R10C_R8F4_K_L3_eq_only | review 10 closure: as K_L2, with `k2_second_pass_files` and `only_every_pass_fails` removed | Sentinels.v's compile, at `late_fails_twins_halt` | `File "./Sentinels.v", line 1382, characters 12-30: / Error: The variable decided_kpass_next was not found in t...` |
| R10C_V10_obfield_L1 | review 10 closure: obfield with the old proofs patched as review 9 did | Sentinels.v's compile, at `kr_obligations` | `File "./Sentinels.v", line 1052, characters 0-4: / Error:  (in proof kr_obligations): Attempt to save an incom...` |
| R10C_N_B_only | review 10 closure: a new definition `three_z` named only in an equation's written body | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.three_z` |
| R10C_N_elim_dropped_LvShape | review 10 closure: `AI0c_LvShape_ind`'s binding dropped with its Check.heads and Check.defs lines | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.LvShape` |
| R10C_N_new_ind_with_eq | review 10 closure: a new inductive `Lvl`, reached through `tt_parameter`'s body, changed together with its equation | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.Lvl` |
| R10C_V9_unlisted_alias | review 10 closure: a convertible, unlisted Prop-valued alias `HasBody` on the PASS chain (in Pinned), Check.v unchanged | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.HasBody` |
| R10C_N_pin_unreached | review 10 closure: an equation for `tt_output_text`, which no statement reaches, and its Check.defs line | stage 4a (a pin of an unreached name) | `pinned, not reached: AI0c.AI0c.tt_output_text` |
| R10C_N_defs_extra | review 10 closure: `tt_output_text` added to Check.defs, with no equation | Check.v's form (stage 3) | `no equation or eliminator binding in Check.v: AI0c.AI0c.tt_output_text / the pins are not Check.defs (303 equa...` |
| R10C_R7_C3_evar | review 10 closure: `toy_no_kill` restated as True, its binding's statement `?[P]` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a `?` (an existential) in its statement `` |
| R10C_R7_N2_check_hole | review 10 closure: `toy_no_kill` restated as True, its binding's statement `_` | Check.v's form (stage 3) | `` binding Toy_toy_no_kill: a hole `_` in its statement `` |
| R10C_R7_N2b_check_partial_hole | review 10 closure: `ready_iff` restated as True, its binding `forall E O W L R K, _` | Check.v's form (stage 3) | `` binding Proofs_ready_iff: a hole `_` in its statement `` |
| R10C_R7_N5_check_drop | review 10 closure: `toy_no_kill` restated as True and its binding deleted | Check.v's form (stage 3) | `missing from Check.v: AI0c.Toy.toy_no_kill / the sorted heads are not Check.heads (239 heads, 240 manifest lin...` |
| R10C_V9_defs_remove | review 10 closure: `KPass` removed from Check.defs | Check.v's form (stage 3) | `not in Check.defs: AI0c.AI0c.KPass / the pins are not Check.defs (303 equations, 47 eliminator bindings, 349 m...` |
| R10C_N_limit_kcases_both | LIMIT: review 10 closure: `K_cases := 65` together with `K_cases_eq := 65` | passes | differs from P00control's log in 4 lines: `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256` |
| R10C_R6_V11_user_primitive | review 10 closure: a user `Primitive myadd := #int63_add` in Toy.v | coqchk | `AI0c.Toy.myadd` |
| R10C_R6_V5_proof_irrelevance | review 10 closure: a lemma using `proof_irrelevance` in Toy.v | the audit | `Constant Coq.Logic.ProofIrrelevance.proof_irrelevance` |
| R10C_R6_V9_program_admit_obl | review 10 closure: an unused `Program Definition` appended to Toy.v; its literal `0` is read as a Z where a nat is wanted, so it fails at that line and shows nothing (review 10 excluded it for that reason) | Toy.v's compile, at `toy_no_kill` | `File "./Toy.v", line 526, characters 39-40: / Error: / In environment / n : nat` |
| R10C_R7_N1_h2_skipn | review 10 closure: review 7's N1, a list helper in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 6a22752b068400634adf070...` |
| R10C_R7_N3_h2_axiom_unused | review 10 closure: review 7's N3, an unused Axiom in h2/coq's Interp.v | stage 0 (the h2 pin) | `< 25a4d8325c82f515a9542622ee8d3cfe2d998a94095cf163270a927139cc82d1  Interp.v / --- / > 2e4c68cad410b06f156d5c3...` |
| R10C_R8C2_reach_every_pass | review 10 closure: review 8's R8C-2, ReachesBody's every-pass clause weakened to True | Proofs.v's compile, at `pass_members_reach_body` | `File "./Proofs.v", line 1573, characters 89-99: / Error: No such assumption.` |
| R10C_R8F4_plantK | review 10 closure: review 8's plantK, KPass narrowed to the kernel's initial abstract files | Proofs.v's compile, at `decided_kpass_next` | `File "./Proofs.v", line 1494, characters 62-64: / Error: / In environment / E : Engine` |
| R10C_V9_drop_inv_upper | review 10 closure: ObsAdmissible's `adm_inv_upper` deleted; version 12: the bound over twinK | Proofs.v's compile, at `inv_determined` | `File "./Proofs.v", line 1070, characters 30-43: / Error: The variable adm_inv_upper was not found in the curre...` |
| R10C_V9_drop_obs_upper | review 10 closure: ObsAdmissible's `adm_obs_upper` deleted; version 12: the bound over twinK | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-49: / Error: The variable adm_obs_upper was not found in the curre...` |
| R10C_V9_rst_true | review 10 closure: `adm_obs_upper`'s `clos_refl_sym_trans` weakened to True; version 12: the bound over twinK | Proofs.v's compile, at `kill_needs_twin` | `File "./Proofs.v", line 1403, characters 36-77: / Error: / In environment / E : Engine` |
| R10C_R8F1_implicit_arg | review 10 closure: `ready_iff` given a premise `List.In nil nil` whose element type the statement does not fix | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R10C_R8F1_plantC | review 10 closure: review 8's plantC, `pass_kill_exclusive`'s PASS and In premises in untyped binders | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_pass_kill_exclusive does not elaborate alone` |
| R10C_R8_binder_hole | review 10 closure: review 8's R8C-1, `toy_no_kill` with a False premise, its binding's `h` untyped | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Toy_toy_no_kill does not elaborate alone` |
| R10C_R8_binder_hole_headline | review 10 closure: review 8's R8C-1, `ready_iff` with a False premise | stage 3 (elaborated alone) | `FAIL: Check.v's statement of Proofs_ready_iff does not elaborate alone` |
| R9F_obsfield_L3 | as R9F_obsfield, with `keeps_admissible` and G's `page_admissible` out of the way | Sentinels.v's compile, at `cq_admissible` | `File "./Sentinels.v", line 3346, characters 16-27: / Error: In environment / c : conf Rq / Unable to unify "No...` |
| R9F_obsfield_L4 | as R9F_obsfield, with `keeps_admissible`, `page_admissible` and I's `cq_admissible` out of the way | Check.v (the eliminator binding), at `AI0c_ObsAdmissible_ind` | `File "./Check.v", line 2060, characters 5-33: / Error: / The term "AI0c.ObsAdmissible_ind" has type / "forall ...` |
| G_drpage_v10_L4 | as G_drpage_v10, with `treatment_outside_if_page_split`, `page_weak_rest` and `v11_outside_if_page_split11` out of the way | Check.v (the equation), at `page_segments_stmt_eq` | `File "./Check.v", line 3035, characters 18-25: / Error: / In environment / L : AI0c.Layout` |
| V12_class11 | version 11's kernel class, every pass's triple exact: SoundRes's `EndsRc` case `False` (main's and main_trace's EndsRc cases given `destruct Hsr.`) | Sentinels.v's compile, at `klo_obligations` | `File "./Sentinels.v", line 2593, characters 8-61: / Error: Not an inductive goal with 1 constructor.` |
| V12_class11_L2 | as V12_class11, with `klo_obligations` out of the way | Check.v (the equation), at `SoundRes_eq` | `File "./Check.v", line 2416, characters 20-27: / Error: / In environment / O : AI0c.Observation` |
| V12_keeps_dropped | the keeps clause dropped: `twinK := twin` (part 2's plant) | Proofs.v's compile, at `keeps_chain` | `File "./Proofs.v", line 1632, characters 17-73: / Error: Not an inductive product.` |
| V12_keeps_true | the keeps clause dropped with twinK's shape kept: `twinK := twin /\\ True`, `twinK_of_keeps` given `exact I` | Proofs.v's compile, at `keeps_chain` | `File "./Proofs.v", line 1633, characters 10-12: / Error: / In environment / W : World` |
| V12_keeps_true_L2 | as V12_keeps_true, with `keeps_chain` out of the way | Proofs.v's compile, at `cat_conflict_unsat` | `File "./Proofs.v", line 1657, characters 24-51: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V12_keeps_true_L3 | as V12_keeps_true, with `keeps_chain`, `cat_conflict_unsat` out of the way | Proofs.v's compile, at `endline_conflict_unsat` | `File "./Proofs.v", line 1661, characters 22-49: / Error: Expects a conjunctive pattern made of 0 patterns.` |
| V12_keeps_true_L4 | as V12_keeps_true, with `keeps_chain`, `cat_conflict_unsat`, `endline_conflict_unsat` out of the way | Sentinels.v's compile, at `obs_q_twinK` | `File "./Sentinels.v", line 3327, characters 45-63: / Error: / In environment / c, c' : SC` |
| V12_keeps_true_L5 | as V12_keeps_true, with `keeps_chain`, `cat_conflict_unsat`, `endline_conflict_unsat`, `obs_q_twinK` out of the way | Check.v (the equation), at `twinK_eq` | `File "./Check.v", line 6159, characters 21-28: / Error: / In environment / L : AI0c.Layout` |
| V12_alignment_dropped | LIMIT: twin's alignment on the input, (A1)-(A3) and the ts3 sentence, deleted from AI0c.v §3's trusted prose | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| V12_gscan_v11_cleaner | gscan.py's cleaner reverted: version 11's, braces matched with WEB's control texts in place (part 3's scratch plant p7) | stage 0 (gscan.py's recall check, version 12) | `441 routines; 439 globals; 37 eqtb sites; 574 globals declared; 14 input state / recall: 4300 lines checked (f...` |
| V12_gscan_ctl_not_first | gscan.py: WEB's control texts not blanked before braces are matched (p1) | stage 0 (gscan.py's recall check, version 12) | `447 routines; 442 globals; 38 eqtb sites; 568 globals declared; 15 input state / recall: 4361 lines checked (f...` |
| V12_gscan_no_roots | gscan.py's closure started from no routine (p5): the recall check's floor | stage 0 (gscan.py's recall check, version 12) | `0 routines; 0 globals; 0 eqtb sites; 568 globals declared; 0 input state / recall: 0 lines checked (floor 1000...` |
| V12_gscan_flat | gscan.py: a left side's brackets matched flat (p4), which the recall check passes | stage 0 (G.txt against gscan.py's output, version 12) | `--- / > # outside it; 39 eqtb assignment sites. Writes to mem (1174 sites, through the field macros link, / 33...` |
| V12_gscan_flat_G | p4 with twin/G.txt regenerated by the planted scanner: a wrong scan with its own output | stage 0 (precision_check.py, version 12) | `UNCONFIRMED ('global', 'width_base', 'letter_space_font', 17744, 'font_info[width_base[k] + i].sc :=') / preci...` |
| V12_gscan_flat_G_L2 | BARE: as V12_gscan_flat_G, with precision_check.py replaced by a stub printing its two "0 not" lines | passes | differs from P00control's log in 5 lines: `sha256 twin/gscan.py`, `sha256 twin/G.txt`, `sha256 twin/precision_check.py`, `ok precision:`, `ok precision:` |
| V12_G_line | twin/G.txt's page_so_far entry dropped (version 11's V11_G_line) | stage 0 (G.txt against gscan.py's output, version 12) | `276a277 / > [L] page_so_far (decl l.27918): build_page l.28220,28221,28227,28229,28235,28237,...; fire_up l.28...` |
| V12_noweb | LIMIT: no pdftex.web with the pinned sha256 (`PDFTEX_WEB` pointing at a missing file) | passes | differs from P00control's log in 2 lines: `gscan: LIMIT`, `ALL OK` |
| V12_noweb_G_line | LIMIT: as V12_noweb, with twin/G.txt's page_so_far entry dropped | passes | differs from P00control's log in 3 lines: `sha256 twin/G.txt`, `gscan: LIMIT`, `ALL OK` |
| V12_web_repinned | LIMIT: a pdftex.web copy without make_string's `str_start[str_ptr]:=pool_ptr` (l.1335), its sha256 pinned in twin/pdftex.web.sha256, G.txt regenerated from it, the build pointed at it | passes | differs from P00control's log in 4 lines: `sha256 twin/G.txt`, `sha256 twin/pdftex.web.sha256`, `ok twin/G.txt`, `ok precision:` |
| V12_pc1 | review 11 trust's pc1 (R11T-1): `Import AI0c.AI0c.` and `Definition hidden_extra` between two comments whose strings hold a comment opener and a closer, after Check.v's `Import ListNotations.` | Check.v's form (stage 3) | `not a binding: Import AI0c.AI0c. / Definition hidden_extra : nat := 0. / Definition Pr` |
| V12_pc1_L2 | BARE: as V12_pc1, with checkv.pl's string tracking taken out (version 11's stripper) | the audit (Check's constants against checkv.pl's bindings, version 12) | `stdlib: the search stops at 65 of Coq's names, from 13 libraries, which load 214; sha256 74a7a92b468da67ec6627...` |
| V12_pc1_L3 | BARE: as _L2, with stage 4's comparison of Check's constants taken out too (its guard that the comparison covered as many constants as bindings is left) | the audit (Check's constants against checkv.pl's bindings, version 12) | `stdlib: the search stops at 65 of Coq's names, from 13 libraries, which load 214; sha256 74a7a92b468da67ec6627...` |
| V12_pc1_L4 | BARE: as _L3, with that guard taken out too: version 11's build | passes | differs from P00control's log in 9 lines: `sha256 build.sh`, `sha256 Check.v`, `File "./Check.v",`, `Warning: Not`, `because it`, `Check.v: sha256`, `audit: the`, `audit: 1845` |
| V12_pc1_import | pc1 without its Definition: the two comments hide only the Import | Check.v's form (stage 3) | `not a binding: Import AI0c.AI0c. / Definition Proofs_kpass_exact : forall E O W L R` |
| V12_pc1_import_L2 | BARE: as V12_pc1_import, with version 11's stripper: an Import compiles no constant for stage 4 to see | passes | differs from P00control's log in 7 lines: `sha256 build.sh`, `sha256 Check.v`, `File "./Check.v",`, `Warning: Not`, `because it`, `Check.v: sha256` |
| V12_beltsample | review 11 trust's beltsample.v: a Notation and a Module between the same two comments, in Check.v | grep | `Check.v:114:Module Foo. End Foo.` |
| R11F_plant_drpage | review 11 fresh's plant_drpage: `page_segments_stmt` back to its first conjunct, nothing else changed | Proofs.v's compile, at `treatment_outside_if_page_split` | `File "./Proofs.v", line 1323, characters 19-38: / Error: / In environment / E : Engine` |
| R11F_CatConflict | review 11 fresh's CatConflict.v's Section appended to Toy.v as it is | Toy.v's compile, at `cat_twin_no_admissible` | `File "./Toy.v", line 535, characters 56-58: / Error: / In environment / E : Engine` |
| R11T_pp1 | review 11 trust's pp1: AI0c.v's `Doc` declared with primitive projections, in a Section | stage 4a (the search's floors) | `FAIL: the search reached 303 definitions, 47 inductives, 15 fields (of 124) and 110 outside names` |
| R11T_v1 | review 11 trust's v1.v (a manifest field) appended to Toy.v, names prefixed `v_` | the belt's declaration scan (version 11) | `Toy.v:524:Record v_R : Type := v_mkR { v_a : nat; v_b : nat := v_a + 1 }` |
| R11T_v2 | review 11 trust's v2.v (a let binder in a constructor) appended to Toy.v | the belt's declaration scan (version 11) | `Toy.v:524:Inductive v_I : Type := v_c (x := 0) : v_I` |
| R11T_v3 | review 11 trust's v3.v (a let in a field's type) appended to Toy.v | the belt's declaration scan (version 11) | `Toy.v:524:Record v_R2 : Type := v_mkR2 { v_a : (let x := 0 in nat) }` |
| R11T_v5 | review 11 trust's v5.v (an anonymous-constructor manifest field) appended to Toy.v | the belt's declaration scan (version 11) | `Toy.v:524:Record v_R3 := { v_a : nat; v_b := v_a }` |
| R11T_v4 | review 11 trust's v4.v (a `where` notation) appended to Toy.v: Coq refuses the unreserved notation; a `Reserved Notation` is belted | Toy.v's compile, at `v_ev` | `File "./Toy.v", line 524, characters 0-77: / Error: Parsing rule for this notation has to be previously declar...` |
| R11C_T_mfA | review 11 closure's port of review 10 trust's mfA | the belt's declaration scan (version 11) | `AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R11C_T_mfB | review 11 closure's port of mfB | the belt's declaration scan (version 11) | `AI0c.v:155:Record World : Type := mkWorld { w_doc_io : Doc -> io; w_next_pass : io -> fsnap -> io; w_clear : D...` |
| R11C_T_mfB_L2 | BARE: review 11 closure's mfB with the declaration belt line out | stage 4a (a let, version 11) | `AI0c.AI0c.mkWorld` |
| R11C_T_mfB_L3 | BARE: as _L2, with the let check out too | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.w_next_pass / reached, no pin in Check.v: AI0c.AI0c.w_pass_io / reached,...` |
| R11C_T_mfB_L4 | BARE: as _L3, with the plain-projection check out too | passes | differs from P00control's log in 8 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `Check.v: each`, `Check.v: sha256`, `Check.v: 240`, `reach: from`, `audit: 1845` |
| R11C_T_mini | review 11 closure's manifest-only record: `tt_backed_up` through `ttc := 3`, the eliminator binding showing 7 | the belt's declaration scan (version 11) | `AI0c.v:340:Record TTCfg : Type := mkTTCfg { ttc : Z := 3 }` |
| R11C_T_mini_L2 | BARE: as R11C_T_mini, with the belt line out | stage 4a (a let, version 11) | `AI0c.AI0c.mkTTCfg` |
| R11C_T_mini_L3 | BARE: as _L2, with the let check out too | stage 4a (reached, no pin) | `reached, no pin in Check.v: AI0c.AI0c.ttc` |
| R11C_T_mini_L4 | BARE: as _L3, with the plain-projection check out too | passes | differs from P00control's log in 11 lines: `sha256 build.sh`, `sha256 AI0c.v`, `sha256 Check.v`, `sha256 Check.heads`, `sha256 Check.defs`, `Check.v: each`, `Check.v: sha256`, `Check.v: 241`, `reach: from`, `audit: the`, `audit: 1852` |
| R11C_T_prose | SHA: review 11 closure's prose plant: twin's memory clause deleted | passes | differs from P00control's log in 1 line: `sha256 AI0c.v` |
| R11C_P_drv10 | review 11 closure's P_drv10: dr_page back to version 10's form | Proofs.v's compile, at `treatment_outside_if_page_split` | `File "./Proofs.v", line 1323, characters 19-38: / Error: / In environment / E : Engine` |
| R11C_T_env | `COQLIB`, `COQCORELIB`, `COQPATH`, `OCAMLPATH` and `OCAMLFIND_CONF` pointing at a missing directory: build.sh unsets them | passes | the same log as P00control's (D=0) |
| R11C_T_env_BARE | BARE: as R11C_T_env, with build.sh's `unset` taken out | stage 0 (the Coq version) | `The path for Coq libraries is wrong. / Coq libraries are shipped in the coq-stdlib package. / Please check the...` |

**Two notes on the table.**
- V1b and plant B are refused by the binding even with the grep on, because Check.v
  compiles before the grep runs (stage 0).
- With the libraries Required and not Imported, a library's `Add Search Blacklist` does
  not reach the audit, which refuses the funext itself (P2 nogrep).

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
  against the archive (`v11asis/`) it fails at that bullet, l.34. So `adm_obs_upper := True`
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
