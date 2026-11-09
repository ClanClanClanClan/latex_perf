# AI-0c part 1: the Coq statements, mapped and audited (version 5)

**What this is.** Part (1) of the cheap discriminator AI-0c (OPEN-129). The owner chose
"cheap tests first" (decision E16) and approved the PASS and KILL numbers on 2026-11-07
(item 3), replacing the KILL consequence with ruling R1's response.

Part (1) asks for "the Coq statements (no proofs) of `decide` with the protocol's retry loop
and per-pass start states (§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy`
arguments (§2.2), and output-routine summaries keyed by read set (§2.4, §3.3), over
`Interp.v`'s types with `step*` as a parameter" (`b3828c3b:docs/v27/spike/AI-scoping.md`,
row AI-0c of §8.2).

**Files.**

| file | what it holds |
|---|---|
| [`AI0c.v`](AI0c.v) | the statements, and the protocol tests (§11). Every statement is a `Definition` of a `Prop`. |
| [`Proofs.v`](Proofs.v) | §10's five theorems, proved from the Obligations for every Engine, Observation, World, Layout, Resumable and Kernel; the loop agreement; what a treatment cannot see; that a KILL concerns a document the model decides |
| [`Holes.v`](Holes.v) | five situations version 3 could not state, stated; `\emph` and `\textbf` in the order LaTeX runs them |
| [`Toy.v`](Toy.v) | a toy for which every Obligation, every DesignRequirement and the Treatment hold together |
| [`mutants/`](mutants/) | six wrong protocol loops, each refused |
| [`Check.v`](Check.v) | the types of the statements and theorems, for a reader |
| [`build.sh`](build.sh) | builds everything and runs the audit (§7) |

The branch is `spike/v27165-ai-0c-statements`, cut from `spike/v27165-engine-translation` at
`f4f50725`. Nothing was graded and no pdflatex was run on any corpus: grading waits for
OPEN-128's fixed clock (owner ruling of 2026-11-07, item 3). Review 4's faithfulness lens ran
the local TL2026 pdflatex on eight tiny test files of its own.

**Status.**
- **Reviews 1 and 2 found versions 1 and 2 MISLEADING.** Each built, in Coq, a kernel that
  meets every obligation and still answers READY on a job that fails: version 1 by choosing
  which jobs its theorem spoke about, version 2 by resuming a hole's continuation at a later
  pop at the same depth.
- **Review 3 found version 3 ACCURATE WITH CORRECTIONS** on all four of its lenses, and
  PROVED its composition. Its 11 confirmed findings concerned what the statements can
  express, what is trusted, and whether the tests discriminate; version 4 answered them.
- **Review 4 found version 4 ACCURATE WITH CORRECTIONS** on all three of its lenses
  (meaning, faithfulness to pdfTeX and LaTeX, proof and build audit). No finding gives a
  wrong verdict, and every earlier counterexample still fails at a named Obligation. Its
  findings: 1 HIGH, 9 MEDIUM, 1 LOW-MEDIUM and 13 LOW. The assistant re-ran each one's
  Coq evidence and read its TeX logs; no second verifier was run.
- **Version 5 answers them** (§2). Machine-checked with the spike's pinned Coq 8.18.0, by
  `./build.sh` (§7):
  - §10's five theorems hold for every instantiation that meets the Obligations
    (`Proofs.v`);
  - a treatment's selected case is sound at every configuration its observers cannot tell
    apart, and a KILL concerns a document the model decides (`Proofs.v`);
  - the relational protocol loop agrees with the functional one, and six wrong loops are
    refused: three by proof, three by tests (`mutants/`);
  - the scoping's holes can be stated, in LaTeX's measured order (`Holes.v`);
  - the Obligations, the DesignRequirements and the Treatment can hold together (`Toy.v`);
  - coqchk re-checks every library, and every one of the 610 constants Coq lists depends
    only on Coq's primitive modules.
- **Not claimed.**
  - That a kernel for pdfTeX meeting the Obligations exists.
  - That a real AI-7 `step*` can meet `ai7_agrees_stmt` and `lev_coherent_stmt`.
  - Which observer equivalence the Treatment uses: part (3) must fix it.
  - Version 5 has not been reviewed yet.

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
   - **What j counts.** It counts every push of a level holding those tokens, other macros'
     copies included, so it depends on the argument's shape. `\emph{x}`'s execution is the
     6th push (j = 5): pass_text's skip of the math branch, `\text@command`'s scan,
     `\text@command`'s two reads of its copy (`\edef`, `\check@nocorr@`'s scan),
     `\check@nocorr@`'s copy, then the execution (`Holes.v` test 1). For `\emph{ab}` it is
     the 5th.
   - **j is the kernel's choice.** The same hole can be stated for a j that names a copy,
     and two arguments with equal tokens are told apart only by j. So "the hole is the
     execution" is the kernel's admission, not something the statements guarantee.
   - **Where the push is counted from.** From the current configuration, so a continuation
     can hole a macro's second argument (test 2). The hole is tied by tokens, not by a
     scan, so a segment that resumes after the page builder can hole an argument scanned
     before it (test 3).
   - **Arguments scanned in their own segment** (`arg_scan = Some n`): `args_scanned_stmt`
     states the tokenization-time table at that scan. That is, the tokens decode to the
     kernel's, and, if read from a file, the catcodes (all 256) and `\endlinechar` are the
     ones the kernel declared.
   - **Arguments declared scanned before the segment** (`arg_scan = None`): admissible only
     if every scan in the segment that stores those tokens comes after a push of them, so
     that scan is a copy's. A kernel therefore cannot hide an argument the engine scans
     inside the segment (test 3 shows the refusal).
   - **A level's life is not its argument's execution.** The level is popped at the first
     get_next, back_input or macro_call that finds it exhausted. That can happen:
     - mid-command: a number, dimen, glue or keyword scan, an optional space,
       `\expandafter`, `\futurelet`'s second token, or a macro whose arguments lie beyond;
     - in main_loop's look-ahead, with a ligature or kern pending (pdftex.web
       l.28952-28965);
     - at back_input's cleanup, for a `\futurelet` peek;
     - in macro_call's conserve-stack-space loop, before a final macro's body is pushed
       (l.9358-9359).
     `\aftergroup` and `\afterassignment` tokens act after the pop. So an argument's last
     command may finish in the continuation.
4. **The fold resumes a hole exactly at its own pop.**
   - The kernel must report every pop at an open hole's depth (`popped_exact_stmt`), and
     only pops that happened.
   - Every segment's summary stops at such a pop (`SegEnd`).
   - AI-7's stack events must agree with the stack's height on every reachable step
     (`lev_coherent_stmt`). With heights coherent, the first pop at depth d after a push at
     depth d is that level's own. The exception is a step that hides a matched pop and
     push, which only lengthens what a hole spans.
5. **The page builder is outside every other summary.** Every segment stops at
   `build_page`'s entry, so the page builder and the `\output` tokens it pushes are summarised
   on their own, looked up by read set at the state where they fire. No page-safety
   assumption appears anywhere. A segment may start where its own end condition holds
   (test 4). In LaTeX the only push inside build_page is fire_up's `\output`, read up to its
   brace, so LaTeX's page-builder segments are `Post` or `Ends`.
6. **The verdict is what the oracle grades,** (rc, PDF written). The cause rides beside it:
   exact against the model's log, and against the real log with its own corollary.
   - **The installation is a set of labels.** It is the pdfTeX revision, char signedness,
     the tree digest and the work root's file-system semantics, which must be byte-exact.
     `Installed` only compares them.
   - **The corollaries are about the oracle on the installation the kernel names.** The
     oracle is indexed by installation. Each corollary takes only what its proof uses: the
     oracle has no other verdict on that one document (`OracleAgreesAt`), which
     `FaithfulEngine` implies.
7. **A treatment cannot see past §3.1's observers.**
   - **`same_obs`.** §3.1's observer equivalence, a parameter. It must be admissible
     (`ObsAdmissible`): it keeps the control events, the input stack and the history,
     which is what the Obligations read at a boundary. A treatment (`Treatment same_obs K`)
     is a kernel that meets the Obligations and the DesignRequirements and whose γ,
     occurrence predicate and cached keys are closed under `same_obs`.
   - **What closure buys.** The case such a kernel selects at a configuration is then
     sound at every configuration `same_obs` relates to it (`treatment_case_blind`).
   - **PASS (2) and (3)** (`ai0c_pass_stmt`) are about ONE kernel: no contradiction on the
     battery, and a verdict on each listed member.
   - **The KILL** (`ai0c_kill_stmt`) fires only where layout is the obstacle: some kernel
     with no observer restriction decides the document, and every treatment is Outside
     on it. Such a document is one the model decides (`kill_has_verdict`), so neither a
     Stuck site nor a failing world obligation can fire the KILL.

Exactness comes from the run semantics alone. Some conjuncts only decide which summaries
are **admissible** (completeness and reuse), and no theorem uses them. `AI0c.v` marks them
`[admission]`, and `Proofs.v` shows which parts it discards. These conjuncts are:
- the hole's push count and tokens;
- `hist_ok` on the way;
- `caps_within` and `caps_end`;
- `Ends`'s "before the segment's end".

Three of `ai7_agrees_stmt`'s four parts are likewise used by no theorem: the start store,
"the engine halts ⇒ R halts", and the Stuck clause. They state what AI-7 must build.

## 2. The reviews, and what changed

**Review 1** (of version 1): `~/.cache/lp-ai0c/review/` (Vac1.v reproduces H1).

| finding | what it said | now |
|---|---|---|
| H1 vacuity | the kernel's own `k_job` could be `False` | the world owns the job; the kernel parses |
| H2 unsatisfiable obligation | every macro_call scan constrained | only the declared scan of each argument (`arg_scan`) |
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
| F-1 the table not stated (HIGH) | `arg_env_honest` outside the composition | `ArgScanned` at the declared scan, in `args_scanned_stmt`; admission |
| F-2 a hole not tied to this argument | any parameter push with equal tokens counted | the push is counted and tied by its tokens; which argument it is, is the kernel's j (§1.3) |
| F-3 the page builder inside ordinary segments | only `\output` tokens were separate | segments stop at `build_page`'s entry; `page_segments_stmt` |
| F-5 `PopsOwnParam` too wide | pops of later levels at low depths | `SegEnd` stops only at the open holes' depths |
| F-6 C-95 incomplete | outputs cleared before every pass | `World.w_clear`, in `pass_io` for every pass |
| F-8 two exits | `pdftex_fail` exits directly | both are `EHalt`; the others are Stuck |
| F-10 untested branches | the 4-pass branch; a failing pass with a PDF | tested; review 4 found the 4th-pass test did not show a 4th pass runs, and added it (A3) |
| L-C1 unused obligations | three obligations used by no theorem | in `DesignRequirements`; unused conjuncts marked admission |
| L-C3 `FaithfulCause` unused | — | `static_cause_pdflatex_stmt` |
| L1, F-9 read set nominal | locations had no fixed meaning | `av_local_stmt` |

**Review 3** (of version 3): `~/.cache/lp-ai0c/review3/`, workflow `wf_bac027c6-949`, 28
agents; each HIGH and MEDIUM finding went to two verifiers.

| finding | what it said | now |
|---|---|---|
| H1 (HIGH) PASS trivial, KILL cannot fire | a kernel with no hole and an empty key, over a coarse step*, meets all 14 Obligations; an engine-simulating kernel also does | `Treatment` (§1.7); the KILL corrected by review 4 (M4-1); `Toy.v` shows the coarse step* still passes, so §5 trusts the step*'s granularity |
| F1 (HIGH), COMP-1, M1 a hole is the FIRST push | the execution of `\emph`'s `#1` could never be a hole | the push is counted (`Hole i j`); test 1 states the execution as the 6th push (review 4 corrected the count) |
| PORT-M2, F2, M1 scans counted from the continuation | a macro's second argument, or one scanned before the page builder, could never be a hole | tied by tokens, counted from the current configuration; tests 2 and 3 |
| PORT-M1, COMP-4 coherence forces atomic steps | identities change in place at constant height | heights only, on reachable configurations; test 5 |
| F3 "one level change per step" is false | a step may pop and re-push | restated (§1.4) |
| M2 the AI-0c clauses carry no weight | every theorem closes without them | exactness from the run semantics; those clauses are admission |
| M4, COMP-3, F6, PORT-L2 the trust list | what the verdict and the side claims trust | §5 |
| F4 the relational tests | wrong LoopRels passed every test | `loop_rel_agrees` proved; m1-m3 refused by proof |
| PORT-L1 no hole from the page builder's entry | NthAfter's guard at its own start | guard strictly between; test 4 |
| PORT-L3, F9 the assumption grep | some forms slipped through | coqchk and `Print Assumptions` on every constant Coq lists (§7; review 4, A1-A2) |
| COMP-2, L2 unused parts | `popped_exact`'s ← used only at open depths; two redundant checks | ← only at open depths; both checks removed |
| COMP-5 nothing is proved | the composition was proved in scratch | `Proofs.v` |
| F10 Δ constant per case | Δ should be affine in an argument's size | `Post w (d : kA -> Delta)` |
| F7, L4 the table's moment | read at the end of the scan | stated so, with three exceptions (F6); the scanner state dropped |
| L1, F5 recycled pointers | a pointer reused by a later argument | tied by tokens |
| L3 the body start | `k_body_start` is the kernel's | stated as not constrained (F9) |
| L5 `hist_ok` | required on the way, not only at boundaries | F14 corrected |
| F8 citations | five wrong lines or claims | corrected |
| M3 (refuted) | — | the LOW wording point answered in §1.2 |

**Review 4** (of version 4): `~/.cache/lp-ai0c/review4/{meaning,faith,audit}/`, three
independent lenses, reports in each `REPORT.md`. Every Coq file it cites compiles with
primitives only.

| finding | what it said | now |
|---|---|---|
| M4-1 (HIGH) the KILL fires with no restriction | `ai0c_kill_stmt` held for every `same_obs`, equality included, whenever the model has no verdict (a Stuck site) or a world obligation fails (`Kill.v`) | the KILL also needs a kernel with no observer restriction that decides d; `kill_has_verdict` |
| M4-2 a treatment can see past `same_obs` | γ, occurrences and keys were closed, but boundaries were not, so a treatment could be wrong on a class (`AtBnd.v`) | `ObsAdmissible`; `treatment_case_blind` |
| M4-3, FA-4 the installation's name semantics | `inst_fs` is only a label; the model's lookups are not byte-exact (kpathsea's caseless fallback); Boundary.v l.394 is the output-name check; CI's case-sensitivity is asserted, not measured | §1.6, F23; the oracle indexed by installation; the binding trusted (§5) |
| M4-4 the table avoidable | an argument scanned inside its segment could be declared None (`ArgNone.v`) | None admissible only where the segment's scans of those tokens follow a push; test 3's refusal |
| M4-5 too strong a premise | the corollaries use only agreement at d | `OracleAgreesAt`, `CauseAgreesAt`; `faithful_agrees_at` |
| M4-6 the admission list | two more unused parts | listed (§1) |
| M4-7, M4-8, M4-9 wording | `same_obs` sentences; "a hole is that argument's level"; two unlisted labels | reworded; §1.3, §5 |
| M4-10 PASS (2) and (3) on different kernels | — | `ai0c_pass_stmt`, one kernel |
| FA-1 `\emph`'s count | the execution is the 6th push (j = 5), not the 4th (`tex/emph.log`) | test 1 replaced by the measured trace (credited) |
| FA-2 `\textbf`'s order | pass_text pushes before build_page; `\everypar` enters the page builder twice more (`tex/textbf.log`) | test 3 replaced by the measured trace |
| FA-3 the hole-life caveat | incomplete, and its `\cite` example false | the general rule (§1.3), F7 corrected |
| FA-5 two exits | there are more process exits | "two modelled exits; the others are Stuck" |
| FA-6, FA-8, FA-9 | a citation off by one; the push step's label; a third exception to the table | corrected; §5; F6 |
| FA-7 test 4 cannot occur in LaTeX | — | marked hypothetical (§1.5) |
| A1 a module-disguised axiom passes the gate | `Module PrimInt63. Conjectures cheat …` passed `build.sh` | coqchk and `Locate` (§7) |
| A2 the extractor misses declaration forms | `Instance`, `Variant`, `Program`, `Let`, … | constants enumerated by Coq (`Search … inside`) |
| A3 three wrong loops pass every test | stopping on a PDF; no 4th pass; the first pass's cause (`JointMutants.v`) | three tests and their relational twins; j1-j3 in `mutants/` |
| A4, A5, A6 | the hole's j is a choice; trivially true conjuncts in `Holes.v`; wording | §1.3; tests use `SegEnd` and a 256-entry table; reworded |

## 3. Map: each definition to its section of AI-scoping.md

| `AI0c.v` (§) | definitions | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 ∃ fuel and fuel monotonicity |
| §1 | `Doc`, `World`, `pass_io`, `Pass`, `Verdict`, `LoopRel`, `Protocol`, `protocol_functional_stmt` | §2.3 protocol; §2.4 passes |
| §1 | `OracleOut`, `FsSem`, `Installation`, `Installed`, `FaithfulEngine`, `FaithfulCause`, `OracleAgreesAt`, `CauseAgreesAt` | §2.1 world premise; ADR-014 §4.2; ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1; §3.1; §3.5 |
| §3 | `LevelEvent`, `Resumable` (`step*`, `dispatch`, `lev`, `scan`, `pb`), `Reach`, `Until`, `NthAfter`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7 |
| §4 | `Bnd`, `BndTok`, `AtBoundary`, `PageStart`, `PageEnd`, `HoleEnd` | §2.1 boundaries; §2.4, §3.3 |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2); §2.2 (three uses; Copy) |
| §6 | `obsloc`, `obs_agree`, `Key` | §4.1 (M3) |
| §7 | `Delta`, `Res`, `Seg`, `Summary`, `K_cases`, `CutRes` | §2.2; §8 K = 64 |
| §8 | `Kernel`, `retry`, `protocol_loop`, `lookup`, `select`, `fold`/`res`, `kpass`, `decide`, `decide_doc` | §2.3; §2.4 |
| §9 | `env_holds`, `ArgScanned`, `SegEnd`, `PushOf`, `SoundRes`, `SoundEntry`, the 14 `Obligations`, the 5 `DesignRequirements` | §2.1-§2.4; §3.3; §4.1, §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt`, the three pdflatex corollaries, `ai0c_no_contradiction_stmt` | §2.3; §8.2 AI-0c PASS (2) |
| §10b | `ObsAdmissible`, `Treatment`, `ai0c_pass_stmt`, `ai0c_kill_stmt` | §8.2 AI-0c PASS (2), (3) and KILL; §3.1 observers |
| §11 | 10 functional and 9 relational tests; `loop_rel_agrees_stmt` | §2.4 witness h1; run_to_fixpoint's branches |

## 4. What the report leaves undefined, contradictory or wrong

Tags: [R] read at the cited place, [M] measured, [I] inferred.

- **F1. No `step*` and no `run s`.** **Done:** `Resumable` and `HaltsBefore`.
- **F2. `decide` loses the PDF clause.** The grade is `rc == 0 and pdf` (`_oracle.py`
  l.1500) [R]. **Done:** tests `nopages`, `fail_with_pdf`, `rc0_not_pdf`.
- **F3. `Bnd` misses every boundary after a run of characters.** The character loop exits by
  `goto reswitch` (l.28922; the module name at l.28770-28771) [R]. **Done:** dispatch points
  with a pending token.
- **F4. A "byte offset p" is not what the engine holds.** It holds (line, column);
  `input_ln` strips trailing spaces and `next_line`'s file branch appends `\endlinechar`
  (pdftex.web l.8862-8863; l.8811 is the terminal branch) [R]. **Done.**
- **F5. Catcodes alone do not fix the tokens.** **Done:** `TokEnv`, and tokens by name.
- **F6. "The table when the scanner read it" is not defined for arguments read from token
  lists** [I from R]. **Done:** the table is stated at the declared scan, when that scan
  reads from a file level (`ArgScanned`). It is read at the scan's end, which is exact for
  catcodes, since macro_call scans without expansion. Three exceptions are not stated:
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
    `\@citex@checkblank`'s scan both run inside the hole [M: review4/faith/tex/finalmacro.log].
    Continuations therefore depend on the argument's last command.
- **F8. A failed pass's aux output is taken from the wrong state** [I from R]. **Done:**
  `Ends` applies a write set to the use-site state.
- **F9. Where the body starts contradicts itself** (§2.1 against §2.4 (i)-(iii)) [R].
  **Not stated:** `k_body_start` is the kernel's own predicate, and nothing says it is
  `\begin{document}`. One possible definition: the first `Bnd` on the main file's line after
  `\begin{document}`, once `\document`'s hooks have returned, read through the Layout.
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
  meeting the Obligations is exact, an engine-simulating one included. **Done in part:**
  - both are stated over a `Treatment` (`ai0c_pass_stmt`, `ai0c_kill_stmt`);
  - the KILL also needs a kernel with no observer restriction that decides the document,
    so it fires only where layout is the obstacle.
  **Open:**
  - `same_obs` must be fixed from §3.1;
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
- **F19. A pass's end has two modelled exits:** `do_final_end` (defined at tex.ch
  l.858-865, called at l.4299) and pdfTeX's `pdftex_fail`. **Done:** both are `EHalt`. The
  process's other exits (texmfmp.c's buffer and pool overflows, a failed format dump,
  kpathsea's FATAL) are Stuck where the model reaches them [R: review 4, FA-5].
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
  no verdict, so the KILL cannot fire on it (`kill_has_verdict`).
- **F22 (review 2, F-6). The scoping's `aux#_empty` is not the oracle's pass 1.** The oracle
  clears only `<job>.{pdf,log,fls,fmt}`, so a stale `.aux` in the document's directory is
  read on pass 1 [R: `_oracle.run_pdflatex`, C-95]. **Done:** `Protocol` starts from the
  job's own files.
- **F23 (reviews 3 and 4). A work root's file-system semantics are part of the
  installation.** The model's file-system operations compare names byte for byte
  (Boundary.v l.386-395, the output-name check) [R]. Name lookup is a separate layer:
  kpathsea retries an exact miss case-insensitively (`texmf_casefold_search = 1`;
  pathsearch.c) [R: review 4, FA-4]. That fallback is engine behaviour, modelled in
  `Kpse.v` on spike/v27165-boundary. On f4f50725 `kpse_find_file` is the measured table
  `io_kpsefind`. The oracle's container work root on the Mac folds case and Unicode
  normalisation in the file system itself (`_oracle.py` l.906-921, measured). CI's Linux
  root is asserted case-sensitive there, not measured. **Done:** `Installation.inst_fs`
  must be `fs_exact`. This is a label: that an oracle's runs were made on the installation
  it is indexed by is trusted (§5). So the Mac container's oracle is not covered, unless
  someone binds it to an installation it does not have.

## 5. What is trusted, and for what

**The verdict.** §10's theorems are proved for every Engine, Observation, World, Layout,
Resumable and Kernel that meet the Obligations (`Proofs.v`). So the verdict trusts no
Layout reader and no AI-7 observation: a bad one can only make an Obligation unsatisfiable,
never a verdict wrong. It does trust three definitions:
- the translated engine `E`, its external `e_ext` included;
- the `Observation` (what a pass's PDF, first error and files are);
- the `World` (the job's io, argv and environment; what is cleared before each pass;
  `w_next_pass`).

Only the separate per-document premises (`OracleAgreesAt`, `CauseAgreesAt`, implied by
`FaithfulEngine`, `FaithfulCause`) connect those definitions to the oracle. Their
installation labels are trusted as names:
- `e_rev` and `w_tree_digest`, which `Installed` compares;
- `inst_fs`, which nothing reads.

The corollaries are also trusted to be applied to the oracle whose runs were made on the
installation it is indexed by. `w_clear`'s file set and the argv appear only in comments
(`_oracle.py` l.1585). A wrong one makes `OracleAgreesAt` false, which only AI-0c part (2)'s
differential can detect.

**What the side claims mean.** These claims are: a hole is the argument's level (by the
kernel's j); the table is the scanner's; the page builder is its own segment; AI-0c's PASS
and KILL discriminate. Their meaning trusts:
- AI-7's `dispatch`, `scan`, `pb` and `lev`'s level labels, defined against the program
  text. A push's label comes from begin_token_list's arguments, since at statement
  granularity cur_input still holds the old top (pdftex.web l.8206, l.8223).
- the Layout's readers;
- above all, R's `step` and `store` between a job's start and its outcome.
  `ai7_agrees_stmt` pins only the start state and the outcome. A step* with no
  intermediate states meets it for every engine, and under it every configuration looks
  alike (`Toy.v`). So the meaning of these claims rests on AI-7's step* being pdfTeX's
  program, statement by statement.

AI-7's criteria should therefore say, as a definition the size of `Interp.v`: R's stores
are a subsequence of an instrumented exec's trace, at labelled program points, with every
`push_input`/`pop_input` its own event. With those labels, `dispatch`, `scan`, `pb` and
`lev` could be defined rather than trusted. Review 4's faithfulness lens checked that a
statement-level step* can meet `lev_coherent_stmt`:
- `input_ptr` changes only by one, in push_input and pop_input;
- every cleanup loop pops one level per iteration;
- only call statements both pop and push [R].

**Checked.** `lev`'s depths against the stack's height (`lev_coherent_stmt`), the kernel's
pops against `lev` (`popped_exact_stmt`), and everything §10 needs.

## 6. What remains open in these statements

- **The observer equivalence.** `same_obs` must come from §3.1's observers. It must be
  admissible and must forget node-list contents beyond them; equality makes a treatment
  just a kernel meeting the Obligations. `Toy.v` shows that with a coarse step* even the
  coarsest admissible `same_obs` admits a kernel with an empty read set.
- **No Δ before a hole** (F10).
- **The body start** (F9) is the kernel's.
- **The table's three exceptions** (F6), and the table of an argument scanned before its
  segment, are not stated.
- **Satisfiability for pdfTeX.** Nothing here shows that a real AI-7 step* and a real
  kernel meet the Obligations. `Toy.v` shows only that the Obligations are not
  contradictory, and `Holes.v` that the scoping's holes can be stated. The KILL needs such
  a kernel to exist for the document.

## 7. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

The full output is in `~/.cache/lp-ai0c/build-output-v5.txt` on the machine that built it
(Coq 8.18.0, opam switch `l0-testing`). Summary [M]:

```
ok ../../h2/coq/Syntax.v, Values.v, Interp.v  (one warning: abstract-large-number, Interp.v:698)
ok AI0c.v  Proofs.v  Holes.v  Toy.v  Check.v
grep: 8 files, no assumption or checker-weakening command
coqchk: libraries re-checked; 126 axioms in their closure, all in Coq's standard library
audit: 610 constants, 610 blocks, 296 closed; 27 assumptions used, all in PrimInt63, PrimFloat, PArray
ok m1: AI0c.v's relational tests refuse it
ok m1, m2, m3: Refute<M>.v proves loop_rel_agrees_stmt false under it
ok j1, j2, j3: AI0c.v's tests refuse it (rc0_not_pdf, fourth_pass_runs, confirming_cause)
ok: each Refute<M>.v fails against the real AI0c.v
ALL OK
```

What `build.sh` checks:
1. **The Coq version** is 8.18.0.
2. **A grep belt.** No `Admitted`, `admit`, `Admit`, `Axiom`, `Parameter`, `Conjecture`(s),
   `Module`, `Unset` or `bypass_check` in any file, comments included, and no `Hypothesis`
   or `Context` in `AI0c.v`. grep's exit status is checked, so a grep that cannot run
   fails.
3. **coqchk**, Coq's independent kernel checker, re-checks every library. It must list no
   axiom outside Coq's standard library, fully qualified, so no module name can disguise
   one. It must report nothing relying on type-in-type, unsafe fixpoints or assumed
   positivity.
4. **Print Assumptions** on every constant Coq lists in the four modules (`Search … inside`,
   so no declaration form escapes). Every assumption used must resolve, by `Locate`, to
   PrimInt63, PrimFloat or PArray.
5. **The mutation check.** It runs `mutants/mutants.sh`: three wrong LoopRels proved wrong,
   three wrong `retry`s refused by `AI0c.v`'s own tests.

The gates were tested on planted violations [M]. Each was planted in a fresh scratch copy of
this directory (`~/.cache/lp-ai0c/v5plants-1/`, one `.out` per case), and each was refused
at the stage meant to catch it:

| planted | refused by |
|---|---|
| review 4's `Module PrimInt63. Conjectures cheat …`, proving `kpass_exact` (A) | the grep; with the grep disabled, coqchk (`AI0c.Proofs.PrimInt63.cheat`) |
| review 4's top-level `Hypothesis` and 12 hidden declaration forms in `Toy.v` (B) | the grep; with the grep disabled, coqchk (`AI0c.Toy.cheat_v`) |
| a lemma using `functional_extensionality`, an axiom of Coq's own library (C) | Locate (`Coq.Logic.FunctionalExtensionality.functional_extensionality_dep`) |
| `Admitted` in a comment; a top-level `Variable` used by a lemma; a section `Hypothesis` in `AI0c.v` (D1-D3) | the grep; coqchk; the grep |

The unmodified copy passed (ALL OK).
