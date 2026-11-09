# AI-0c part 1: the Coq statements, mapped and audited (version 4)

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
| [`Proofs.v`](Proofs.v) | §10's five theorems, proved from the Obligations for every Engine, Observation, World, Layout, Resumable and Kernel; the loop agreement; each toy's unique verdict |
| [`Holes.v`](Holes.v) | five situations version 3 could not state, stated (§2, review 3) |
| [`Toy.v`](Toy.v) | a toy for which every Obligation, every DesignRequirement and the Treatment hold together |
| [`mutants/`](mutants/) | three wrong versions of the protocol loop, each proved wrong |
| [`Check.v`](Check.v) | the types of the statements and theorems, for a reader |
| [`build.sh`](build.sh) | builds everything and runs the audit (§7) |

The branch is `spike/v27165-ai-0c-statements`, cut from `spike/v27165-engine-translation` at
`f4f50725`. Nothing was graded and no pdflatex was run: grading waits for OPEN-128's fixed
clock (owner ruling of 2026-11-07, item 3).

**Status.**
- **Reviews 1 and 2 found versions 1 and 2 MISLEADING.** Each built, in Coq, a kernel that
  meets every obligation and still answers READY on a job that fails: version 1 by choosing
  which jobs its theorem spoke about, version 2 by resuming a hole's continuation at a later
  pop at the same depth.
- **Review 3 found version 3 ACCURATE WITH CORRECTIONS** on all four of its lenses (porting
  the earlier counterexamples, vacuity, composition, faithfulness). Every earlier
  counterexample fails against version 3, and the composition lens PROVED version 3's
  theorems. Its 11 confirmed findings (2 HIGH, 9 MEDIUM) concern what the statements can
  express, what is trusted, and whether the tests discriminate. None of them gives a wrong
  verdict.
- **Version 4 answers them** (§2). Machine-checked with the spike's pinned Coq 8.18.0, by
  `./build.sh` (§7):
  - §10's five theorems hold for every instantiation that meets the Obligations
    (`Proofs.v`);
  - the relational protocol loop agrees with the functional one for every deterministic
    pass, and three wrong loops are each proved wrong (`mutants/`);
  - the scoping's own holes can be stated (`Holes.v`);
  - the Obligations, the DesignRequirements and the Treatment can hold together (`Toy.v`);
  - every one of the 290 declared constants depends only on Coq's primitive modules.
- **Not claimed.**
  - That a kernel for pdfTeX meeting the Obligations exists.
  - That a real AI-7 `step*` can meet `ai7_agrees_stmt` and `lev_coherent_stmt`.
  - Which observer equivalence the Treatment uses: part (3) must fix it.
  - Version 4 has not been reviewed yet.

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
   The push is counted, so a kernel can name `\emph`'s execution (the 4th push of `#1`'s
   tokens; `Holes.v` test 1). It is counted from the current configuration, so a
   continuation can hole a macro's second argument (test 2). It is tied to the argument by
   its tokens, not by a scan, so a segment that resumes after the page builder can hole an
   argument scanned before it (test 3).
   - Where an argument is scanned inside its own segment (`arg_scan = Some n`),
     `args_scanned_stmt` states the tokenization-time table at that scan: the tokens decode
     to the kernel's, and, if read from a file, the catcodes and `\endlinechar` are the ones
     the kernel declared.
   - A level's life is not exactly its argument's execution. Two cases:
     - macro_call's conserve-stack-space loop pops an exhausted argument level before a
       final macro's body is pushed (pdftex.web l.9357-9358);
     - back_input pops a one-token argument at a `\futurelet` look-ahead.
     So an argument's last command may run in the continuation.
4. **The fold resumes a hole exactly at its own pop.**
   - The kernel must report every pop at an open hole's depth (`popped_exact_stmt`), and
     only pops that happened.
   - Every segment's summary stops at such a pop (`SegEnd`).
   - AI-7's stack events must agree with the stack's height on every reachable step
     (`lev_coherent_stmt`). With heights coherent, the first pop at depth d after a push at
     depth d is that level's own.
5. **The page builder is outside every other summary.** Every segment stops at
   `build_page`'s entry, so the page builder and the `\output` tokens it pushes are summarised
   on their own, looked up by read set at the state where they fire. No page-safety
   assumption appears anywhere. A segment may start where its own end condition holds
   (test 4).
6. **The verdict is what the oracle grades,** (rc, PDF written). The cause rides beside it:
   exact against the model's log, and against the real log under the separate premise
   `FaithfulCause`, with its own corollary. The installation a verdict names includes the
   work root's name semantics, which must be the model's (byte-exact).
7. **A treatment cannot see past §3.1's observers.** `Treatment same_obs K` is the
   Obligations and the DesignRequirements, plus three closure conditions under `same_obs`:
   γ, the occurrence predicate and every cached key are each closed under it. AI-0c's
   PASS (3) is `ai0c_treats_stmt` and its KILL is `ai0c_kill_stmt`; both quantify over
   treatments. This is the KILL's own phrase, "without concrete layout", made a condition.
   `same_obs` is a parameter: §6 says what part (3) must fix.

Exactness comes from the run semantics alone. Some conjuncts of the Obligations only decide
which summaries are **admissible** (completeness and reuse) and no theorem uses them;
`AI0c.v` marks them `[admission]`, and `Proofs.v` shows which parts it discards. These
conjuncts are:
- the hole's push count and tokens;
- `hist_ok` on the way;
- `caps_within` and `caps_end`.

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
| F-2 a hole not tied to this argument | any parameter push with equal tokens counted | the push is counted, and tied by its tokens (review 3 showed the pointer tie did not separate `\emph`'s pushes) |
| F-3 the page builder inside ordinary segments | only `\output` tokens were separate | segments stop at `build_page`'s entry; `page_segments_stmt` |
| F-5 `PopsOwnParam` too wide | pops of later levels at low depths | `SegEnd` stops only at the open holes' depths |
| F-6 C-95 incomplete | outputs cleared before every pass | `World.w_clear`, in `pass_io` for every pass |
| F-8 two exits | `pdftex_fail` exits directly | both are `EHalt` |
| F-10 untested branches | the 4-pass branch; a failing pass with a PDF | tested both ways, and the loop agreement is proved (review 3, F4) |
| L-C1 unused obligations | three obligations used by no theorem | in `DesignRequirements`; unused conjuncts marked admission |
| L-C3 `FaithfulCause` unused | — | `static_cause_pdflatex_stmt` |
| L1, F-9 read set nominal | locations had no fixed meaning | `av_local_stmt` |

**Review 3** (of version 3): `~/.cache/lp-ai0c/review3/`, workflow `wf_bac027c6-949`, 28
agents; each HIGH and MEDIUM finding went to two verifiers. All its files compile with
primitives only.

| finding | what it said | now |
|---|---|---|
| H1 (HIGH) PASS trivial, KILL cannot fire | a kernel with no hole and an empty key, over a step* with no intermediate states, meets all 14 Obligations with a verdict (`NonVac.v`); an engine-simulating kernel (γ = equality) also does | `Treatment` and `ai0c_treats_stmt` / `ai0c_kill_stmt` (§1.7); `Toy.v` shows the coarse step* still passes, so §5 trusts the step*'s granularity; F16 restated |
| F1 (HIGH), COMP-1, M1 a hole is the FIRST push | `\emph`'s `#1` is pushed when pass_text skips the math branch, when `\text@command` scans it, and only then executed: the execution could never be a hole (`Hole2.v`) | the push is counted (`Hole i j`); `Holes.v` test 1 states the execution as the 4th push |
| PORT-M2, F2, M1 scans counted from the continuation | a continuation's hole counts scans from the previous hole's pop, so a macro's second argument, or one scanned before the page builder, can never be a hole (`ScanAnchor.v`, `SecondHole.v`, `HoleSplit.v`) | the hole is tied by tokens, counted from the current configuration; tests 2 and 3 |
| PORT-M1, COMP-4 coherence forces atomic steps | identities change in place at constant height in begin_token_list, begin_file_reading then start_input, back_input's callers, and show_context's walk, so a statement-level step* fails the obligation for every document (`Coherence.v`) | heights only, on reachable configurations; test 5 |
| F3 "one level change per step" is false | a step may pop and re-push a level with the same type and start (`Merge.v`) | restated: a step may hide a matched pop and push, which only lengthens a hole |
| M2 the AI-0c clauses carry no weight | every theorem still closes with the table, BndTok, the page stop and the read set deleted (`abl/`); one verifier refuted it as wording | exactness from the run semantics alone; these clauses are admission, marked (§1) |
| M4, COMP-3, F6, PORT-L2 the trust list | the verdict trusts no Layout or AI-7 observation, but does trust World, Observation and `e_ext`; the side claims trust R's step and store between start and outcome | §5 rewritten |
| F4 the relational tests | two wrong LoopRels passed all 11 tests; a third passed the proposed exclusions too | `loop_rel_agrees` proved in general; `oscillating_rel`, `fail_with_pdf_rel`; `mutants/` refuses all three |
| PORT-L1 no hole from the page builder's entry | NthAfter required its guard at its own start | the guard holds strictly between; test 4 |
| PORT-L3, F9 the assumption grep | top-level `Variable`, `Context`, `Admit Obligations` slipped through; `Print Assumptions` unchecked | `build.sh` audits every constant (§7) and was tested on planted violations |
| COMP-2, L2 unused parts | `popped_exact`'s ← used only at open depths; a0's `k_open = []` and the fold's resume check redundant | ← only at open depths; both checks removed |
| COMP-5 nothing is proved | the composition was proved in scratch | `Proofs.v` |
| F10 Δ constant per case | §2.2 wants Δ affine in an argument's size | `Post w (d : kA -> Delta)` |
| F7, L4 the table's moment | read at the end of the scan | stated so, with its two exceptions; the scanner state dropped (the one that matters is at the scan's start, which no event marks) |
| L1, F5 recycled pointers | a pointer reused by a later argument | the hole is tied by tokens; an empty argument's tokens are `[]` |
| L3 the body start | `k_body_start` is the kernel's | stated as not constrained; F9 restated |
| L5 `hist_ok` | required at every configuration on the way, not only at boundaries | F14 corrected |
| F8 citations | five wrong lines or claims | corrected (§4) |
| M3 (refuted) keyed by read set does not bind | — | both verifiers refuted it; the LOW wording point is answered in §1.2 |

## 3. Map: each definition to its section of AI-scoping.md

| `AI0c.v` (§) | definitions | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 ∃ fuel and fuel monotonicity |
| §1 | `Doc`, `World`, `pass_io`, `Pass`, `Verdict`, `LoopRel`, `Protocol`, `protocol_functional_stmt` | §2.3 protocol; §2.4 passes |
| §1 | `OracleOut`, `FsSem`, `Installation`, `Installed`, `FaithfulEngine`, `FaithfulCause` | §2.1 world premise; ADR-014 §4.2; ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1; §3.1; §3.5 |
| §3 | `LevelEvent`, `Resumable` (`step*`, `dispatch`, `lev`, `scan`, `pb`), `Reach`, `Until`, `NthAfter`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7 |
| §4 | `Bnd`, `BndTok`, `AtBoundary`, `PageStart`, `PageEnd`, `HoleEnd` | §2.1 boundaries; §2.4, §3.3 |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2); §2.2 (three uses; Copy) |
| §6 | `obsloc`, `obs_agree`, `Key` | §4.1 (M3) |
| §7 | `Delta`, `Res`, `Seg`, `Summary`, `K_cases`, `CutRes` | §2.2; §8 K = 64 |
| §8 | `Kernel`, `retry`, `protocol_loop`, `lookup`, `select`, `fold`/`res`, `kpass`, `decide`, `decide_doc` | §2.3; §2.4 |
| §9 | `env_holds`, `ArgScanned`, `SegEnd`, `PushOf`, `SoundRes`, `SoundEntry`, the 14 `Obligations`, the 5 `DesignRequirements` | §2.1-§2.4; §3.3; §4.1, §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt`, the three pdflatex corollaries, `ai0c_no_contradiction_stmt` | §2.3; §8.2 AI-0c PASS (2) |
| §10b | `Treatment`, `ai0c_treats_stmt`, `ai0c_kill_stmt` | §8.2 AI-0c PASS (3) and KILL; §3.1 observers |
| §11 | 7 functional and 6 relational tests; `loop_rel_agrees_stmt` | §2.4 witness h1; run_to_fixpoint's branches |

## 4. What the report leaves undefined, contradictory or wrong

Tags: [R] read at the cited place, [M] measured, [I] inferred.

- **F1. No `step*` and no `run s`.** **Done:** `Resumable` and `HaltsBefore`.
- **F2. `decide` loses the PDF clause.** The grade is `rc == 0 and pdf` (`_oracle.py`
  l.1500) [R]. **Done:** tests `nopages` and `fail_with_pdf`.
- **F3. `Bnd` misses every boundary after a run of characters.** The character loop exits by
  `goto reswitch` (l.28922; the module name at l.28770-28771) [R]. **Done:** dispatch points
  with a pending token.
- **F4. A "byte offset p" is not what the engine holds.** It holds (line, column);
  `input_ln` strips trailing spaces and `next_line`'s file branch appends `\endlinechar`
  (pdftex.web l.8862-8863; l.8811 is the terminal branch) [R]. **Done.**
- **F5. Catcodes alone do not fix the tokens.** **Done:** `TokEnv`, and tokens by name.
- **F6. "The table when the scanner read it" is not defined for arguments read from token
  lists** [I from R]. **Done:** the table is stated at the declared scan, only when that
  scan reads from a file level (`ArgScanned`). It is read at the scan's end. That is exact
  for catcodes, since macro_call scans without expansion. It is not exact for a look-ahead
  tokenized before the scan, nor for a line loaded before an `\endlinechar` assignment.
- **F7. A hole's start and end are undefined** [R].
  - **Done:** a hole runs from the counted push of its argument's tokens to the first pop
    at its depth.
  - **Consequence:** the pop can come before the argument's last command has run.
    macro_call's conserve-stack-space loop pops the exhausted argument level before it
    pushes a final macro's body (pdftex.web l.9357-9358), so the whole expansion of
    `\emph{see \cite{x}}`'s `\cite` belongs to the continuation. back_input pops a
    one-token argument at a `\futurelet` look-ahead. Continuations therefore depend on
    the argument's last command.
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
  meeting the Obligations is exact, an engine-simulating one included, so a "sound
  treatment" always exists. **Done in part:** both are stated over a `Treatment`
  (`ai0c_treats_stmt`, `ai0c_kill_stmt`). **Open:**
  - `same_obs` must be fixed from §3.1;
  - AI-7's step* must be fine-grained (`Toy.v`);
  - a kernel keyed on one document's text must be excluded by protocol, by freezing the
    kernel before the sealed witnesses are drawn.
- **F17. `Copy(Arg i, C_i)` is wrong for `\label`.** `\protected@write` holds the
  `\edef`-expansion of the argument, keeping protected and unexpandable tokens (`\thepage`
  stays a token) [R: latex.ltx]. **Done:** `CArgCopy` is valid only where guards make the
  expansion equal the tokens.
- **F18. "Same job on every pass except the files" is false on f4f50725** [R]. **Done:**
  `World.w_next_pass`.
- **F19. A pass's end has two exits:** `do_final_end` (defined at tex.ch l.858-865, called
  at l.4299) and pdfTeX's `pdftex_fail`. **Done:** both are `EHalt`.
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
  Which ones ordinary papers reach is unmeasured.
- **F22 (review 2, F-6). The scoping's `aux#_empty` is not the oracle's pass 1.** The oracle
  clears only `<job>.{pdf,log,fls,fmt}`, so a stale `.aux` in the document's directory is
  read on pass 1 [R: `_oracle.run_pdflatex`, C-95]. **Done:** `Protocol` starts from the
  job's own files.
- **F23 (review 3, F6). The work root's name semantics are part of the installation.** The
  oracle's container work root on the Mac is case- and Unicode-normalisation-insensitive.
  CI's Linux work root is not (`_oracle.py` l.905-924, measured there) [R]. The model
  compares names byte for byte (`Boundary.v` l.394) [R]. **Done:** `Installation.inst_fs`,
  which `Installed` requires to be `fs_exact`. So a verdict covers neither the Mac
  container nor any other case-folding work root.

## 5. What is trusted, and for what

**The verdict.** §10's theorems are proved for every Engine, Observation, World, Layout,
Resumable and Kernel that meet the Obligations (`Proofs.v`). So the verdict trusts no
Layout reader and no AI-7 observation: a bad one can only make an Obligation unsatisfiable,
never a verdict wrong. It does trust three definitions, which only the separate premise
`FaithfulEngine` (and `FaithfulCause`, for the cause) connects to the oracle:
- the translated engine `E`, its external `e_ext` included;
- the `Observation` (what a pass's PDF, first error and files are);
- the `World` (the job's io, argv and environment; what is cleared before each pass;
  `w_next_pass`).

`w_clear`'s file set and the argv appear only in comments (`_oracle.py` l.1585). A wrong
one makes `FaithfulEngine` false, which only AI-0c part (2)'s differential can detect.

**What the side claims mean.** These claims are: a hole is that argument's level; the
table is the scanner's; the page builder is its own segment; AI-0c's PASS and KILL
discriminate. Their meaning trusts:
- AI-7's `dispatch`, `scan`, `pb` and `lev`'s level labels, defined against the program
  text;
- the Layout's readers;
- above all, R's `step` and `store` between a job's start and its outcome.
  `ai7_agrees_stmt` pins only the start state and the outcome. A step* with no
  intermediate states meets it for every engine, and under it every configuration looks
  alike (`Toy.v`). So the meaning of these claims rests on AI-7's step* being pdfTeX's
  program, statement by statement.

AI-7's criteria should therefore say, as a definition the size of `Interp.v`: R's stores
are a subsequence of an instrumented exec's trace, at labelled program points, with every
`push_input`/`pop_input` its own event. With those labels, `dispatch`, `scan`, `pb` and
`lev` could be defined rather than trusted.

**Checked.** `lev`'s depths against the stack's height (`lev_coherent_stmt`), the kernel's
pops against `lev` (`popped_exact_stmt`), and everything §10 needs.

## 6. What remains open in these statements

- **The observer equivalence.** `same_obs` must come from §3.1's observers. It must forget
  node-list contents beyond them, or the Treatment is empty. It must also keep what the
  Obligations ask γ to know (the stack's height, the events, the history), or no kernel is
  a treatment. `Toy.v` shows that with a coarse step* even the coarsest `same_obs` admits a
  kernel with an empty read set.
- **No Δ before a hole** (F10).
- **The body start** (F9) is the kernel's.
- **The table** is stated at the scan's end; its two exceptions are not stated (F6).
- **Satisfiability for pdfTeX.** Nothing here shows that a real AI-7 step* and a real
  kernel meet the Obligations. `Toy.v` shows only that the Obligations are not
  contradictory, and `Holes.v` that the scoping's holes can be stated.

## 7. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

The full output is in `~/.cache/lp-ai0c/build-output-v4.txt` on the machine that built it
(Coq 8.18.0, opam switch `l0-testing`). Summary [M]:

```
ok ../../h2/coq/Syntax.v, Values.v, Interp.v  (one warning: abstract-large-number, Interp.v:698)
ok AI0c.v  Proofs.v  Holes.v  Toy.v  Check.v
assumption grep: 8 files, no match
audit: 290 constants, 290 Print Assumptions blocks, 113 closed, the rest primitives only
ok m1: AI0c.v's oscillating_rel test refuses it
ok m1, m2, m3: Refute<M>.v proves loop_rel_agrees_stmt false under it
ok: each Refute<M>.v fails against the real AI0c.v
ALL OK
```

What `build.sh` checks:
1. **No assumption command.** It refuses any `Admitted`, `admit`, `Admit`, `Axiom`,
   `Parameter` or `Conjecture` in any file, comments included, and any `Hypothesis` or
   `Context` in `AI0c.v`. grep's exit status is checked, so a grep that cannot run fails.
2. **Print Assumptions of every constant.** It runs `Print Assumptions` on every declared
   constant of the four files. It fails on any assumption outside PrimInt63, PrimFloat and
   PArray, or if the blocks do not cover every constant.
3. **The mutation check.** It runs `mutants/mutants.sh`.

It was tested on planted violations, in a scratch copy of this directory [M]:
- an `Admitted` in a comment;
- a top-level `Variable cheat : False` used by a lemma;
- a section `Hypothesis` in `AI0c.v`.

Each one failed the build, and the clean copy passed.
