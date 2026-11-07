# AI-0c part 1: the Coq statements, mapped and audited (version 3)

**What this is.** Part (1) of the cheap discriminator AI-0c (OPEN-129). The owner chose
"cheap tests first" (decision E16) and approved the PASS and KILL numbers on 2026-11-07
(item 3), replacing the KILL consequence with ruling R1's response.

Part (1) asks for "the Coq statements (no proofs) of `decide` with the protocol's retry loop
and per-pass start states (§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy`
arguments (§2.2), and output-routine summaries keyed by read set (§2.4, §3.3), over
`Interp.v`'s types with `step*` as a parameter" (`b3828c3b:docs/v27/spike/AI-scoping.md`,
row AI-0c of §8.2).

**Files.** [`AI0c.v`](AI0c.v) holds the statements; [`Check.v`](Check.v) prints their types
and `Print Assumptions`; [`build.sh`](build.sh) builds both. The branch is
`spike/v27165-ai-0c-statements`, cut from `spike/v27165-engine-translation` at `f4f50725`.
Nothing was graded and no pdflatex was run: grading waits for OPEN-128's fixed clock
(owner ruling of 2026-11-07, item 3).

**Status.**
- **Two adversarial reviews found versions 1 and 2 MISLEADING.** Each built, in Coq, a
  kernel that satisfies every obligation and still answers READY on a job that fails:
  - version 1, by choosing which jobs its theorem spoke about;
  - version 2, by resuming a hole's continuation at a later pop at the same depth.
- **Version 3 closes both routes.** It typechecks with the spike's pinned Coq 8.18.0 against
  `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v`. `Print Assumptions` of every statement
  lists only Coq's primitive modules (PrimInt63, PrimFloat, PArray), which `Values.v` uses,
  and all 11 tests are closed.
- **It is not yet re-reviewed,** and nothing in it is proved. After two failures, the claim
  is only that the statements typecheck and answer every confirmed finding so far.

## 1. The design, in six points

1. **The world owns the job.** `World.w_doc_io`, `w_next_pass` and `w_clear` define the
   job, and `Pass` and `Protocol` follow `_oracle.run_to_fixpoint` case for case, with
   ∃ fuel per pass. The kernel only parses a document (`k_parse`).
2. **A summary case is relative to its use site.** `Post w` applies a write set to the state
   where the summary is used. A cached entry must be sound on every state whose
   observations satisfy its read-set key (`SoundEntry`, `KeyHolds`).
3. **A hole is argument i of this command, executed.**
   - It starts at the engine's own scan of that argument, the `arg_scan`-th scan after
     the segment's start. The scanned tokens must decode to the kernel's, and if they were
     read from a file, the catcode table, `\endlinechar` and scan state must be the ones
     the kernel declared. This is the tokenization-time table, stated where the scanner
     reads.
   - The engine then pushes *that* token list as a parameter level.
   - The hole ends at the first pop at that level's depth.
4. **The fold resumes a hole exactly at its own pop.** An abstract observer must say
   exactly when a parameter level was just popped (`popped_exact_stmt`, both ways). Every
   segment's summary stops at the pop of any open hole's level (`SegEnd`). AI-7's stack
   events must agree with the stack, one level change per step (`lev_coherent_stmt`).
5. **The page builder is outside every other summary.** Every segment stops at
   `build_page`'s entry, so the page builder and the `\output` tokens it pushes are summarised
   on their own, looked up by read set at the state where they fire. No page-safety
   assumption appears anywhere.
6. **The verdict is what the oracle grades,** (rc, PDF written). The cause rides beside it:
   exact against the model's log, and against the real log under the separate premise
   `FaithfulCause`, with its own corollary.

## 2. The reviews, and what changed

**Review 1** (of version 1): `~/.cache/lp-ai0c/review/` (Vac1.v reproduces H1).

| finding | what it said | now |
|---|---|---|
| H1 vacuity | the kernel's own `k_job` could be `False` | the world owns the job; the kernel parses |
| H2 unsatisfiable obligation | every macro_call scan constrained | only the declared scan of each argument (`arg_scan`) |
| H3 holes never start | no dispatch point sees a whole argument | a hole starts at its scan and the push of that list |
| H4 constant post-states | `Post a'` discarded the use site | write sets applied by `k_apply`; files in `kA` |
| M1 `with_fs` | per-run `io_kpsefind` | `World.w_next_pass` |
| M2 verdict carries the cause | the oracle grades (rc, pdf) only | cause beside the verdict; `FaithfulCause` |
| M3 decorative read set and table | unused | `SoundEntry` over `KeyHolds`; the table stated at the scan |
| M4, M5 depth and identity | stack heights; start pointers reused | see review 2's S1 |
| L1-L6 | minor | answered |

**Review 2** (of version 2): `~/.cache/lp-ai0c/rereview/` (three lenses; every HIGH and
MEDIUM finding was confirmed by two refuters).

| finding | what it said | now |
|---|---|---|
| S1 / H-C1 stale hole frame (HIGH) | the cut could skip a hole's own pop and resume at a later pop at the same depth (`\def\foo#1#2{#1#2}`); every obligation held while the verdict was wrong (`Stale.v`) | the fold resumes by `k_popped`, exact both ways (`popped_exact_stmt`); `CutHoleEnd` removed |
| S1b / H-C2 / F-4 coherence (HIGH, MEDIUM) | nothing tied `lev`'s depths to `l_stack` (`Stale2.v`) | `lev_coherent_stmt`: one level change per step, agreeing with the stack |
| S2 a0 unsatisfiable (MEDIUM) | `hist_ok` from the job's start, though history is `fatal_error_stop` during initialization (pdftex.web l.33384) | no history condition on the way; `hist_ok` at the body start only |
| F-1 the table not stated (HIGH) | `arg_env_honest` sat outside the composition, at the wrong moment | `ArgScanned` at the declared scan, inside `SoundRes Hole`, and for every argument in `args_scanned_stmt` |
| F-2 a hole not tied to this argument (MEDIUM) | any parameter push with equal tokens counted | the pushed start pointer must be the declared scan's |
| F-3 the page builder inside ordinary segments (MEDIUM) | only `\output` tokens were separate | segments stop at `build_page`'s entry (`pb`, `PageStart`); `page_segments_stmt` |
| F-5 `PopsOwnParam` too wide | pops of later levels at low depths | `SegEnd` stops only at the open holes' depths (`k_open`) |
| F-6 C-95 incomplete | the oracle clears `<job>.{pdf,log,fls,fmt}` before every pass, pass 1 included | `World.w_clear`, used by `pass_io` for every pass |
| F-8 two exits | pdfTeX's `pdftex_fail` exits directly | both are `EHalt`; `ob_files` covers both |
| F-10 untested branches | the 4-pass branch; a failing pass with a PDF | `four_passes`, `fail_with_pdf`, `four_passes_rel` |
| L-C1 unused obligations | three obligations used by no theorem | moved to `DesignRequirements`, each saying why it is there |
| L-C3 `FaithfulCause` unused | — | `static_cause_pdflatex_stmt` |
| L1, F-9 read set nominal | locations had no fixed meaning | `av_local_stmt` (in `DesignRequirements`: reuse needs it, soundness does not) |
| M-C1, L4 overclaim | "answers every finding" | this table; the status line says what is and is not claimed |
| F-7, F-11 citations | — | corrected; F17 and F21 restated (§4) |

## 3. Map: each definition to its section of AI-scoping.md

| `AI0c.v` (§) | definitions | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 ∃ fuel and fuel monotonicity |
| §1 | `Doc`, `World`, `pass_io`, `Pass`, `Verdict`, `LoopRel`, `Protocol`, `protocol_functional_stmt` | §2.3 protocol; §2.4 passes |
| §1 | `OracleOut`, `Installation`, `Installed`, `FaithfulEngine`, `FaithfulCause` | §2.1 world premise; ADR-014 §4.2; ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `same_level`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1; §3.1; §3.5 |
| §3 | `LevelEvent`, `Resumable` (`step*`, `dispatch`, `lev`, `scan`, `pb`), `Until`, `NthAfter`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7 |
| §4 | `Bnd`, `BndTok`, `AtBoundary`, `PageStart`, `PageEnd`, `HoleEnd` | §2.1 boundaries; §2.4, §3.3 |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2); §2.2 (three uses; Copy) |
| §6 | `obsloc`, `obs_agree`, `Key` | §4.1 (M3) |
| §7 | `Delta`, `Res`, `Seg`, `Summary`, `K_cases`, `CutRes` | §2.2; §8 K = 64 |
| §8 | `Kernel`, `retry`, `protocol_loop`, `lookup`, `select`, `fold`/`res`, `kpass`, `decide`, `decide_doc` | §2.3; §2.4 |
| §9 | `env_holds`, `ArgScanned`, `SegEnd`, `SoundRes`, `SoundEntry`, the 14 `Obligations`, the 5 `DesignRequirements` | §2.1-§2.4; §3.3; §4.1, §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt`, the three pdflatex corollaries, `ai0c_no_contradiction_stmt` | §2.3; §8.2 AI-0c PASS clause |
| §11 | 7 functional and 4 relational tests | §2.4 witness h1; run_to_fixpoint's branches |

## 4. What the report leaves undefined, contradictory or wrong

Tags: [R] read at the cited place, [M] measured, [I] inferred.

- **F1. No `step*` and no `run s`.** **Done:** `Resumable` and `HaltsBefore`.
- **F2. `decide` loses the PDF clause.** The grade is `rc == 0 and pdf` (`_oracle.py`
  l.1500) [R]. **Done:** tests `nopages` and `fail_with_pdf`.
- **F3. `Bnd` misses every boundary after a run of characters.** The character loop exits by
  `goto reswitch` (l.28771) [R]. **Done:** dispatch points with a pending token.
- **F4. A "byte offset p" is not what the engine holds.** It holds (line, column);
  `input_ln` strips trailing spaces and `next_line` appends `\endlinechar` (l.8811) [R].
  **Done.**
- **F5. Catcodes alone do not fix the tokens.** **Done:** `TokEnv`, and tokens by name.
- **F6. "The table when the scanner read it" is not defined for arguments read from token
  lists** [I from R]. **Done:** the table is stated at the declared scan, only when that
  scan reads from a file level (`ArgScanned`).
- **F7. A hole's start and end are undefined** [R].
  - **Done:** a hole runs from its declared scan, through the push of that token list, to
    the first pop at its depth.
  - **Consequence for reuse:** the pop happens when the engine first reads past the
    argument. If the argument's last command looks ahead, the rest of that command's
    execution belongs to the continuation, so continuations depend on that last command.
- **F8. A failed pass's aux output is taken from the wrong state** [I from R]. **Done:**
  `Ends` applies a write set to the use-site state.
- **F9. Where the body starts contradicts itself** (§2.1 against §2.4 (i)-(iii)) [R].
  **Done:** the body starts at `\begin{document}`.
- **F10. Capacity is a conclusion where it must be a premise** [I]. **Done for `Post`.
  Open:** there is no Δ on the way to a hole.
- **F11. The hole's end needed relational information.** **Resolved:** it is a per-state
  fact about the engine's pop (`HoleEnd`), with `k_popped` exact and the stack coherent.
  §3.1's `Sym x` still needs γ with a valuation when AI-1 designs the domain.
- **F12. ADR-014 §4.2's `FaithfulEngine` is refuted by its own oracle** [R]. **Done:** where
  the model has a verdict, the oracle has no other one.
- **F13. `Forked` is never produced** [R]. **Done:** an undecided guard is
  `Outside WUndecided`.
- **F14. "No error between s and s′" is redundant under `-halt-on-error`** [R: tex.ch
  l.858-865, l.879-895]. **Done:** `hist_ok` at summary boundaries only. History is
  `fatal_error_stop` during initialization (pdftex.web l.33384-33402).
- **F15. The output routine's extent is undefined** (`new_graf`; l.28645-28666) [R].
  **Done:** the page builder is its own segment, from `build_page`'s entry to its return;
  the `\output` tokens are cut like any token list.
- **F16. AI-0c's KILL line cannot be stated as written.** It quantifies over every sound
  kernel. **Open.**
- **F17. `Copy(Arg i, C_i)` is wrong for `\label`.** `\protected@write` holds the
  `\edef`-expansion of the argument, keeping protected and unexpandable tokens (`\thepage`
  stays a token) [R: latex.ltx]. **Done:** `CArgCopy` is valid only where guards make the
  expansion equal the tokens.
- **F18. "Same job on every pass except the files" is false on f4f50725** [R]. **Done:**
  `World.w_next_pass`.
- **F19. A pass's end has two exits:** `do_final_end` (tex.ch l.4295-4299) and pdfTeX's
  `pdftex_fail`. **Done:** both are `EHalt`.
- **F20. Layout blocks part (3) in general.** `pdf_ship_out` walks node lists and calls
  `write_out` inside the walk (l.18756 ff., l.36149-36183) [R], and §3.3's M5 already makes
  every paragraph end Stuck. **Consequence:** part (3) must state that it assumes AI-9's
  abstraction.
- **F21 (step-back check, 2026-11-07). The translator's order check adds Stuck sites the
  report does not count.** The manifest lists 25 entries in 16 procedures
  (`h2/evidence/manifest.json`, `unsequenced_conflicts`) [R]. Among them: `makeover`
  (`\overline`); `trybreak` ×4, `totalpw`, `charstretch`, `charshrink`, `kernstretch` and
  `kernshrink` (microtype); `initmath`; `pdfshipout`; `doextension` ×3. Which ones ordinary
  papers reach is unmeasured.
- **F22 (review 2, F-6). The scoping's `aux#_empty` is not the oracle's pass 1.** The oracle
  clears only `<job>.{pdf,log,fls,fmt}`, so a stale `.aux` in the document's directory is
  read on pass 1 [R: `_oracle.run_pdflatex`, C-95]. **Done:** `Protocol` starts from the
  job's own files.

## 5. What remains open in these statements

- **Trusted AI-7 observations.** `dispatch`, `scan` and `pb` must be defined against the
  program text by AI-7, and nothing here checks them. `lev` is tied to the stack by
  `lev_coherent_stmt`, which also requires AI-7's step to expose each pop of a cleanup
  loop separately. The `Layout` readers are trusted the same way (ProgGlobals.v).
- **No Δ before a hole.** The run from a segment's start to its hole carries none.
- **F16:** the KILL line's meaning.
- **Nothing is proved.** `kpass_exact_stmt` and `static_decider_exact_stmt` are not
  proved, and version 3's composition has not been re-checked.

## 6. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

The output is in `~/.cache/lp-ai0c/build-output-v3.txt` on the machine that built it.
Summary [M]:

```
The Coq Proof Assistant, version 8.18.0
ok ../../h2/coq/Syntax.v
ok ../../h2/coq/Values.v
ok ../../h2/coq/Interp.v        (one warning: abstract-large-number, at Interp.v:698)
ok AI0c.v
ok Check.v
Print Assumptions: 11 "Closed under the global context" (the 11 tests); every other
                   statement lists only PrimInt63, PrimFloat and PArray
ALL OK
```

`build.sh` refuses any `Admitted`, `admit`, `Axiom`, `Parameter`, `Hypothesis` or
`Conjecture` in `AI0c.v`, including in comments. Its pattern was tested on a known positive
(2 of 2 lines matched).
