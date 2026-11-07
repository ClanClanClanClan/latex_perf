# AI-0c part 1: the Coq statements, mapped and audited (version 2)

**What this is.** Part (1) of the cheap discriminator AI-0c (OPEN-129; owner decision E16,
"cheap tests first"; its PASS/KILL numbers approved by the owner on 2026-11-07, item 3,
with the KILL consequence replaced by ruling R1's response). Part (1) asks for "the Coq
statements (no proofs) of `decide` with the protocol's retry loop and per-pass start states
(§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
output-routine summaries keyed by read set (§2.4, §3.3), over `Interp.v`'s types with
`step*` as a parameter" (`b3828c3b:docs/v27/spike/AI-scoping.md`, row AI-0c of §8.2).

**Files.** [`AI0c.v`](AI0c.v) holds the statements; [`Check.v`](Check.v) prints their types
and `Print Assumptions`; [`build.sh`](build.sh) builds both. The branch is
`spike/v27165-ai-0c-statements`, cut from `spike/v27165-engine-translation` at `f4f50725`.
Nothing was graded and no pdflatex was run: grading waits for OPEN-128's fixed clock (owner
ruling of 2026-11-07, item 3).

**Status.**
- **Version 1 was reviewed adversarially and found MISLEADING.**
  - A kernel that answers READY on every body satisfied all its obligations. The review
    proved it in Coq: `~/.cache/lp-ai0c/review/Vac1.v`.
  - Its holes could never start.
  - One obligation could not hold for any real command.
  - Its post-states could not depend on where a summary is used.
- **Version 2 answers every finding (§2).** It typechecks with the spike's pinned Coq
  8.18.0 against `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v`. `Print Assumptions` of
  every statement lists only Coq's primitive modules (PrimInt63, PrimFloat, PArray), which
  `Values.v` uses, and all eight tests are closed.
- **That meets the first clause of AI-0c's PASS line.**
- **It is not yet re-reviewed.** Version 1 shows why a re-review matters: a fresh adversarial
  review is required before this is called done.

## 1. The design, in five sentences

1. The **world** fixes what a document's job is: `World.w_doc_io` and `w_next_pass`, and
   `Pass` and `Protocol` follow `_oracle.run_to_fixpoint` case for case, with ∃ fuel per
   pass. The kernel only **parses** a document (`k_parse`), so it cannot make its theorem
   vacuous by choosing which jobs it speaks about.
2. A summary case is **relative to its use site**: `Post w d` applies a write set to the
   state where the summary is used. A cached entry must be sound on **every** state whose
   observations match its **read-set key** (`SoundEntry`, `KeyHolds`).
3. Boundaries are main_control's dispatch points (`big_switch`, or `reswitch` with a
   pending token), or the engine's own push or pop of a token-list level. **A hole starts
   at the push of its parameter level**, whose tokens must decode to the kernel's (the
   scoping's M2 correction, made exact). **It ends at the pop of that level at its
   depth.**
4. A segment's summary stops at its own end, at the output routine's start, or at the pop
   of a hole's level (`SegEnd`). So **the output routine is always a segment of its own**,
   looked up by read set at the state where it fires, and no page-safety assumption
   appears anywhere.
5. The verdict is what the oracle grades, (rc, PDF written), and the cause rides beside it:
   exact against the model's log, and against the real log only under the separate premise
   `FaithfulCause`.

## 2. The review of version 1, and what version 2 does

The review: `~/.cache/lp-ai0c/review/` (Vac1.v and Vac2.v compile; verdict MISLEADING).
I reproduced H1 by compiling Vac1.v [M], and the TeX facts behind H3 and L5 by reading
pdftex.web (l.8782-8783, l.28752-28753, l.8811) [R].

| finding | what it said | version 2 |
|---|---|---|
| H1 vacuity | `k_job`, the kernel's own relation, could be `False`, so every theorem held | `World` owns the job; the kernel has `k_parse` only; the theorems quantify over every document; with `γ = False` a kernel can no longer satisfy `a0_sound_stmt` unless it parses nothing, which makes no claim |
| H2 unsatisfiable obligation | `occurs_tokens_stmt` constrained every macro_call scan (`\emph`'s `\@nomath\em`) | deleted. The M2 content is `HoleStart`'s token equality at the push; `arg_env_honest_stmt` keeps the table as a design requirement outside the composition |
| H3 holes never start | no dispatch point ever has the whole argument unread (parameter push + `goto restart`) | a hole starts at the push event (`LevelEvent`, `HoleStart`) |
| H4 constant post-states | `Post a'` discarded the use-site state, losing position, earlier writes and files | `Post w`, `Ends … w` and `Hole i w_h k` are write sets applied by `k_apply`; the abstract files live in `kA` (`k_files`) |
| M1 `with_fs` | `io_kpsefind` is a per-run table, so replacing `io_fs` alone breaks pass 2 on f4f50725 | `World.w_next_pass`; `world_pass1_stmt`; the comment records that the boundary branch searches `io_fs` |
| M2 verdict carries the cause | the oracle grades only (rc, pdf); its first-error text is "A DIAGNOSTIC, NOT EVIDENCE" (`_oracle.py` l.2295-2302) | `Verdict` = `VCompiles | VFails rc pdf`; the cause is a separate output of `LoopRel`/`Protocol`; `FaithfulCause` is a separate premise |
| M3 decorative read set and table | `agree_on`, the key's reads and `TokEnv` were unused | `SoundEntry` is quantified over `KeyHolds`; `key_agrees_sound_stmt`; `TokEnv` is checked by `arg_env_honest_stmt`, labelled as not used by the composition |
| M4 depth check | compared stack heights at the hole's start and end | frames hold the parameter level's depth; `CutHoleEnd d` must be a pop at `d` (`cut_sound_stmt`) |
| M5 level identity by start pointer | `#1#1` pushes the same pointer twice | the end is the pop event at the hole's depth: the first pop at that depth after the push is the hole's own |
| L1 weak READY clause | READY only implied "compiles ∨ timeout ∨ refused" | READY implies every verdict the oracle gives is Compiles |
| L2 output not forced separate | a summary could run through a firing | `SegEnd` stops every non-output segment at an output push |
| L3 unconstrained observations | `ai7_agrees_stmt` covered halting only | it now fixes the first store; `dispatch` and `lev` are listed as AI-7's to define (§5) |
| L4 no Δ up to a hole start | — | open, recorded (§5) |
| L5 citations | dispatch lines; `\endlinechar` is appended by next_line | corrected (l.28752-28753; l.8811) |
| L6 C-196 location | C-196 is on Track B's branch; main refuses via OracleError (C-99) | corrected in the comment |
| "ProtocolFrom untested" | — | `LoopRel` (the relational loop) has three tests by derivation |
| Check.v | printed assumptions for one statement | prints them for every statement and test |

## 3. Map: each definition to its section of AI-scoping.md

| `AI0c.v` (§ of file) | definitions | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 "∃ fuel, with a fuel-monotonicity lemma" |
| §1 | `Doc`, `World`, `pass_io`, `Pass`, `Verdict`, `LoopRel`, `Protocol`, `protocol_functional_stmt` | §2.3 protocol comment; §2.4 "Passes" |
| §1 | `OracleOut`, `Installation`, `Installed`, `FaithfulEngine`, `FaithfulCause` | §2.1 world premise; ADR-014 §4.2; owner ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1; §3.1; §3.5 |
| §3 | `LevelEvent`, `Resumable` (`step*`), `Until`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7 |
| §4 | `Bnd`, `BndTok`, `BndEvent`, `AtBoundary`, `OutputStart`, `PopsOwnParam` | §2.1 boundary states; §2.4 |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2), §2.2 (three uses; Copy) |
| §6 | `obsloc`, `obs_agree`, `agree_on`, `Key` | §4.1 (M3: reads that bypass cell_at) |
| §7 | `Delta`, `Res`, `Seg`, `Summary`, `K_cases`, `CutRes` | §2.2; §8 K = 64 |
| §8 | `Kernel`, `retry`, `protocol_loop`, `lookup`, `select`, `fold`/`res`, `kpass`, `decide`, `decide_doc` | §2.3 fold, decide; §2.4 per-pass start states |
| §9 | `HoleStart`, `HoleEnd`, `SegEnd`, `SoundRes`, `SoundEntry`, the obligations, `Obligations`, `arg_env_honest_stmt` | §2.2 Sound Σ; §2.3 hypotheses; §2.4, §3.3; §4.1, §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt`, `static_ready_iff_pdflatex_stmt`, `static_not_ready_pdflatex_stmt`, `ai0c_no_contradiction_stmt` | §2.3 theorem and corollary; §8.2 AI-0c PASS clause |
| §11 | 5 functional and 3 relational tests | §2.4 witness h1; run_to_fixpoint's branches |

## 4. What the report leaves undefined, contradictory or wrong

Status after version 2. Tags: [R] read at the cited place, [M] measured, [I] inferred.

- **F1. No `step*`, no `run s`.** §2.1 says so itself. **Done:** `Resumable` with
  `HaltsBefore`.
- **F2. `decide` loses the PDF clause.** It treats `Ended Compiles` as rc 0, but the grade
  is `rc == 0 and pdf` (`_oracle.py` l.1500) [R]. ADR-014 §4.1 had `NoPages`; the scoping
  dropped it. **Done:** the verdict is (rc, pdf); test `nopages`.
- **F3. `Bnd` misses every boundary after a run of characters.** The character loop leaves
  by `goto reswitch` (l.28771) [R]. **Done:** dispatch points with a pending token.
- **F4. "Byte offset p" is not what the engine holds.** The engine holds a line and a
  column; input_ln strips trailing spaces and next_line appends `\endlinechar` (l.8811)
  [R]. **Done:** position is (line, column).
- **F5. Catcodes alone do not fix the tokens.** The scan state and `\endlinechar` matter
  too, and a cs token is a hash address [R]. **Done:** `TokEnv`, name-level `ktok`.
- **F6. "The table when the scanner read it" is wrong for arguments read from token
  lists.** Those tokens were made earlier, under the table then [I from R]. **Done:**
  soundness rests on token equality at the push (`HoleStart`); the table is checked only
  for arguments read from the file (`arg_env_honest_stmt`). Version 1's `occurs_tokens`
  form was unsatisfiable (review H2).
- **F7. The end of a hole is undefined.** Look-ahead past the argument pops its level
  inside a step, and no hole start is ever a dispatch point (review H3) [R].
  **Done:** a hole starts at the push and ends at the pop at its depth; segments stop at a
  hole's pop (`PopsOwnParam`).
- **F8. A failed pass's aux output is taken from the wrong state.** The report uses
  `aux_out a`, the state *before* the failing segment [I from R]. **Done:** `Ends` applies
  a write set to the use-site state, so earlier writes are kept. Version 1's constant
  post-states undid this (review H4).
- **F9. Where the body starts contradicts itself** (§2.1 against §2.4 (i)-(iii)) [R].
  **Done:** the body starts at `\begin{document}`, with `k_a0` per pass.
- **F10. Capacity is a conclusion where it must be a premise** [I]. **Done for `Post`.
  Open:** no Δ on the run up to a hole's start (review L4).
- **F11. A per-state γ cannot state the hole end.** **Resolved:** the hole end is a
  per-state fact about the engine's own pop event (`cut_sound_stmt`, `CutHoleEnd d`). §3.1's
  `Sym x` ("unknown but fixed") still needs γ with a valuation when AI-1 designs the
  domain; these statements do not use it.
- **F12. ADR-014 §4.2's `FaithfulEngine` is refuted by its own oracle.** Its `oracle ↔
  Protocol` form fails on timeouts (300 s per pass, rc -1), on C-196 refusals, and on a
  Stuck model [R]. **Done:** where the model has a verdict, the oracle has no other one.
  An oracle that only ever times out satisfies it, so the corollary claims nothing about
  such runs.
- **F13. `Forked` is never produced** [R]. **Done:** an undecided guard is
  `Outside WUndecided`.
- **F14. "No error between s and s′" is redundant under `-halt-on-error`**, and history may
  become `warning_issued` [R: tex.ch l.858-865, l.879-895]. **Done:** `hist_ok`.
- **F15. The output routine's extent is undefined.** `new_graf` pushes `\everypar` and then
  calls `build_page`; "Resume the page builder" pops the level and calls `build_page`
  again (l.28645-28666) [R]. **Done:** the routine is a segment from its push to its pop;
  a refiring is a new segment.
- **F16. AI-0c's KILL line cannot be stated as written.** It quantifies over every possible
  sound kernel, so it can be judged only per design. **Open.**
- **F17. `Copy(Arg i, C_i)` is wrong for `\label`.** `\protected@write` `\edef`s the text,
  so the whatsit holds the *expansion* of `#1` and the value of `\@currentlabel`; only
  `\thepage` stays a token (the review corrected version 1 here) [R: latex.ltx]. **Done:**
  a `CArgCopy` piece is valid only where guards make the expansion equal the tokens.
  Otherwise the kernel must compute the expansion itself.
- **F18. "The same job on every pass, except the files" is false on f4f50725.**
  `io_kpsefind` is a per-run table (review M1) [R]. **Done:** `World.w_next_pass`.
- **F19. A job that returns without halting has no verdict.** TeX always ends through
  `do_final_end` [R: tex.ch l.4295-4299], so `EOk` should not occur.
- **F20. Layout blocks part (3) in general, not only `ship_out`.** `pdf_ship_out` walks
  node lists and calls `write_out` inside the walk (l.18756 ff., l.36149-36183) [R], and
  §3.4's list of traversals omits it. More generally, §3.3's M5 already makes every
  paragraph end Stuck until AI-9. **Consequence:** part (3), the hand application, must
  state that it assumes AI-9's abstraction of line breaking, packaging and shipout.
  Otherwise AI-0c's KILL line fires on a gap AI-0b and AI-9 already own.
- **F21 (new, from the step-back check of 2026-11-07). The translator's order check adds
  Stuck sites the report does not count.** The engine's manifest lists 25 sites that are
  Stuck when reached, in 18 procedures (`h2/evidence/manifest.json`,
  `unsequenced_conflicts`) [R]. Among them: `makeover` (`\overline`); `trybreak` ×4,
  `totalpw` and the stretch/shrink pair (microtype); `initmath`; `pdfshipout`;
  `doextension` ×3. Which of them ordinary papers reach is unmeasured, and AI-scoping's
  coverage ceiling does not include them.

## 5. What remains open in these statements

- **AI-7's observations are trusted here.** `dispatch` and `lev` must be defined against
  the program text by AI-7, and nothing here checks them (review L3).
- **No Δ before a hole.** The run from a segment's start to its hole carries no Δ (review
  L4).
- **F16:** the KILL line's meaning, as above.
- **Not proved:** `kpass_exact_stmt` and `static_decider_exact_stmt` are not proved. The
  review of version 1 sketched the proof and found it goes through, holes aside; version 2
  changes holes, and its composition has not been re-checked.

## 6. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

The output is in `~/.cache/lp-ai0c/build-output-v2.txt` on the machine that built it.
Summary [M]:

```
The Coq Proof Assistant, version 8.18.0
ok ../../h2/coq/Syntax.v
ok ../../h2/coq/Values.v
ok ../../h2/coq/Interp.v        (one warning: abstract-large-number, at Interp.v:698)
ok AI0c.v
ok Check.v
Print Assumptions: 9 "Closed under the global context" (the 8 tests, and one statement)
                   14 "Axioms:" lists, whose entries are only PrimInt63 (92), PrimFloat (168)
                   and PArray (48)
ALL OK
```

`build.sh` refuses any `Admitted`, `admit`, `Axiom`, `Parameter`, `Hypothesis` or
`Conjecture` in `AI0c.v`. Its pattern was tested on a known positive (2 of 2 lines
matched).
