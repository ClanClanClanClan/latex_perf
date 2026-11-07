# AI-0c part 1: the Coq statements, mapped and audited

**What this is.** Part (1) of the cheap discriminator AI-0c (OPEN-129; owner decision E16,
"cheap tests first"; its PASS/KILL numbers approved by the owner on 2026-11-07, item 3,
with the KILL consequence replaced by ruling R1's response). Part (1) asks for "the Coq
statements (no proofs) of `decide` with the protocol's retry loop and per-pass start states
(§2.3), `BndTok` and the tokenization-time table (§2.1), `Copy` arguments (§2.2), and
output-routine summaries keyed by read set (§2.4, §3.3), over `Interp.v`'s types with
`step*` as a parameter" (`b3828c3b:docs/v27/spike/AI-scoping.md`, row AI-0c of §8.2).

**Files.** [`AI0c.v`](AI0c.v), the statements (894 lines); [`Check.v`](Check.v), which
prints their types and `Print Assumptions`; [`build.sh`](build.sh); the build output is
quoted in §4 below. Branch `spike/v27165-ai-0c-statements`, cut from
`spike/v27165-engine-translation` at `f4f50725`. Nothing was graded and no pdflatex was
run: grading waits for OPEN-128's fixed clock (owner ruling of 2026-11-07, item 3).

**Status, in one paragraph.** The statements typecheck with the spike's pinned Coq 8.18.0
against `h2/coq`'s `Syntax.v`, `Values.v` and `Interp.v`, with no `Admitted`, no axiom and
no section hypothesis. That meets the first clause of AI-0c's PASS line. It does **not**
mean the judgement is complete: writing it against the real engine found 20 places where
the report is undefined, contradictory or wrong (§3, F1-F20). Sixteen are repaired in the
statements; three are recorded and left open (F11, F15's double firing, F16); and one,
**F20, bears on AI-0c's own KILL line**: shipping a page walks the page's node lists, so
before AI-9 every document that ships a page is `Stuck` at its first `\shipout`. Part (3),
the hand application, must therefore say explicitly that it assumes an AI-9 abstraction of
`pdf_ship_out`. Without that assumption the KILL line would fire vacuously, on a gap that
AI-0b and AI-9 already own.

## 1. Design choices that differ from the report's sketch

- **Statements are `Definition … : Prop`, never `Theorem … Admitted`.** Nothing can be
  mistaken for proved, `Print Assumptions` of every statement lists only Coq's primitive
  integers, floats and arrays (which `Values.v` uses), and the project rule of no
  `Admitted` holds. The only proof terms are five `Example`s (§11 of the file): computations
  of the retry loop on run_to_fixpoint's cases, closed by `eq_refl`. They test this file's
  definitions, not the engine.
- **The missing objects are records of parameters**, not section hypotheses (which would
  vanish into binders at `End`, the trap `proofs/Strict/Bridge.v`'s header names):
  `Engine` (Main.v's `run` instantiates it), `Observation`, `Layout` (ProgGlobals.v's
  readers), `Resumable` (AI-7's `step*`), `Kernel` (AI-1, AI-2, AI-3).
- **`step*` is a small-step function on a configuration type of AI-7's choosing**, with a
  projection to the PS store. A configuration may hold control state outside the store,
  which is exactly AI-7's KILL case (c); the statements do not presuppose that it fails.
  Determinism is free because `step` is a function.
- **The protocol is defined, not a parameter**: `ProtocolFrom`/`Protocol` follow
  `_oracle.run_to_fixpoint` (`origin/main` `15c59737`, `scripts/tools/_oracle.py`
  l.1673-1699) case for case, over Interp.v's `callp` with ∃ fuel per pass. The kernel's
  `retry` loop is written to mirror it, and the five `Example`s exercise the cases: h1's
  retry, rc 0 without a PDF, three failures, an oscillating `.aux`, and Outside after a
  failure.
- **Output-routine summaries need no special construct.** A segment's `Post` leaves the
  `output_text` level on top when the page fills, and the fold cuts the routine next as an
  output-kind segment, looked up by read-set key at that state (`output_segments_stmt`).
  That is the report's "per-state output-routine summaries … no assumption proved once",
  with the routine's extent made exact (F15).
- **The verdict carries its cause and its installation**: `KNotReady rc pdf err` with the
  first error's message, context and `l.N`; `k_inst : kCfg -> Installation` and
  `job_installed_stmt` (owner ruling of 2026-11-07, item 5).

## 2. Map: each statement to its section of AI-scoping.md

| `AI0c.v` (§ of file) | definition | AI-scoping.md |
|---|---|---|
| §0 | `Engine`, `job`, `fuel_monotone_stmt` | §2.1 "∃ fuel, with a fuel-monotonicity lemma" |
| §1 | `Pass`, `Verdict`, `verdict_of`, `ProtocolFrom`, `Protocol`, `protocol_functional_stmt` | §2.3 (the protocol comment), §2.4 "Passes" |
| §1 | `OracleOut`, `Installation`, `Installed`, `FaithfulEngine` | §2.1 world premise; ADR-014 §4.2; owner ruling 2026-11-07 item 5 |
| §2 | `LevelView`, `ktok`, `Layout`, `decode`, `cap_val` | §2.1 objects; §3.1 (token lists); §3.5 counters |
| §3 | `Resumable` (`step*`), `Until`, `HaltsBefore`, `StuckFrom`, `ai7_agrees_stmt` | §2.1 "There is no `step*`"; §8.3 AI-7 |
| §4 | `Bnd`, `BndTok`, `AtBoundary`, `hist_ok`, `on_stack` | §2.1 "A boundary state", "Token-list boundaries" |
| §5 | `TokEnv`, `Arg`, `CTok`, `CopyVal`, `flatten` | §2.1 (M2), §2.2 (three uses; `Copy`) |
| §6 | `obsloc`, `obs_agree`, `agree_on`, `Key` | §4.1 (M3: reads that bypass `cell_at`) |
| §7 | `Delta`, `Res` (`Post`/`Ends`/`Hole`), `Seg`, `Summary`, `K_cases`, `CutRes`, `Kernel` | §2.2 the judgement; §8 K = 64 |
| §8 | `retry`, `protocol_loop`, `lookup`, `select`, `fold`/`res`, `kpass`, `decide` | §2.3 `fold`, `decide`; §2.4 per-pass start states |
| §9 | `HoleStart`, `LevelGone`, `OutputStart`, `SoundRes`, `FirstCase`, `Sound` | §2.2 `Sound Σ`; §2.4, §3.3 output routine |
| §9 | `cache_sound_stmt` … `job_installed_stmt`, `Obligations` | §2.3 hypotheses; §4.1 reuse; §4.4; §5 |
| §10 | `kpass_exact_stmt`, `static_decider_exact_stmt` | §2.3 `static_decider_exact` |
| §10 | `static_ready_iff_pdflatex_stmt`, `static_not_ready_pdflatex_stmt` | §2.3 corollary |
| §10 | `Witness`, `agrees_with`, `ai0c_no_contradiction_stmt` | §8.2 AI-0c PASS "0 contradictions with the oracle on the battery" |
| §11 | five `Example`s | §2.4's witness h1; the protocol's other branches |

## 3. What the report leaves undefined, contradictory or wrong

Each item: what the report says, what is true, what `AI0c.v` does. [R] = read at the cited
place, [M] = measured, [I] = inferred.

- **F1. `step*` and `run s` do not exist** (§2.1, review M1) [R]. `Resumable` is the
  parameter; `run s = Fatal m c l` becomes `HaltsBefore` from a configuration.
- **F2. The report's `decide` loses the PDF clause.** It treats `Ended Compiles` as rc 0.
  The oracle's grade is `rc == 0 and pdf` (`OracleRun.compiles`, `_oracle.py` l.1500) [R],
  and a pass with rc 0 and "No pages of output." breaks the loop without compiling. ADR-014
  §4.1 has `NoPages`; the scoping dropped it. **Repaired:** `PEnded` carries rc and the PDF
  flag; the loop breaks on rc 0 and the verdict is `kverdict_of rc pdf` (test `nopages`).
- **F3. `Bnd` misses every boundary after a run of characters.** main_control dispatches
  at `big_switch` or at `reswitch`, and the character loop leaves by `goto reswitch` with
  the next token already fetched (pdftex.web l.28745-28749, l.28771; `hmode+no_boundary`
  too) [R]. A boundary defined by the input stack alone, with nothing pending, never holds
  there. **Repaired:** `dispatch` is `big_switch` or `reswitch` with a pending token, and
  `Bnd`/`BndTok` take it.
- **F4. "Byte offset p" is not what the engine holds.** The file level holds a line and a
  position in the line buffer. `input_ln` strips trailing spaces and appends
  `\endlinechar` when it loads a line [R: tex.web §31]. **Repaired:** position is
  (line, column); mapping the kernel's bytes to it is the cutter's obligation.
- **F5. "Tokenized under the table C_i": the catcodes alone do not fix the tokens.**
  `get_next` also reads the scanner state (`state_field`) and the `\endlinechar` that was
  appended at load time, and a control-sequence token is `cs_token_flag` + a hash address,
  which depends on every name in the table (AI-2) [R]. **Repaired:** `TokEnv` has the
  catcodes, `\endlinechar` and the scan state, and the kernel's tokens are by name
  (`ktok`, decoded through `Layout`).
- **F6. "The table at the moment the engine's scanner read it" is wrong for arguments read
  from token lists** (inside a hole, or from a macro body). Those tokens were made earlier,
  under the table then. The exact obligation is token equality, not table equality at scan
  time [I from R]. **Repaired:** `occurs_tokens_stmt` and `HoleStart` require the engine's
  tokens to decode to the kernel's.
- **F7. The end of a hole is undefined.** Look-ahead past an argument's last token (the
  character loop's lookahead, keyword and number scanning, `\futurelet`) pops the parameter
  level inside a step [R: main_loop_lookahead, pdftex.web around l.28771]. So no boundary
  with "an exhausted parameter level on top" need ever occur, and the report does not say
  where the continuation resumes. **Repaired:** `LevelGone` is the first dispatch point
  where the level, identified by its start pointer, is off the stack, followed along the
  same run. The consequence is recorded as part of F11: a segment inside a hole can read
  past the hole's end.
- **F8. A failed pass's aux output is taken from the wrong state.** `fold` writes
  `Ended (Fatal m c l) (aux_out a)`, with `a` the state *before* the failing segment. That
  misses the `\immediate\write`s made inside the segment before the error, and what
  `close_files_and_terminate` flushes [I from R]. **Repaired:** `Ends` carries the abstract
  files the summary gives.
- **F9. Where the body starts contradicts itself.** §2.1 says P runs "up to and including
  `\begin{document}`". §2.4 (i)-(iii) puts the snapshot *before* `\begin{document}` reads
  the `.aux`, and summarises the `.aux` reading and the hooks as segments [R].
  **Repaired:** the body starts at `\begin{document}`, and `k_a0 cfg f` is given per pass
  from the abstract files.
- **F10. Capacity is a conclusion where it must be a premise.** `Sound` concludes "stayed
  ≤ v(s)+peak_v", while `fold` checks `capacity_ok` first. For a summary reused at states
  whose counters differ, "if v(s)+peak ≤ limit then …" is the sound form [I]. Holes carry
  no Δ in the report. **Repaired:** `caps_complete` and `caps_fit` are premises of `Post`.
  A continuation's Δ is relative to the hole's end; that is a choice the report does not
  make.
- **F11. A per-state γ cannot express everything the fold needs.** Two things relate two
  configurations of one run:
  - §3.1's `Sym x`, "an unknown but fixed value";
  - the fold's obligation at `CutHoleEnd`: that the innermost open hole's level is gone
    *in the run being followed*.

  `s ∈ γ(a)`, as the report writes it, has no valuation of symbols carried along a run [I].
  **Open:** stated as missing at `cut_sound_stmt`. It needs γ with a valuation, a standard
  device, but every statement that mentions γ changes with it. Related: the kernel's cut
  must refuse a segment that crosses a hole's end (F7); that is not stated either.
- **F12. `FaithfulEngine` as ADR-014 §4.2 states it is refuted by its own oracle.** Its
  form is `oracle ↔ Protocol` on every document in class. The oracle times out at 300 s
  per pass (rc -1) and, under C-196, refuses runs where pdfTeX is nondeterministic. The
  model has neither. And a `Stuck` model on a document the oracle grades would falsify an
  "↔" as well [R: `_oracle.py` l.1689-1699; C-196]. **Repaired:** wherever the model has a
  verdict, the oracle has no other one. The corollary then reads READY ⇒ compiles ∨ timeout
  ∨ refused, and says so instead of hiding it.
- **F13. `Forked` is never produced.** `decide` matches `Forked` but `fold` has no way to
  return it [R]. **Repaired:** an undecided guard gives `Outside WUndecided`, and
  `kpass_exact_stmt` makes one abstract pass speak for every file system its abstract files
  allow.
- **F14. "No error was issued between s and s′" is redundant under `-halt-on-error`.** Any
  error halts with rc 1 (web2c `do_final_end`, tex.ch l.858-865), and `history` may
  legitimately become `warning_issued` (an overfull box) [R]. **Repaired:** `hist_ok` means
  history ≤ `warning_issued` along the path.
- **F15. The output routine's extent is undefined.**
  - When it fires: `new_graf` pushes `\everypar`, then calls `build_page`, so `output_text`
    sits on top of `every_par_text` (pdftex.web, `new_graf`) [R].
  - When it ends: "Resume the page builder" pops the level and calls `build_page` again,
    which may fire again (l.28645-28666) [R].
  - **Repaired:** `OutputStart`, `LevelGone` and `output_segments_stmt`.
  - **Open:** a refiring pushes the same `output_routine` list, so it has the same start
    pointer. The segment may then fuse two firings; that is sound, but coarser.
- **F16. AI-0c's own KILL line cannot be stated as written.** "A witness class whose only
  sound treatment is Outside for every document that ships a page" quantifies over every
  possible sound kernel, so it can be judged only per design. **Open.** The owner's ruling
  of 2026-11-07 replaced the KILL *consequence* (R1's response, never "ADR-014's product");
  this is about the line's *meaning*.
- **F17. `Copy(Arg i, C_i)` is too narrow.** `\label{#1}` stores
  `\newlabel{#1}{{\@currentlabel}{\thepage}}` in a write whatsit, not `#1` alone [R:
  latex.ltx `\label`, through `\protected@write`]. **Repaired:** `CopyVal` is a template
  with `CArgCopy` pieces.
- **F18. Same job on every pass, except the files.** Each pass must see the same argv,
  environment, kpathsea tables, stdin and clock readings, except for the file system.
  That holds under E10's fixed clock and the oracle's environment; without them, `with_fs`
  would not describe a pass [I]. Recorded as an assumption of `Pass`.
- **F19. A job that returns without halting has no verdict.** The model treats `EOk`
  (mainbody returning without `uexit`) as no pass end. TeX always ends through
  `do_final_end` (tex.ch l.4295-4299) [R], so `EOk` should not occur.
- **F20. Shipping a page traverses node lists, so before AI-9 every document that ships a
  page is `Stuck` at its first `\shipout`.**
  - `pdf_ship_out` walks the box with `pdf_vlist_out`/`pdf_hlist_out` (pdftex.web l.18756
    ff.).
  - Each whatsit node reaches `out_what`, and a `\write` reaches `write_out` (l.18820,
    l.18961, l.36149-36183), *inside* that traversal [R].
  - §3.4 lists `line_break`, `hpack`, `vpack`, `mlist_to_hlist` and `build_page` as
    traversals that are `Stuck` until AI-9, but **not `ship_out`**. Yet the `Copy` lists of
    §2.2 are expanded exactly there.
  - **Consequence for AI-0c:** part (3), the hand application, must state that it assumes
    an AI-9 abstraction of `pdf_ship_out`. Otherwise every witness that ships a page is
    Outside, and the KILL line would fire on a gap that AI-0b and AI-9 already own.

Minor: the report's theorem uses `ProvenReady`/`ProvenNotReady`, but its `decide` returns
`Ready`/`NotReady`/`Outside`. `AI0c.v` uses one set of names (`KReady`, `KNotReady`,
`KOutside`).

## 4. Commands and output

```
cd docs/v27/spike/ai/ai0c && ./build.sh
```

Output (abridged; the full text is `~/.cache/lp-ai0c/build-output.txt` on the machine that
built it):

```
The Coq Proof Assistant, version 8.18.0
compiled with OCaml 5.2.0
ok ../../h2/coq/Syntax.v
ok ../../h2/coq/Values.v
File "./Interp.v", line 698, characters 0-1007:
Warning: To avoid stack overflow, large numbers in nat are interpreted as
applications of Init.Nat.of_num_uint. [abstract-large-number,numbers,default]
ok ../../h2/coq/Interp.v
ok AI0c.v
… (Check.v prints the type of each statement) …
Print Assumptions h1_retry / nopages / third_pass / oscillating / outside_later:
  Closed under the global context            (each of the five)
Print Assumptions static_decider_exact_stmt:
  Axioms: PrimInt63.*, PrimFloat.*, PArray.*  (Coq's primitive types, used by Values.v)
ok Check.v
statement mentions: 36
ALL OK
```

The `build.sh` gate refuses any `Admitted`, `admit`, `Axiom`, `Parameter`, `Hypothesis` or
`Conjecture` in `AI0c.v`. Its pattern was tested on a known positive (2 of 2 lines
matched) before use, because of the macOS search trap the project memory records.

## 5. What this does not do

- No proof of any statement. AI-7, AI-1, AI-2 and AI-3 own those.
- No grading. Part (2), the witness battery, waits for OPEN-128.
- No hand application. Part (3) needs F20's explicit assumption first.
- The statements were checked against the engine's Coq types, and against pdfTeX's source
  for F3, F7, F14, F15, F19 and F20. They have not yet had an independent adversarial
  review: requested before anything lands.
- `Interp.v` on `spike/v27165-boundary` extends `Values.v`'s `io` record (35 lines). The
  statements use `io` only through `with_fs`, `io_fs` and `io_char_signed`, so porting
  them means updating `with_fs` and `io_agree` to the new fields.
