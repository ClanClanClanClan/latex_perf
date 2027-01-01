# ADR-015 — The proven tier is static, real-time and engine-free, built on a Coq translation of the pinned pdfTeX

**Status:** Accepted (2026-09-29). **Deciders:** maintainer (owner).
**Extends:** ADR-012 (its goals, verdict type, oracle and exit codes are unchanged). It
replaces the *mechanism* by which names enter the proven tier: the per-name signature/contract
admission of OPEN-116/OPEN-122 is stopped.
**Design basis (historical drafts, committed verbatim):**
[`drafts/ADR-013-draft-R-EFFECT.md`](drafts/ADR-013-draft-R-EFFECT.md) and
[`drafts/ADR-014-draft-interpreter.md`](drafts/ADR-014-draft-interpreter.md).
**Tracking:** OPEN-123 (the foundation spike); OPEN-129 (the abstract-interpreter scoping); OPEN-130 (the product track). **First result:** [`docs/v27/spike/H1-report.md`](../spike/H1-report.md).
**Results of record:** § "H.1 result" and § "H.2 and H.3 results" below; H.5 per E12.

Evidence tags as elsewhere: **[M]** measured, **[R]** read from a source, **[I]** inferred.

## Context

- The per-name **command-signature track** (M1 slice 2, OPEN-120: each command attested by solo
  probes under the oracle, then admitted by its signature) failed adversarial review four rounds
  running, each time on a composition hole the previous round had missed. This is the track the
  owner was asked about ("The command-signature track (the running dynamic workflow) has failed
  review 4 rounds running on composition holes. Stop it?", 2026-09-29 06:12:50Z). The holes, as
  the assistant summarised them to the owner at 06:12:44Z (the summary names findings from rounds
  1–3 only):
  - round 1: commands that swallow the next token;
  - round 2: the mode a command leaves behind, and fragile commands inside moving arguments;
  - round 3: `x \section{a}\par\unskip x`, where whether `\unskip` is allowed depends on what is
    already on the page;
  - also round 3: `\label` stores a counter's printed form, and `\ref` makes it fatal on a later
    pass (the 27th `enumii` item gives "Counter too large").

  The corrections are recorded on the unmerged branch `feat/v27165-contract-signatures` (last
  commit `1224b4b7`): C-82 (a probe that saw one way of taking a token; a typing witness that
  toggled the mode it tested) and C-90 (each use attested in isolation, so what a use leaves
  behind was never attested). Every one of these holes was in *our model* of how commands
  compose, not in pdfTeX.
- Corroborating, from a different track: step 2 slice A of the hand-modelled L_S0 kernel
  (OPEN-122, branch `feat/v27165-strict-args`, unmerged) had its own review rounds find capacity
  and closure holes: C-92, C-94, C-96, C-98. Slice A is not stopped by this ADR (D4).
- On 2026-09-29 the owner restated the goal: "the goal is yet again PERFECTNESS: we need to
  provably declare compilation if and only if it will compile (within a subset of latex where
  thsi [sic] can be done). So no shortcuts, no bandaids, only perfect and durable solutions."
- Two architectures were then designed to the same depth, as the owner asked ("Design both,
  then decide"):
  - **ADR-013 draft, R-EFFECT.** Per-command behaviour programs, derived from a static read/write
    and error-site census of each name's code plus traced probes; a multi-pass semantics; per
    document configuration attestation. Its trusted base grows with every package (a complete
    static analyser of TeX macro code, representative probes).
  - **ADR-014 draft, a verified interpreter.** Translate pdfTeX's own tangled program into Coq
    mechanically, load the real `pdflatex.fmt` as data, and decide by execution. It has one
    fixed premise (`FaithfulEngine`, per engine revision, image and architecture). Its own §10.3
    pointed out the cost: it is, in effect, pdflatex re-run inside Coq, estimated 10–60x slower
    than pdfTeX [I], so it complies with ADR-012 decision 3 ("never compile the body") only in
    wording unless the purpose of that decision is stated.

## Decision

The owner answered four questions in the working session (recorded answers, UTC timestamps of
the session transcript `6724887f`; item 1 below holds two of them, the architecture and the
signature track, so three items carry four answers):

1. **2026-09-29 07:14:57Z — architecture:** "Design both, then decide". **Signature track:**
   "Stop it now". The per-name signature workflow is stopped; its branch is kept for its measured
   composition holes and is never shipped as a basis for PROVEN verdicts (its last commit is
   `1224b4b7`, "WIP (STOPPED, do not merge)", on `feat/v27165-contract-signatures`).
2. **2026-09-29 07:52:26Z — what the proof is for:** "Static, real-time, engine-free". The
   option, verbatim: *"The proven verdict must come WITHOUT running pdflatex on the document
   (fast, per keystroke, works where TeX isn't installed). Build the synthesis: translate pdfTeX
   into Coq as the fixed foundation, derive proven command summaries offline by sound abstract
   interpretation, keep the fast static kernel for real-time decisions."*
3. **2026-09-29 07:52:26Z — the spike:** "Yes, start the spike". The option, verbatim: *"Run
   steps H.1–H.6 with their kill criteria; report before any further architecture commitment."*

What this decides, and what it does not:

- **D1. Purpose.** A PROVEN verdict is static: it is computed without running a TeX engine on the
  document, fast enough for keystroke use. This is the reason behind ADR-012 decision 3 and it is
  now stated. ADR-014's "decide by executing the whole document in Coq" is therefore **not** the
  product; it is the foundation.
- **D2. Architecture: the synthesis.**
  - *Foundation.* pdfTeX's program, from the exact source revision of the pinned binary,
    mechanically translated into Coq (ADR-014 draft §2: `tie` + `tangle` of `pdftex.web` and its
    change files, the tangled Pascal translated statement by statement under a small reviewed
    semantics `PS`). The one premise about the world is `FaithfulEngine`, fixed per (engine
    source revision, image digest, architecture). It replaces `Faithful` over the hand-written
    relation `Runs`.
  - *Admission, offline.* A Coq-proven **sound abstract interpreter** over the translated engine
    symbolically executes a command's *real* definition (from the pinned format and the
    package's own code) and produces a summary whose soundness is a theorem, not a trusted
    analysis. This happens when a configuration is set up, not per keystroke.
  - *Decision, real time.* The fast static kernel (`proofs/Strict`, extracted) decides the
    document using only proven summaries.
  - *Boundary.* Anything the abstract interpreter cannot summarise soundly, and any combination
    it cannot cover, is **outside the tier**, never guessed.
- **D3. The foundation spike is funded**: ADR-014 draft §9, "(H) Feasibility spike (≈ 2 weeks of
  agent work)", the plan the owner approved with "Run steps H.1–H.6 with their kill criteria" (the
  question put was "Fund the 2-week foundation spike", 07:40:16Z). The days, pass criteria, kill
  criteria and fallbacks below are the draft's, verbatim; the work column is summarised:

  | step | days | work | pass criterion | kills the approach if (fallback) |
  |---|---|---|---|---|
  | H.1 | 1–2 | identify the exact source revision of the pinned binary; build it; confirm `INTEGER_TYPE`, `GLUERATIO_TYPE`, `-ffp-contract` | the reference build's logs and `.aux` equal the pinned binary's on 200 corpus documents (PDF modulo `/ID`) | the revision cannot be identified, **and** no revision reproduces the logs. Fallback: pin the reference build as the new oracle (an ADR-012 decision-7 change) |
  | H.2 | 3–6 | translator for the Pascal subset → Coq AST; `PS` as a fuelled interpreter; closure compiler; extraction | 100 % of procedures translated; Coq accepts the term; the extracted binary runs INITEX to the `*` prompt | the Coq term or its extraction is intractable (> 2 h compile or > 16 GB). Fallback: split the program into per-part modules, or emit a shallow embedding with a generated reflection lemma |
  | H.3 | 7–8 | load the real `pdflatex.fmt` in the model; round-trip `store_fmt_file`; meanings of the kernel names; locate F7's byte difference | round trip byte-exact; meanings byte-identical to the contract generator's; F7 explained | the load cannot be made exact within the spike |
  | H.4 | 9–11 | reproduce all L_S0 evidence, ADR-013's ≈ 50 measured documents and the owner's composition cases in the model | verdict, message and `l.N` agree with the recorded oracle grades on 100 %, or every disagreement is traced to a stubbed external | disagreements traced to the *translated* code keep appearing after 3 fixes: the translator or `PS` is wrong in a way that is not converging |
  | H.5 | 12 | speed: the one-line document, the 12-page synthetic paper, a 40-page corpus paper; cold and from a preamble snapshot | ≤ 60× pdfTeX per pass | > 200× with no profile-guided fix in sight. Fallback: a verified-refinement fast interpreter becomes its own project |
  | H.6 | 13–14 | co-simulation: a digest change file in the reference build; step-by-step comparison on 20 documents | the first divergence (if any) is localised to a unit automatically | the digest cannot be made to match on a *correct* model (hidden C state not in the translated globals) |

  The spike reports before any further architecture commitment.
- **D4. The per-name signature track is stopped** (answer 1). As a consequence (derived, not a
  separate question put to the owner): OPEN-122's slices B–D of ADR-012 step 2 are **frozen**
  pending the synthesis. The L_S0 kernel on `main` stays as it is: the synchronous fast path and
  regression evidence. Slice A (branch `feat/v27165-strict-args`, not merged) is unaffected by this
  ADR; whether it merges is decided on its own review.
- **Not decided here** (ADR-014 draft §12, still open): O-9 (restricted `\write18`); O-7's exact
  wording of the trusted base. (O-5, the clock — quantify verdicts over the date and the random
  seed, or change the oracle to a forced date — was listed here; it was decided on 2026-10-05 by
  E10 below.) O-8 (accept a reference build as the oracle if the
  revision cannot be identified) is moot after H.1: see below. Everything still open as of
  2026-11-03, including the ADR-014 questions never cited here, is listed in § "Open, not decided
  (as of 2026-11-03)" below.

## Owner decisions of 2026-09-30 (after the H.1 report)

This section is the one place of record for these decisions. Other documents (OPEN-123,
OPEN-124, the CHANGELOG) point here. Where a decision answers an open question of the ADR-014
draft §12, the O-n id is given; otherwise none exists and none is invented.

- **E1. The Pascal "Stuck" rule is ACCEPTED.** Arithmetic that pdfTeX's Pascal semantics leave
  undefined (signed overflow, division by zero or INT_MIN/−1, out-of-range real→integer
  conversion) stops the run in `PS`: the document is **outside the tier**, never assigned a
  verdict. This is the reading H.1 proposed for H.2 (§H.1 result above, report §5.4). It needs no
  per-architecture model for those operations. It settles, for this class, part of what O-7's
  trusted base must name (the implementation-defined classes, `char` signedness and FMA
  contraction, remain parameters of `FaithfulEngine` per architecture, as above).
- **E2. The CPU architecture IS part of the oracle's identity.** A PROVEN verdict names its
  architecture, and graders must not compare grades across architectures (C-103: the same image
  digest gives different exit codes on aarch64 and x86_64). This makes the per-architecture
  `FaithfulEngine` of D2 and O-7 binding on the oracle as well as on the proofs. It amends
  ADR-012 decision 7 (the digest-pinned oracle) by adding the architecture to the pin.
  **Implementation is a later oracle PR**; until it lands, nothing in `_oracle.py` or the
  artefacts enforces it. *Implementation note (2026-10-02, OPEN-126, branch
  `fix/v27165-oracle-arch`; not a new decision):* the architecture of record is aarch64
  (`_oracle.ARCH_OF_RECORD`); the oracle refuses to grade on any other; every oracle block
  recorded in a tracked JSON file must name it (`check_oracle_pin.py` DISCOVERS every such block
  and fails one that is unregistered or of another architecture; until review round 2 it checked
  a hand list of 15 and missed the L_S0 bytes evidence, the contracts and the re-grade diffs,
  C-127), so a recorded grade and a live one are of one architecture by construction; the
  comparers check it again on the recorded side (`require_same_oracle`; `gen_contract.py probes`
  and `check_contracts_reproducible.py` compare a contract pin's image, architecture and format);
  and CI's `tex-oracle` job runs on a native arm64 runner, which `check_oracle_pin.py` also
  enforces. Choosing aarch64 for CI (rather than keeping amd64
  with per-architecture baselines) is put to the owner in OPEN-126. *Decided 2026-10-05: E9
  (aarch64; no per-architecture baselines).*
- **E3. Native amd64 confirmation: approved, not yet run.** [⚠ Banner 2026-11-03: superseded; it was RUN on
  2026-10-02, see "E3 status" under the decisions of 2026-10-05.] The owner approved confirming the
  emulated amd64 evidence of H.1 by a one-off GitHub Actions job on the spike branch. That job has
  not been created or run: adding the workflow awaits the owner's permission. Until it runs, all
  amd64 evidence stays emulated and OPEN-123 lists the confirmation as open.
- **E4. Speed: no optimisation funding yet.** The spike's speed measurements so far (≈150–300×
  pdfTeX, taken at a machine load average of 57–114, so not a speed measurement a decision can
  rest on) fund no optimisation work. Speed is re-measured on a quiet machine with a real
  document during H.3. H.5's pass and kill criteria (D3's table: pass at ≤ 60× per pass, kill
  above 200× with no profile-guided fix in sight) are **unchanged**.
- **E5. Step 2 (ADR-012 step 2, slice A, branch `feat/v27165-strict-args`) is PARKED**, as
  OPEN-124 already records. This is the answer to the slice-A part of O-10: the branch is kept as
  a backup and does not merge; capacity limits are to be derived from the translated engine
  (Consequences, first bullet), not modelled by hand.

## Owner decisions of 2026-10-05 (after the H.3 checkpoint 1 report)

Same rule as above: this is the one place of record. The H.3 report and its evidence are on
branch `spike/v27165-engine-translation`, at `7d927b5f:docs/v27/spike/H3-report.md`.

- **E3 status (no new decision).** The native amd64 confirmation approved in E3 was RUN on
  2026-10-02 on GitHub-hosted x86_64 runners (`spike-native-amd64.yml`, branch
  `ci/v27165-native-amd64`, PR #630 into the spike branch). It CONFIRMS every committed H.1
  architecture probe. For H.2's differential it confirms 176 of 178 rows and REFUTES 2: at
  `t205` and `t208` the committed emulated amd64 exit code was qemu's, not the binary's (C-113 on
  that branch). E3's "not yet run" is superseded by this line.
- **E6. H.3's "round trip byte-exact" means MODEL = BINARY.** The pass clause is met when the
  model's run, given `pdflatex.fmt` and dumping again, is byte-identical to the pinned binary's
  run of the same input: terminal output, log and the dumped format stream. It does **not** mean
  that dumping a loaded format reproduces the loaded file (`store(load(x)) = x`). The pinned
  pdfTeX does not satisfy that reading either: its re-dump appends the strings created by the run.
  The difference between the re-dumped and the shipped format must still be **fully explained**,
  byte by byte, by decoding the format beyond the string pool. "Not yet decoded" is not an
  explanation.
- **E7. `_oracle.py` gets a measurement entry point.** It must provide terminal input, an explicit
  architecture and the clock shim, so that every run of the pinned binary goes through the pinned,
  checked oracle and `check_oracle_pin`. That includes the binary side of the spike's H.2 and H.3
  evidence (today a quoted recipe) and of H.4 and H.6. It builds on E2's implementation (OPEN-126,
  branch `fix/v27165-oracle-arch`) and lands after it.
- **E8. Memory: measure before funding.** No new heap representation is funded yet. The model's
  full meaning dump (H.3's remaining clause) is first run once on a GitHub-hosted runner. The
  repository is public, so `ubuntu-latest` is documented as 4 vCPU / 16 GB; the job records what
  it actually got. The run records the peak memory, time and result. Whether the remaining heap
  growth (C-112 on the spike branch) is an H.5 matter is decided on that measurement.
  Profile-guided fixes of the kind already made stay within the spike's scope (D3, H.5's kill
  criterion).

## Owner decisions of 2026-10-05 (continued)

Same rule as above: this is the one place of record. Both decisions answer owner questions that
OPEN-126 (branch `fix/v27165-oracle-arch`) put; the evidence they rest on is that row's.

- **E9. The architecture of record for grading is aarch64.** CI's required `tex-oracle` job runs
  on GitHub's `ubuntu-24.04-arm` runner. No per-architecture baselines are kept.
  *Chosen over:* keeping amd64 CI with per-architecture baselines.
  *Rationale (the evidence and argument of OPEN-126, which the owner was shown; no other reason
  is of record):* E2 forbids comparing grades across
  architectures, and every graded artefact was recorded on aarch64 (all 15, MEASURED in OPEN-126),
  while CI had graded on amd64 since #617 (C-119). Keeping amd64 CI with per-architecture
  baselines would first need a native amd64 grade of every fixture set.
  *Author's note, NOT a reason the owner was shown (added by the recording agent, 2026-10-05):*
  per-architecture baselines are two baselines to keep in step at every oracle-baseline change;
  one architecture means one baseline, and a CI grade and a local grade are then the same
  comparison.
  *Author's note (review round 2 of OPEN-126, 2026-10-05):* "all 15" was the hand list
  `check_oracle_pin.GRADED`. The gate now discovers every recorded oracle block. There are 40, in
  36 files, and every one is aarch64 except the pinned host diagnostic, which is no grade
  (C-127). The rationale shown to the owner holds for all of them.
  *Consequence:* this makes OPEN-126's choice of `ubuntu-24.04-arm` and
  `check_oracle_pin`'s refusal of any non-arm64 `tex-oracle` runner **binding**; E2's
  implementation note no longer awaits the owner. E3's one-off amd64 confirmation is unaffected:
  it measures the difference between the architectures, it does not grade.
- **E10. O-5 (the clock) is ADOPTED TOGETHER WITH E7's clock shim, in one change: grading runs
  with every run-dependent input fixed.** Contracts are regenerated accordingly. Date-dependent
  names are found by explicitly VARYING the fixed clock, not by relying on the real clock.
  *Chosen over:* (i) adopting `FORCE_SOURCE_DATE` alone now; (ii) quantifying verdicts over the
  dates (O-5 option (a)).
  *Rationale (the evidence and argument of OPEN-126 (d), which the owner was shown; no other
  reason is of record):* under `FORCE_SOURCE_DATE=1` 0 of 600
  sample rows moved (MEASURED, OPEN-126 (d)), but `FORCE_SOURCE_DATE` alone does not fix every
  run-dependent input: it does not pin `\pdfrandomseed`, `\pdfelapsedtime` or
  `\pdffilemoddate` (MEASURED 2026-09-29,
  `check_strict_kernel.py` R-CLOCK), so under it a grade would still not be a function of the
  input bytes; adopting it also changes how `gen_contract.py` finds the kernel's date-dependent
  names, so every contract is regenerated; and only the 600 sample rows were measured under it
  (OPEN-126 (d) (i)-(iii)). E7's clock shim could fix the seed and the timers as well as the date
  (OPEN-126 (d) (iv)). The question put to the owner marked the combined option ("date, seed and
  timers at once") as recommended. OPEN-126 (d) made no argument against quantifying over dates
  (option (ii)); no reason for rejecting it is of record.
  *Author's notes, NOT reasons the owner was shown (added by the recording agent, 2026-10-05):*
  adopting `FORCE_SOURCE_DATE` alone now would be one oracle-baseline change, and fixing the rest
  of the run-dependent inputs later a second; and the H.1 pass criterion was met only with the
  clock fixed (§ H.1 result).
  *What this means for the implementation (derived, not separate decisions):* the change is ONE
  oracle-baseline change, made by a follow-up track, not by OPEN-126's branch; until it lands
  `_oracle.PROTOCOL_CLOCK` stays `real` and nothing on `main` fixes the clock in grading. Its
  whole scope (the class census, E7's measurement entry point, the clock in the oracle's identity,
  run-start stamping, the `_oracle.py` comments, varying the fixed clock in `gen_contract.py`, the
  re-grade and regeneration, the `GRADING_CODE_PENDING` producers, CI's tmpfs) is ONE ledger row,
  **OPEN-128** in `docs/v27/PROJECT_STATE.md`, and is not restated here.

## Owner decisions of 2026-10-06

Same rule as above: this is the one place of record. E11 was decided on 2026-10-05 and its
outcome is recorded here. E12–E15 were approved by the owner on 2026-10-06 ("ok, go") after an
audited recommendation: the assistant's re-audit of its own first recommendation (a working
note, not committed; its errors are C-130). The spike's code and evidence are on branch
`spike/v27165-engine-translation`; a file cited as `67ca47df:path` is on that commit (the
branch tip when this was written), not on `main`.

- **E11. A time-boxed heap-representation fix was funded (decided 2026-10-05; outcome recorded
  now).** This is the "profile-guided fix" that H.5's kill criterion allows for (D3). Its terms, as
  recorded at `67ca47df:docs/v27/spike/H5-heap-design.md` (lines 4–9): stage 1, profile and
  design, by the end of 2026-10-06; stage 2, implement and measure, by the end of 2026-10-10;
  "if at the end of the box no representation gives memory that does not grow with the work done
  and a speed at or below 200× pdfTeX on H.5's documents, H.5's kill criterion fires". E8's "no new
  heap representation is funded yet" is superseded by this line. *Outcome* (stage 1: spike commits
  `b9ea746c`, `ee148dcc`; stage 2: `b330a029`, `b3c05b38`, `284ef72c`; E8's runner measurement:
  `67ca47df`; the details are at `67ca47df:docs/v27/spike/H5-heap-design.md` §8 and
  `67ca47df:docs/v27/spike/H3-report.md` § "H.5 stage 2"):
  - **B2 is the model build.** The ten members of the interpreter's fuelled mutual block in
    `67ca47df:docs/v27/spike/h2/coq/Interp.v` were restructured at the source, so that no
    extracted closure holds a state across a call. Each member, and `Main.run`, is proved equal
    to its pre-B2 definition (`67ca47df:docs/v27/spike/h2/coq/RefInterp.v`) by `reflexivity`, in
    `67ca47df:docs/v27/spike/h2/coq/B2Equiv.v`, with no axiom. `Extract.v` (the realizers),
    `driver.ml`, `Boundary.v`, `Values.v`, `Main.v` and the translator are unchanged: **the
    trusted base is unchanged**. B2 adds no realizer; T1, T2 and candidate A's in-place array are
    not in it.
  - **Memory is flat**, apart from the I/O residual [M]. Before B2 the full meaning dump grew by
    ≈ 3.1 MB per name and was killed at ≈ 14.5 GB at 4,000 names on a 16 GB GitHub runner. On B2
    the full 23,519-name dump peaks at 2.46 GB locally and 2.47 GB on the runner; what still
    grows is the I/O lists (≈ 15 kB per name locally, ≈ 43 kB per name between 2,000 and 4,000
    names on the runner). B2's memory property is tested, not proved: a standing retention check,
    whose static half is required because its dynamic half catches only 5 of 10 single-member
    reverts (C-150 on the spike branch).
  - **The full 23,519-name meaning dump on the B2 model build is IDENTICAL to the pinned binary**
    [M], `meanings_sha256` `4879fa65…` (the contract's digest): locally (macOS arm64, 2,673 s CPU,
    `67ca47df:docs/v27/spike/h5/evidence/stage2/fulldump/compare.json`) and on GitHub run
    37397064131 (x86_64, OCaml without flambda, 2,475 s CPU,
    `67ca47df:docs/v27/spike/h3/evidence/meanings/run3-37397064131/`). H.2's INITEX evidence, the
    178-input differential and the round trip (`55629ae0…`) are unchanged on the B2 build.
  - **Speed was NOT fixed.** B2 removes retention, not the cost of the integer conversions, and
    no profile-guided fix to ≤ 200× is in sight (E12).
- **E12. H.5: the meaning-dump proxy counts as H.5's evidence** (H5-heap-design §6, owner
  question 1, option (a)). H.5 is therefore recorded as **killed on the proxy by owner ruling
  (H5 Q1(a))**. The re-audit's corrected wording, which this records: *"The only legitimate form
  is 'killed on the proxy by owner ruling (H5 Q1(a)), A+T1+T2 build'."* Every figure is labelled
  by its build (D3's lines: pass at ≤ 60× pdfTeX per pass, kill above 200× with no profile-guided
  fix in sight):
  - *A+T1+T2 profiling build* (in-place arrays plus the conversion realizers; not a model build;
    a profiling build in E14's sense): **818×** on the whole dump, **≈ 1,540×** marginal
    per name, **59×** on the format load, **122×** at 1,000 names
    (`67ca47df:docs/v27/spike/h5/evidence/fair/fairtable.txt`, interleaved medians). On this build
    the format load and the 1,000-name run are under the kill line; the marginal cost and the
    whole dump exceed it.
  - *B2 model build*: **≈ 11,700×** on the whole dump (2,673 s CPU against the binary's 0.229 s
    median; one run, under a load average of up to 283, not interleaved rounds), and **≈ 315×**
    on the format load (≈ 35.3 s CPU at the end of the load in a retention-probe run of the B2
    build, `67ca47df:docs/v27/spike/h5/evidence/stage2/retprobe/B2-p50/probes.txt`, against the
    binary's 0.112 s median; this ratio is computed by the re-audit and not committed on the spike
    branch).
  - *No profile-guided fix in sight*: H5-heap-design §3.4 estimates every further change together
    at ≈ 370× central and ≈ 150× generous, relative to A+T1+T2 [I, from measured profile shares];
    only the generous case crosses 200×, and only with all four changes at once, which is the
    fallback project (E13).

  What this is **NOT**:
  - it is **not** a measurement on H.5's three documents (the one-line document, the 12-page
    synthetic paper, a 40-page corpus paper), which cannot run in the model yet: a pass reaches
    externals that are Stuck (43 of 188 are modelled), so they wait on the C boundary model
    (OPEN-123). On A+T1+T2 the proxy predicts the one-line document near 60× [I];
  - E4's re-measurement "on a quiet machine with a real document" was **not done**;
  - the ruling **replaces waiting for E11's box** to end on 2026-10-10. It does not apply H.5's
    criterion on its own conditions.
- **E13. The fallback is NOT funded now.** D3's fallback for H.5, "a verified-refinement fast
  interpreter becomes its own project", is a **new funding decision**, not a continuation of the
  spike. It is costed on record at verified-compilation scale: H5-heap-design §3.4 puts the model
  at ≈ 370× central and ≈ 150× generous after every profile-guided change, so ≤ 60× is reachable
  only by code generated from the IR with a verified compilation, "a research project of its own"
  (and the ADR-014 draft §10.2(4) called a proved-equivalent fast interpreter "a CompCert-sized
  proof effort"). It is **deferred until the abstract interpreter is scoped**. Its criteria are
  then pre-registered from the needs measured by that scoping: the cost and turnaround of the
  evidence, and the first-verdict latency on a new configuration. The model stays the
  specification.
- **E14. Realizer policy: evidence builds add NO new unverified realizer rows.**
  - T1 and T2 (the conversion and `Z` realizers) are allowed **only in profiling builds that are
    tagged as such in their provenance**. A gate must refuse evidence from such a build. That gate
    is **not yet implemented**; it is to be implemented later on the spike branch.
  - Zero-trust steps are allowed, e.g. emitting the IR's integer literals as `Z`
    (`67ca47df:docs/v27/spike/H5-heap-design.md` lines 639–642; it repeats H.2's size
    measurement).
  - A PrimInt63 re-expression is **scoped to i32 arithmetic**. TI64, 64-bit words and double bit
    patterns are out of its scope. Its stdlib spec Axioms would join `Print Assumptions`, and
    zarith stays, so the trusted base does not shrink. It is **deferred**.
- **E15. CI grading uses ONE launch definition**: the `ContainerOracle` invocation
  (`scripts/tools/_oracle.py`), run from the arm64 runner host, which already runs Docker
  (`tex-oracle.yml` runs `docker run` on the host; it is not a job container).
  - The in-image grading `docker run` steps of `tex-oracle.yml` and the native grading branch of
    `scripts/tools/_oracle.sh` are **retired**. `NativeOracle` is kept **only as a non-grading
    class** (`HostDiagnostic`'s base and a comparator).
  - The claim is **"one configuration by construction"**, NOT "identical platform". The platform
    residuals are enumerated and are to be measured: the work-root file system (case- and
    Unicode-insensitive locally, virtiofs over APFS, against case-sensitive Linux in CI; the
    local insensitivity is measured, `_oracle.py`'s "ONE FILE, MANY NAMES"; whether it changes
    any real document's grade is not), the kernel, CPU speed against the wall-clock timeout,
    memory, and disk.
  - **OPEN, pending that measurement:** O3.2 (grades of record come only from CI) or O3.3 (a
    VM-local Linux work root for local grading).
  - E15 **supersedes OPEN-128 item (9)** ("match the container's options"): native work
    directories are on the in-image `/tmp` tmpfs and the container's are on the bind mount, so
    matching mount flags cannot make the two configurations equal.
  - Per the approved recommendation it is implemented inside OPEN-128's single re-grade (it
    changes grading code, so it needs a full re-grade, which that row already carries). Nothing on
    `main` implements E15 yet.
- **Open, not decided: O1.2**, a per-configuration preamble snapshot, dumped offline by the
  pinned binary and loaded through the format-load path whose exactness H.3 established. It needs
  an owner ruling on the clause "works where TeX isn't installed" of the owner's 2026-09-29
  answer (Decision, item 2), to be informed by the abstract-interpreter scoping.

## Owner decisions of 2026-10-06 (continued; recorded on `main` 2026-11-03)

Same rule as above: this is the one place of record. These three rulings were in force from the
times below, but until 2026-11-03 they were held only in the working session, the assistant's
memory and `~/.cache` (C-170). Times are UTC, read from the session transcript `1757d56f` (not
committed). The abstract-interpreter scoping they refer to is OPEN-129; its report is on branch
`spike/v27165-ai-scoping`, cited as `b3828c3b:path`, not on `main`.

- **E16. "Cheap tests first."** Asked after the abstract-interpreter scoping was reviewed;
  answered 2026-10-06T20:25:48Z: *"Cheap tests first (Recommended)"*. The option, verbatim:
  *"Before funding any big milestone, run three cheap decisive tests (each a few agent-weeks), each
  with a kill line fixed in advance: (1) can pdfTeX state be reused across different papers'
  configurations; (2) can paragraph line-breaking and box packing be analysed soundly on typical
  text; (3) can multi-pass runs and page output be handled. The C-code modelling, oracle and
  faithfulness work continue in parallel, since every outcome needs them. Decide after the
  tests."* *Chosen over:* "Fund the full research programme", "Re-scope the vision", "Narrow,
  accept tiny coverage".
  - The three tests are AI-0a, AI-0b and AI-0c. **Their PASS and KILL lines are the report's, not
    the owner's:** they are in `b3828c3b:docs/v27/spike/AI-scoping.md` §8.2 (summarised in
    OPEN-129), committed by the scoping agent at 20:26:36Z, 48 s after the owner's answer. On
    that day the owner approved that each test has a kill line fixed in advance, not these
    lines. None of the tests had started by 2026-11-03.
    **Corrected 2026-12-31.** This entry used to say that the lines were never shown to the
    owner. That was wrong. The lines were shown to the owner in a summary table on 6 October
    2026 (21:35 UTC) and were not put to them for approval then. Three parts were not in that
    summary: the second half of the first test's pass line, the third test's stop line, and
    "any stop ends the track". The owner approved the lines on 7 November 2026; the record of
    that ruling is not on this page yet.
  - *Not decided by E16:* whether a cost discriminator (AI-0d) is added, and what route follows
    a KILL beyond E19's rule. See § "Open, not decided".
- **E17. Engine-in-the-loop is not a product.** The owner, 21:04:44Z, on the option "Re-scope
  the vision" of E16's question (*"get exact verdicts by running the pinned pdfTeX offline"*):
  *"In which world would our product be any use if what it does is run latex and say: "uhhhh,
  not compile"?????"*. The owner's message is a question. The assistant answered at 21:06:09Z,
  verbatim: *"In no world. You're right, and I shouldn't have put that option on the menu. Any
  author can already run `pdflatex` and watch it fail. A product that does only that adds
  nothing, and it throws away the one thing you set out to build. I've struck it and saved it in
  memory as a rule: running the engine is only ever an internal tool for measuring and checking
  our own answers, never what the user gets."* The owner never confirmed that restatement; it is
  recorded as the assistant's reading of his question.
  - *Derived, not a separate question:* this extends D1 from PROVEN verdicts to every fallback.
    The scoping report's KILL path (`b3828c3b:docs/v27/spike/AI-scoping.md` §8.2 and §10: on any
    KILL, "ADR-014's product (deciding by executing the document asynchronously)", called "the
    engine-free option") contradicts D1 and E17 and must be corrected before that report merges
    (OPEN-129, C-172).
- **E18. A product track runs alongside the cheap tests.** Asked at 21:06:09Z and again at
  22:09:15Z: whether to add a track for what users would actually notice (real-time speed,
  cause-and-fix diagnostics, measured lint precision) alongside the cheap tests. Answered
  22:11:30Z (00:11 on 2026-10-07 local time, which is why the working notes say 2026-10-07):
  *"yes fir the track"* [sic].
  - The approval covers the track and its three strands. The targets, order and protocol in the
    brief the assistant wrote afterwards (`~/.cache/lp-session-1757d56f/product-track-brief.md`,
    not committed) are the assistant's plan, not owner decisions.
  - The ledger rows are OPEN-130 (the track), OPEN-131 (real time), OPEN-132 (cause and fix) and
    OPEN-133 (lint precision). They do not reuse ROADMAP Track P's ids P1–P4. Until 2026-11-03
    nothing in the track had started; since 2026-11-03 restart track E (branch
    `feat/v27165-p2-baseline`, ledger row OPEN-138 on that branch) is building OPEN-132's
    baseline.

## Owner decisions of 2026-10-21 (recorded on `main` 2026-11-03)

Same rule as above. Times are UTC, read from the session transcript `c40e4af6` (not committed).

- **E19. The vision is fixed and is never re-scoped.** The 2026-10-19 stock-take (not committed)
  had put "continue the research bet or re-scope?" to the owner. The owner, 11:59:19Z:
  *"Also, for the rulings: I refuse to change the project: This is a product that provably
  verifies and tells us in real time, while typing whether a latex document will compile and if
  not, exactly why (plus all the heuristics for things that are best practices or best rules but
  cannot be provably verified)"*.
  - The assistant, not the owner, wrote two consequences at 12:03:05Z, in the message the owner
    answered with *"go and ok"* at 12:05:18Z. They are the assistant's wording, accepted by that
    answer:
    - *"A failed test retires a design route, never the goal. The cost problem stays a real
      problem: the current design predicts 25–45 CPU-hours per new configuration, and real time
      needs far less. It's an engineering problem to solve, not a reason to shrink the product. So
      a cost test (AI-0d) is still worth running early. If it fails, it tells us to look for
      another way to admit commands faster."* (The CPU-hour figure is the scoping report's
      inferred estimate, `b3828c3b:docs/v27/spike/AI-scoping.md` §6.3, not a measurement.)
    - *"'Exactly why' is part of the core product, so diagnostics with cause and location (P2)
      belong on the main line, not a side track."* "P2" there is the product track's
      cause-and-fix strand, OPEN-132, not ROADMAP Track P's row P2.
  - *Derived, not put to the owner:* two outcomes are excluded because they change the project:
    re-scoping now (the stock-take's §8 item 1 (c)), and stopping the proven-tier build while
    keeping the translated engine and boundary as "a verified oracle and research asset" (§8
    item 2 (c)). Whether E19 also excluded §8 item 2 (a) (narrowing the static proven tier) and
    item 4 (accepting a first tier with a low coverage ceiling) was left open here; the
    assistant's 11:55:29Z recommendation had bundled 2 (a) with 2 (c). **Settled on 2026-11-03
    by E20 (R1):** narrowing is allowed as a stage, never as the destination.
- **Restart tracks A–E authorised (operational, not an architecture decision).** "go" started
  the five tracks the assistant had listed at 12:03:05Z:
  - this record;
  - the OPEN-128 review, then its grading lanes;
  - finishing the boundary differential;
  - the quick fixes;
  - the cause-and-fix (OPEN-132) diagnostics baseline.

  "ok" approved shrinking the spike's scratch directory. The tracks were launched on 2026-11-03
  after the restart steps; the owner's "ok, go" of 2026-11-03T15:36:28Z (coordinating session
  `e5675261`) answered a message that named the launch of tracks A–E as the next step.
  - *What "go" therefore answers among the stock-take's §8 items* (the 12:03:05Z list points to
    the 11:55:29Z message for its items' content):
    - **item 14, answered:** OPEN-128 gets a narrow review of the oracle change first, then the
      grading runs (11:55:29Z: *"OPEN-128: a narrow review of the oracle change first, then the
      grading runs."*);
    - **item 19, answered:** pin the CI runners to `ubuntu-24.04` (11:55:29Z quick fixes:
      *"pinning CI runners to `ubuntu-24.04`"*);
    - **item 20, answered in part:** close the 24 stale `proof-regression` issues (*"closing 24
      stale issues"*). Enabling Dependabot and secret scanning, and deleting or untagging ghcr
      `:v27.1.63`, are NOT ruled.
    - The same quick-fix list also holds the README Docker command and the silent CI cache
      failures; the scope of the P2 baseline is the five words *"the P2 diagnostics baseline"*
      (12:03:05Z), nothing more (see OPEN-132).

## The spike's time boxes (facts recorded 2026-11-03; no decision)

- **E11's box expired on 2026-10-10 and nothing recorded it.** E11 set stage 2 to end by the end
  of 2026-10-10. E12 (2026-10-06) had already replaced waiting for the box, so the expiry changed
  no verdict: memory is flat on B2, speed was not fixed, and H.5 stands killed on the proxy (E12).
  No working branch moved between 2026-10-06T22:05Z and 2026-11-03
  (`git for-each-ref --sort=-committerdate refs/remotes/origin`, read 2026-11-03), so no branch
  records the expiry either. E11 is closed by E12; nothing was extended (C-171).
- **D3's spike has overrun.** D3, accepted on 2026-09-29, funded "≈ 2 weeks of agent work" for
  H.1–H.6 and requires that "the spike reports before any further architecture commitment".
  As of 2026-11-03, 35 calendar days later:
  - H.1 and H.2 have passed;
  - H.3 has no "PASSED" recorded;
  - H.5 is killed on the proxy (E12);
  - H.4 and H.6 have not started (§ "H.2 and H.3 results");
  - no consolidated spike report exists;
  - no extension of D3 is recorded.

  E11–E18 were decided without that report. Whether to extend D3 with a date or to require the
  consolidated report before any further commitment is **NOT decided** (stock-take §8 item 11).

## Owner decisions of 2026-11-03 (the assistant's recommendations, adopted by the owner)

Same rule as above: this is the one place of record. Times are UTC, read from the coordinating
session's transcript `e5675261` (not committed). **Provenance, exactly:** the owner asked at
17:43:50Z, verbatim: *"EWHat are the answers leading to the best product for the orginal vision?
Ultrathink"* [sic]. The coordinating assistant answered at 17:48:15Z with five recommendations,
R1–R5 below. At 17:54:13Z the owner replied, verbatim: *"Yes to run docker builder prune and
listing the images. And I asked best recommendations for perfect project concerning your other two
questions"*. The assistant read that reply as adopting R1–R5 (17:54:53Z: *"I'll take it that
you're adopting my recommendations as the answers to the open questions"*). So R1–R5 are **the
assistant's recommendations of 2026-11-03, adopted by the owner**. Their wording is the
assistant's, never the owner's.

- **E20. R1–R5 are adopted.**
  - **R1. Narrowing the proven tier is allowed as a stage, never as the destination** (stock-take
    §8 items 2 (a) and 4). *Item 4:* a narrow first proven tier is accepted (its coverage ceiling
    is OPEN-129's estimate, not restated here) under four conditions:
    1. the stated goal stays every paper;
    2. the tier is exact inside its contract, and everything else is Outside;
    3. papers outside the tier still get the heuristic tier plus cause-and-fix (OPEN-132);
    4. proven-coverage growth is the tracked progress number, with dated milestones.

    *Item 2 (what a discriminator KILL leads to):* 2 (a), narrowing temporarily, TOGETHER WITH
    2 (b), strengthening the heuristic tier, while a replacement route to the same goal is
    scoped. 2 (c), stopping the proven-tier build, stays excluded under E19. This settles E19's
    open question about 2 (a) and item 4.
  - **R2. Cause-and-fix (OPEN-132) may NOT use sample 3, for anything:** no baseline, no design,
    no scoring. Sample 3 stays sealed for the verdict tier's North-Star measurement (OPEN-119).
    The assistant's supporting reason: sample 3 has too few failing documents for P2's floors
    (its counts are in PROJECT_STATE §1's generated block).
  - **R3. P2's out-of-sample sets.**
    - Frame offsets 920–1999 of the real-paper frame (sorted by `sha256(arxiv_id)`) are designated
      P2's held-out set, sealed with the same mechanism as sample 3: no P2 design, triage or
      per-document reading on it; measurement only, aggregate output only. Before sealing, the
      window must be checked unreferenced on every branch: the assistant checked `origin/main`
      only; on 2026-11-03 a narrow search for `--offset` / `"offset"` values in the window found
      none on the spike, OPEN-128 and P2 branches (this record's check, not a full audit).
    - Recorded with it: under the pinned TL2026, arXiv failures are mostly package drift (arXiv
      built these papers on an older TeX Live), which is the publisher's situation, not the
      laptop author's.
    - A second set of NATURAL broken states for authors (for example, public LaTeX repositories
      where one commit breaks the build and a later one fixes it) is to be feasibility-checked
      (about a day). Injected or synthetic errors are for development and regression tests only,
      never for a headline number.
  - **R4. P2's lines** (a change to the pre-registration, before the owner commits it as
    FIXED):
    - every prediction carries a claim tier, CERTIFIED or HEURISTIC, scored separately;
    - CERTIFIED: precision exactly 1.0. One wrong certified claim is a soundness defect, treated
      like a wrong PROVEN: that channel stops and the class is fixed. It is not a statistical
      kill;
    - HEURISTIC: success at precision ≥ 0.95; kill below 0.90, which retires that heuristic route;
    - the floor for any success claim is n ≥ 29 claims (zero errors in 29 gives a one-sided 95 %
      lower bound of 0.90); 59 (bound 0.95) is recorded as the next floor, once the sets can
      supply it;
    - location: TeX's stopping line (`l.N`) is the gold for certified location claims; the CAUSE
      line (for example the `\usepackage` on line 3 when TeX reports line 4) is a heuristic claim,
      scored against gold from two independent labellers;
    - kept: the validity lines that void a run; the recall targets (location ≥ 0.50, cause ≥ 0.80)
      on certified and heuristic claims together; the baseline predicted at zero;
    - the lines stay PROPOSED in the pre-registration's machine block until the owner commits
      FIXED (the scorer's rule); R4 is what the owner has agreed the FIXED values will be. The
      pre-registration is track E's (OPEN-138, branch `feat/v27165-p2-baseline`).
  - **R5. Three fixes are folded into track B's single re-grade** (OPEN-128): the shim fix
    (C-133..C-137, on track B's branch) plus the sample-3 seal in the grading tools (OPEN-139),
    the first-error extraction fix (C-181) and `sha256_tree` seeing symlinked directories (C-182),
    those three ids being track E's, on its branch. The seal in the grading tools keeps a
    MEASUREMENT-ONLY mode for sample 3 that writes the results file but prints aggregates only
    (today `--record` prints each FALSE-READY's id and first error).
  - *Not ruled by E20:* AI-0d and its KILL line (the assistant is to bring a separate
    recommendation), branch clean-up list B, and the rest of the stock-take's §8 not named above.

## Open, not decided (as of 2026-11-03)

Listed here so that nothing pending reads as decided. Item numbers refer to §8 of the 2026-10-19
stock-take (not committed).

- **AI-0d, a cost discriminator** (the stock-take's §8 item 3; the assistant's "ruling 1" on
  2026-10-21 at 11:55:29Z): not ruled. If it is adopted, the owner sets its KILL line before it
  runs; a criterion invented after the measurement is the goalpost risk that H.5 showed. Under the
  assistant's sentence the owner accepted in E19, a failed AI-0d would retire the admission route
  it tests, not the goal.
- **Which replacement route follows a KILL**: E20 (R1) settles the stance (narrow temporarily
  together with a stronger heuristic tier, while a replacement route is scoped; 2 (c) excluded),
  but no replacement route is chosen for any KILL.
- **ADR-014 draft questions never cited by a decision above:**
  - **O-3:** bit-exact pointer-level state, or an algebraic model with separate capacity
    accounts.
  - **O-4:** format loading, either B1 (decode the shipped format) with a B2 cross-check, or B2
    only. ADR-014's B1/B2 are format-loading strategies, not the spike's "B2" model build of
    E11, so E11 does not answer O-4.
  - **O-6:** fix ADR-013's D-1 (the stale PDF across passes) first.

  O-7 and O-9 stay open as listed under Decision. O-1, O-2 and O-11 are answered in substance by
  D1, D2 and D3, and O-10 by D4 and E5; O-5 is decided by E10; O-8 is moot after H.1.
- **O1.2** and **O3.2 / O3.3**: open, as recorded under E15.
- **May AI-0c run before OPEN-128's fixed clock lands?** (item 12): not ruled.
- **The rest of the stock-take's §8** is not ruled. The exceptions:
  - E19 settles item 1 against re-scoping;
  - "go" (2026-10-21T12:05:18Z) answers item 14, item 19 and part of item 20 (see "Restart
    tracks A–E authorised" above);
  - E20 answers items 2 and 4 (R1) and item 16's sample-3 sub-question (R2); E18 and the
    restart tracks start item 16's track, while its other sub-questions stay open (see OPEN-130);
  - item 21 (disk) was approved by "ok" at 2026-10-21T12:05:18Z and carried out outside the
    repository: the spike's scratch directory was shrunk on 2026-10-29, and its two remaining
    rebuildable debugging directories were deleted on 2026-11-02 after the branch-citation guard
    was re-run;
  - item 22: only list A (the worktrees) was approved ("ok, agreed", 2026-11-03T15:04:04Z,
    session `e5675261`) and done that day. **List B (bundling, then deleting, the branches) was
    neither approved nor done**: 39 local branches whose upstream is gone and 134 `worktree-*`
    branches remain (counted 2026-11-03 with `git for-each-ref`).

## Consequences

- Nothing about TeX's behaviour is written by hand any more; what remains hand-modelled is the
  C boundary (kpathsea, the first line, the clock, the terminal, the PDF-side C libraries), which
  ADR-014 draft §2.5 enumerates. That is where the next scrutiny belongs.
- Payoff is a step function: no new PROVEN verdict on a real paper until the foundation, the
  format load and the abstract interpreter exist. The published strict-tier number stays what the
  L_S0 kernel measures until then.
- The engine pin becomes a *source* pin as well as a digest pin. H.1 establishes it.

## H.1 result (2026-09-30, full numbers in `docs/v27/spike/H1-report.md`)

- **The revision is identified, and the binary is reproduced byte for byte on both architectures [M].**
  The image's `pdftex` for both architectures is byte-identical to the assets of TeX Live's
  GitHub release `svn78081` (TeX-Live/texlive-source commit `dc8efcd4…`, svn r78081, 2026-02-23).
  Rebuilds of that commit with TeX Live's own CI recipe give the pinned sha256 on aarch64
  (`cee621bf…`, native) and on x86_64 (`1c5ff711…`, under emulation). The kill criterion of H.1
  did not fire.
- **The shipped `pdflatex.fmt` is reproducible byte for byte [M]**, contrary to the ADR-014
  draft's F7. The only run-dependent content is the INITEX run's clock (`\time`, `\day`,
  `\month`, `\year` are dumped with the format, and the format identifier carries the date). A
  rebuild with `SOURCE_DATE_EPOCH` set to the shipped build's start minute and
  `FORCE_SOURCE_DATE=1` is identical to the shipped file.
- The draft's source citations were read from TeX Live **trunk**. Ten of the eleven files it
  cites are identical to r78081; `tex.ch` is not (trunk has since changed `scan_file_name`'s
  handling of `\relax`). The spike uses r78081.
- **The pass criterion was met only with the clock fixed [M].** Under the protocol's real clock, 7 of
  the 200 real papers differ between the two builds (2 logs, 5 PDFs beyond `/ID`). All 7 differ
  through the clock; the two binaries are the same bytes. With `FORCE_SOURCE_DATE` and one
  `SOURCE_DATE_EPOCH`, 200 of 200 agree. Treating the clock as an input is O-5, decided 2026-10-05 by E10 (fixed clock).
- **The architectures differ in the compile VERDICT, not only in the PDF [M]** (corrected after
  spike review round 2; round 1's record said "in the PDF only", C-103). The same C source means
  different things on the two architectures wherever C leaves the result undefined or
  implementation-defined and the two ISAs or compilers answer differently. Five such classes were
  enumerated from the binaries (report §5.4). Adversarial documents run in the pinned image on
  both architectures show three of them changing rc, log or TeX state, one changing the PDF, and
  one with no difference found:
  - *integer division*: x86_64 traps (SIGFPE) where aarch64 returns 0. `\pdfsnapy 0pt`, a
    pdfTeX primitive with no external file, exits 136 on x86_64 and 0 on aarch64; an Exif
    resolution of INT_MIN/-1 in a JPEG exits 136 and 1;
  - *float-to-int conversion out of range*: x86_64 gives INT_MIN where aarch64 saturates. A valid
    40000×8-pixel JPEG without a resolution is `\wd` = −32768pt with rc 0 on x86_64 and
    "Huge page cannot be shipped out", rc 1, on aarch64; an Exif resolution of 2·10⁹/cm exits 1
    and 0; a map line's huge `SlantFont` changes the log and the PDF, a NaN one the PDF;
  - *signed overflow exploited differently by the two compilers* (aarch64 gcc 10, x86_64
    gcc 11): `\divide` of INT_MIN by INT_MIN, reachable in plain TeX because `\advance` does not
    check integer overflow, gives −1 on aarch64 and 1 on x86_64;
  - *fused multiply-add* (round 1): one `/Rect` byte in a 400,000-link document;
  - *plain `char` signedness*: 317 functions change under `-fsigned-char` (of TeX's tangled
    procedures only four, all in C string handling: file names, the command line, the pool); every TeX-visible
    string primitive among them, swept over all 255 bytes, agrees.
  - On the corpus (200 real papers, 489 evidence documents, 40 traced documents) no difference was
    observed.
  So `FaithfulEngine` is per architecture in substance, not as a formality: the proven tier's
  verdict for a document is a verdict *for one architecture*. What H.2 must do follows per class,
  not per site (report §5.4): the undefined-behaviour members (division by zero or INT_MIN/−1,
  out-of-range conversion, signed overflow) are **Stuck** in `PS`, which is Pascal's own reading
  and needs no per-architecture model; the implementation-defined ones (`char` signedness,
  contraction) are parameters of `FaithfulEngine` taken from that architecture's binary, or the
  affected output is not claimed. Of the 316 division and conversion sites, 196 are open (152 in
  libpng and xpdf); they are H.2's C-boundary work list. All x86_64 runs were emulated.
- **All amd64 evidence is emulated** (qemu-user on an arm64 host): the rebuild, the behaviour runs
  and the format run. A confirmation on a native amd64 host, the CI runner of `tex-oracle.yml`, is
  open (OPEN-123).

## H.2 and H.3 results (recorded on `main` 2026-10-06; full text on the spike branch)

The spike branch's copy of this ADR
(`67ca47df:docs/v27/adr/ADR-015-static-proven-tier-on-translated-engine.md`) has diverged from
this one: it has an H.2 result section and later corrections of the H.1 text, and it lacks
E1–E15. **This copy is the record.** What only the spike copy had is summarised below, with
pointers; the spike branch must merge `main` to take the record (OPEN-123).

- **H.1 (unchanged above): passed only with the clock fixed** [M]. The spike copy's H.1 section
  also carries corrections from later spike review rounds (round 3, C-106; round 4) that this
  copy's H.1 text predates. As that copy states them: a plain `\xleaders` over a glue of 2³¹−2 sp
  wraps `rule_wd + 10` and then divides by 0 (rc 0 on aarch64, SIGFPE on x86_64); of the 316
  division and conversion sites, 15 diverge, 4 are machine-checked unreachable, 77 are translated
  sites the Stuck rule covers and 220 are boundary sites with no evidence either way; and the
  native amd64 run of 2026-10-02 confirmed the behaviour runs and the format run, while the
  rebuild, the corpus comparisons and the gdb traces remain emulated only.
- **H.2: passed; the kill criterion did not fire** [M] (2026-09-30, review round 1 closed
  2026-10-01; `67ca47df:docs/v27/spike/H2-report.md`). 603 of 603 procedures of the tangled
  `pdftex.p` are translated into a Coq deep embedding; Coq accepts the program with its semantics
  `PS` (a fuelled interpreter) and extracts it to OCaml in minutes, under 0.6 GB per file; the
  extracted program runs INITEX through the `*` prompt with terminal output, log file and exit
  status byte-identical to the pinned binary's (the x86_64 `char` configuration against the amd64
  binary under qemu, and a hybrid aarch64 configuration against the arm64 binary). `PS`
  implements E1's Stuck rule, except at 13 pointer-arithmetic sites where it follows the binary.
  The C boundary is the open part: 23 of 189 externals were modelled at H.2, 43 of 188 at H.3's
  checkpoint 2, and the rest are Stuck. The 178-input differential, in both configurations: 134
  identical, 43 Stuck, 1 without a result (`romn`, killed by a 5,000 MB cap), 0 divergent; no row
  changed on the B2 build (E11). Its native amd64 confirmation is in "E3 status" above.
- **H.3: no "H.3 PASSED" is recorded.** Clause by clause (`67ca47df:docs/v27/spike/H3-report.md`):
  - *"round trip byte-exact"*: **met in E6's reading** (model = binary: exit status, terminal
    output, log and the dumped format stream `55629ae0…`), on the B2 build too, **on arm64
    only**; the amd64 configuration of the round trip is open. The difference between the
    re-dumped and the shipped format is accounted for byte by byte, as E6 requires.
  - *"meanings byte-identical to the contract generator's"*: **MET on the B2 model build** (E11:
    `4879fa65…`, locally and on GitHub run 37397064131). It was not met before B2: the model's
    full dump ran out of memory on 16 GB runners (E8's runs 37302258127 and 37306038862).
  - *"F7 explained"*: **explained by H.1** (C-100: the only run-dependent bytes of the shipped
    format are the INITEX run's clock), not re-derived by the model. This meets the literal
    clause, since D3's H.3 work column asks only to "locate F7's byte difference".
  - Kill criterion ("the load cannot be made exact within the spike"): **not fired**; the load is
    exact.
- **H.4 and H.6: not started. H.5: killed on the proxy by owner ruling (E12).** H.4, H.5's
  documents and H.6 share one blocker: the **C boundary model** (kpathsea file input, TFM loading,
  the general C-main command line, the PDF back end), which is unmodelled today.
