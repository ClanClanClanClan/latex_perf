#!/usr/bin/env python3
"""Gate: the workflows behind REQUIRED status checks must be unambiguous, and
the toolchain the workflows build with must be the pinned one.

Ten failure modes. Modes 1-7 each bit this repo; the classes added to modes
8 and 9 and the whole of mode 10 come from reviews that planted edits which
the gate as it then stood let through (C-200, C-201).

1. DUPLICATE REQUIRED CONTEXT (the reason this gate exists).
   A workflow with an unfiltered `push:` fires on every branch, so a commit
   on a PR branch runs it TWICE -- once on `push`, once on `pull_request` --
   publishing two check-runs under the SAME required-context name on the SAME
   sha. They do not cancel each other: the usual concurrency group key,
   `${{ github.workflow }}-${{ github.event.pull_request.number || github.ref }}`,
   falls back to `github.ref` when there is no pull_request number, so the two
   runs land in different groups. GitHub's status rollup then honours whichever
   check-run reported LAST rather than whichever passed.

   PR #531 was blocked exactly this way: the push-event `unit-tests` passed in
   11m50s while the duplicate pull_request-event run hit a 25-minute network
   timeout in setup-ocaml-env and was cancelled. One flake, zero real failures,
   a hard merge block -- and the check LIST looked green, because the failure is
   only visible in `gh pr view --json statusCheckRollup`.

   1b. A DISPATCHABLE REQUIRED CONTEXT (C-202). `workflow_dispatch:` makes
   the same duplicate by hand: a dispatch run on a PR's branch publishes the
   required context on the PR head sha from the concurrency group
   `<wf>-refs/heads/<branch>` (the PR run's is `<wf>-<number>`), and it
   checks out the branch TIP, not the PR's merge ref, so a gate that reads
   history (check_release_debt.py counts first-parent commits since a tag)
   can pass on the dispatch run and fail on the PR run; whichever reported
   last wins. A workflow that publishes a required context may therefore not
   be dispatchable. The two pairs in DISPATCH_PREDATES had the trigger on
   main before this rule and are exempt by name: their duplicate-check-run
   hazard is recorded, not removed (C-202). A draft PR is the way to run a
   toolchain change before review. More generally, a workflow that
   publishes a required context may be triggered only by `push` (scoped,
   mode 1) and `pull_request` (and `workflow_dispatch` for those two
   pairs); any other trigger is refused (REQUIRED-TRIGGER), because this
   gate does not model which sha and concurrency group its runs publish on:
   `repository_dispatch` runs on the default branch in main's push group
   (C-202's third hazard), and `workflow_run`, `workflow_call`,
   `pull_request_target`, `merge_group` and `schedule` are not modelled
   either. A trigger block that is not a string, list or mapping is refused.

2. COLLIDING JOB NAME. The job id IS the status-check context. Two workflow
   files declaring the same job id make a required context ambiguous: it can
   resolve to the wrong workflow, or hang pending forever. spec-drift.yml's own
   job comment records a prior instance ("renamed from the generic [check],
   which collided with another workflow's job of the same name"). At the time of
   writing, `build` is declared by BOTH ci.yml and spacy-container.yml -- which
   is why `build` cannot be promoted to required until one is renamed. This gate
   makes that prerequisite mechanical instead of remembered.
   A job's context is its `name:` when it has one. A `name:` that is an
   expression (`${{ ... }}`) or not a string is refused in EVERY workflow
   (TEMPLATED-JOB-NAME, C-202): GitHub names the check run with the
   evaluated value, which this gate cannot compute, so `name: ${{
   'unit-tests' }}` in any workflow would be a second publisher that modes
   1-3 did not see. A job that publishes a required context may not have a
   `strategy.matrix` or be a reusable-workflow call (job-level `uses:`)
   (REQUIRED-JOB-SHAPE): GitHub names those check runs `<name> (<values>)`
   and `<name> / <called job>`, so the required context itself would never
   be published. Check runs and statuses that a step creates through the
   API are not seen (NOT CHECKED (ix)).

3. ORPHANED REQUIRED CONTEXT. Renaming a job that is in the required list
   orphans the requirement: no run ever publishes it, so every PR waits pending
   forever with no failing check to point at.

4. A RETRY LOOP THAT CANNOT FAIL (found 2026-09-13).
   The idiom

       for attempt in 1 2 3; do
         probe && break
         sleep 15
       done

   exits 0 when every attempt fails: under `bash -eo pipefail` a command that
   fails inside an `&&` list does not trip -e, and the loop's exit status is
   that of its last command -- `sleep`. Four of these were live at once, all
   of them readiness waits, all of them reporting READY when nothing was:
   setup-ocaml-env's dependency install, and the warmup loops in
   rust-proxy-smoke / rest-smoke / rest-schema. Measured before the fix: with
   every probe failing, all four exited 0. A bounded loop that `break`s on
   success must therefore be followed by an exhaustion guard that exits
   non-zero. This is a SHAPE check -- it proves a failing exit exists after the
   loop, not that it is reachable for the right reason.

5. A DRIFTED `uses:` RETRY PAIR.
   A `uses:` step cannot be wrapped in a shell retry loop, so retrying one means
   writing it twice: attempt 1 with `continue-on-error: true` and an `id`,
   attempt 2 guarded by `if: steps.<id>.outcome == 'failure'`. The two `with:`
   blocks are then a copy-paste pair that nothing keeps in step, and a retry
   that installs a DIFFERENT toolchain than the first attempt is worse than no
   retry. This gate pins them byte-equal.

6. A CACHE CLIENT FOR THE RETIRED CACHE SERVICE (C-176, found 2026-11-03).
   ocaml/setup-ocaml@v2 bundles a cache client for GitHub's legacy cache
   service. After that service was retired every restore warned "Cache
   service responded with 400" and every save warned "Our services aren't
   available right now" -- six warnings per X64 job, every job GREEN, no opam
   cache restored for at least five weeks. A cache failure is only a warning,
   so nothing went red. Refused: actions/cache below v3.4.0 / v4.2.0, and
   an actions/cache SHA whose registry label is not an exact vX.Y.Z (a bare
   `v3` names whichever release the tag pointed at when it was pinned, which
   may be a pre-v3.4.0 legacy client; C-202). The
   version is the one .github/action-pins.json records for the pinned SHA:
   this mode TRUSTS that registry (and mode 8 requires the line's
   `# <version>` comment to equal it), so a lying comment fails, while a lying
   registry entry is a reviewed diff. `pin_actions.py --verify` re-derives
   the registry from GitHub only when someone runs it by hand (network, gh
   auth); no CI job runs it (NOT CHECKED (vii)).

7. A FLOATING RUNNER LABEL (C-177). `ubuntu-latest` moved to Ubuntu 26.04
   from 2026-10-19 (actions/runner-images#14748) and main's jobs changed OS
   with no commit. Every `runs-on:` label must be on an ALLOW-list of fixed
   images (ubuntu-NN.NN[-arm], macos-NN[...], windows-NNNN; compared
   case-insensitively, as GitHub does), a literal or a `${{ matrix.KEY }}`
   over literal values; any other expression is refused because it cannot be
   shown to be fixed. A label in DEPRECATED_RUNNER (an image GitHub has
   announced for retirement, with its brownout and retirement dates) or in
   RETIRED_RUNNER (an image GitHub has already retired: ubuntu-16.04, 18.04
   and 20.04, macos-11, 12 and 13, windows-2016 and 2019, each with the
   actions/runner-images issue that says so) is refused too (C-202); a
   variant label (`macos-13-xlarge`, `ubuntu-20.04-arm`) matches its image.
   Those two tables are exactly what is checked: an image announced or
   retired after they were last read from GitHub passes until it is added
   (NOT CHECKED (vi)).
   (A fixed label is not a fixed image CONTENT: see NOT CHECKED (vi).)

8. A FLOATING TOOLCHAIN, ACTION OR IMAGE (C-179, C-200, C-201). setup-ocaml
   resolves opam to the newest upstream release at run time (2.1.6 under v2,
   2.6.1 on 2026-11-03); dtolnay/rust-toolchain@stable resolves rustc the
   same way; a tag or branch ref (`@v4`, `@1.99`, `@release`) is mutable; an
   image by tag is re-pointed without a commit. Every value below is read
   through the YAML parse, and anything the gate cannot resolve is refused:
   8a. `uses:` (steps and job-level reusable workflows). A third-party ref
       must be `@<40-hex SHA> # <version>` with that SHA -> version pair in
       .github/action-pins.json; setup-ocaml is refused at any ref; a
       `docker://` ref needs `@sha256:<digest>`. The `# <version>` comment is
       read on the line where the parser found THAT `uses` value, for every
       occurrence (a repeated value with a lying second comment fails). A
       `uses` whose key is quoted, or that is in flow style, spans lines or
       has anything after its `# <version>` comment, is refused, and so is a
       `uses` key anywhere but a step or a job. Anywhere in a workflow or
       action file, so is an anchor, alias or `<<` merge key, a duplicate
       key, a non-scalar key, a key YAML 1.1 does not read as a string
       (except the top-level `on`), a NEL, LS or PS character (YAML 1.1,
       which this gate parses, reads it as a line break; YAML 1.2 does not),
       and a bare CR (a line break to both YAML versions, but not to git,
       whose diff shows a bare-CR file as one line, so the reviewed text and
       the parsed text differ; how GitHub's own parser reads it is not
       checked): in each case the gate, GitHub and the reviewer could read
       different files. Files are read as raw UTF-8 bytes with no newline
       translation (`Path.read_text()` turned a bare CR into LF, so that
       check never fired: C-202); a file that is not UTF-8 is refused; CRLF
       is allowed.
   8b. Images by digest. `jobs.*.container` (string or `.image`) and
       `jobs.*.services.*.image` must be `name@sha256:<64 hex>` (a
       `${{ matrix.KEY }}` over literals is resolved). In `run:` text, the
       image operand of `docker|podman|nerdctl run|create|pull` (also
       `container run|create|pull` and `image pull`; docker 29.7 has no
       `container pull` and exits 1 on it, but it is read as a pull anyway,
       C-202) must be a digest ref; or
       `$VAR` / `${VAR}` whose literal value in the step, job or workflow
       `env:` is one and which that run block does not assign; or, for
       run/create only (never pull, never `--pull always`), a literal tag
       built earlier in the same job by `docker [buildx|image|builder] build
       -t` or docker/build-push-action with `load: true`. Options are skipped
       by a per-subcommand flag table; an option not in it is refused, and so
       are global options before the subcommand.
   8c. Local actions. Every action.yml / action.yaml in the repo must be
       `using: composite`, or `using: docker` with `image:
       docker://NAME@sha256:<64 hex>`; a node (JavaScript) local action, a
       Dockerfile-built one, and a directory holding both files are refused.
       A step's `uses: ./X` must normalise to such a directory, inside the
       repo, with no `@ref`; a job-level `uses: ./X` must name an existing
       .github/workflows/*.yml|yaml file.
   8d. Version-selecting actions. VERSION_ACTIONS gives, per repo, the input
       that selects the version and the inputs allowed beside it: the version
       input must be present and exact, and any other input
       (`python-version-file`, `check-latest`, `allow-prereleases`, ...) is
       refused, because the gate does not model what it does. Every repo in
       .github/action-pins.json must be in VERSION_ACTIONS or NOT_TOOLCHAIN,
       so registering a new action with `pin_actions.py --pin` cannot skip
       this table (UNCLASSIFIED-ACTION). For every registered third-party
       action, any `with:` input named like a version (toolchain, version,
       *-version) must be an exact X.Y.Z (a YAML number such as an unquoted
       3.10, read as 3.1, is refused with that explanation).
   8e. Rust in `run:` text: rustup naming stable/beta/nightly or a bare X or
       X.Y, `rustup update|up|self`, a toolchain proxy (`cargo`, `rustc`,
       ...) called with `+X` where X is not exact, rustup-init (direct, or
       the sh.rustup.rs script) without an exact `--default-toolchain`, and
       RUSTUP_TOOLCHAIN set (in `env:` or the run text) to anything inexact;
       and a tracked rust-toolchain / rust-toolchain.toml whose channel is
       not exact.
   8f. FETCH-EXEC, in every `run:` of every workflow and action (C-201,
       C-202). Fetched bytes may reach the log, a file, or a command in
       FETCH_CONSUMERS (jq, grep, head, tail, wc, cut, tr, uniq, cat, tee,
       base64, sha*sum, md5sum: commands that, by the options this gate
       has read, do not run their input) and nothing else. This is an
       ALLOW-list (C-202): the deny-list it replaced was bypassed by a new
       spelling in every review. A fetcher is curl or wget as a command
       word (after `VAR=` prefixes, the wrappers in WRAPPER_OPTS and the
       reserved words `{ ! if then else elif while until do`), or a `$VAR`
       that the run block or a literal `env:` sets to one. Refused:
       - in a pipeline, every command after a fetcher that is not in
         FETCH_CONSUMERS, or that runs under xargs, or that has a `$(...)`
         or backtick operand (a command substitution inherits the pipe as
         its stdin): `| bash`, `| bash ./x.sh`, `| bash /dev/stdin` (or
         /dev/fd/0, /proc/<p>/fd/0, /proc/<p>/task/<t>/fd/0, through
         /proc/<p>/root, a leading `..` or a variable), `| source
         /dev/stdin`, `| . -`, `| python3 -c ...`, `| awk ...`, `| sed
         ...`, `| xargs bash -c`, `| sh -c "$(cat)"`, `| while read ...`,
         `| parallel`. A message says "which runs it as a program" when
         the command demonstrably reads its PROGRAM from stdin;
       - the same after a first command whose word the gate cannot
         resolve (`$CMD`, `$'\\x63url'`, `${{ }}`), in any run block;
       - in a FETCH BLOCK (a run block that names curl or wget anywhere,
         read with quotes and backslashes dropped and `$'...'` decoded, so
         `"cu""rl"` counts): the same after a group or loop closer (`)`,
         `}`, `done`, `fi`, `esac`) or a function the block defines; a
         process substitution `<(...)` or `>(...)` whose command is not in
         FETCH_CONSUMERS (`> >(bash)`, `| tee >(bash)`, `| cat <(bash)`,
         `exec > >(bash)`); any command that reads its PROGRAM from stdin
         (`echo '...' | sh`, `bash <<< '...'`); `sh -c PROG` / `eval PROG`
         where PROG has an expansion other than a `$VAR` the block assigns
         literally (whose values are read as programs); and `coproc`,
         `mkfifo`, `mknod` and `shopt -s expand_aliases`;
       - curl or wget anywhere inside `$(...)`, backticks, `<(...)` or
         `>(...)`, across lines (`X=$(curl ...)`, `bash <<< "$(curl
         ...)"`, `source <(curl ...)`, `eval "$(wget -qO- ...)"`): the gate
         cannot follow fetched text once it is shell text or a file
         descriptor;
       - fetched text written to GITHUB_ENV, GITHUB_PATH, GITHUB_OUTPUT,
         GITHUB_STATE or BASH_ENV, by a fetcher, by a consumer after one,
         or by a group closer's redirection in a block that fetches
         (except the canonical opam step, frozen by 9a): a later step
         reads it as environment, PATH or an expression's value.
       What fetched bytes do once written to a file is NOT CHECKED (iii).

9. OPAM FROM ANYWHERE BUT THE PIN (C-179, C-200, C-201). opam is installed
   only by the composite .github/actions/setup-ocaml-env (SOE below):
   9a. The composite is FROZEN. CANON_COMPOSITE below holds its inputs (names,
       required, defaults; descriptions ignored) and its whole `runs:` block
       as an ordered list of step mappings. Every step must be named and
       every name unique (no last-wins lookup), the steps must equal CANON's
       in order and in every key and value (`run` compared line by line with
       blank and comment-only lines dropped and each line trimmed; an added
       `continue-on-error`, `shell`, `working-directory` or `env` differs),
       except that the opam step's `env` is checked for its exact key set and
       each value's shape (OPAM_ENV), so the versions and sums are spelled
       once, in action.yml. That step downloads an exact release URL, checks
       its sha256 with a line that fails the step under `set -euo pipefail`
       before the binary is touched, and the switch is built from the one
       OCAML_VERSION. No other composite step may spell an X.Y.Z. Any edit
       to the composite means editing CANON_COMPOSITE: that is the point.
   9b. Call sites. SOE may only be a step of a workflow job (not a job-level
       `uses:`, not a step of any composite), spelled exactly
       `./.github/actions/setup-ocaml-env` (a path that normalises or
       resolves to it under another spelling, including another letter case,
       is refused), at most once per job, with step keys from {name, id,
       uses, with} and `with:` keys from CANON's inputs, each a literal
       string: system-packages words from SYSPKG_ALLOW, extra-repos words
       from REPO_ALLOW, opam-packages words of OPAM_PKG_WORD's shape naming
       no compiler package (COMPILER_PKG) and not opam-devel.
   9c. What reaches the pin. In a job that calls SOE: no `container:` (the
       composite's curl, sha256sum and sudo would be the image's); every
       workflow-level and job-level `env:` name in ENV_ALLOW (PATH, BASH_ENV,
       OPAM*, ... reach the composite's steps); and the only steps before it
       are actions/checkout with keys from {name, id, uses, with} and `with:`
       keys from {fetch-depth, fetch-tags, persist-credentials} (`ref`,
       `repository`, `path` would run a composite this gate did not read).
       This is POSITIONAL: whatever a step before the pin could write to
       GITHUB_PATH / GITHUB_ENV / BASH_ENV, no such step is allowed.
   9d. opam elsewhere, in every `run:` except the composite's own opam step
       (exempt only at its canonical index and with CANON's text):
       OPAM-URL (github.com or githubusercontent.com /ocaml/opam, any
       .../ocaml/opam/releases/, opam.ocaml.org/install, an opam release
       binary name); a package-manager word (PM_WORD, wherever it appears in
       a simple command; everything after the first one is its operands)
       whose operands name opam (OPAM_TOKEN), take their words from stdin
       (xargs), or contain an expansion the gate cannot resolve -- `$VAR`
       resolves only through literal assignments in the same run block that
       nothing else in it re-binds, and inside the composite
       `${{ inputs.system-packages }}` is read as the SYSPKG_ALLOW words 9b
       enforces; any other `${{ }}`, `$(...)`, backticks, braces and globs
       are refused (PM-UNRESOLVED-OPERAND); an apt operand whose name is an
       apt pattern; and a file named `opam` written by
       install/cp/mv/ln/rsync/tee/dd/curl/wget or a redirection.

10. A SHELL THAT CANNOT FAIL (C-201). `shell:` must be exactly `bash`
   everywhere it appears: `defaults.run.shell` (workflow and job), workflow
   steps and composite steps. `bash -c true {0}` exits 0 without running the
   script (measured), `bash {0}` drops -e and pipefail, and mode 4 assumes
   GitHub's `bash --noprofile --norc -eo pipefail {0}`. A step with no
   `shell:` keeps that default.

How `run:` text is read (8b, 8e, 8f, 9d). Backslash-newline continuations
are joined, a `#` comment after whitespace is dropped, a line that ends in
`|`, `|&`, `||` or `&&` is joined to the next (C-202), and each line is
tokenised with shell quoting (shlex), split into pipelines and simple
commands at | || && ; & ( ) <( >( and redirections; `sh|bash|... -c STRING`,
`su -c STRING` and `eval ARGS` are read again the same way. A command word
is found after `VAR=` prefixes, wrappers and the reserved words `{ ! if
then else elif while until do`. Heredoc bodies are read as commands too.
`${{ }}` is opaque. This recognises SPELLINGS; it is not a shell, and it
does not follow what a command does (8f's allow-list is how it fails
closed where that matters).

NOT CHECKED. The gate cannot see, and does not claim:
  (i)   arbitrary shell AFTER setup-ocaml-env in the same job: a later step
        can overwrite /usr/local/bin/opam, prepend to PATH or GITHUB_PATH,
        edit _opam, or re-set through GITHUB_ENV a variable that a docker
        operand was resolved through; only the spellings of 8b, 8e, 8f and
        9d are refused;
  (ii)  scripts and programs a `run:` step calls (bash scripts/x.sh, make,
        an inline `python -c` / `node -e` program, actions/github-script's
        `script:`), what a command does beyond its spelling, and what a
        `${{ }}` expression in `run:` text expands to (it is opaque, and
        refused only where a rule needs the value: package-manager, docker
        and rustup operands);
  (iii) downloading to a file and then running or installing it (`curl -o
        x.sh && sh x.sh`, `curl ... | tee x.sh` then `bash x.sh`, a
        fetched .deb or tarball, `curl -o /dev/fd/N` into a descriptor
        a script opened), fetchers other than curl/wget (`python3 -c
        'urllib...'`, `gh api`, `git clone`, `docker cp`), and a fetcher
        the gate cannot see as one: run by a script or by a function or
        alias defined outside the run block, or named by a variable that
        an earlier step's GITHUB_ENV sets (an unresolvable command word
        taints only its own pipeline, 8f), and FETCH_CONSUMERS options
        this gate has not read; container CLIs other than docker/podman/nerdctl (buildah, ctr,
        skopeo, crane), docker invoked through a variable or a script,
        `docker tag`/`load`, compose files, and package lists read from files
        or stdin (requirements files, Brewfiles, `dpkg --set-selections`),
        pattern syntax of managers other than apt, and a package manager
        that is not in PM_WORD (a list, extended as reviews find them);
  (iv)  what registered actions fetch at run time under their own defaults:
        setup-buildx's BuildKit image and buildx, trivy-action's binary and
        database, cosign-installer's cosign (only inputs named like a version
        are checked, 8d);
  (v)   dependency versions: opam-repository and coq-released (OPEN-136 a),
        Cargo crates (d), pip packages, including the unpinned `pip install`
        in the required spec-drift and smoke-cli checks (e), and the base
        images of images built in a job (c); and, on a cache hit, the opam
        root and switch that actions/cache restores (whatever an earlier run
        with the same key saved; only the opam BINARY is downloaded and
        checksummed on every run);
  (vi)  what the runner image behind a fixed label contains, and the apt
        versions of the allow-listed system packages; and an image GitHub
        announced for retirement, or retired, after DEPRECATED_RUNNER and
        RETIRED_RUNNER were last read from actions/runner-images (mode 7
        refuses only the labels in those tables);
  (vii) CANON_COMPOSITE, the allow-lists, VERSION_ACTIONS / NOT_TOOLCHAIN and
        .github/action-pins.json are edited in the same PR as the workflows:
        a change to them is a reviewed diff, not a sandbox. Against a
        deliberate edit this gate is a tripwire, not a boundary. Nor does
        it check the registry against GitHub: `pin_actions.py --verify` does
        that, by hand only (network, gh auth); no CI job runs it;
  (viii) differences between PyYAML (YAML 1.1, used here) and GitHub's own
        workflow parser beyond the classes 8a refuses;
  (ix)  check runs and commit statuses that a step creates through the API
        (`gh api .../check-runs`, actions/github-script) under a required
        context's name: modes 1-3 read job names only, and a GITHUB_TOKEN
        check run is attributed to the same GitHub Actions app.

One run may not list every violation. Some checks run only once an earlier
one passes (8d reads a step's inputs only when its `uses:` is a registered
SHA pin; a file with an anchor, or with a non-scalar key, is not read
further), so fixing one finding can reveal another. A finding names its file
and, where the parse gives one, its line (`uses:` findings) or its job, step
and line within the `run:` block; the report then drops EXACT duplicate
messages, so two violations that print the same text (the same spelling in
two steps of one name, say) are listed once.

Inputs and floors. Every rule counts what it examined and prints the counts;
a count below its FLOORS entry fails the gate as probably vacuous, so a
walker that silently stops finding its inputs cannot PASS.

Authority: .github/required-status-checks.json. That file -- never the
branch-protection API -- is the source of truth; branch-protection.yml PUTs its
contents on every push to main, so an API patch is reverted on the next push.

Exit 1 on any violation.
"""

from __future__ import annotations

import argparse
import json
import os
import posixpath
import re
import shlex
import subprocess
import sys
from pathlib import Path

import yaml

WORKFLOW_DIR = Path(".github/workflows")
ACTION_DIR = Path(".github/actions")
REQUIRED_JSON = Path(".github/required-status-checks.json")

# A `push:` trigger counts as SCOPED if it carries any of these filters. Any one
# of them stops the workflow firing on every branch of every PR, which is all
# this gate cares about.
PUSH_FILTERS = ("branches", "branches-ignore", "tags", "tags-ignore", "paths",
                "paths-ignore")


def load_on_block(doc: dict) -> dict | list | None:
    """Return a workflow's trigger block.

    YAML 1.1 parses a bare `on:` key as the boolean True, so the block can be
    filed under either "on" or True depending on quoting. Check both.
    """
    if "on" in doc:
        return doc["on"]
    return doc.get(True)


def push_is_unfiltered(on_block: dict | list | None) -> bool:
    """True iff this workflow fires on a push to ANY branch."""
    if isinstance(on_block, str):
        return on_block == "push"
    if isinstance(on_block, list):
        # Flow style, e.g. `on: [push, pull_request]` -- no filters possible.
        return "push" in on_block
    if not isinstance(on_block, dict) or "push" not in on_block:
        return False
    push = on_block["push"]
    if push is None:  # bare `push:` with an empty body
        return True
    if isinstance(push, dict):
        return not any(k in push for k in PUSH_FILTERS)
    return False


def is_dispatchable(on_block: dict | list | str | None) -> bool:
    """True iff the workflow has a `workflow_dispatch` trigger (mode 1b)."""
    if isinstance(on_block, str):
        return on_block == "workflow_dispatch"
    if isinstance(on_block, (list, dict)):
        return "workflow_dispatch" in on_block
    return False


def triggers_of(on_block) -> list[str] | None:
    """The workflow's trigger names, or None when the block is not a string,
    a list of strings or a mapping with string keys (mode 1b refuses that
    for a required context's workflow)."""
    if isinstance(on_block, str):
        return [on_block]
    if isinstance(on_block, list) and all(isinstance(t, str) for t in on_block):
        return list(on_block)
    if isinstance(on_block, dict) and all(isinstance(t, str) for t in on_block):
        return list(on_block)
    return None


# ── Failure mode 4: bounded retry loops that cannot fail ──────────────

LOOP_HEAD = re.compile(r"^(\s*)(?:for|while|until)\b.*;\s*do\s*$")
# `exit 1`, `exit 2`, `exit $rc`, `exit "$rc"` -- anything but `exit 0`.
FAILING_EXIT = re.compile(r"\bexit\s+(?:[1-9]\d*|\$|\"\$)")
# An early exit from the loop on SUCCESS: bare `break`, `... && break`,
# `; break`, or an `exit 0` used the same way. Anchored on a command
# boundary so the word inside a longer token does not match.
EARLY_BREAK = re.compile(r"(?:^|[;&|]\s*|\bthen\s+)(?:break\b|exit\s+0\b)")


def strip_comment(line: str) -> str:
    """Drop a trailing `# ...` so prose about `break` is not read as code."""
    out, quote = [], None
    for ch in line:
        if quote:
            out.append(ch)
            if ch == quote:
                quote = None
        elif ch in "'\"":
            quote = ch
            out.append(ch)
        elif ch == "#" and (not out or out[-1].isspace()):
            break
        else:
            out.append(ch)
    return "".join(out).strip()


def iter_run_blocks(doc: dict, rel: str):
    """Yield (step_label, run_text) for every `run:` in a workflow or action."""
    if isinstance(doc.get("jobs"), dict):
        for job_id, job in doc["jobs"].items():
            if not isinstance(job, dict):
                continue
            for i, step in enumerate(job.get("steps") or []):
                if isinstance(step, dict) and isinstance(step.get("run"), str) and step["run"]:
                    label = step.get("name") or f"step {i}"
                    yield f"{rel} :: {job_id} :: {label}", step["run"]
    runs = doc.get("runs")
    if isinstance(runs, dict):
        for i, step in enumerate(runs.get("steps") or []):
            if isinstance(step, dict) and isinstance(step.get("run"), str) and step["run"]:
                label = step.get("name") or f"step {i}"
                yield f"{rel} :: {label}", step["run"]


def unguarded_retry_loops(run_text: str) -> list[int]:
    """Line numbers (1-based, within the block) of retry loops with no guard.

    A RETRY loop is a bounded loop whose body contains a bare `break` or a
    bare `exit 0` -- i.e. one that stops early on success. Its guard is a
    failing `exit` anywhere between its own `done` and the next retry loop
    (or the end of the run block).
    """
    lines = run_text.splitlines()
    heads = []
    for n, line in enumerate(lines):
        m = LOOP_HEAD.match(line)
        if m:
            heads.append((n, m.group(1)))

    bad = []
    for idx, (start, indent) in enumerate(heads):
        done = None
        for n in range(start + 1, len(lines)):
            if lines[n].rstrip() == f"{indent}done":
                done = n
                break
        if done is None:            # `done` on a shared line etc -- not our shape
            continue
        body = [strip_comment(ln) for ln in lines[start + 1:done]]
        # `break` is rarely on a line of its own: the compact form of this
        # idiom is `probe && break`, which is what the FIRST draft of this
        # detector missed -- on exactly the loop that prompted it.
        breaks_early = any(EARLY_BREAK.search(b) for b in body)
        if not breaks_early:
            continue                # a plain for-each, not a retry
        nxt = next((h for h, _ in heads[idx + 1:] if h > done), len(lines))
        window = lines[done + 1:nxt]
        if not any(FAILING_EXIT.search(ln) for ln in window):
            bad.append(start + 1)
    return bad


# ── Failure mode 5: drifted `uses:` retry pairs ───────────────────────

def drifted_retry_pairs(doc: dict, rel: str) -> list[str]:
    """A continue-on-error `uses:` step and its guarded twin must match."""
    steps = []
    if isinstance(doc.get("runs"), dict):
        steps += doc["runs"].get("steps") or []
    if isinstance(doc.get("jobs"), dict):
        for job in doc["jobs"].values():
            if isinstance(job, dict):
                steps += job.get("steps") or []

    out = []
    for step in steps:
        if not isinstance(step, dict):
            continue
        if not (step.get("continue-on-error") is True and step.get("uses")
                and step.get("id")):
            continue
        want = f"steps.{step['id']}.outcome == 'failure'"
        twin = next((t for t in steps if isinstance(t, dict)
                     and want in str(t.get("if", ""))
                     and t.get("uses") == step["uses"]), None)
        if twin is None:
            out.append(
                f"{rel}: step '{step.get('name', step['id'])}' is "
                f"continue-on-error, so its failure is SWALLOWED, but no later "
                f"step re-runs `{step['uses']}` under "
                f"`if: {want}`. Either add the retry or drop continue-on-error.")
            continue
        if (step.get("with") or {}) != (twin.get("with") or {}):
            out.append(
                f"{rel}: the two `{step['uses']}` attempts have DRIFTED -- "
                f"attempt 1 ('{step.get('name', step['id'])}') and its retry "
                f"('{twin.get('name', '?')}') pass different `with:` blocks, so "
                f"a retry would build a different toolchain than the attempt it "
                f"replaces. Keep them byte-identical.")
    # (OPEN-126's cross-pair compiler arm -- setup-ocaml v2 on X64, v3
    # elsewhere, must install the same OCaml -- was removed with C-179: no
    # setup-ocaml step remains, mode 8 refuses one at any ref, and the one
    # compiler is named once, in setup-ocaml-env's switch-create command.)
    return out


# ── Failure modes 6-10: shared constants ──────────────────────────────
#
# TRUST ROOT. A SHA says nothing about which release it is, so every
# third-party `uses:` must be `owner/repo[/path]@<40-hex> # <version>` AND
# that SHA -> version pair must be recorded in .github/action-pins.json.
# Modes 6 and 8 TRUST that registry (a reviewed, committed file written by
# scripts/tools/pin_actions.py; its `--verify` re-derives every entry from
# GitHub when run by hand -- network, gh auth -- and no CI job runs it). A
# comment that disagrees with the registry is refused, so a lying `# v4.3.0`
# on another SHA fails; a lying registry entry is a reviewed diff.

PIN_REGISTRY = Path(".github/action-pins.json")
SHA_REF = re.compile(r"^[0-9a-f]{40}$")
VERSION_REF = re.compile(r"^v?(\d+)(?:\.(\d+))?(?:\.(\d+))?$")
DIGEST_REF = re.compile(r"^docker://[^@\s$]+@sha256:[0-9a-f]{64}$")
DIGEST_IMAGE = re.compile(r"^[^@\s$]+@sha256:[0-9a-f]{64}$")
# actions/cache talks to the current cache service from v3.4.0 / v4.2.0
# (actions/cache README at v4.3.0); v5+ also.
CACHE_ACTION = "actions/cache"
# Runner labels: an ALLOW-list of fixed images (compared case-insensitively;
# GitHub matches labels case-insensitively). ubuntu-latest, ubuntu-slim and
# any unknown label are refused.
FIXED_RUNNER = re.compile(
    r"^(ubuntu-\d{2}\.\d{2}(-arm)?|macos-\d{2}(-(arm64|intel|large|xlarge))?"
    r"|windows-\d{4}(-arm)?)$")
# Images GitHub has announced for retirement (lower-case label -> notice).
# Read with `gh api repos/actions/runner-images/issues/14254` on 2026-11-09.
DEPRECATED_RUNNER = {
    lab: ("actions/runner-images#14254: deprecated from 2026-09-17, brownouts "
          "(jobs fail) 2027-03-23, 03-30, 04-06 and 04-13 from 14:00 UTC, "
          "unsupported from 2027-04-17")
    for lab in ("ubuntu-22.04", "ubuntu-22.04-arm")
}
# Images GitHub has RETIRED (lower-case image label -> notice). A label
# matches its image exactly or as `<image>-<variant>` (macos-13-xlarge).
# Each read with `gh api repos/actions/runner-images/issues/<n>` on
# 2026-11-14 (~/.cache/lp-track-D/round5/fix/runner_issues.out).
RETIRED_RUNNER = {
    "ubuntu-16.04": "actions/runner-images#3287: removed from GitHub on 2021-09-20",
    "ubuntu-18.04": "actions/runner-images#6002: fully unsupported from 2023-04-03",
    "ubuntu-20.04": "actions/runner-images#11101: fully unsupported from 2025-04-15",
    "macos-11": ("actions/runner-images#10097: deprecated and removed (maintainer's "
                 "closing comment, 2024-07; the changelog it links gives 2024-06-28)"),
    "macos-12": "actions/runner-images#10721: fully unsupported from 2024-12-03",
    "macos-13": ("actions/runner-images#13046: macos-13 and its arm64 variant fully "
                 "unsupported from 2025-12-08 (the title says December 4th)"),
    "windows-2016": ("actions/runner-images#5177, quoting GitHub's changelog of "
                     "2021-10-19: removed on 2022-03-15"),
    "windows-2019": "actions/runner-images#12045: fully unsupported from 2025-06-30",
}


def retired_notice(label: str) -> str | None:
    lab = label.lower()
    for img, notice in RETIRED_RUNNER.items():
        if lab == img or lab.startswith(img + "-"):
            return notice
    return None


# 1b. (workflow, required context) pairs that were dispatchable on main
# before C-202; any other required context's workflow may not be.
DISPATCH_PREDATES = {
    (".github/workflows/rest-smoke.yml", "rest-smoke"),
    (".github/workflows/tex-oracle.yml", "tex-oracle"),
}
# 1b. The only triggers a workflow that publishes a required context may
# have (workflow_dispatch only for DISPATCH_PREDATES; push must be scoped).
REQUIRED_TRIGGERS = {"push", "pull_request"}
# `with:` inputs that select a toolchain version.
VERSION_INPUT = re.compile(r"^(toolchain|version|ocaml-compiler|[a-z0-9-]+-version)$", re.I)
EXACT_VERSION = re.compile(r"^\d+\.\d+\.\d+(?:[.+-][0-9A-Za-z.]+)?$")
EXPR = re.compile(r"\$\{\{")
MATRIX_REF = re.compile(r"^\$\{\{\s*matrix\.([\w-]+)\s*\}\}$")

# 8d. Actions that select a toolchain version: repo -> (the input that
# selects it, the inputs allowed beside it). Every other registered repo
# must be listed in NOT_TOOLCHAIN; a registered repo in neither is refused.
VERSION_ACTIONS = {
    "actions/setup-python": ("python-version", {"python-version"}),
    "actions/setup-node": ("node-version", {"node-version"}),
    "actions/setup-go": ("go-version", {"go-version"}),
    "actions/setup-java": ("java-version", {"java-version", "distribution"}),
    "dtolnay/rust-toolchain": ("toolchain", {"toolchain", "components", "targets"}),
}
NOT_TOOLCHAIN = {
    "actions/cache", "actions/checkout", "actions/github-script",
    "actions/upload-artifact", "aquasecurity/trivy-action",
    "dawidd6/action-send-mail", "docker/build-push-action",
    "docker/login-action", "docker/setup-buildx-action",
    "peaceiris/actions-gh-pages",
    "sigstore/cosign-installer", "softprops/action-gh-release",
}

# 9. The opam pin.
SOE = "./.github/actions/setup-ocaml-env"
SOE_NORM = posixpath.normpath(SOE)
OPAM_INSTALLER = ACTION_DIR / "setup-ocaml-env" / "action.yml"
OPAM_STEP = "Install opam (pinned, checksum-verified)"
OPAM_ENV = {
    "OCAML_VERSION": re.compile(r"^\d+\.\d+\.\d+$"),
    "OPAM_VERSION": re.compile(r"^\d+\.\d+\.\d+$"),
    "OPAM_SHA256_X64": re.compile(r"^[0-9a-f]{64}$"),
    "OPAM_SHA256_ARM64": re.compile(r"^[0-9a-f]{64}$"),
}
# 9b. The values in use at every call site (measured 2026-11-07: 15 inputs).
SYSPKG_ALLOW = {"jq", "curl", "libgmp-dev", "pkg-config"}
REPO_ALLOW = {"coq-released=https://coq.inria.fr/opam/released"}
OPAM_PKG_WORD = re.compile(
    r"^(?:\.|--deps-only|--with-test|--with-doc"
    r"|[a-z][a-z0-9_-]*(?:[.=][0-9][0-9A-Za-z.+~-]*)?)$")
COMPILER_PKG = re.compile(
    r"^(?:ocaml|ocaml-base-compiler|ocaml-variants|ocaml-system|ocaml-config"
    r"|ocaml-compiler|ocaml-beta|ocaml-options?-[a-z0-9-]+|opam-devel)(?:[.=].*)?$")
SOE_STEP_KEYS = {"name", "id", "uses", "with"}
# 9c. Environment names allowed in a job that calls setup-ocaml-env.
ENV_ALLOW = {"L0_VALIDATORS", "TEX_IMAGE", "TEX_EXPECT_VERSION"}
CHECKOUT_KEYS = {"name", "id", "uses", "with"}
CHECKOUT_WITH = {"fetch-depth", "fetch-tags", "persist-credentials"}

# 9a. THE FROZEN COMPOSITE. Inputs (descriptions ignored) and the whole
# `runs:` block of .github/actions/setup-ocaml-env/action.yml. `run` is
# compared through canon() (blank and comment-only lines dropped, each line
# trimmed); every other key and value exactly; the opam step's `env` by key
# set and OPAM_ENV shape only. Editing the composite means editing this.
CANON_COMPOSITE = r"""
inputs:
  opam-packages:
    required: false
    default: ". --deps-only --with-test"
  extra-repos:
    required: false
    default: ""
  system-packages:
    required: false
    default: ""
runs:
  using: composite
  steps:
    - name: Install system packages (Linux)
      if: runner.os == 'Linux'
      shell: bash
      run: |
        sudo rm -f /etc/apt/sources.list.d/microsoft* \
                   /etc/apt/sources.list.d/*azure* 2>/dev/null || true
        sudo apt-get update
        multilib=""
        if [ "${RUNNER_ARCH:-X64}" = "X64" ]; then
          multilib="g++-multilib gcc-multilib"
        fi
        sudo apt-get install -y \
          $multilib \
          mercurial \
          musl-tools \
          rsync
    - name: Install opam (pinned, checksum-verified)
      shell: bash
      env:
        OCAML_VERSION: "<OPAM_ENV shape>"
        OPAM_VERSION: "<OPAM_ENV shape>"
        OPAM_SHA256_X64: "<OPAM_ENV shape>"
        OPAM_SHA256_ARM64: "<OPAM_ENV shape>"
      run: |
        set -euo pipefail
        case "${RUNNER_OS}/${RUNNER_ARCH}" in
          Linux/X64)   arch=x86_64; sum="${OPAM_SHA256_X64}" ;;
          Linux/ARM64) arch=arm64;  sum="${OPAM_SHA256_ARM64}" ;;
          *) echo "::error::[setup-ocaml-env] no pinned opam for ${RUNNER_OS}/${RUNNER_ARCH} (Linux X64 and ARM64 only)"; exit 1 ;;
        esac
        url="https://github.com/ocaml/opam/releases/download/${OPAM_VERSION}/opam-${OPAM_VERSION}-${arch}-linux"
        curl -fsSL --retry 5 --retry-all-errors -o "${RUNNER_TEMP}/opam" "${url}"
        echo "${sum}  ${RUNNER_TEMP}/opam" | sha256sum -c -
        sudo install -m 0755 "${RUNNER_TEMP}/opam" /usr/local/bin/opam
        test "$(opam --version)" = "${OPAM_VERSION}"
        {
          echo "LP_OPAM_VERSION=${OPAM_VERSION}"
          echo "LP_OCAML_VERSION=${OCAML_VERSION}"
          echo "OPAMROOT=${HOME}/.opam"
          echo "OPAMCOLOR=always"
          echo "OPAMCONFIRMLEVEL=unsafe-yes"
          echo "OPAMDOWNLOADJOBS=$(nproc)"
          echo "OPAMERRLOGLEN=0"
          echo "OPAMEXTERNALSOLVER=builtin-0install"
          echo "OPAMPRECISETRACKING=1"
          echo "OPAMRETRIES=10"
          echo "OPAMSOLVERTIMEOUT=600"
          echo "OPAMYES=1"
          echo "CLICOLOR_FORCE=1"
        } >> "${GITHUB_ENV}"
    - name: Compute the toolchain cache key
      id: opam_key
      shell: bash
      env:
        PKGS: ${{ inputs.opam-packages }}
        REPOS: ${{ inputs.extra-repos }}
        SYSPKGS: ${{ inputs.system-packages }}
      run: |
        set -euo pipefail
        h=$( { printf '%s\n' "${PKGS}" "${REPOS}" "${SYSPKGS}"; \
               cat ./*.opam ./latex-parse/*.opam "${GITHUB_ACTION_PATH}/action.yml"; } \
             | sha256sum | cut -c1-16)
        echo "key=lp-opam-v1-${ImageOS}-${RUNNER_ARCH}-opam${LP_OPAM_VERSION}-ocaml${LP_OCAML_VERSION}-${h}-$(date -u +%G-%V)" >> "${GITHUB_OUTPUT}"
    - name: Restore the opam root and switch
      id: opam_cache
      uses: actions/cache/restore@caa296126883cff596d87d8935842f9db880ef25
      with:
        path: |
          ~/.opam
          _opam
        key: ${{ steps.opam_key.outputs.key }}
    - name: Initialise opam and the OCaml switch (cache miss)
      if: steps.opam_cache.outputs.cache-hit != 'true'
      shell: bash
      run: |
        ok=0
        for attempt in 1 2; do
          rm -rf "${OPAMROOT}" _opam
          if opam init --bare --no-setup --disable-sandboxing default https://opam.ocaml.org \
             && opam switch create . --no-install --packages="ocaml-base-compiler.${LP_OCAML_VERSION}"; then
            ok=1
            break
          fi
          echo "::warning::[setup-ocaml-env] switch setup failed (attempt $attempt/2)"
          sleep 15
        done
        if [ "$ok" -ne 1 ]; then
          echo "::error::[setup-ocaml-env] opam init / switch create failed 2/2"
          exit 1
        fi
    - name: Pin the local opam packages
      shell: bash
      run: |
        set -euo pipefail
        for f in ./*.opam; do
          opam pin --no-action add "$(basename "$f" .opam).dev" .
        done
        opam config report
    - name: Install extra system packages
      if: inputs.system-packages != ''
      shell: bash
      run: |
        sudo rm -f /etc/apt/sources.list.d/microsoft* \
                   /etc/apt/sources.list.d/*azure* 2>/dev/null || true
        sudo apt-get update -y
        sudo apt-get install -y ${{ inputs.system-packages }}
    - name: Install opam dependencies (with retry)
      shell: bash
      run: |
        opam repo add default https://opam.ocaml.org || true
        for pair in ${{ inputs.extra-repos }}; do
          name="${pair%%=*}"
          url="${pair#*=}"
          opam repo add "$name" "$url" || true
        done
        installed=0
        for attempt in 1 2 3; do
          if opam update -y && opam install -y ${{ inputs.opam-packages }}; then
            installed=1
            break
          fi
          echo "[setup-ocaml-env] opam install failed (attempt $attempt/3), retrying in 15s..."
          sleep 15
        done
        if [ "$installed" -ne 1 ]; then
          echo "::error::[setup-ocaml-env] opam install failed 3/3 for:" \
               "${{ inputs.opam-packages }}"
          exit 1
        fi
    - name: Save the opam root and switch
      if: steps.opam_cache.outputs.cache-hit != 'true'
      uses: actions/cache/save@caa296126883cff596d87d8935842f9db880ef25
      with:
        path: |
          ~/.opam
          _opam
        key: ${{ steps.opam_key.outputs.key }}
"""
CANON = yaml.safe_load(CANON_COMPOSITE)
CANON_OPAM_INDEX = [s["name"] for s in CANON["runs"]["steps"]].index(OPAM_STEP)
SOE_INPUTS = set(CANON["inputs"])
COMPOSITE_TOP_KEYS = {"name", "description", "author", "branding", "inputs", "runs"}

# 10. The only shell.
SHELL_ALLOW = "bash"

# 8f / 9d. Words and spellings in run: text.
FETCHERS = {"curl", "wget"}
SHELLS = {"sh", "bash", "zsh", "dash", "ksh", "ash", "mksh", "yash", "fish"}
# A script argument that is the process's own stdin (C-202: `curl ... | bash
# /dev/stdin` passed the gate, read as a script FILE).
STDIN_PATHS = {"/dev/stdin", "/dev/fd/0", "/proc/self/fd/0"}
PROC_PID = r"(?:self|thread-self|\d+|\$\$|\$\{?BASHPID\}?)"
PROC_FD0 = re.compile(rf"^/proc/{PROC_PID}(?:/task/(?:\d+|\$\{{?BASHPID\}}?))?/fd/0$")
# /proc/<p>/root (and a task's) is that process's root directory: a path
# below it is the same path from / (C-202: `bash /proc/self/root/dev/stdin`).
PROC_ROOT = re.compile(rf"^/proc/{PROC_PID}(?:/task/(?:\d+|\$\{{?BASHPID\}}?))?/root(?=/|$)")


def is_stdin_path(a: str) -> bool:
    """`a` names the process's own stdin, in any spelling that normalises to
    one of STDIN_PATHS or /proc/<self|thread-self|pid|$$|$BASHPID>[/task/
    <tid>]/fd/0: after `/proc/<p>/root` prefixes are dropped, and reading a
    relative path that climbs with `..` as if it reached / (lexically; a
    deep enough `../../../dev/stdin` does, from any working directory)."""
    n = re.sub(r"/+", "/", posixpath.normpath(a))
    if not n.startswith("/"):
        if not n.startswith("../"):
            return False
        while n.startswith("../"):
            n = n[3:]
        n = "/" + n
    while True:
        m = PROC_ROOT.match(n)
        if not m:
            break
        n = n[m.end():] or "/"
    return n in STDIN_PATHS or PROC_FD0.match(n) is not None
OTHER_INTERPRETERS = re.compile(r"^(?:python[0-9.]*|pypy[0-9.]*|perl[0-9.]*|ruby|node|nodejs|php|lua|Rscript|tclsh|pwsh)$")
INTERP_RX = (r"(?:\S*/)?(?:(?:ba|z|da|k|a|mk|y)?sh|fish|python[0-9.]*|pypy[0-9.]*"
             r"|perl|ruby|node|php|lua|Rscript)")
B = r"(?:^|[\s;&|(\"'`])"
FETCH_SUBST = re.compile(
    rf"{B}{INTERP_RX}\s(?:[^;&|]*\s)?<\(\s*(?:\S*/)?(?:curl|wget)\b"
    rf"|{B}(?:source|\.)\s+<\(\s*(?:\S*/)?(?:curl|wget)\b"
    rf"|{B}(?:{INTERP_RX}\s+(?:-\S+\s+)*-\w*c\w*|eval)\s+[\"']?(?:\$\(|`)\s*(?:\S*/)?(?:curl|wget)\b")
# 8f's ALLOW-list (C-202): the only commands fetched bytes may be piped into.
# Each, by the options read here, writes or filters its input and never runs
# it. `sort` is absent (`--compress-program=PROG` pipes data into PROG), and
# so are sed (its `e` command) and awk (`system()`, `print | "sh"`).
FETCH_CONSUMERS = {"jq", "grep", "egrep", "fgrep", "head", "tail", "wc", "cut",
                   "tr", "uniq", "cat", "tee", "base64", "sha1sum", "sha256sum",
                   "sha512sum", "md5sum"}
AWKS = {"awk", "gawk", "mawk", "nawk"}
# A fetcher named anywhere in a run block's text (quoted or not): the block
# is then a FETCH BLOCK, and 8f's block-level arms apply.
FETCHER_WORD = re.compile(r"(?<![\w.-])(?:curl|wget)(?![\w.-])")
# Words that close a group or loop: as the first command of a pipeline in a
# fetch block, they may be carrying a fetcher's output (`{ curl ...; } | x`).
CLOSERS = {")", "}", "done", "fi", "esac"}
# Reserved words that may precede a command word (`if curl ... | bash`).
RESERVED_PREFIX = {"{", "!", "if", "then", "else", "elif", "while", "until", "do"}
FUNC_DEF = re.compile(r"(?:^|[\s;&|(){}])(?:function\s+([A-Za-z_][\w:.-]*)"
                      r"|([A-Za-z_][\w:.-]*)\s*\(\s*\))")
# Files a later step reads as environment, PATH, outputs or a startup file.
GH_FILES = re.compile(r"GITHUB_(?:ENV|PATH|OUTPUT|STATE)\b|\bBASH_ENV\b")
FETCH_BLOCK_WORDS = {"coproc": "a coprocess", "mkfifo": "a FIFO", "mknod": "a FIFO"}
OPAM_URL = re.compile(
    r"(?:github\.com|githubusercontent\.com)/ocaml/opam(?![\w-])"
    r"|ocaml/opam/releases/|opam\.ocaml\.org/install"
    r"|(?<![\w-])opam-\d+\.\d+(?:\.\d+)?(?:[~.-][\w.~]*)?-(?:x86_64|amd64|arm64|aarch64|i686|armhf|ppc64le|s390x|riscv64)",
    re.I)
PM_WORD = re.compile(
    r"^(?:apt|apt-get|aptitude|apt-fast|nala|dpkg|brew|port|dnf|dnf5|yum|microdnf|zypper"
    r"|rpm|eopkg|slackpkg|swupd|cave|tdnf|pkcon"
    r"|pacman|apk|emerge|snap|flatpak|nix|nix-env|nix-shell|guix|conda|mamba"
    r"|micromamba|pixi|pkg|pkgin|pkg_add|xbps-install|urpmi|opkg|spack|asdf|mise"
    r"|pip[0-9.]*|pipx|uv|npm|yarn|pnpm|cargo|gem|choco|scoop|winget)$")
APT_FAMILY = {"apt", "apt-get", "aptitude", "apt-fast", "nala"}
# An apt operand whose NAME has no regex/glob character apt would expand.
APT_OPERAND = re.compile(r"^[A-Za-z0-9][A-Za-z0-9+-]*(?:[:=/][A-Za-z0-9.+~:=-]+)?$")
OPAM_TOKEN = re.compile(r"(?:^|[^A-Za-z0-9])opam(?:$|[^A-Za-z-]|-[0-9])", re.I)
OPAM_WRITERS = {"install", "cp", "mv", "ln", "rsync", "tee", "dd", "curl", "wget"}
RUST_PROXIES = {"cargo", "rustc", "rustdoc", "rustfmt", "cargo-clippy",
                "clippy-driver", "rust-gdb", "rust-lldb", "rust-analyzer"}
RUST_FLOAT = re.compile(r"^(?:stable|beta|nightly)(?:[-+].*)?$|^\d+(?:\.\d+)?$")
RUST_EXACT = re.compile(r"^\d+\.\d+\.\d+(?:-[\w.-]+)?$")
VAR_REF = re.compile(r"^\$(?:\{([A-Za-z_]\w*)\}|([A-Za-z_]\w*))$")
GHX = "__GHEXPR__"
GH_EXPR = re.compile(r"\$\{\{.*?\}\}", re.S)
CONTINUATION = re.compile(r"\\\r?\n")

# Wrappers whose first non-option word is the real command; per wrapper,
# the options that take a value.
WRAPPER_OPTS = {
    "sudo": {"-u", "-g", "-C", "-D", "-h", "-p", "-r", "-t", "-U", "-T", "-R",
             "--user", "--group", "--close-from", "--chdir", "--host", "--prompt",
             "--role", "--type", "--other-user", "--command-timeout", "--chroot"},
    "doas": {"-u", "-C"},
    "env": {"-u", "--unset", "-C", "--chdir", "-S", "--split-string"},
    "nohup": set(), "time": set(), "command": set(), "builtin": set(),
    "exec": {"-a"}, "nice": {"-n", "--adjustment"},
    "ionice": {"-c", "-n", "-p", "--class", "--classdata"},
    "stdbuf": {"-i", "-o", "-e", "--input", "--output", "--error"},
    "timeout": {"-s", "-k", "--signal", "--kill-after"},
    "xargs": {"-a", "-d", "-E", "-e", "-I", "-i", "-L", "-l", "-n", "-P", "-s",
              "--arg-file", "--delimiter", "--eof", "--replace", "--max-lines",
              "--max-args", "--max-procs", "--max-chars", "--process-slot-var"},
    "busybox": set(), "unbuffer": set(), "chronic": set(),
}
ASSIGN_WORD = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\+?=")

# 8b. docker/podman/nerdctl option tables (docker 27 `--help`).
DOCKER_CLIS = {"docker", "podman", "nerdctl"}
DOCKER_RUN_BOOL = {
    "-d", "--detach", "--disable-content-trust", "--init", "-i", "--interactive",
    "--no-healthcheck", "--oom-kill-disable", "--privileged", "-P",
    "--publish-all", "-q", "--quiet", "--read-only", "--rm", "--sig-proxy",
    "-t", "--tty", "--use-api-socket"}
DOCKER_RUN_VAL = {
    "--add-host", "--annotation", "-a", "--attach", "--blkio-weight",
    "--blkio-weight-device", "--cap-add", "--cap-drop", "--cgroup-parent",
    "--cgroupns", "--cidfile", "--cpu-period", "--cpu-quota", "--cpu-rt-period",
    "--cpu-rt-runtime", "-c", "--cpu-shares", "--cpus", "--cpuset-cpus",
    "--cpuset-mems", "--detach-keys", "--device", "--device-cgroup-rule",
    "--device-read-bps", "--device-read-iops", "--device-write-bps",
    "--device-write-iops", "--dns", "--dns-option", "--dns-search",
    "--domainname", "--entrypoint", "-e", "--env", "--env-file", "--expose",
    "--gpus", "--group-add", "--health-cmd", "--health-interval",
    "--health-retries", "--health-start-interval", "--health-start-period",
    "--health-timeout", "-h", "--hostname", "--ip", "--ip6", "--ipc",
    "--isolation", "--kernel-memory", "-l", "--label", "--label-file", "--link",
    "--link-local-ip", "--log-driver", "--log-opt", "--mac-address", "-m",
    "--memory", "--memory-reservation", "--memory-swap", "--memory-swappiness",
    "--mount", "--name", "--network", "--net", "--network-alias",
    "--oom-score-adj", "--pid", "--pids-limit", "--platform", "-p", "--publish",
    "--pull", "--restart", "--runtime", "--security-opt", "--shm-size",
    "--stop-signal", "--stop-timeout", "--storage-opt", "--sysctl", "--tmpfs",
    "--ulimit", "-u", "--user", "--userns", "--uts", "-v", "--volume",
    "--volume-driver", "--volumes-from", "-w", "--workdir"}
DOCKER_PULL_BOOL = {"-a", "--all-tags", "--disable-content-trust", "-q", "--quiet"}
DOCKER_PULL_VAL = {"--platform"}

# Floors: every rule's input count must reach these on a real tree (the
# kill-tests run on a copy of it), or the rule is probably not looking.
FLOORS = {
    "run blocks (mode 4)": 1,
    "uses refs (modes 6, 8a)": 20,
    "runner labels (mode 7)": 20,
    "jobs (8b, 9c, 10)": 10,
    "run lines read (8b, 8e, 8f, 9d)": 100,
    "docker image operands (8b)": 1,
    "local actions (8c)": 1,
    "version-selecting action steps (8d)": 1,
    "package-manager commands (9d)": 1,
    "composite steps compared (9a)": 1,
    "setup-ocaml-env calls (9b)": 1,
    "jobs calling setup-ocaml-env (9c)": 1,
    "shell keys (10)": 1,
}


def canon(text: str) -> list[str]:
    return [ln.strip() for ln in text.splitlines()
            if ln.strip() and not ln.strip().startswith("#")]


CANON_OPAM_RUN = canon(CANON["runs"]["steps"][CANON_OPAM_INDEX]["run"])


# ── Reading a workflow/action file through the YAML parse ─────────────

STR_TAG = "tag:yaml.org,2002:str"
MERGE_TAG = "tag:yaml.org,2002:merge"
YAML11_ONLY_BREAK = re.compile("[\x85\u2028\u2029]|\r(?!\n)")
YAML_LINE_END = re.compile("\r\n|[\n\r\x85\u2028\u2029]")
USES_TAIL = re.compile(r"[ \t]*(?:#[ \t]*(\S+))?[ \t]*")


def read_raw(path: Path) -> str:
    """The file's bytes decoded as UTF-8, with NO newline translation.

    `Path.read_text()` opens in universal-newline mode and turns every bare
    CR into LF before the parse, so YAML11_ONLY_BREAK's `\\r(?!\\n)` arm could
    never fire (C-202: a bare-CR workflow passed). Raises UnicodeDecodeError
    on a file that is not UTF-8; the caller refuses it."""
    return path.read_bytes().decode("utf-8")


class Parsed:
    """One file: its data, every `uses` node by path (line, value, comment),
    the paths of `uses` nodes refused by the walk, and parse findings."""

    def __init__(self, rel: str, text: str):
        self.rel = rel
        self.text = text
        self.doc: dict = {}
        self.uses: dict[tuple, tuple[int, str, str | None]] = {}
        self.bad_uses: set[tuple] = set()
        self.findings: list[str] = []


def parse_file(rel: str, text: str) -> Parsed:
    """Parse once (raises yaml.YAMLError on invalid YAML). A file with an
    anchor or alias is refused and its data is not read further."""
    p = Parsed(rel, text)
    if YAML11_ONLY_BREAK.search(text):
        p.findings.append(
            f"YAML-AMBIGUOUS: {rel} contains a NEL, LS, PS or bare CR "
            f"character: YAML 1.1 (this gate's parser) reads NEL/LS/PS as a "
            f"line break and YAML 1.2 does not, and git shows a bare CR as no "
            f"line break at all, so the gate, GitHub and the reviewer could "
            f"read different files (C-201, C-202).")
    for ev in yaml.parse(text, Loader=yaml.SafeLoader):
        if isinstance(ev, yaml.AliasEvent) or getattr(ev, "anchor", None):
            p.findings.append(
                f"YAML-ALIAS: {rel} line {ev.start_mark.line + 1}: anchors and "
                f"aliases are refused in workflow and action files; a value "
                f"reached through one is not spelled where it is used, so its "
                f"comment and context cannot be read (C-201).")
            return p
    loader = yaml.SafeLoader(text)
    try:
        node = loader.get_single_node()
        if node is None:
            return p
        _walk(p, node)
        try:
            doc = loader.construct_document(node)
        except yaml.YAMLError as exc:
            # A non-scalar key cannot be constructed into a dict (unhashable),
            # so without this the walk's own finding was lost behind a bare
            # "not valid YAML" (C-202). Report it, and read nothing further.
            if not p.findings:
                raise
            p.findings.append(f"YAML-AMBIGUOUS: {rel}: not constructible after the "
                              f"findings above ({getattr(exc, 'problem', exc)}) (C-202).")
            return p
    finally:
        loader.dispose()
    if not isinstance(doc, dict):
        p.findings.append(f"YAML-AMBIGUOUS: {rel} is not a mapping (C-201).")
        return p
    p.doc = doc
    return p


def _walk(p: Parsed, root) -> None:
    stack = [(root, ())]
    while stack:
        n, path = stack.pop()
        if isinstance(n, yaml.MappingNode):
            seen: set[str] = set()
            for k, v in n.value:
                if not isinstance(k, yaml.ScalarNode):
                    p.findings.append(
                        f"YAML-AMBIGUOUS: {p.rel} line {k.start_mark.line + 1}: a "
                        f"non-scalar mapping key (C-201).")
                    continue
                line = k.start_mark.line + 1
                if k.tag == MERGE_TAG:
                    p.findings.append(
                        f"YAML-ALIAS: {p.rel} line {line}: a `<<` merge key; "
                        f"merged keys are not spelled where they are used (C-201).")
                    continue
                if k.tag != STR_TAG and not (path == () and k.value == "on"):
                    p.findings.append(
                        f"YAML-AMBIGUOUS: {p.rel} line {line}: key `{k.value}` "
                        f"is read by YAML 1.1 as a {k.tag.rsplit(':', 1)[-1]}, "
                        f"by GitHub as a string; quote it (C-201).")
                if k.value in seen:
                    p.findings.append(
                        f"YAML-AMBIGUOUS: {p.rel} line {line}: duplicate key "
                        f"`{k.value}`; this gate reads the last one (C-201).")
                seen.add(k.value)
                kpath = path + (k.value,)
                if k.value == "uses":
                    _record_uses(p, n, k, v, kpath)
                stack.append((v, kpath))
        elif isinstance(n, yaml.SequenceNode):
            for i, item in enumerate(n.value):
                stack.append((item, path + (i,)))


def _record_uses(p: Parsed, m, k, v, path: tuple) -> None:
    line = (v.start_mark.line if hasattr(v, "start_mark") else k.start_mark.line) + 1
    if not isinstance(v, yaml.ScalarNode) or v.tag != STR_TAG:
        p.bad_uses.add(path)
        p.findings.append(f"UNSCANNED-USES: {p.rel} line {line}: a `uses:` value "
                          f"that is not a string (C-200).")
        return
    if (k.style is not None or m.flow_style or v.style not in (None, "'", '"')
            or v.start_mark.line != v.end_mark.line
            or k.start_mark.line != v.start_mark.line):
        p.bad_uses.add(path)
        p.findings.append(
            f"UNSCANNED-USES: {p.rel} line {line}: `uses: {v.value}` is not a "
            f"plain, one-line, block-style `uses: VALUE # <version>` (a quoted "
            f"key, flow style or a multi-line value), so its version comment "
            f"cannot be read; write it plainly (C-200, C-201).")
        return
    tail = YAML_LINE_END.split(p.text[v.end_mark.index:], 1)[0]
    cm = USES_TAIL.fullmatch(tail)
    if cm is None:
        p.bad_uses.add(path)
        p.findings.append(
            f"UNSCANNED-USES: {p.rel} line {line}: `uses: {v.value}` is followed "
            f"by `{tail.strip()[:60]}`, not by `# <version>` alone (C-200).")
        return
    p.uses[path] = (line, v.value, cm.group(1))


def shape_findings(doc: dict, rel: str, is_workflow: bool) -> list[str]:
    """The walkers below assume these shapes; anything else is refused rather
    than skipped (GitHub would reject most of it anyway)."""
    out = []
    if is_workflow:
        jobs = doc.get("jobs")
        if not isinstance(jobs, dict):
            return [f"YAML-AMBIGUOUS: {rel}: `jobs` is not a mapping (C-201)."]
        for jid, job in jobs.items():
            if not isinstance(job, dict):
                out.append(f"YAML-AMBIGUOUS: {rel}: job `{jid}` is not a mapping (C-201).")
                continue
            if "steps" in job and not isinstance(job["steps"], list):
                out.append(f"YAML-AMBIGUOUS: {rel}: job `{jid}` steps is not a list (C-201).")
                continue
            for i, st in enumerate(job.get("steps") or []):
                if not isinstance(st, dict):
                    out.append(f"YAML-AMBIGUOUS: {rel}: job `{jid}` step {i + 1} is not a mapping (C-201).")
                elif "run" in st and not isinstance(st["run"], str):
                    out.append(f"YAML-AMBIGUOUS: {rel}: job `{jid}` step {i + 1} `run` is not a string (C-201).")
            for k in ("env",):
                if k in job and job[k] is not None and not isinstance(job[k], dict):
                    out.append(f"YAML-AMBIGUOUS: {rel}: job `{jid}` `{k}` is not a literal mapping (C-201).")
        if "env" in doc and doc["env"] is not None and not isinstance(doc["env"], dict):
            out.append(f"YAML-AMBIGUOUS: {rel}: workflow `env` is not a literal mapping (C-201).")
    runs = doc.get("runs")
    if runs is not None:
        if not isinstance(runs, dict):
            out.append(f"YAML-AMBIGUOUS: {rel}: `runs` is not a mapping (C-201).")
        elif "steps" in runs:
            if not isinstance(runs["steps"], list):
                out.append(f"YAML-AMBIGUOUS: {rel}: `runs.steps` is not a list (C-201).")
            else:
                for i, st in enumerate(runs["steps"]):
                    if not isinstance(st, dict):
                        out.append(f"YAML-AMBIGUOUS: {rel}: step {i + 1} is not a mapping (C-201).")
                    elif "run" in st and not isinstance(st["run"], str):
                        out.append(f"YAML-AMBIGUOUS: {rel}: step {i + 1} `run` is not a string (C-201).")
    return out


def jobs_of(doc: dict) -> dict:
    """The `jobs` mapping, or {} when it is absent or not a mapping (which
    shape_findings refuses): every walker below iterates it, and a string
    there used to crash them (C-202)."""
    jobs = doc.get("jobs")
    return jobs if isinstance(jobs, dict) else {}


def all_steps(doc: dict):
    """(job id or None, path, step) for every step, plus job-level `uses:`."""
    runs = doc.get("runs")
    if isinstance(runs, dict) and isinstance(runs.get("steps"), list):
        for i, st in enumerate(runs["steps"]):
            yield None, ("runs", "steps", i), st
    jobs = doc.get("jobs")
    if isinstance(jobs, dict):
        for jid, job in jobs.items():
            if not isinstance(job, dict):
                continue
            if "uses" in job:
                yield jid, ("jobs", jid), {"uses": job["uses"], "with": job.get("with")}
            if isinstance(job.get("steps"), list):
                for i, st in enumerate(job["steps"]):
                    yield jid, ("jobs", jid, "steps", i), st


CACHE_EXACT = re.compile(r"^v?(\d+)\.(\d+)\.(\d+)$")


def cache_version_ok(ver: str) -> bool:
    """An actions/cache registry label that names a client for the CURRENT
    cache service: an exact vX.Y.Z at or above v3.4.0 / v4.2.0 (any v5+). A
    SHA is one fixed commit, so a bare major (`v3`) says only which tag it
    was read from, which may be a pre-v3.4.0 legacy client (C-202)."""
    m = CACHE_EXACT.match(ver)
    if not m:
        return False
    major, minor = int(m.group(1)), int(m.group(2))
    if major <= 2:
        return False
    floor = {3: (3, 4), 4: (4, 2)}.get(major)
    return not (floor and (major, minor) < floor)


def resolve_matrix(value: str, matrix) -> list[str] | None:
    """Literal values of a bare `${{ matrix.KEY }}`, else None (unresolvable)."""
    m = MATRIX_REF.match(value)
    if not (m and isinstance(matrix, dict)):
        return None
    vals = matrix.get(m.group(1))
    if not isinstance(vals, list):
        vals = [] if vals is None else None
    if vals is None:
        return None
    vals = list(vals)
    for inc in matrix.get("include") or []:
        if isinstance(inc, dict) and m.group(1) in inc:
            vals.append(inc[m.group(1)])
    if not vals or any(not isinstance(v, (str, int, float)) or EXPR.search(str(v))
                       for v in vals):
        return None
    return [str(v) for v in vals]


def job_matrix(doc: dict, jid):
    if jid is None:
        return None
    job = jobs_of(doc).get(jid)
    if not isinstance(job, dict) or not isinstance(job.get("strategy"), dict):
        return None
    return job["strategy"].get("matrix")


def repo_of(action: str) -> str:
    return "/".join(action.lower().split("/")[:2])


def local_target(repo: Path, full: str) -> tuple[str | None, str | None]:
    """(normalised path, None) for a local `./X` ref, or (None, reason)."""
    if "@" in full:
        return None, "a local reference cannot carry an `@ref`"
    np = posixpath.normpath(full)
    if np in (".", "") or np.startswith(("..", "/")):
        return None, "it does not name a path inside the repository"
    return np, None


def is_soe(full, repo: Path) -> bool:
    """True if a `uses:` value reaches setup-ocaml-env under ANY spelling:
    normalised, case-folded (macOS and Windows runners fold case) or through
    a symlink."""
    if not isinstance(full, str) or not full.startswith("./"):
        return False
    np = posixpath.normpath(full.split("@", 1)[0])
    if np.lower() == SOE_NORM.lower():
        return True
    try:
        return (repo / np).resolve() == (repo / SOE_NORM).resolve()
    except OSError:
        return False


# ── Modes 6, 8a, 8c, 8d: every `uses:` ────────────────────────────────

def uses_findings(p: Parsed, registry: dict, repo: Path, counts: dict) -> list[str]:
    doc, rel = p.doc, p.rel
    out: list[str] = []
    step_paths = set()
    for jid, path, st in all_steps(doc):
        if not isinstance(st, dict) or "uses" not in st:
            continue
        upath = path + ("uses",)
        step_paths.add(upath)
        counts["uses refs (modes 6, 8a)"] += 1
        if upath in p.bad_uses:
            continue
        if upath not in p.uses:
            out.append(f"UNSCANNED-USES: {rel}: `uses: {st['uses']!r}` was not found "
                       f"as a plain YAML node (C-201).")
            continue
        line, full, comment = p.uses[upath]
        job_level = len(path) == 2
        if full.startswith("./"):
            np, why = local_target(repo, full)
            if np is None:
                out.append(f"LOCAL-ACTION: {rel} uses `{full}` (line {line}): {why} (C-201).")
                continue
            if job_level:
                ok = (posixpath.dirname(np) == str(WORKFLOW_DIR)
                      and np.endswith((".yml", ".yaml")) and (repo / np).is_file())
                if not ok:
                    out.append(f"LOCAL-ACTION: {rel} job `{jid}` calls `{full}` (line "
                               f"{line}), which is not an existing "
                               f".github/workflows/*.yml|yaml file (C-201).")
                continue
            found = [n for n in ("action.yml", "action.yaml") if (repo / np / n).is_file()]
            if len(found) != 1:
                out.append(f"LOCAL-ACTION: {rel} uses `{full}` (line {line}): "
                           f"{'no' if not found else 'both'} action.yml/action.yaml "
                           f"in {np} (C-201).")
            continue
        if full.lower().startswith("docker://"):
            if not DIGEST_REF.match(full):
                out.append(f"FLOATING-TOOLCHAIN: {rel} uses `{full}` (line {line}): a "
                           f"docker image must be pinned by `@sha256:<digest>` (C-200).")
            continue
        action, at, ref = full.partition("@")
        action_l = action.lower()
        repo_l = repo_of(action)
        if repo_l == "ocaml/setup-ocaml":
            out.append(
                f"FLOATING-TOOLCHAIN: {rel} uses `{full}` (line {line}). Every setup-ocaml "
                f"release resolves opam to the newest upstream release at run "
                f"time (v2's bundled cache client also talks to the retired "
                f"cache service, C-176), whatever ref pins the action itself. "
                f"Use ./.github/actions/setup-ocaml-env, which pins opam (C-179).")
            continue
        if not at or not SHA_REF.match(ref):
            out.append(
                f"FLOATING-TOOLCHAIN: {rel} uses `{full}` (line {line}): a third-party action "
                f"must be pinned by a 40-hex commit SHA with a `# <version>` "
                f"comment (tags and branches are mutable; run "
                f"scripts/tools/pin_actions.py --pin) (C-200).")
            continue
        recorded = registry.get(repo_l, {}).get(ref)
        if recorded is None:
            out.append(f"FLOATING-TOOLCHAIN: {rel} uses `{full}` (line {line}), a SHA "
                       f"not recorded in {PIN_REGISTRY} (C-200).")
            continue
        if comment != recorded:
            out.append(f"FLOATING-TOOLCHAIN: {rel} uses `{full}` (line {line}) with "
                       f"comment `# {comment}`, but {PIN_REGISTRY} records that SHA "
                       f"as `{recorded}` (C-200, C-201).")
            continue
        if action_l.split("/")[:2] == ["actions", "cache"] and not cache_version_ok(recorded):
            vm = VERSION_REF.match(recorded)
            if not vm:
                why = ("whose registry label is not a version, so the gate cannot "
                       "show it is not a client for GitHub's retired legacy cache "
                       "service (C-176)")
            elif CACHE_EXACT.match(recorded) or int(vm.group(1)) <= 2:
                why = ("which talks to GitHub's retired legacy cache service: every "
                       "restore and save fails with only a WARNING, so the job stays "
                       "green with no cache (C-176)")
            else:
                why = ("whose registry label is not an exact vX.Y.Z: a SHA is one "
                       "commit, and a bare major names whichever release the tag "
                       "pointed at when it was pinned, possibly a pre-v3.4.0 "
                       "client for the retired legacy cache service (C-176, C-202)")
            out.append(
                f"LEGACY-CACHE: {rel} uses `{action}@{ref} # {recorded}` (line {line}), "
                f"{why}. Use actions/cache >= v4.2.0 (or >= v3.4.0), registered "
                f"with its exact vX.Y.Z.")
        with_ = st.get("with")
        if with_ is not None and not isinstance(with_, dict):
            out.append(f"FLOATING-TOOLCHAIN: {rel}: `{action}` (line {line}) `with:` is "
                       f"not a literal mapping (C-201).")
            continue
        with_ = with_ or {}
        matrix = job_matrix(doc, jid)
        if repo_l in VERSION_ACTIONS:
            counts["version-selecting action steps (8d)"] += 1
            req, allowed = VERSION_ACTIONS[repo_l]
            if req not in with_:
                out.append(
                    f"FLOATING-TOOLCHAIN: {rel}: `{action}` (line {line}) has no "
                    f"`{req}:` input, so the version comes from a file, the image "
                    f"or the action's default, none of which this gate reads "
                    f"(VERSION_ACTIONS) (C-201).")
            for k in with_:
                if k not in allowed:
                    out.append(
                        f"FLOATING-TOOLCHAIN: {rel}: `{action}` (line {line}) input "
                        f"`{k}` is not in this gate's allow-list {sorted(allowed)} "
                        f"for that action: the gate does not model what it does "
                        f"to the version (VERSION_ACTIONS) (C-201).")
        for k, v in with_.items():
            if not VERSION_INPUT.match(str(k)):
                continue
            if isinstance(v, (int, float)) and not isinstance(v, bool):
                out.append(
                    f"FLOATING-TOOLCHAIN: {rel}: `{action}` (line {line}) input `{k}: {v!r}` is "
                    f"a YAML number, not a version: YAML drops trailing zeros (an "
                    f"unquoted 3.10 reads as 3.1); quote an exact X.Y.Z (C-201).")
                continue
            vals = [str(v)] if not EXPR.search(str(v)) else resolve_matrix(str(v).strip(), matrix)
            if vals is None:
                out.append(f"FLOATING-TOOLCHAIN: {rel}: `{action}` (line {line}) input "
                           f"`{k}: {v}` is an expression this gate cannot resolve (C-200).")
                continue
            for x in vals:
                if not EXACT_VERSION.match(x.strip()):
                    out.append(
                        f"FLOATING-TOOLCHAIN: {rel}: `{action}` (line {line}) input `{k}: {x}` "
                        f"is not an exact version (stable/nightly/latest, a bare "
                        f"major or a minor all resolve at run time) (C-200).")
    for upath, (line, val, _c) in p.uses.items():
        if upath not in step_paths:
            out.append(f"UNSCANNED-USES: {rel} line {line}: a `uses` key that is not "
                       f"a step's or a job's (`{val}`) (C-201).")
    return out


def registry_findings(registry: dict) -> list[str]:
    out = []
    for repo_l in sorted(registry):
        if repo_l not in VERSION_ACTIONS and repo_l not in NOT_TOOLCHAIN:
            out.append(
                f"UNCLASSIFIED-ACTION: {repo_l} is registered in {PIN_REGISTRY} but "
                f"is in neither VERSION_ACTIONS nor NOT_TOOLCHAIN in "
                f"check_workflow_triggers.py; classify it (and list its version "
                f"inputs if it selects a toolchain) (C-201).")
    return out


# ── 8c: local action files ────────────────────────────────────────────

def local_action_findings(paths: list[Path], parsed: dict[str, Parsed], repo: Path,
                          counts: dict) -> list[str]:
    out = []
    dirs: dict[Path, list[str]] = {}
    for a in paths:
        dirs.setdefault(a.parent, []).append(a.name)
    for d, names in sorted(dirs.items()):
        if len(names) > 1:
            out.append(f"LOCAL-ACTION: {d.relative_to(repo)} holds both {sorted(names)}; "
                       f"which one GitHub runs is not this gate's to guess (C-201).")
    for a in paths:
        rel = str(a.relative_to(repo))
        p = parsed.get(rel)
        if p is None:
            continue
        counts["local actions (8c)"] += 1
        runs = p.doc.get("runs") if isinstance(p.doc, dict) else None
        using = str((runs or {}).get("using", "")) if isinstance(runs, dict) else ""
        if using == "composite":
            continue
        if using == "docker":
            img = str(runs.get("image", ""))
            if not DIGEST_REF.match(img):
                out.append(
                    f"FLOATING-IMAGE: {rel} is a docker action with image `{img}`: "
                    f"only `docker://NAME@sha256:<64 hex>` is allowed (a tag floats; "
                    f"a Dockerfile's FROM and RUN lines are not read) (C-201).")
            continue
        out.append(f"LOCAL-ACTION: {rel} has runs.using `{using}`: only composite "
                   f"and digest-pinned docker local actions are allowed (a node "
                   f"action's JavaScript is not read) (C-201).")
    return out


# ── 8b images in job fields ───────────────────────────────────────────

def job_image_findings(doc: dict, rel: str) -> list[str]:
    out = []
    for jid, job in jobs_of(doc).items():
        if not isinstance(job, dict):
            continue
        matrix = job_matrix(doc, jid)
        cands = []
        if "container" in job:
            c = job["container"]
            img = c.get("image") if isinstance(c, dict) else c
            cands.append(("container", img))
        svcs = job.get("services")
        if svcs is not None:
            if not isinstance(svcs, dict):
                out.append(f"FLOATING-IMAGE: {rel} job `{jid}`: `services` is not a "
                           f"literal mapping (C-201).")
            else:
                for sname, svc in svcs.items():
                    img = svc.get("image") if isinstance(svc, dict) else None
                    cands.append((f"service `{sname}`", img))
        for what, img in cands:
            if not isinstance(img, str):
                out.append(f"FLOATING-IMAGE: {rel} job `{jid}` {what}: no literal image "
                           f"(C-201).")
                continue
            vals = [img] if not EXPR.search(img) else resolve_matrix(img.strip(), matrix)
            if vals is None:
                out.append(f"FLOATING-IMAGE: {rel} job `{jid}` {what} `{img}` is an "
                           f"expression this gate cannot resolve (C-201).")
                continue
            why = ("a job container runs every step, including the pinned opam "
                   "step's curl and sha256sum" if what == "container" else
                   "a service floats the behaviour of every check that talks to it")
            for v in vals:
                if not DIGEST_IMAGE.match(v.strip()):
                    out.append(
                        f"FLOATING-IMAGE: {rel} job `{jid}` {what} `{v}` is not pinned "
                        f"by digest (NAME@sha256:<64 hex>): a tag is re-pointed "
                        f"without a commit, and {why} (C-201).")
    return out


# ── 10: shells ────────────────────────────────────────────────────────

def shell_findings(doc: dict, rel: str, counts: dict) -> list[str]:
    out = []

    def check(where, v):
        counts["shell keys (10)"] += 1
        if v != SHELL_ALLOW:
            out.append(
                f"SHELL: {rel} {where} is `{v}`; every `shell:` must be exactly "
                f"`bash` (GitHub's `bash --noprofile --norc -eo pipefail {{0}}`). A "
                f"custom template can drop -e or never run the script (`bash -c "
                f"true {{0}}` exits 0 unrun) (C-201).")

    def defaults(where, block):
        d = block.get("defaults") if isinstance(block, dict) else None
        if d is None:
            return
        r = d.get("run") if isinstance(d, dict) else None
        if isinstance(r, dict) and "shell" in r:
            check(f"{where}defaults.run.shell", r["shell"])
        elif not isinstance(d, dict) or (r is not None and not isinstance(r, dict)):
            out.append(f"SHELL: {rel} {where}defaults is not a literal mapping (C-201).")

    defaults("", doc)
    for jid, job in jobs_of(doc).items():
        if isinstance(job, dict):
            defaults(f"job `{jid}` ", job)
    for jid, path, st in all_steps(doc):
        if isinstance(st, dict) and "shell" in st:
            name = st.get("name") or f"step {path[-1] + 1}"
            where = f"job `{jid}` step `{name}` shell" if jid is not None else f"step `{name}` shell"
            check(where, st["shell"])
    return out


# ── Reading run: text (8b, 8e, 8f, 9d) ────────────────────────────────

OPS = ["<<<", "&>>", ";;&", ">>", "<<", "&&", "||", "|&", ";;", ";&", "&>", ">&",
       "<&", "<>", ">|", "<(", ">(", "|", "&", ";", "(", ")", "<", ">"]
PUNCT = set("();<>|&")
REDIRECT_OPS = {">", ">>", ">|", "<", "<<", "<<<", "&>", "&>>", ">&", "<&", "<>"}
PIPE_OPS = {"|", "|&"}


PIPE_TAIL = re.compile(r"(?:\||&&)\s*$")


def logical_lines(text: str):
    """Code lines, with backslash-newline joined, comments dropped, and a
    line that ends in `|`, `|&`, `||` or `&&` joined to the next one (bash
    continues the pipeline or list there: C-202, `curl ... |` NEWLINE
    `bash` was two lines to the gate)."""
    carry = ""
    for ln in CONTINUATION.sub(" ", text).splitlines():
        code = strip_comment(ln)
        if not code:
            continue
        if carry:
            code = f"{carry} {code}"
        if PIPE_TAIL.search(code):
            carry = code
            continue
        carry = ""
        yield code
    if carry:
        yield carry


def split_ops(t: str) -> list[str]:
    i, out = 0, []
    while i < len(t):
        for op in OPS:
            if t.startswith(op, i):
                out.append(op)
                i += len(op)
                break
        else:
            out.append(t[i])
            i += 1
    return out


def tokenize(line: str) -> list[tuple[str, str]]:
    lx = shlex.shlex(line, posix=True, punctuation_chars=True)
    lx.whitespace_split = True
    lx.commenters = ""   # comments are already dropped; `#` inside a word is literal
    try:
        toks = list(lx)
    except ValueError:   # unbalanced quotes: fall back to a quote-blind split
        toks = [t.strip("'\"") for t in re.findall(r"[();<>|&]+|[^\s();<>|&]+", line)]
    out = []
    for t in toks:
        if t and set(t) <= PUNCT:
            out.extend(("OP", op) for op in split_ops(t))
        else:
            out.append(("W", t))
    return out


def pipelines(tokens) -> list[list[tuple[list[str], list[str]]]]:
    """Pipelines of simple commands (words, redirection targets)."""
    result, pipe, words, redirs = [], [], [], []
    want_target = False
    prev = None

    def end_cmd():
        nonlocal words, redirs
        if words or redirs:
            pipe.append((words, redirs))
        words, redirs = [], []

    def end_pipe():
        nonlocal pipe
        end_cmd()
        if pipe:
            result.append(pipe)
        pipe = []

    for kind, t in tokens:
        if kind == "OP":
            if t in REDIRECT_OPS:
                want_target = True
            elif t in PIPE_OPS:
                # `( ... ) | x`: the group is the producer. Keep it as a `)`
                # member, or the pipe would start at x (C-202).
                if prev == ")" and not (words or redirs) and not pipe:
                    pipe.append(([")"], []))
                end_cmd()
            else:
                if t in ("<(", ">("):
                    # `> >(cmd)`: the process substitution IS the target, so
                    # cmd's first word is not taken as a file name (C-202).
                    want_target = False
                end_pipe()
            prev = t
            continue
        prev = None
        if want_target:
            redirs.append(t)
            want_target = False
        else:
            words.append(t)
    end_pipe()
    return result


def _skip_opt(opt: str, valset: set, i: int) -> int:
    """Index after option `opt` (at i-1) and its value, if it takes one."""
    if opt.startswith("--"):
        return i + (1 if ("=" not in opt and opt in valset) else 0)
    for j, ch in enumerate(opt[1:]):
        if f"-{ch}" in valset:
            return i + (1 if j == len(opt) - 2 else 0)
    return i


def command_word(words: list[str]) -> tuple[int | None, list[str]]:
    """Index of the real command word after `VAR=val` prefixes and wrappers."""
    i, wrappers = 0, []
    while i < len(words):
        w = words[i]
        if ASSIGN_WORD.match(w) or w in RESERVED_PREFIX:
            i += 1
            continue
        b = posixpath.basename(w)
        if b in WRAPPER_OPTS:
            wrappers.append(b)
            i += 1
            if b == "command" and i < len(words) and words[i] in ("-v", "-V"):
                return None, wrappers           # a lookup, not an execution
            while i < len(words) and words[i].startswith("-") and words[i] != "-":
                opt = words[i]
                i += 1
                if opt == "--":
                    break
                i = _skip_opt(opt, WRAPPER_OPTS[b], i)
            if b == "env":
                while i < len(words) and ASSIGN_WORD.match(words[i]):
                    i += 1
            if b == "timeout" and i < len(words):
                i += 1                           # the duration
            continue
        return i, wrappers
    return None, wrappers


def _stdin_operand(a: str, ctx) -> bool:
    """`a` is `-` or a stdin path, also through a `$VAR` that the run block
    assigns literally (C-202: `D=/dev/stdin; curl ... | bash "$D"`)."""
    m = VAR_REF.fullmatch(a)
    if m and ctx is not None:
        vals = ctx.binds.literal(m.group(1) or m.group(2))
        return bool(vals) and any(v == "-" or is_stdin_path(v) for v in vals)
    return a == "-" or is_stdin_path(a)


def stdin_program(cw: str, args: list[str], ctx=None) -> bool:
    """True if `cw` with `args` demonstrably reads its PROGRAM from stdin.
    After a fetcher this only picks 8f's message: every command there that
    is not in FETCH_CONSUMERS is refused whatever this returns."""
    if cw in ("source", "."):
        rest = [a for a in args if a != "--"]
        if rest[:1] == ["-p"]:          # bash 5.3 `source -p PATH FILE`
            rest = rest[2:]
        return bool(rest) and _stdin_operand(rest[0], ctx)
    if cw in AWKS:
        return any(a in ("-f", "--file") and j + 1 < len(args) and _stdin_operand(args[j + 1], ctx)
                   or (a.startswith("--file=") and _stdin_operand(a[7:], ctx))
                   for j, a in enumerate(args))
    if cw in SHELLS:
        i = 0
        while i < len(args):
            a = args[i]
            if a.startswith("-") and not a.startswith("--") and len(a) > 1:
                if "c" in a[1:]:
                    return False
                if "s" in a[1:]:
                    return True
                if a[1:] in ("o", "O"):
                    i += 2
                    continue
                i += 1
                continue
            if a.startswith("+") or a.startswith("--"):
                i += 2 if a in ("+o", "+O", "--rcfile", "--init-file") else 1
                continue
            return _stdin_operand(a, ctx)        # else a script file
        return True
    if OTHER_INTERPRETERS.match(cw):
        i = 0
        while i < len(args):
            a = args[i]
            if _stdin_operand(a, ctx):
                return True
            if a.startswith(("-c", "-m", "-e", "-E", "-r", "--eval", "-p", "--print", "-Command")):
                return False
            if a in ("-W", "-X", "-I", "-M"):
                i += 2
                continue
            if a.startswith("-"):
                i += 1
                continue
            return False
        return True
    return False


class Bindings:
    """Shell variables assigned in one run block: literal values, and the
    names with any other binding (non-literal value, `+=`, a loop, `read`,
    `${X:=...}`, `printf -v`...), which are unresolvable."""

    ASSIGN = re.compile(
        r"(?:^|(?<=[\s;&|(\"']))(?:(?:export|readonly|local|declare|typeset)\s+(?:-\w+\s+)*)?"
        r"([A-Za-z_]\w*)(\+?)=")
    # Other ways a name gets a value in bash.
    BINDER = (r"(?:\bfor|\bselect)\s+{n}\s+in\b"
              r"|\b(?:read|mapfile|readarray|unset|export|declare|typeset|local|readonly)\b"
              r"[^;&|\n]*(?<![\w$]){n}(?!\w)"
              r"|\bprintf\s+-v\s*{n}\b|\bgetopts\s+\S+\s+{n}\b|\$\{{{n}:?=")
    LITERAL = re.compile(r"\"[^\"$`\\]*\"|'[^']*'|[^\s;&|$`\"'\\()<>]*(?=$|[\s;&|)])")

    def __init__(self, text: str):
        self.text = text
        self.vals: dict[str, list[str]] = {}
        self.spans: dict[str, list[tuple[int, int]]] = {}
        self.dynamic: set[str] = set()
        for m in self.ASSIGN.finditer(text):
            name = m.group(1)
            lm = self.LITERAL.match(text, m.end())
            # `+=`, a non-literal value, or a `${{ }}` (opaque) value
            if m.group(2) or lm is None or GHX in lm.group(0):
                self.dynamic.add(name)
                continue
            self.vals.setdefault(name, []).append(lm.group(0).strip("\"'"))
            self.spans.setdefault(name, []).append((m.start(1), lm.end()))

    def literal(self, name: str) -> list[str] | None:
        if name in self.dynamic or name not in self.vals:
            return None
        t = self.text
        for a, b in sorted(self.spans[name], reverse=True):
            t = t[:a] + " " + t[b:]
        t = re.sub(r"\$(?:\{" + name + r"\}|" + name + r"(?![\w]))", " ", t)
        if re.search(r"(?<![\w])" + name + r"(?![\w])", t):
            return None            # bound some other way, or a ${name...} form
        return self.vals[name]

    def rebinds(self, name: str) -> bool:
        """True if the run block gives `name` a value in any recognised way."""
        return (name in self.vals or name in self.dynamic
                or re.search(self.BINDER.format(n=name), self.text) is not None)


class RunCtx:
    def __init__(self, label: str, run_text: str, env_layers: list, built: set,
                 soe_file: bool, opam_step: bool, counts: dict):
        self.label = label
        self.env_layers = env_layers          # [step env, job env, workflow env]
        self.built = built                    # tags built earlier in this job
        self.soe_file = soe_file
        self.opam_step = opam_step            # the canonical opam step itself
        self.counts = counts
        text = "\n".join(logical_lines(run_text))
        if soe_file:
            text = text.replace("${{ inputs.system-packages }}",
                                " ".join(sorted(SYSPKG_ALLOW)))
        self.text = GH_EXPR.sub(GHX, text)
        self.binds = Bindings(self.text)
        # 8f: a block that names a fetcher anywhere, and the functions it
        # defines (C-202).
        self.fetch_block = FETCHER_WORD.search(dequote(self.text)) is not None
        self.funcs = {a or b for a, b in FUNC_DEF.findall(self.text)}


ANSI_C = re.compile(r"\$'((?:[^'\\]|\\.)*)'")


def dequote(text: str) -> str:
    """`text` with ANSI-C `$'...'` strings decoded and every quote and
    backslash dropped, so `"cu""rl"`, `c\\url` and `$'\\x63url'` read as
    curl when deciding whether a run block fetches (C-202)."""
    def dec(m):
        try:
            return m.group(1).encode("latin-1", "backslashreplace").decode("unicode_escape")
        except (UnicodeDecodeError, ValueError):
            return m.group(1)
    return re.sub(r"[\"'\\]", "", ANSI_C.sub(dec, text))


def fetch_in_subst(text: str) -> str | None:
    """The first `$(...)`, backtick, `<(...)` or `>(...)` in `text` (across
    lines) whose body names curl or wget, or None. Single-quoted text is
    literal and skipped; a `bash -c '...'` string is read again on its own
    (analyze_line), so a fetcher inside it is still found. Fail closed: an
    unclosed opener runs to the end of the text, and a fetcher named inside
    a quoted string within the body counts (C-202)."""
    stack: list[tuple[str, int, str | None]] = []   # (opener, body start, outer quote)
    quote = None
    i, n = 0, len(text)
    while i < n:
        c = text[i]
        if quote == "'":
            if c == "'":
                quote = None
            i += 1
            continue
        if c == "\\":
            i += 2
            continue
        if c == "'" and quote is None:
            quote = "'"
            i += 1
            continue
        if c == '"':
            quote = None if quote == '"' else '"'
            i += 1
            continue
        if c == "`":
            if stack and stack[-1][0] == "`":
                op, start, q = stack.pop()
                if FETCHER_WORD.search(text, start, i):
                    return text[start - 1:i + 1]
                quote = q
            else:
                stack.append(("`", i + 1, quote))
                quote = None
            i += 1
            continue
        if c == "(":
            opener = text[i - 1] if i and text[i - 1] in "$<>" else "("
            stack.append((opener, i + 1, quote))
            quote = None
            i += 1
            continue
        if c == ")" and stack and stack[-1][0] != "`":
            op, start, q = stack.pop()
            if op != "(" and FETCHER_WORD.search(text, start, i):
                return text[start - 2:i + 1]
            quote = q
            i += 1
            continue
        i += 1
    for op, start, _q in stack:
        if op != "(" and FETCHER_WORD.search(text, start):
            return text[max(start - 2, 0):][:100]
    return None


def resolve_word(tok: str, ctx: RunCtx) -> list[str] | None:
    """The words a package-manager operand can expand to, or None."""
    if GHX in tok or "`" in tok or any(c in tok for c in "{}*?["):
        return None
    m = VAR_REF.fullmatch(tok)
    if m:
        vals = ctx.binds.literal(m.group(1) or m.group(2))
        if vals is None:
            return None
        words = [w for v in vals for w in v.split()]
        # an unquoted expansion is globbed too: `P='op*'; conda install $P`
        if any(c in w for w in words for c in "{}*?["):
            return None
        return words
    if "$" in tok:
        return None
    return [tok]


def analyze_text(text: str, ctx: RunCtx, depth: int = 0) -> list[str]:
    out = []
    hit = fetch_in_subst(text)
    if hit:
        out.append(f"FETCH-EXEC: {ctx.label}: `{' '.join(hit.split())[:100]}` puts "
                   f"curl/wget inside a command or process substitution: the gate "
                   f"cannot follow fetched text once it is shell text or a file "
                   f"descriptor (eval, `sh -c`, a here-string, a command word and "
                   f"GITHUB_ENV can all run it). Write it to a file with -o (C-202).")
    for code in logical_lines(text):
        out.extend(analyze_line(code, ctx, depth))
    return out


def resolve_cmd_word(raw: str, ctx: RunCtx) -> list[str] | None:
    """The command names a command word can be: itself if literal, the
    literal values of a `$VAR` the run block assigns or a literal `env:` sets,
    else None (unresolvable)."""
    if GHX in raw or "`" in raw or "$(" in raw:
        return None
    m = VAR_REF.fullmatch(raw)
    if m:
        name = m.group(1) or m.group(2)
        vals = ctx.binds.literal(name)
        if vals is None and not ctx.binds.rebinds(name):
            for layer in ctx.env_layers:
                if isinstance(layer, dict) and name in layer:
                    v = layer[name]
                    vals = [v] if isinstance(v, str) and not EXPR.search(v) else None
                    break
        if not vals:
            return None
        return [posixpath.basename(w.split()[0]) if w.split() else "" for w in vals]
    if "$" in raw:
        return None
    return [posixpath.basename(raw)]


def fetch_pipe_findings(pipe, ctx: RunCtx, code: str) -> list[str]:
    """8f's pipeline arms (C-202): after a fetcher -- or, in a fetch block,
    after a group closer, a function the block defines or an unresolvable
    command word -- every command must be in FETCH_CONSUMERS, not under
    xargs, with no command-substitution operand, and nothing may write to a
    GITHUB_* file. Fail closed."""
    out, lab = [], ctx.label
    tainted, why = False, ""
    for k, (words, redirs) in enumerate(pipe):
        ci, wrappers = command_word(words)
        raw = words[ci] if ci is not None else (words[0] if words else "")
        names = resolve_cmd_word(raw, ctx) if ci is not None else None
        cw = posixpath.basename(raw) if ci is not None else ""
        args = words[ci + 1:] if ci is not None else []
        if tainted:
            shown = cw or raw or "<no command>"
            if ci is None or names is None or not set(names) <= FETCH_CONSUMERS:
                if names and stdin_program(names[0], args, ctx):
                    tail = "which runs it as a program"
                else:
                    tail = (f"which is not in FETCH_CONSUMERS (commands that do not "
                            f"run their input), so the gate cannot show it does not "
                            f"run it as a program")
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` pipes fetched text "
                           f"{why}into `{shown}`, {tail} (C-201, C-202).")
            elif "xargs" in wrappers:
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` pipes fetched text "
                           f"{why}into `{shown}` under xargs, which runs a command "
                           f"built from it (C-202).")
            elif any("$(" in w or "`" in w for w in words):
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` pipes fetched text "
                           f"{why}into `{shown}` with a command-substitution operand, "
                           f"which inherits the pipe as its stdin (C-202).")
            if any(GH_FILES.search(x) for x in words + redirs):
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` writes fetched text to a "
                           f"GITHUB_* file or BASH_ENV, which a later step runs or "
                           f"reads as environment (C-202).")
            continue
        is_fetch = names is not None and bool(set(names) & FETCHERS)
        if is_fetch:
            tainted, why = True, ""
            if any(GH_FILES.search(x) for x in words + redirs):
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` writes fetched text to a "
                           f"GITHUB_* file or BASH_ENV, which a later step runs or "
                           f"reads as environment (C-202).")
        elif k == 0 and ci is not None and names is None:
            # A command word the gate cannot resolve (`$CMD`, `$'\x63url'`,
            # `${{ }}`) may BE a fetcher, in any run block.
            if len(pipe) > 1:
                tainted = True
                why = (f"(from `{raw}`, a command word this gate cannot resolve, "
                       f"which may be a fetcher) ")
        elif k == 0 and ctx.fetch_block and not ctx.opam_step and (
                raw in CLOSERS or (names is not None and set(names) & ctx.funcs)):
            if raw in CLOSERS and any(GH_FILES.search(x) for x in redirs):
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` redirects a group's "
                           f"output to a GITHUB_* file or BASH_ENV in a run block that "
                           f"fetches (C-202).")
            if len(pipe) > 1:
                tainted = True
                why = (f"(from `{raw}`, which in a run block that fetches may be "
                       f"carrying a fetcher's output) ")
        if (not tainted and ctx.fetch_block and not ctx.opam_step and names
                and stdin_program(names[0], args, ctx)):
            # `echo 'curl ... | sh' | sh`, `bash <<< '...'`: a program read
            # from stdin in a block that fetches; its text is not read.
            out.append(f"FETCH-EXEC: {lab}: `{code[:100]}`: `{cw}` reads its program "
                       f"from stdin in a run block that fetches, and the gate does not "
                       f"read that program (a here-string, a pipe, a redirected file) "
                       f"(C-202).")
    return out


def program_expansion_findings(cw: str, prog: str, ctx: RunCtx, code: str,
                               depth: int) -> list[str]:
    """`sh -c PROG` / `eval PROG` in a run block that fetches: a `$VAR` in
    PROG is read through its literal assignments in the block (each value
    analysed as a program); any other expansion is refused, since its value
    is a program the gate cannot read (C-202: `X='curl ... | sh'; bash -c
    "$X"`)."""
    if not ctx.fetch_block or ctx.opam_step or ("$" not in prog and "`" not in prog
                                                and GHX not in prog):
        return []
    out = []
    for m in re.finditer(r"\$(?:\{([A-Za-z_]\w*)\}|([A-Za-z_]\w*))", prog):
        vals = ctx.binds.literal(m.group(1) or m.group(2))
        if vals is None:
            out.append(f"FETCH-EXEC: {ctx.label}: `{code[:100]}`: `{cw}` runs a program "
                       f"built from `{m.group(0)}`, which this gate cannot resolve, in a "
                       f"run block that fetches (C-202).")
            return out
        for v in vals:
            out.extend(analyze_text(v, ctx, depth + 1))
    rest = re.sub(r"\$(?:\{[A-Za-z_]\w*\}|[A-Za-z_]\w*)", "", prog)
    if "$" in rest or "`" in rest or GHX in rest:
        out.append(f"FETCH-EXEC: {ctx.label}: `{code[:100]}`: `{cw}` runs a program "
                   f"with an expansion this gate cannot resolve, in a run block that "
                   f"fetches (C-202).")
    return out


def fetch_block_findings(tokens, ctx: RunCtx, code: str) -> list[str]:
    """8f's block-level arms (C-202), in a run block that names a fetcher:
    a process substitution whose command is not in FETCH_CONSUMERS, and the
    words of FETCH_BLOCK_WORDS and `expand_aliases`."""
    if not ctx.fetch_block or ctx.opam_step:
        return []
    out, lab = [], ctx.label
    for j, (kind, t) in enumerate(tokens):
        if kind == "OP" and t in ("<(", ">("):
            inner = []
            for k2, t2 in tokens[j + 1:]:
                if k2 == "OP":
                    break
                inner.append(t2)
            ci, wrappers = command_word(inner)
            names = resolve_cmd_word(inner[ci], ctx) if ci is not None else None
            if names is None or not set(names) <= FETCH_CONSUMERS or "xargs" in wrappers:
                shown = inner[ci] if ci is not None else "<no command>"
                out.append(f"FETCH-EXEC: {lab}: `{code[:100]}`: the process "
                           f"substitution `{t}{shown} ...)` in a run block that fetches "
                           f"runs `{shown}`, which is not in FETCH_CONSUMERS, on "
                           f"whatever is written to it or on the shell's stdin (C-202).")
        elif kind == "W" and (t in FETCH_BLOCK_WORDS or t == "expand_aliases"):
            what = FETCH_BLOCK_WORDS.get(t, "an alias (shopt -s expand_aliases)")
            out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` makes {what} in a run block "
                       f"that fetches; fetched text could reach a program through it, "
                       f"which this gate does not follow (C-202).")
    return out


def analyze_line(code: str, ctx: RunCtx, depth: int = 0) -> list[str]:
    out: list[str] = []
    lab = ctx.label
    if depth == 0:
        ctx.counts["run lines read (8b, 8e, 8f, 9d)"] += 1
    if FETCH_SUBST.search(code):
        out.append(f"FETCH-EXEC: {lab}: `{code[:100]}` runs fetched text as a "
                   f"program; the toolchain it installs is whatever the URL serves "
                   f"that day (C-201).")
    if not ctx.opam_step and OPAM_URL.search(code):
        out.append(f"OPAM-ELSEWHERE: {lab} fetches opam outside {OPAM_INSTALLER}'s "
                   f"pinned step: `{code[:100]}` (C-200, C-201).")
    tokens = tokenize(code)
    out.extend(fetch_block_findings(tokens, ctx, code))
    for pipe in pipelines(tokens):
        out.extend(fetch_pipe_findings(pipe, ctx, code))
        for words, redirs in pipe:
            if not ctx.opam_step:
                for r in redirs:
                    if posixpath.basename(r.rstrip("/")) == "opam":
                        out.append(f"OPAM-ELSEWHERE: {lab} writes a file named opam: "
                                   f"`{code[:100]}` (C-201).")
            ci, wrappers = command_word(words)
            cw = posixpath.basename(words[ci]) if ci is not None else ""
            args = words[ci + 1:] if ci is not None else []
            if depth < 3:
                prog = None
                if cw in SHELLS or cw == "su":
                    for j, a in enumerate(args[:-1]):
                        if a.startswith("-") and not a.startswith("--") and "c" in a[1:]:
                            prog = args[j + 1]
                            break
                elif cw == "eval":
                    prog = " ".join(args)
                if prog is not None:
                    out.extend(analyze_text(prog, ctx, depth + 1))
                    out.extend(program_expansion_findings(cw, prog, ctx, code, depth))
            out.extend(pm_findings(words, ctx, code))
            out.extend(docker_findings(words, ctx, code))
            out.extend(rust_findings(words, cw, args, ctx, code))
            if not ctx.opam_step and cw in OPAM_WRITERS:
                for a in args:
                    t = a.split("=", 1)[1] if a.startswith(("of=", "--output=", "--output-document=")) else a
                    if posixpath.basename(t.rstrip("/")) == "opam":
                        out.append(f"OPAM-ELSEWHERE: {lab} writes a file named opam "
                                   f"with `{cw}`: `{code[:100]}` (C-201).")
                        break
    return out


def pm_findings(words: list[str], ctx: RunCtx, code: str) -> list[str]:
    for i, w in enumerate(words):
        b = posixpath.basename(w)
        if not PM_WORD.match(b):
            continue
        ctx.counts["package-manager commands (9d)"] += 1
        lab = ctx.label
        if any(posixpath.basename(x) == "xargs" for x in words[:i]):
            return [f"PM-UNRESOLVED-OPERAND: {lab}: `{b}` under xargs takes its "
                    f"operands from stdin, which this gate cannot read: "
                    f"`{code[:90]}` (C-201)."]
        for tok in words[i + 1:]:
            vals = resolve_word(tok, ctx)
            if vals is None:
                return [f"PM-UNRESOLVED-OPERAND: {lab}: `{tok}` in a `{b}` command "
                        f"is an expansion this gate cannot resolve (only `$VAR` "
                        f"with literal assignments in the same run block is): "
                        f"`{code[:90]}` (C-201)."]
            for v in vals:
                if OPAM_TOKEN.search(v):
                    return [f"OPAM-ELSEWHERE: {lab}: a `{b}` command names opam "
                            f"(`{v}`): `{code[:90]}`; opam comes only from "
                            f"{OPAM_INSTALLER} (C-200, C-201)."]
                if b in APT_FAMILY and v and not v.startswith("-") and not APT_OPERAND.match(v):
                    return [f"PM-UNRESOLVED-OPERAND: {lab}: apt operand `{v}` is not "
                            f"a plain package name (apt reads `.?*[]^$|` in a name "
                            f"as a pattern): `{code[:90]}` (C-201)."]
        return []
    return []


def _docker_operand(args: list[str], bools: set, vals: set):
    """(index of the image operand, {option: value}) or (error, None)."""
    opts: dict[str, str] = {}
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--":
            return (i + 1, opts) if i + 1 < len(args) else ("no image after `--`", None)
        if a.startswith("--"):
            name, eq, val = a.partition("=")
            if name not in bools and name not in vals:
                return f"option `{a}` is not in this gate's flag table", None
            if name in vals and not eq:
                if i + 1 >= len(args):
                    return f"option `{a}` has no value", None
                val = args[i + 1]
                i += 1
            opts[name] = val
            i += 1
            continue
        if a.startswith("-") and len(a) > 1:
            j = 1
            consumed = False
            while j < len(a):
                f = "-" + a[j]
                if f in bools:
                    j += 1
                    continue
                if f in vals:
                    if j == len(a) - 1:
                        if i + 1 >= len(args):
                            return f"option `{a}` has no value", None
                        opts[f] = args[i + 1]
                        consumed = True
                    else:
                        opts[f] = a[j + 1:]
                    break
                return f"option `{a}` is not in this gate's flag table", None
            i += 2 if consumed else 1
            continue
        return i, opts
    return "no image operand", None


def _built_tags(args: list[str]) -> list[str]:
    tags, i = [], 0
    while i < len(args):
        a = args[i]
        if a in ("-t", "--tag") and i + 1 < len(args):
            tags.append(args[i + 1])
            i += 2
            continue
        if a.startswith("--tag="):
            tags.append(a[6:])
        elif a.startswith("-t") and len(a) > 2:
            tags.append(a[2:])
        i += 1
    return [t for t in tags if "$" not in t and GHX not in t]


def docker_findings(words: list[str], ctx: RunCtx, code: str) -> list[str]:
    lab = ctx.label
    for i, w in enumerate(words):
        if posixpath.basename(w) not in DOCKER_CLIS:
            continue
        sub = words[i + 1:]
        if not sub:
            return []
        if sub[0].startswith("-"):
            if len(sub) > 1 and any(x in ("run", "create", "pull", "container", "image")
                                    for x in sub[1:]):
                return [f"FLOATING-IMAGE: {lab}: `{code[:90]}` puts global options "
                        f"before the subcommand, which this gate does not parse (C-201)."]
            return []
        if sub[0] in ("container", "image", "builder") and len(sub) > 1:
            verb, rest = f"{sub[0]} {sub[1]}", sub[2:]
        elif sub[0] == "buildx" and len(sub) > 1:
            verb, rest = f"buildx {sub[1]}", sub[2:]
        else:
            verb, rest = sub[0], sub[1:]
        if verb in ("build", "buildx build", "image build", "builder build", "buildx b"):
            ctx.built.update(_built_tags(rest))
            return []
        if verb in ("run", "create", "container run", "container create"):
            kind, bools, vals = "run", DOCKER_RUN_BOOL, DOCKER_RUN_VAL
        elif verb in ("pull", "image pull", "container pull"):
            # `container pull` is not a docker 29.7 subcommand (it exits 1,
            # measured); it is read as a pull anyway, so an alias added later
            # cannot carry a floating tag past this table (C-202).
            kind, bools, vals = "pull", DOCKER_PULL_BOOL, DOCKER_PULL_VAL
        else:
            return []
        ctx.counts["docker image operands (8b)"] += 1
        idx, opts = _docker_operand(rest, bools, vals)
        if opts is None:
            return [f"FLOATING-IMAGE: {lab}: `{code[:90]}`: {idx}, so the image "
                    f"operand cannot be found (C-201)."]
        ok, why = resolve_image(rest[idx], ctx, kind, opts)
        if not ok:
            return [f"FLOATING-IMAGE: {lab}: `{posixpath.basename(w)} {verb}` of "
                    f"`{rest[idx]}` ({why}): `{code[:90]}`. An image must be pinned "
                    f"by digest (NAME@sha256:<64 hex>) (C-201)."]
        return []
    return []


def resolve_image(tok: str, ctx: RunCtx, kind: str, opts: dict) -> tuple[bool, str]:
    m = VAR_REF.fullmatch(tok)
    if m:
        name = m.group(1) or m.group(2)
        if ctx.binds.rebinds(name):
            return False, f"`{name}` is assigned in this run block"
        val = None
        for layer in ctx.env_layers:
            if isinstance(layer, dict) and name in layer:
                val = layer[name]
                break
        if val is None:
            return False, f"`{name}` is not set by a literal `env:`"
        if not isinstance(val, str) or EXPR.search(val):
            return False, f"`{name}` is not a literal string"
        tok = val
    elif GHX in tok or "$" in tok or "`" in tok:
        return False, "an expansion this gate cannot resolve"
    if DIGEST_IMAGE.match(tok):
        return True, tok
    if kind == "run" and tok in ctx.built:
        if opts.get("--pull", "missing") not in ("missing", "never"):
            return False, f"a locally built tag run with --pull {opts['--pull']}"
        return True, tok
    return False, "not a digest" + (" (a pull always fetches from a registry)"
                                     if tok in ctx.built else "")


def rust_findings(words: list[str], cw: str, args: list[str], ctx: RunCtx,
                  code: str) -> list[str]:
    lab, out = ctx.label, []
    for w in words:
        if ASSIGN_WORD.match(w) and w.startswith("RUSTUP_TOOLCHAIN="):
            v = w.split("=", 1)[1]
            if not RUST_EXACT.match(v):
                out.append(f"FLOATING-TOOLCHAIN: {lab}: `RUSTUP_TOOLCHAIN={v}` is not "
                           f"an exact toolchain: `{code[:90]}` (C-201).")
    for i, w in enumerate(words):
        b = posixpath.basename(w)
        rest = words[i + 1:]
        if b == "rustup":
            if rest and rest[0] in ("update", "up", "self"):
                out.append(f"FLOATING-TOOLCHAIN: {lab}: `rustup {rest[0]}` moves the "
                           f"toolchain or rustup itself: `{code[:90]}` (C-201).")
            elif any(RUST_FLOAT.match(a) or GHX in a or a.startswith("$") for a in rest):
                out.append(f"FLOATING-TOOLCHAIN: {lab}: rustup names a toolchain that "
                           f"is not an exact X.Y.Z: `{code[:90]}` (C-201).")
            break
        if b in RUST_PROXIES and rest and rest[0].startswith("+"):
            if not RUST_EXACT.match(rest[0][1:]):
                out.append(f"FLOATING-TOOLCHAIN: {lab}: `{b} {rest[0]}` selects a "
                           f"toolchain that is not an exact X.Y.Z: `{code[:90]}` (C-201).")
            break
        if b in ("rustup-init", "rustup-init.sh") or (
                b in SHELLS and "sh.rustup.rs" in code and stdin_program(b, rest)):
            tc = None
            for j, a in enumerate(rest):
                if a == "--default-toolchain" and j + 1 < len(rest):
                    tc = rest[j + 1]
                elif a.startswith("--default-toolchain="):
                    tc = a.split("=", 1)[1]
            if tc is None or not RUST_EXACT.match(tc):
                out.append(f"FLOATING-TOOLCHAIN: {lab}: rustup-init without an exact "
                           f"`--default-toolchain X.Y.Z` (got `{tc}`): `{code[:90]}` (C-201).")
            break
    return out


def env_rust_findings(layers: list[tuple[str, dict]], rel: str) -> list[str]:
    out = []
    for where, env in layers:
        if isinstance(env, dict) and "RUSTUP_TOOLCHAIN" in env:
            v = str(env["RUSTUP_TOOLCHAIN"])
            if not RUST_EXACT.match(v):
                out.append(f"FLOATING-TOOLCHAIN: {rel} {where} env RUSTUP_TOOLCHAIN `{v}` "
                           f"is not an exact toolchain (C-201).")
    return out


def run_findings(p: Parsed, repo: Path, counts: dict) -> list[str]:
    """8b (docker in run:), 8e, 8f and 9d over every run block of one file."""
    doc, rel, out = p.doc, p.rel, []
    soe_file = rel == str(OPAM_INSTALLER)
    wenv = doc.get("env") if isinstance(doc.get("env"), dict) else None
    out += env_rust_findings([("workflow", wenv)], rel)
    runs = doc.get("runs")
    if isinstance(runs, dict) and isinstance(runs.get("steps"), list):
        built: set[str] = set()
        for i, st in enumerate(runs["steps"]):
            if not isinstance(st, dict):
                continue
            senv = st.get("env") if isinstance(st.get("env"), dict) else None
            out += env_rust_findings([(f"step {i + 1}", senv)], rel)
            if isinstance(st.get("run"), str):
                # Only the composite's opam step, at its canonical index and
                # with CANON's own text, is exempt from 9d; a same-named step
                # anywhere else (A24) is read like any other.
                opam_step = (soe_file and i == CANON_OPAM_INDEX
                             and st.get("name") == OPAM_STEP
                             and canon(st["run"]) == CANON_OPAM_RUN)
                ctx = RunCtx(f"{rel} :: {st.get('name') or f'step {i + 1}'}", st["run"],
                             [senv], built, soe_file, opam_step, counts)
                out += analyze_text(ctx.text, ctx)
    for jid, job in jobs_of(doc).items():
        if not isinstance(job, dict):
            continue
        counts["jobs (8b, 9c, 10)"] += 1
        jenv = job.get("env") if isinstance(job.get("env"), dict) else None
        out += env_rust_findings([(f"job `{jid}`", jenv)], rel)
        built = set()
        for i, st in enumerate(job.get("steps") or []):
            if not isinstance(st, dict):
                continue
            senv = st.get("env") if isinstance(st.get("env"), dict) else None
            out += env_rust_findings([(f"job `{jid}` step {i + 1}", senv)], rel)
            u = st.get("uses")
            if isinstance(u, str) and repo_of(u.split("@")[0]) == "docker/build-push-action":
                w = st.get("with") or {}
                if isinstance(w, dict) and str(w.get("load")).lower() == "true":
                    tags = str(w.get("tags", ""))
                    built.update(t for t in re.split(r"[\s,]+", tags)
                                 if t and "$" not in t)
            if isinstance(st.get("run"), str):
                ctx = RunCtx(f"{rel} :: {jid} :: {st.get('name') or f'step {i + 1}'}",
                             st["run"], [senv, jenv, wenv], built, False, False, counts)
                out += analyze_text(ctx.text, ctx)
    return out


# ── 9a: the frozen composite ──────────────────────────────────────────

def composite_findings(p: Parsed | None) -> list[str]:
    f = OPAM_INSTALLER
    if p is None:
        return [f"FLOATING-TOOLCHAIN: {f} not found; nothing pins opam"]
    doc = p.doc
    out = []
    extra = set(doc) - COMPOSITE_TOP_KEYS
    if extra or "runs" not in doc or "inputs" not in doc:
        out.append(f"COMPOSITE-NOT-CANONICAL: {f}: top-level keys {sorted(map(str, doc))} "
                   f"(allowed {sorted(COMPOSITE_TOP_KEYS)}, with inputs and runs) (C-201).")
    runs = doc.get("runs")
    if not isinstance(runs, dict):
        return out + [f"COMPOSITE-NOT-CANONICAL: {f}: no `runs` mapping (C-201)."]
    if set(runs) != set(CANON["runs"]) or runs.get("using") != CANON["runs"]["using"]:
        out.append(f"COMPOSITE-NOT-CANONICAL: {f}: runs keys {sorted(runs)} / using "
                   f"`{runs.get('using')}` differ from the canonical "
                   f"{sorted(CANON['runs'])} / composite (C-201).")
    ins = doc.get("inputs")
    norm_in = ({k: ({kk: vv for kk, vv in v.items() if kk != "description"}
                    if isinstance(v, dict) else v)
                for k, v in ins.items()} if isinstance(ins, dict) else ins)
    if norm_in != CANON["inputs"]:
        out.append(f"COMPOSITE-NOT-CANONICAL: {f}: inputs (names, required, defaults) "
                   f"differ from CANON_COMPOSITE: {norm_in!r:.200} (C-201).")
    steps = runs.get("steps")
    if not isinstance(steps, list):
        return out + [f"COMPOSITE-NOT-CANONICAL: {f}: runs.steps is not a list (C-201)."]
    names = [st.get("name") if isinstance(st, dict) else None for st in steps]
    dup = sorted({str(n) for n in names if n is None or names.count(n) > 1})
    if dup:
        out.append(f"COMPOSITE-DUP-STEP: {f}: every step must be named, and every name "
                   f"unique; repeated or missing: {dup}. A lookup by name keeps only "
                   f"one of two same-named steps (C-201).")
    canon_steps = CANON["runs"]["steps"]
    if len(steps) != len(canon_steps):
        out.append(f"COMPOSITE-NOT-CANONICAL: {f} has {len(steps)} steps; "
                   f"CANON_COMPOSITE has {len(canon_steps)} (an inserted, removed or "
                   f"duplicated step) (C-201).")
    for i, (st, cs) in enumerate(zip(steps, canon_steps)):
        if not isinstance(st, dict):
            out.append(f"COMPOSITE-NOT-CANONICAL: {f} step {i + 1} is not a mapping (C-201).")
            continue
        diff = sorted(set(st) ^ set(cs))
        for k in sorted(set(st) & set(cs)):
            if k == "run":
                same = isinstance(st[k], str) and canon(st[k]) == canon(cs[k])
            elif k == "env" and i == CANON_OPAM_INDEX:
                same = isinstance(st[k], dict) and set(st[k]) == set(cs[k])
            else:
                same = st[k] == cs[k]
            if not same:
                diff.append(k)
        if diff:
            out.append(
                f"COMPOSITE-NOT-CANONICAL: {f} step {i + 1} `{st.get('name')}` differs "
                f"from CANON_COMPOSITE in check_workflow_triggers.py in {diff} (exact "
                f"download URL, a checksum that fails the step before the binary is "
                f"touched, the switch built from LP_OCAML_VERSION, no added "
                f"continue-on-error/shell/env); if the edit is intended, update "
                f"CANON_COMPOSITE (C-179, C-201).")
    if CANON_OPAM_INDEX < len(steps) and isinstance(steps[CANON_OPAM_INDEX], dict):
        st = steps[CANON_OPAM_INDEX]
        env = st.get("env") if isinstance(st.get("env"), dict) else {}
        if set(env) != set(OPAM_ENV) or any(not OPAM_ENV[k].match(str(env[k]))
                                            for k in OPAM_ENV if k in env):
            out.append(f"FLOATING-TOOLCHAIN: {f} step `{OPAM_STEP}` must "
                       f"set exactly {sorted(OPAM_ENV)}, each exact (an X.Y.Z "
                       f"version, a 64-hex sha256); found "
                       f"{ {k: str(v) for k, v in env.items()} } (C-179)")
    # The compiler/opam version is spelled ONCE (the opam step's env); any
    # other step value naming an X.Y.Z would be a second, unsynchronised copy.
    for i, st in enumerate(steps):
        if not isinstance(st, dict):
            continue
        w, e = st.get("with"), st.get("env")
        vals = [str(st.get("run", ""))] + [str(v) for v in (w.values() if isinstance(w, dict) else [w or ""])]
        if i != CANON_OPAM_INDEX:
            vals += [str(v) for v in (e.values() if isinstance(e, dict) else [e or ""])]
        for v in vals:
            for ln in v.splitlines():
                if re.search(r"\b\d+\.\d+\.\d+\b", strip_comment(ln)):
                    out.append(f"FLOATING-TOOLCHAIN: {f} step "
                               f"`{st.get('name')}` spells a version number "
                               f"(`{ln.strip()[:80]}`); derive it from OCAML_VERSION "
                               f"/ OPAM_VERSION (C-200)")
    return out


# ── 9b, 9c: who calls setup-ocaml-env, and what reaches it ────────────

def soe_findings(p: Parsed, repo: Path, is_workflow: bool, counts: dict) -> list[str]:
    doc, rel, out = p.doc, p.rel, []
    if not is_workflow:
        runs = doc.get("runs")
        for st in (runs.get("steps") or []) if isinstance(runs, dict) else []:
            if isinstance(st, dict) and is_soe(st.get("uses"), repo):
                out.append(f"SOE-CALL: {rel} calls setup-ocaml-env from a composite "
                           f"action; it may only be a step of a workflow job, where "
                           f"9c can see what runs before it (C-201).")
        return out
    wenv = doc.get("env")
    for jid, job in jobs_of(doc).items():
        if not isinstance(job, dict):
            continue
        if is_soe(job.get("uses"), repo):
            out.append(f"SOE-CALL: {rel} job `{jid}` calls setup-ocaml-env as a "
                       f"job-level `uses:` (C-201).")
        steps = job.get("steps") if isinstance(job.get("steps"), list) else []
        idx = [i for i, st in enumerate(steps)
               if isinstance(st, dict) and is_soe(st.get("uses"), repo)]
        if not idx:
            continue
        counts["jobs calling setup-ocaml-env (9c)"] += 1
        if len(idx) > 1:
            out.append(f"SOE-CALL: {rel} job `{jid}` calls setup-ocaml-env "
                       f"{len(idx)} times (steps {[i + 1 for i in idx]}); the second "
                       f"call would follow arbitrary steps (C-201).")
        if "container" in job:
            out.append(f"SOE-ENV: {rel} job `{jid}` runs in a `container:`, so the "
                       f"pinned opam step's curl, sha256sum and sudo are the image's "
                       f"(C-201).")
        for where, env in (("workflow", wenv), (f"job `{jid}`", job.get("env"))):
            if env is None:
                continue
            if not isinstance(env, dict):
                out.append(f"SOE-ENV: {rel} {where} `env:` is not a literal mapping "
                           f"(C-201).")
                continue
            for k in env:
                if k not in ENV_ALLOW:
                    out.append(
                        f"SOE-ENV: {rel} {where} env `{k}` reaches setup-ocaml-env "
                        f"in job `{jid}`: only {sorted(ENV_ALLOW)} may (PATH, "
                        f"BASH_ENV and OPAM* change what the pinned step runs) (C-201).")
        for i, st in enumerate(steps[:idx[0]]):
            label = (st.get("name") or st.get("uses") or str(st.get("run", ""))[:40]) \
                if isinstance(st, dict) else st
            u = st.get("uses") if isinstance(st, dict) else None
            if not (isinstance(u, str) and "@" in u
                    and u.split("@", 1)[0].lower() == "actions/checkout"):
                out.append(
                    f"PRE-SOE-STEP: {rel} job `{jid}` step {i + 1} `{label}` runs "
                    f"before setup-ocaml-env and is not actions/checkout; a step "
                    f"there can write GITHUB_PATH / GITHUB_ENV / BASH_ENV and change "
                    f"what the pinned step runs. Move it after (C-201).")
                continue
            bad = sorted(set(st) - CHECKOUT_KEYS)
            w = st.get("with")
            if w is not None and not isinstance(w, dict):
                bad.append("with (not a mapping)")
            bad += [f"with.{k}" for k in sorted(set(w or {}) - CHECKOUT_WITH)] \
                if isinstance(w, dict) else []
            if bad:
                out.append(
                    f"PRE-SOE-STEP: {rel} job `{jid}` step {i + 1} (checkout before "
                    f"setup-ocaml-env) has {bad}; allowed: keys {sorted(CHECKOUT_KEYS)}, "
                    f"with {sorted(CHECKOUT_WITH)} (`ref`/`repository`/`path` would "
                    f"run a composite this gate did not read) (C-201).")
        for i in idx:
            st = steps[i]
            counts["setup-ocaml-env calls (9b)"] += 1
            if st["uses"] != SOE:
                out.append(f"SOE-CALL: {rel} job `{jid}` spells setup-ocaml-env "
                           f"`{st['uses']}`; write exactly `{SOE}` (C-201).")
            extra = sorted(set(st) - SOE_STEP_KEYS)
            if extra:
                out.append(f"SOE-CALL: {rel} job `{jid}` setup-ocaml-env step has keys "
                           f"{extra}; allowed {sorted(SOE_STEP_KEYS)} (an `env:` reaches "
                           f"the pinned step; `continue-on-error` swallows its "
                           f"checksum failure) (C-201).")
            w = st.get("with")
            if w is None:
                continue
            if not isinstance(w, dict):
                out.append(f"SOE-CALL: {rel} job `{jid}` setup-ocaml-env `with:` is not "
                           f"a literal mapping (C-201).")
                continue
            for k, v in w.items():
                if k not in SOE_INPUTS:
                    out.append(f"SOE-CALL: {rel} job `{jid}` passes unknown input `{k}` "
                               f"to setup-ocaml-env (C-201).")
                    continue
                if not isinstance(v, str) or EXPR.search(v):
                    out.append(f"SOE-CALL: {rel} job `{jid}` setup-ocaml-env input "
                               f"`{k}` is not a literal string (C-201).")
                    continue
                words = v.split()
                if k == "system-packages":
                    bad = [x for x in words if x not in SYSPKG_ALLOW]
                    allow = f"SYSPKG_ALLOW {sorted(SYSPKG_ALLOW)}"
                elif k == "extra-repos":
                    bad = [x for x in words if x not in REPO_ALLOW]
                    allow = f"REPO_ALLOW {sorted(REPO_ALLOW)}"
                else:
                    bad = [x for x in words if not OPAM_PKG_WORD.match(x) or COMPILER_PKG.match(x)]
                    allow = "OPAM_PKG_WORD, naming no compiler package"
                if bad:
                    out.append(
                        f"SOE-CALL: {rel} job `{jid}` setup-ocaml-env input `{k}` has "
                        f"words {bad} outside {allow}. The value is spliced unquoted "
                        f"into the composite's shell, so it can also inject commands "
                        f"(C-201).")
    return out


# ── 8e: tracked rust-toolchain files ──────────────────────────────────

def rust_toolchain_file_findings(repo: Path, files: list[str]) -> list[str]:
    out = []
    for n in files:
        if posixpath.basename(n) not in ("rust-toolchain", "rust-toolchain.toml"):
            continue
        try:
            text = (repo / n).read_text()
        except OSError as exc:
            out.append(f"FLOATING-TOOLCHAIN: {n} unreadable ({exc}) (C-201).")
            continue
        chan = None
        if n.endswith(".toml") or text.lstrip().startswith("["):
            m = re.search(r"^\s*channel\s*=\s*[\"']([^\"']*)[\"']\s*$", text, re.M)
            chan = m.group(1) if m else None
        else:
            chan = text.strip()
        if chan is None or not RUST_EXACT.match(chan):
            out.append(f"FLOATING-TOOLCHAIN: {n} selects rust channel `{chan}`, not an "
                       f"exact X.Y.Z (rustup reads it in every job run below it) (C-201).")
    return out


def iter_runs_on(doc: dict):
    """(job id, label, resolved) for every runner label.

    Fail closed: a label that is an expression is resolved only when it is a
    bare `${{ matrix.KEY }}` over literal values (plus `include:` literals);
    anything else (matrix.cfg.os, inputs.os, fromJSON(...)) is yielded
    unresolved, and the caller refuses it.
    """
    for jid, job in jobs_of(doc).items():
        if not isinstance(job, dict) or "runs-on" not in job:
            continue
        ro = job["runs-on"]
        if isinstance(ro, dict):
            ro = ro.get("labels", [])
            if not ro:
                yield jid, "<runs-on group with no labels>", False
                continue
        labels = ro if isinstance(ro, list) else [ro]
        matrix = job_matrix(doc, jid)
        for lab in labels:
            lab = str(lab).strip()
            if not EXPR.search(lab):
                yield jid, lab, True
                continue
            vals = resolve_matrix(lab, matrix)
            if vals is None:
                yield jid, lab, False
                continue
            for v in vals:
                yield jid, v, True


PRUNE = {".git", "_build", "_opam", "node_modules", "target", ".claude", "__pycache__"}


def repo_files(repo: Path) -> list[str]:
    """Tracked files (git), or a pruned walk when there is no git checkout."""
    if (repo / ".git").exists():
        out = subprocess.run(["git", "-C", str(repo), "ls-files", "-z"],
                             capture_output=True, text=True)
        if out.returncode == 0:
            return sorted(n for n in out.stdout.split("\0") if n)
    found = []
    for root, dirs, files in os.walk(repo):
        dirs[:] = [d for d in dirs if d not in PRUNE]
        for f in files:
            found.append(str((Path(root) / f).relative_to(repo)))
    return sorted(found)


def composite_actions(repo: Path, files: list[str]) -> list[Path]:
    """Every action.yml / action.yaml in the repo, not only under .github/actions."""
    return sorted(repo / n for n in files
                  if posixpath.basename(n) in ("action.yml", "action.yaml"))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default=".", help="repository root")
    ns = ap.parse_args(argv)
    repo = Path(ns.repo).resolve()

    required_path = repo / REQUIRED_JSON
    if not required_path.is_file():
        print(f"FAIL: {REQUIRED_JSON} not found", file=sys.stderr)
        return 1
    required = [c["context"] for c in
                json.loads(required_path.read_text())["checks"]]

    # Non-vacuity, both halves. A gate that silently processes nothing is worse
    # than no gate: it reports PASS forever. This repo has one required check
    # that has SKIPped for 185 days for exactly that reason.
    if not required:
        print(f"FAIL: {REQUIRED_JSON} lists zero required checks", file=sys.stderr)
        return 1

    workflows = sorted([*(repo / WORKFLOW_DIR).glob("*.yml"),
                        *(repo / WORKFLOW_DIR).glob("*.yaml")])
    if not workflows:
        print(f"FAIL: no workflows found under {WORKFLOW_DIR}", file=sys.stderr)
        return 1

    # job id -> [workflow paths declaring it]. The job id is the context name;
    # a `name:` field would override it, so prefer that when present.
    publishers: dict[str, list[str]] = {}
    pub_jobs: dict[str, list[tuple[str, str, dict]]] = {}   # context -> (rel, job id, job)
    unfiltered: set[str] = set()
    dispatchable: set[str] = set()      # workflow files (mode 1b)
    triggers: dict[str, list[str] | None] = {}
    findings: list[str] = []
    parsed: dict[str, Parsed] = {}

    for wf in workflows:
        rel = str(wf.relative_to(repo))
        try:
            p = parse_file(rel, read_raw(wf))
        except (yaml.YAMLError, UnicodeDecodeError) as exc:
            print(f"FAIL: {rel} is not valid UTF-8 YAML: {exc}", file=sys.stderr)
            return 1
        parsed[rel] = p
        doc = p.doc
        bare_push = push_is_unfiltered(load_on_block(doc))
        if is_dispatchable(load_on_block(doc)):
            dispatchable.add(rel)
        triggers[rel] = triggers_of(load_on_block(doc))
        for job_id, job in jobs_of(doc).items():
            name = job.get("name", job_id) if isinstance(job, dict) else job_id
            if not isinstance(name, str) or EXPR.search(name):
                # GitHub names the check run with the EVALUATED name, which
                # this gate cannot compute: it could be any required context
                # (`name: ${{ 'unit-tests' }}`), so it is refused everywhere.
                # (Falling back to the job id, as before C-202, hid it.)
                findings.append(
                    f"TEMPLATED-JOB-NAME: {rel} job `{job_id}` has `name: {name!r}`, "
                    f"{'an expression' if isinstance(name, str) else 'not a string'}. "
                    f"GitHub publishes the check run under the evaluated name, which "
                    f"this gate cannot compute, so it could be a second publisher of "
                    f"a required context that modes 1-3 do not see. Use a literal "
                    f"name (C-202).")
                continue
            context = name
            publishers.setdefault(context, []).append(rel)
            pub_jobs.setdefault(context, []).append((rel, job_id, job))
            if bare_push:
                unfiltered.add(context)

    # ── Failure modes 4-10: scan workflows AND every action file. ──
    # Composite actions were previously invisible to this gate, which is
    # exactly where the worst instance lived (setup-ocaml-env is used by 30
    # jobs, so one silent success there is 30 silent successes).
    files = repo_files(repo)
    actions = composite_actions(repo, files)
    scanned = list(workflows) + actions
    reg_path = repo / PIN_REGISTRY
    try:
        registry = {k.lower(): v for k, v in json.loads(reg_path.read_text()).items()}
    except (OSError, ValueError) as exc:
        print(f"FAIL: {PIN_REGISTRY} unreadable ({exc}); every SHA pin would be "
              f"unverifiable", file=sys.stderr)
        return 1
    counts = {k: 0 for k in FLOORS}
    findings.extend(registry_findings(registry))
    for path in actions:
        rel = str(path.relative_to(repo))
        try:
            parsed[rel] = parse_file(rel, read_raw(path))
        except (yaml.YAMLError, UnicodeDecodeError) as exc:
            findings.append(f"UNREADABLE-ACTION: {rel} is not valid UTF-8 YAML, so none "
                            f"of modes 4-10 can read it: {exc}")
    wf_rels = {str(w.relative_to(repo)) for w in workflows}
    for rel, p in parsed.items():
        doc = p.doc
        is_wf = rel in wf_rels
        findings.extend(p.findings)
        findings.extend(shape_findings(doc, rel, is_wf))
        for label, run_text in iter_run_blocks(doc, rel):
            counts["run blocks (mode 4)"] += 1
            for lineno in unguarded_retry_loops(run_text):
                findings.append(
                    f"SILENT-RETRY: {label}, line {lineno} of its `run:` block, "
                    f"is a bounded retry loop with no exhaustion guard. When "
                    f"every attempt fails the loop's exit status is its last "
                    f"command (usually `sleep`), so the step reports SUCCESS "
                    f"with the thing it was waiting for never ready. Track "
                    f"success in a flag and `exit 1` after `done`.")
        findings.extend(drifted_retry_pairs(doc, rel))
        findings.extend(uses_findings(p, registry, repo, counts))
        findings.extend(shell_findings(doc, rel, counts))
        findings.extend(job_image_findings(doc, rel))
        findings.extend(run_findings(p, repo, counts))
        findings.extend(soe_findings(p, repo, is_wf, counts))
        for jid, lab, resolved in iter_runs_on(doc):
            counts["runner labels (mode 7)"] += 1
            if not resolved:
                findings.append(
                    f"FLOATING-RUNNER: {rel} job '{jid}' runs on `{lab}`, an "
                    f"expression this gate cannot resolve to a fixed image; spell "
                    f"the label out, or use `${{{{ matrix.KEY }}}}` over literal "
                    f"values (C-177).")
            elif not FIXED_RUNNER.match(lab.lower()):
                findings.append(
                    f"FLOATING-RUNNER: {rel} job '{jid}' runs on `{lab}`, which is "
                    f"not a fixed image label (ubuntu-NN.NN[-arm], macos-NN[...], "
                    f"windows-NNNN; compared case-insensitively). `*-latest` and "
                    f"`ubuntu-slim` are re-pointed without a commit (ubuntu-latest "
                    f"became 26.04 from 2026-10-19) (C-177).")
            elif lab.lower() in DEPRECATED_RUNNER:
                findings.append(
                    f"DEPRECATED-RUNNER: {rel} job '{jid}' runs on `{lab}`, an "
                    f"image GitHub has announced for retirement "
                    f"({DEPRECATED_RUNNER[lab.lower()]}). A required job on it "
                    f"blocks every merge during each brownout and for good after "
                    f"retirement; move it to a supported image (C-202).")
            elif retired_notice(lab) is not None:
                findings.append(
                    f"RETIRED-RUNNER: {rel} job '{jid}' runs on `{lab}`, an image "
                    f"GitHub has retired ({retired_notice(lab)}): the job cannot "
                    f"run; move it to a supported image (C-202).")

    findings.extend(local_action_findings(actions, parsed, repo, counts))
    soe_p = parsed.get(str(OPAM_INSTALLER))
    findings.extend(composite_findings(soe_p))
    if soe_p is not None and isinstance(soe_p.doc.get("runs"), dict) \
            and isinstance(soe_p.doc["runs"].get("steps"), list):
        counts["composite steps compared (9a)"] = min(
            len(soe_p.doc["runs"]["steps"]), len(CANON["runs"]["steps"]))
    findings.extend(rust_toolchain_file_findings(repo, files))

    # Floors (a stale walker would otherwise PASS on nothing). Reported with
    # the other findings, so a real violation is not hidden behind it.
    low = [f"{k}: {counts[k]} (floor {v})" for k, v in FLOORS.items() if counts[k] < v]
    if low:
        findings.append("VACUOUS-SCAN: these scans saw fewer inputs than their "
                        "floor and are probably not looking: " + "; ".join(low))

    for context in required:
        who = publishers.get(context, [])
        if not who:
            findings.append(
                f"ORPHANED: required context '{context}' is published by no job "
                f"in {WORKFLOW_DIR}. Every PR will wait pending forever with no "
                f"failing check to point at. Rename the job back, or drop the "
                f"context from {REQUIRED_JSON}.")
        elif len(who) > 1:
            findings.append(
                f"AMBIGUOUS: required context '{context}' is declared by "
                f"{len(who)} workflows ({', '.join(who)}). The job id IS the "
                f"status-check context; a collision resolves to the wrong "
                f"workflow or hangs pending. Rename one.")
        if context in unfiltered:
            findings.append(
                f"DUPLICATED: '{context}' is published by a workflow with an "
                f"unfiltered `push:`, so a PR branch publishes this required "
                f"context TWICE per commit under one name and the rollup "
                f"honours whichever finished last, not whichever passed. Scope "
                f"push to `branches: [main]` -- `pull_request:` already covers "
                f"every push to an open PR.")
        for rel, jid, job in pub_jobs.get(context, []):
            if isinstance(job, dict) and ("uses" in job or (
                    isinstance(job.get("strategy"), dict) and "matrix" in job["strategy"])):
                findings.append(
                    f"REQUIRED-JOB-SHAPE: required context '{context}' is job `{jid}` "
                    f"of {rel}, which is a {'reusable-workflow call' if 'uses' in job else 'matrix job'}: "
                    f"GitHub names its check runs "
                    f"{'`<name> / <called job>`' if 'uses' in job else '`<name> (<matrix values>)`'}, "
                    f"so '{context}' itself is never published and every PR waits "
                    f"pending (C-202).")
        for rel in dict.fromkeys(who):
            trig = triggers.get(rel)
            if trig is None:
                findings.append(
                    f"REQUIRED-TRIGGER: required context '{context}' is published by "
                    f"{rel}, whose `on:` block is not a string, a list of strings or a "
                    f"mapping, so its triggers cannot be read (C-202).")
            else:
                for t in trig:
                    if t in REQUIRED_TRIGGERS or t == "workflow_dispatch":
                        continue
                    findings.append(
                        f"REQUIRED-TRIGGER: required context '{context}' is published "
                        f"by {rel}, which has a `{t}:` trigger. A workflow that "
                        f"publishes a required context may run only on `push` (scoped) "
                        f"and `pull_request`: this gate does not model which sha and "
                        f"concurrency group another event's run publishes on "
                        f"(repository_dispatch runs on the default branch in main's "
                        f"push group, C-202's third hazard) (C-202).")
        for rel in who:
            if rel in dispatchable and (rel, context) not in DISPATCH_PREDATES:
                findings.append(
                    f"DISPATCHABLE: required context '{context}' is published by "
                    f"{rel}, which has a `workflow_dispatch:` trigger. A dispatch "
                    f"run on a PR's branch publishes this context on the PR head "
                    f"sha from another concurrency group, having checked out the "
                    f"branch tip rather than the PR's merge ref, and the rollup "
                    f"honours whichever run reported last (PR #531's class; "
                    f"check_release_debt.py's verdict differs between the two "
                    f"checkouts). Drop the trigger and run the change through a "
                    f"draft PR (C-202).")

    findings = list(dict.fromkeys(findings))
    if findings:
        print(f"[workflow-triggers] FAIL: {len(findings)} violation(s)",
              file=sys.stderr)
        for f in findings:
            print(f"  - {f}", file=sys.stderr)
        return 1

    print(f"[workflow-triggers] PASS: {len(required)} required context(s) each "
          f"resolve to exactly one job, none with an unfiltered push trigger, "
          f"none dispatchable but the {len(DISPATCH_PREDATES)} DISPATCH_PREDATES "
          f"pair(s), no other trigger than push and pull_request, no templated "
          f"job name anywhere; "
          f"{len(scanned)} workflow/action file(s) pass modes 4-10 as the "
          f"docstring defines them, which is NOT a proof that the toolchain is "
          f"fixed: see its NOT CHECKED section (i)-(ix). Inputs: "
          + ", ".join(f"{k} {v}" for k, v in counts.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
