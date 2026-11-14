#!/usr/bin/env python3
"""Kill-tests for the kill-test harness's PARALLEL machinery.

check_gate_selftests.py runs its mutations concurrently, each in an isolated
worktree copy. Parallelism adds one way to be wrong that the serial harness
did not have: a surviving mutant can be LOST between the worker that saw it and
the report (a dropped future, a keyed result overwritten, an aggregation that
skips an entry) — and a lost survivor reads exactly like a kill. Each arm
below asserts the KIND of outcome, not merely that the run went red:

  1. a no-op mutation injected into the registry (--inject-survivor) run with
     2 workers -> exit 1, reported as a blind spot BY NAME;
  2. the same run without the injection -> exit 0 (so arm 1's failure is the
     injection, not a broken gate or a broken copy);
  3. the always-on canary: with the verdict function sabotaged in-process to
     MASK survivors, the run must refuse to report (exit 2, canary FATAL) —
     so a masking defect cannot turn a surviving mutant into a green run;
  4. SHARDS (C-204): the one-mutation slice that holds GATE's mutation, out
     of N = every pure mutation, passes and writes a report that says it is
     one shard; --combine-shards on that report ALONE fails (exit 1, shards
     missing); with the other N-1 reports FABRICATED from it in-process (so
     this arm tests combine's bookkeeping, not those runs) it passes; and it
     fails again once one fabricated report names another working tree.

Cheap by construction: one small gate (--only, or a one-mutation shard), two
workers.
"""
import contextlib
import io
import subprocess
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
HARNESS = HERE / "check_gate_selftests.py"
GATE = "check_fix_producer_ledger"  # one mutation, sub-second gate

fails = 0


def check(name, ok, detail=""):
    global fails
    print(f"  [{'ok' if ok else 'FAIL'}] {name}" + ("" if ok else f"\n{detail}"))
    fails += not ok


def run(*extra):
    r = subprocess.run([sys.executable, str(HARNESS), "--level", "pure",
                        "--only", GATE, "--jobs", "2", *extra],
                       cwd=REPO, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


print("[selftest-gate-selftests] parallel harness kill-tests")
rc, out = run("--inject-survivor")
check("an injected surviving mutant fails the run (exit 1)", rc == 1, out)
check("... and is reported by name as a blind spot",
      "INJECTED SURVIVOR" in out
      and "gate PASSED a known-bad mutation" in out
      and "FAIL: 1 blind spot(s)" in out, out)

rc, out = run()
check("the same run without the injection passes (exit 0)", rc == 0, out)
check("... having run the canary in isolated mode",
      "isolated mode" in out and "PASS: 1 mutation(s)" in out, out)

# Arm 3: sabotage the verdict so a survivor (rc == 0) is classified as a kill.
sys.path.insert(0, str(HERE))
import check_gate_selftests as h  # noqa: E402

_real = h.classify


def masking(g, m, rc, out):
    return None if rc == 0 else _real(g, m, rc, out)


h.classify = masking
argv = sys.argv
sys.argv = [str(HARNESS), "--level", "pure", "--only", GATE, "--jobs", "2"]
buf = io.StringIO()
try:
    with contextlib.redirect_stdout(buf):
        rc = h.main()
finally:
    sys.argv = argv
    h.classify = _real
out = buf.getvalue()
check("a verdict that masks survivors is caught by the canary (exit 2)",
      rc == 2 and "harness canary" in out and "FATAL" in out, out)

# Arm 4: shards. Reports go OUTSIDE the working tree (an untracked file in it
# would change the tree digest the next run records).
import copy  # noqa: E402
import json  # noqa: E402
import tempfile  # noqa: E402

pure = [g for g in h.REGISTRY if g.level == "pure"]
keys = [(gi, mi) for gi, g in enumerate(pure) for mi in range(len(g.mutations))]
mine = [k for k in keys if pure[k[0]].name == GATE]
check(f"{GATE} has exactly one pure mutation (the arm's premise)", len(mine) == 1,
      f"found {len(mine)}")
if len(mine) == 1:
    n_sh = len(keys)
    i_sh = keys.index(mine[0]) + 1
    assert h.shard_slice(keys, i_sh, n_sh) == mine
    with tempfile.TemporaryDirectory() as td:
        rep = Path(td) / f"s{i_sh}.json"
        r = subprocess.run([sys.executable, str(HARNESS), "--level", "pure",
                            "--jobs", "2", "--shard", f"{i_sh}/{n_sh}",
                            "--shard-report", str(rep)],
                           cwd=REPO, capture_output=True, text=True)
        out = r.stdout + r.stderr
        check(f"shard {i_sh}/{n_sh} (one mutation) passes and says it is ONE shard",
              r.returncode == 0 and f"PASS (shard {i_sh} of {n_sh} ONLY)" in out
              and rep.is_file(), out)

        def combine(paths):
            c = subprocess.run([sys.executable, str(HARNESS), "--level", "pure",
                                "--combine-shards", *map(str, paths)],
                               cwd=REPO, capture_output=True, text=True)
            return c.returncode, c.stdout + c.stderr

        if rep.is_file():
            rc, out = combine([rep])
            check("--combine-shards on one of N reports fails (exit 1)",
                  rc == 1 and f"want each of 1..{n_sh}" in out, out)
            real = json.loads(rep.read_text())
            paths = [rep]
            for i in range(1, n_sh + 1):
                if i == i_sh:
                    continue
                f = dict(copy.deepcopy(real), shard=[i, n_sh], ran=sorted(
                    [pure[gi].name, pure[gi].mutations[mi].label]
                    for gi, mi in h.shard_slice(keys, i, n_sh)))
                q = Path(td) / f"s{i}.json"
                q.write_text(json.dumps(f))
                paths.append(q)
            rc, out = combine(paths)
            check("... all N (N-1 fabricated) pass the bookkeeping (exit 0)",
                  rc == 0 and f"{len(keys)} mutation(s)" in out, out)
            bad = json.loads(paths[1].read_text())
            bad["tree"] = "0" * 64
            paths[1].write_text(json.dumps(bad))
            rc, out = combine(paths)
            check("... and fail once one report names another working tree (exit 1)",
                  rc == 1 and "tree" in out and "COMBINE FAIL" in out, out)

if fails:
    print(f"[selftest-gate-selftests] FAIL: {fails} arm(s)")
    sys.exit(1)
print("[selftest-gate-selftests] PASS: 4 arms")
