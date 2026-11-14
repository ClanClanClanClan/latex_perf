#!/usr/bin/env python3
"""OPEN-135: tally the two-worker CI smokes before and after the OPEN-125 fix.

An attempt is classified by the commit it TESTED, by ancestry, never by
timestamp alone (C-203 corrected the first version, which read the head sha
of every run):
  * post: the tested commit contains #632's merge (6316cff5). A push,
    workflow_dispatch or schedule run tests its head sha. A pull_request run
    tests refs/pull/N/merge, the head merged into the base as it stood then,
    so it is post when the head contains 6316cff5, or when the base sha in the
    checkout log's "Merge <head> into <base>" line does;
  * partial: the head carries one of #632's own three commits (PR #632 was
    squash-merged, so they are not ancestors of 6316cff5) but not the merge:
    #632's branch runs, which ran fix code before the merge. They are counted
    in neither pre nor post; a partial attempt that did not succeed blocks the
    bound until its log is read;
  * pre: none of the above. A pull_request run created before the merge
    existed is pre without its log (its base cannot contain the merge; no PR
    was ever based on #632's branch, `gh pr list --base fix/v27165-pool-drop`
    = [] on 2026-11-14). After the merge, its log decides, and an expired or
    unreadable log makes it UNKNOWN;
  * unknown: not completed, any other event, or ancestry undecidable.
Ancestry is decided by local git when the object is present, else by the
GitHub compare API.

It prints, per workflow and in total, runs by (pre|post|unknown, conclusion),
the failing run ids, and the 95% upper bound on the post-fix failure rate
implied by zero post-fix failures (3/n, the rule of three). OPEN-125 (c) can
close on history only when that bound is below the pre-fix failure rate of
the pool class.

Usage: python3 scripts/tools/tally_two_worker_smokes.py [--since 2026-08-01]
Needs `gh` authenticated and a fetched clone.
"""
from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys

REPO = "ClanClanClanClan/latex_perf"
FIX = "6316cff543a00ac85387e445954daa3f3abffd1d"   # #632's merge
FIX_TIME = "2026-10-05T09:05:35Z"
# PR #632's own commits (`gh pr view 632 --json commits`), squash-merged as FIX.
FIX_PR_COMMITS = ("9081d54c379e0bbf6d46d7d6643c4705544814ca",
                  "f5ba0f4c24914489531b31a4fdea278655e916cd",
                  "f53fa3abac9b65a60b3497b3ee15a85a2463a9fd")
PUSH_LIKE = {"push", "workflow_dispatch", "schedule"}
# Every workflow that starts the service with L0_POOL_CORES=0,1.
WORKFLOWS = ["rust-proxy-smoke", "l1-smoke", "l1-nightly", "latency-nightly",
             "prometheus-smoke", "rest-schema", "rest-smoke", "unicode-smoke",
             "validators-pilot-smoke"]


LIMIT = 1000
BAD = ("failure", "cancelled", "timed_out", "startup_failure")


def runs(wf: str, since: str) -> list[dict]:
    out = subprocess.run(
        ["gh", "run", "list", "--repo", REPO, "--workflow", f"{wf}.yml",
         "--limit", str(LIMIT), "--created", f">={since}", "--json",
         "databaseId,conclusion,status,createdAt,headSha,headBranch,attempt,event"],
        capture_output=True, text=True, check=True).stdout
    rs = json.loads(out)
    if len(rs) >= LIMIT:
        raise SystemExit(f"FAIL: {wf}: {len(rs)} runs = --limit {LIMIT}; the list is "
                         f"truncated and the tally would be partial")
    return rs


def attempts(r: dict) -> list[dict]:
    """Every attempt of a run: `gh run list` reports only the latest, and a
    re-run that passed hides the attempt that failed."""
    n = int(r.get("attempt") or 1)
    out = [dict(r, attempt=n, attempts=n)]
    for a in range(1, n):
        d = json.loads(subprocess.run(
            ["gh", "api", f"repos/{REPO}/actions/runs/{r['databaseId']}/attempts/{a}"],
            capture_output=True, text=True, check=True).stdout)
        out.append(dict(r, attempt=a, attempts=n, conclusion=d.get("conclusion"),
                        status=d.get("status")))
    return out


_memo: dict[tuple[str, str], bool | None] = {}


def is_ancestor(anc: str, sha: str) -> bool | None:
    """Does `sha` contain `anc`? None when neither git nor the API can say."""
    if (anc, sha) not in _memo:
        rc = subprocess.run(["git", "merge-base", "--is-ancestor", anc, sha],
                            capture_output=True).returncode
        if rc in (0, 1):
            _memo[anc, sha] = rc == 0
        else:
            st = subprocess.run(
                ["gh", "api", f"repos/{REPO}/compare/{anc}...{sha}", "-q", ".status"],
                capture_output=True, text=True).stdout.strip()
            _memo[anc, sha] = {"ahead": True, "identical": True,
                               "behind": False, "diverged": False}.get(st)
    return _memo[anc, sha]


def contains_fix(sha: str) -> bool | None:
    return is_ancestor(FIX, sha)


def carries_fix_commit(sha: str) -> bool | None:
    got = [is_ancestor(c, sha) for c in FIX_PR_COMMITS]
    return True if any(got) else (None if None in got else False)


MERGE_LINE = re.compile(r"HEAD is now at [0-9a-f]{7,40} Merge ([0-9a-f]{40}) into ([0-9a-f]{40})")


def pr_base_sha(a: dict) -> str | None:
    """The base a pull_request attempt was merged with, from actions/checkout's
    "HEAD is now at <merge> Merge <head> into <base>" log line; None when no
    log has the line (logs expire; an early attempt's log can be gone while a
    later one's is not). A re-run uses the original event's GITHUB_SHA, i.e.
    the same merge commit, so any attempt of the run may answer for another;
    the attempt's own log is tried first."""
    n = int(a.get("attempt") or 1)
    last = int(a.get("attempts") or n)
    for att in [n] + [x for x in range(last, 0, -1) if x != n]:
        # `gh run view --log`, not `gh api .../jobs/ID/logs`: gh 2.x refuses
        # the latter ("the response contains terminal escape sequences").
        log = subprocess.run(["gh", "run", "view", str(a["databaseId"]), "--repo", REPO,
                              "--attempt", str(att), "--log"],
                             capture_output=True, text=True, errors="replace")
        if log.returncode != 0:
            continue
        for m in MERGE_LINE.finditer(log.stdout):
            if m.group(1) == a["headSha"]:
                return m.group(2)
    return None


def classify(a: dict) -> str:
    if a.get("status") != "completed":
        return "unknown"
    head = a["headSha"]
    c = contains_fix(head)
    if c is None:
        return "unknown"
    if c:
        return "post"           # a pull_request merge ref contains its head too
    part = carries_fix_commit(head)
    if part is None:
        return "unknown"
    if part:
        return "partial"
    ev = a.get("event")
    if ev in PUSH_LIKE:
        return "pre"
    if ev != "pull_request":
        return "unknown"
    if a["createdAt"] < FIX_TIME:
        return "pre"
    base = pr_base_sha(a)
    if base is None:
        return "unknown"
    cb, pb = contains_fix(base), carries_fix_commit(base)
    if cb is None or pb is None:
        return "unknown"
    return "post" if cb else ("partial" if pb else "pre")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--since", default="2026-08-01")
    ns = ap.parse_args()
    total = collections.Counter()
    unknown = 0
    for wf in WORKFLOWS:
        rs = runs(wf, ns.since)
        if not rs:
            print(f"FAIL: {wf}: zero runs listed -- the tally would be vacuous")
            return 1
        c = collections.Counter()
        bad = []
        for r in rs:
            for a in attempts(r):
                cls = classify(a)
                unknown += cls == "unknown"
                c[(cls, a.get("conclusion") or a.get("status"))] += 1
                if a.get("conclusion") in BAD:
                    bad.append(f"{cls}:{a['databaseId']}#{a['attempt']}:{a['conclusion']}")
        total.update(c)
        print(f"{wf:24s} {dict(sorted(c.items()))} not-success={bad}")
    print(f"TOTAL attempts {dict(sorted(total.items()))}")
    for cls in ("pre", "partial", "post"):
        n = sum(v for (k, _), v in total.items() if k == cls)
        nb = {b: total[(cls, b)] for b in BAD if total[(cls, b)]}
        print(f"{cls}-fix: {n} attempt(s); not-success {nb or 0}")
    part_bad = sum(total[("partial", b)] for b in BAD)
    if unknown or part_bad:
        print(f"NO BOUND: {unknown} attempt(s) could not be classified (in progress, "
              f"another event, an unreadable pull_request log, or ancestry "
              f"undecidable) and {part_bad} not-success attempt(s) ran part of the "
              f"fix without its merge; refusing to print a rate bound")
        return 1
    post = sum(v for (k, _), v in total.items() if k == "post")
    post_bad = sum(total[("post", b)] for b in BAD)
    if post and not post_bad:
        print(f"zero post-fix failures/cancellations/time-outs bound the post-fix rate "
              f"below 3/{post} = {3 / post:.4f} (95%). A pool hang can surface as "
              f"`cancelled`, so cancellations count as bad here; compare with the "
              f"pre-fix rate of the POOL class only (classify each pre-fix "
              f"not-success attempt by its log first)")
    elif post_bad:
        print(f"{post_bad} post-fix not-success attempt(s): read their logs before any claim")
    return 0


if __name__ == "__main__":
    sys.exit(main())
