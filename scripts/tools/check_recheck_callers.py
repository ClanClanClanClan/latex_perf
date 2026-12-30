#!/usr/bin/env python3
"""Fail when anything but a test calls the per-paragraph re-check.

`Validators.run_all_incremental` and `Validators.run_all_scheduled` re-check a
document paragraph by paragraph. Their answer can differ from the answer of the
whole-document check: `latex-parse/live/test_recheck_known_faults.ml` records
where. Until they are repaired, no program that an author uses may call them.

The check reads every OCaml source file under `latex-parse/`, with comments and
string literals blanked, and looks for the two names. A use is allowed in the
two files that define the functions and in test programs (a file whose name
starts with `test_`). Any other use fails.

It also fails when it cannot see what it is meant to guard: when it read no
file, or when a name is no longer declared in the interface file (after a
rename this check would otherwise pass on nothing).
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

NAMES = ("run_all_incremental", "run_all_scheduled")
DECLARED_IN = "latex-parse/src/validators.mli"
DEFINED_IN = ("latex-parse/src/validators.ml", DECLARED_IN)
NAME_RE = re.compile(r"(?<![A-Za-z0-9_'])(" + "|".join(NAMES) + r")(?![A-Za-z0-9_'])")


def blank_comments_and_strings(text: str) -> str:
    """Return `text` with OCaml comments and string literals replaced by
    spaces, newlines kept, so that line numbers stay true."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        c = text[i]
        two = text[i:i + 2]
        if depth > 0:
            if two == "(*":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "*)":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif two == "(*":
            depth = 1
            out.append("  ")
            i += 2
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\\" and i + 1 < n:
                    out.append(" " if text[i + 1] != "\n" else "\n")
                    out.append(" ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=".")
    args = ap.parse_args()
    repo = Path(args.repo).resolve()
    root = repo / "latex-parse"

    files = sorted(
        p for p in root.rglob("*.ml*")
        if p.suffix in (".ml", ".mli") and "_build" not in p.parts)
    findings = []
    declared = set()
    uses_in_tests = 0
    for p in files:
        rel = p.relative_to(repo).as_posix()
        code = blank_comments_and_strings(p.read_text(encoding="utf-8", errors="replace"))
        for lineno, line in enumerate(code.splitlines(), 1):
            for m in NAME_RE.finditer(line):
                name = m.group(1)
                if rel in DEFINED_IN:
                    if rel == DECLARED_IN:
                        declared.add(name)
                elif p.name.startswith("test_"):
                    uses_in_tests += 1
                else:
                    findings.append(
                        f"{rel}:{lineno}: uses `{name}`, the per-paragraph "
                        f"re-check, outside a test. Its answer can differ from "
                        f"the whole-document check (see "
                        f"latex-parse/live/test_recheck_known_faults.ml).")

    if not files:
        findings.append("no OCaml file found under latex-parse/: this check saw nothing.")
    for name in NAMES:
        if name not in declared:
            findings.append(
                f"`{name}` is not declared in {DECLARED_IN} any more. This "
                f"check guards that name and now sees nothing: update NAMES "
                f"in {Path(__file__).name}.")

    print(f"[recheck-callers] {len(files)} files read, "
          f"{uses_in_tests} uses in test programs")
    if findings:
        for f in findings:
            print(f"[recheck-callers] FAIL: {f}")
        return 1
    print("[recheck-callers] PASS: only tests call the per-paragraph re-check")
    return 0


if __name__ == "__main__":
    sys.exit(main())
