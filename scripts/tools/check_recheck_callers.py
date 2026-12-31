#!/usr/bin/env python3
"""Fail when anything but a test calls the per-paragraph re-check.

`Validators.run_all_incremental` and `Validators.run_all_scheduled` re-check a
document paragraph by paragraph. Their answer can differ from the answer of the
whole-document check: `latex-parse/live/test_recheck_known_faults.ml` records
where. Until they are repaired, no program that an author uses may call them.

The check reads every OCaml source file of the repository that git tracks, and
every new one that git does not ignore. In each file it blanks the comments,
the string literals and the character literals, and looks for the two names in
what is left. A name may be written in two places only:

  * once in each of the two files that define the functions: the definition
    and its declaration. A second mention there fails, because it could hand
    the re-check on under another name, which this check would not follow;
  * in a test program, which is a file whose name starts with `test_`.

Any other mention fails.

It also fails when it cannot see what it is meant to guard: when git lists no
OCaml file, when a file ends inside a comment or a string (the rest of it would
not be read), or when a name is no longer declared in the interface file (after
a rename this check would otherwise pass on nothing).

Three limits. A file counts as a test by its name alone: a library whose file
name starts with `test_` could hand the functions on to a program, and this
check would not see that. The check follows the two names, not the functions:
if the code of one moves under another name and the guarded name stays as an
alias of it, a program can call the other name. And it reads `.ml` and `.mli`
files only, not OCaml that a build rule writes or that stands in a lexer or
parser source.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

NAMES = ("run_all_incremental", "run_all_scheduled")
DECLARED_IN = "latex-parse/src/validators.mli"
DEFINED_IN = ("latex-parse/src/validators.ml", DECLARED_IN)
NAME_RE = re.compile(r"(?<![A-Za-z0-9_'])(" + "|".join(NAMES) + r")(?![A-Za-z0-9_'])")

# A character literal, as OCaml's lexer reads one: 'a', '"', '\n', '\\', '\'',
# '\065', '\x41', '\o101', and a line break between two quotes.
CHAR_RE = re.compile(
    r"'(?:\r*\n|[^\\'\n\r]|\\[\\\"'ntbr ]|\\[0-9]{3}|\\x[0-9A-Fa-f]{2}"
    r"|\\o[0-3][0-7]{2})'")
# A name, with the quotes that belong to it (x', f'a'). In code a byte above
# 127 is a letter of a name; inside a comment the lexer reads ASCII names only.
NAME_IN_CODE_RE = re.compile(r"[A-Za-z_\x80-\xff][A-Za-z0-9_'\x80-\xff]*")
NAME_IN_COMMENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
# The opening of a quoted string: {|, {id|, {%ext| or {%%ext id|. It ends at
# the first |} or |id}. Between ext and id only spaces, tabs and form feeds
# may stand, and a dot in ext must be followed by a name.
_ID = r"[A-Za-z_][A-Za-z0-9_']*"
QUOTED_OPEN_RE = re.compile(
    r"\{(?:%%?" + _ID + r"(?:\." + _ID + r")*[ \t\f]*)?([a-z_]*)\|")
# A line directive, as a preprocessor writes one at the start of a line:
# # 12 "lexer.mll". The lexer skips the whole line; the name is no string.
DIRECTIVE_RE = re.compile(r"#[ \t]*[0-9]+[ \t]*\"[^\n\r\"]*\"[^\n\r]*")


def blank_comments_and_strings(text: str) -> str:
    """Return `text` with OCaml comments, string literals and character
    literals replaced by spaces. Line breaks are kept and nothing is added or
    removed, so that line numbers and columns stay true.

    The rules follow OCaml's own lexer, because one mistake turns the rest of
    the file inside out: the character literal '"' is not the start of a
    string, a quoted string {|...|} may hold a double quote, comments nest, and
    a string or a character literal inside a comment is read as one (so "*)"
    inside a comment does not end it). A name is read whole, with the quotes
    that belong to it (x', f'a'), so those start no character literal.

    `text` must hold one character per byte of the file (the file's bytes
    decoded as Latin-1), because the lexer works on bytes.
    """
    out = []
    n = len(text)
    i = 0
    depth = 0

    def blank(j: int) -> int:
        out.append("".join("\n" if ch == "\n" else " " for ch in text[i:j]))
        return j

    while i < n:
        c = text[i]
        if text.startswith("(*", i):
            depth += 1
            i = blank(i + 2)
        elif depth > 0 and text.startswith("*)", i):
            depth -= 1
            i = blank(i + 2)
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            i = blank(min(j + 1, n))
        elif depth == 0 and (m := NAME_IN_CODE_RE.match(text, i)):
            out.append(m.group())
            i = m.end()
        elif depth > 0 and (m := NAME_IN_COMMENT_RE.match(text, i)):
            i = blank(m.end())
        elif c == "'" and (m := CHAR_RE.match(text, i)):
            i = blank(m.end())
        elif depth > 0 and text.startswith("''", i):
            i = blank(i + 2)
        elif (c == "#" and depth == 0 and (i == 0 or text[i - 1] == "\n")
              and (m := DIRECTIVE_RE.match(text, i))):
            i = blank(m.end())
        elif c == "{" and (m := QUOTED_OPEN_RE.match(text, i)):
            closing = "|" + m.group(1) + "}"
            end = text.find(closing, m.end())
            i = blank(n if end < 0 else end + len(closing))
        elif depth > 0:
            i = blank(i + 1)
        else:
            out.append(c)
            i += 1
    return "".join(out)


def ocaml_files(repo: Path) -> list[str]:
    """The OCaml source files of the repository, as paths from its top: the
    ones git tracks and the new ones it does not ignore."""
    r = subprocess.run(
        ["git", "-C", str(repo), "ls-files", "-z", "--cached", "--others",
         "--exclude-standard", "--", "*.ml", "*.mli"],
        capture_output=True, text=True, check=False)
    if r.returncode != 0:
        raise RuntimeError(f"git ls-files failed: {r.stderr.strip()}")
    return sorted({p for p in r.stdout.split("\0") if p and (repo / p).is_file()})


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--repo", default=".")
    args = ap.parse_args()
    repo = Path(args.repo).resolve()

    files = ocaml_files(repo)
    findings = []
    written = {rel: {name: 0 for name in NAMES} for rel in DEFINED_IN}
    uses_in_tests = 0
    for rel in files:
        p = repo / rel
        # The words added after the text are code, so they must come back
        # unchanged. They do not when the file ends inside a comment or a
        # string.
        code = blank_comments_and_strings(
            p.read_bytes().decode("latin-1") + "\nend_of_file")
        if not code.endswith("end_of_file"):
            findings.append(
                f"{rel}: ends inside a comment or a string, so this check "
                f"cannot read it to its end.")
        for lineno, line in enumerate(code.split("\n"), 1):
            for m in NAME_RE.finditer(line):
                name = m.group(1)
                if rel in DEFINED_IN:
                    written[rel][name] += 1
                elif p.name.startswith("test_"):
                    uses_in_tests += 1
                else:
                    findings.append(
                        f"{rel}:{lineno}: uses `{name}`, the per-paragraph "
                        f"re-check, outside a test. Its answer can differ from "
                        f"the whole-document check (see "
                        f"latex-parse/live/test_recheck_known_faults.ml).")

    if not files:
        findings.append("git lists no OCaml file: this check saw nothing.")
    for name in NAMES:
        if written[DECLARED_IN][name] == 0:
            findings.append(
                f"`{name}` is not declared in {DECLARED_IN} any more. This "
                f"check guards that name and now sees nothing: update NAMES "
                f"in {Path(__file__).name}.")
        for rel in DEFINED_IN:
            if written[rel][name] > 1:
                findings.append(
                    f"`{name}` is written {written[rel][name]} times in the "
                    f"code of {rel}. Only its definition or declaration may "
                    f"stand there: a second mention could hand the "
                    f"per-paragraph re-check on under another name, which this "
                    f"check does not follow.")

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
