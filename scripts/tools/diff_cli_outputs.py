#!/usr/bin/env python3
"""Compare two builds of the command-line program, byte for byte.

Use: a change must leave the program's output as it was. Build the program
before the change and keep a copy. Build it again after the change. This
script runs both on the same texts in the same ways and compares what they
give.

    diff_cli_outputs.py --repo . --old OLD/validators_cli.exe \\
                                 --new NEW/validators_cli.exe

What is compared, for every text and every way of running ("mode"):

  * standard output, byte for byte;
  * error output, byte for byte;
  * the exit code;
  * the files in the folder of the text after the run, names and bytes.

One thing is masked before the comparison. The `--layer` modes print how many
milliseconds each rule took. The digits of those times are replaced by `<ms>`.
The names of the rules on those lines, and their order, are still compared.

The texts:

  * every text of `latex-parse/live/places_inputs.txt` (hand-made, one per
    line: rule name, run kind, origin, text in hex);
  * a few longer documents written by hand for this script (DOCUMENTS below).

No text comes from a real paper. The script reads no other folder.

How a run is made. The text is written alone as `input.tex` into a new empty
folder, one folder per program, per text and per mode. The program is started
in that folder, under the same name for both programs, with a small fixed
environment. The environment names the three data files of the working copy
that the program reads (DATA_FILES below), so that a program kept outside the
working copy reads the same files as one inside it. So nothing differs between
the two runs but the program.

The script ends with exit code 0 only if every comparison found no
difference. It ends with 1 if a difference was found. It ends with 2 if it
found no difference but could not do its work: no comparison was made, a mode
gave no output at all on any text (a sign that the program did not really
run), a run did not end in time, or the two programs are the same file.

Before it reads any real output the script checks itself: it compares made-up
results that differ in one stream, in the exit code or in one file, and
requires that each difference is seen.

`--modes places,places-advisory` runs the new option. The old program does not
know it, so those two modes report differences when the old program is older
than the option. They are not in the default set. They are a way to see the
script fail.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

INPUTS = "latex-parse/live/places_inputs.txt"

# The three data files the program reads, and the variable that names each.
# Without the variable the program looks for the file by walking up from its
# own folder. A copy of the program kept outside the working copy then finds
# nothing and prints other text. With the variables both programs read the
# same files, wherever they lie.
DATA_FILES = {
    "LP_RULE_CONTRACTS_JSON": "specs/rules/rule_contracts.json",
    "LP_RULES_YAML": "specs/rules/rules_v3.yaml",
    "LP_RULE_REMEDIATION_YAML": "governance/rule_remediation.yaml",
}

# The name both programs are started under. The usage text prints this name,
# so it must be the same for both.
PROGRAM_NAME = "validators_cli"
TEXT_NAME = "input.tex"
RUN_TIMEOUT_S = 120

# Longer documents, written by hand for this script. The short texts of the
# input file are mostly one line. These have a preamble, sections, formulas,
# protected regions and several findings at once.
DOCUMENTS: list[bytes] = [
    # 0: a small article with many kinds of text.
    rb"""\documentclass[11pt]{article}
\usepackage[utf8]{inputenc}
\usepackage{amsmath}
\usepackage{hyperref}
\usepackage{graphicx}
\title{A  small test}
\author{Nobody}
\begin{document}
\maketitle
\section{Introduction}
Hello  world ,  this is "quoted" text... See page \ref{sec:two} for details.
We write e.g. this and i.e. that -- or so , as in Figure \ref{fig:one}.

\begin{figure}
\includegraphics{picture.png}
\caption{A picture}
\label{fig:one}
\end{figure}

\section{Second}\label{sec:two}
Let $x^2+y^2 = z^2$ and $$ a \over b $$ then
\begin{equation}
  \frac{1}{2} sin(x) + \alpha_{i}^{j} <= 3 ... 4
\end{equation}
\begin{verbatim}
Hello  world ,  "quoted" ... $x$
\end{verbatim}
% a comment with  two spaces and "quotes"
\url{http://example.org/a  b}
\begin{itemize}
\item one
\item two
\end{itemize}
\end{document}
""",
    # 1: the same kinds of fault, no preamble, lines ending in CR LF.
    b"First  line ,  with \"quotes\"...\r\n\r\nSecond  line -- and a tab\there.\r\n"
    b"Third line ends with spaces   \r\n$a<=b$ and $x''$ and \\ref{a}\r\n",
    # 2: a document that the reader cannot finish.
    rb"""\documentclass{article}
\begin{document}
\section{Open}
An open group { and an open formula $x + y
\begin{itemize}
\item never closed
\end{document}
""",
    # 3: characters of several bytes, and bytes that are not valid UTF-8.
    "Caf\u00e9  na\u00efve \u201cquoted\u201d \u2014 dash\u2026 \u65e5\u672c\u8a9e  text ,"
    " \u00ab guillemets \u00bb et  voil\u00e0 !\n".encode("utf-8")
    + b"Latin-1 bytes: caf\xe9 \xa0 na\xefve\n\xef\xbb\xbfBOM inside\n",
    # 4: the empty text.
    b"",
    # 5: only line ends and spaces.
    b"\n\n   \n\t\n",
    # 6: a class and packages, a bibliography, a table, user macros.
    rb"""\documentclass[a4paper,twocolumn]{amsart}
\usepackage{tikz}
\usepackage{babel}
\usepackage[french]{babel}
\usepackage{hyperref}
\usepackage{cleveref}
\usepackage{amsthm}
\newcommand{\R}{\mathbb{R}}
\def\foo#1{\textbf{#1}}
\newtheorem{theorem}{Theorem}
\begin{document}
\begin{abstract}
We prove  nothing ,  see \cite{a,b} and \cite{c}.
\end{abstract}
\begin{theorem}\label{thm:main}
For all $x \in \R$ we have $x*x >= 0$.
\end{theorem}
\begin{proof}
Obvious ,  by Theorem \ref{thm:main} and eq. (\ref{eq:one}).
\end{proof}
\begin{align}
a &= b \\
c &= d \label{eq:one}
\end{align}
\begin{table}
\begin{tabular}{|l|l|}
\hline
a & b \\
\hline
\end{tabular}
\caption{A table.}
\end{table}
\begin{tikzpicture}
\draw[->] (0,0) -- (1,1);
\end{tikzpicture}
\foo{bold}  \textit{italic} {\bf old} {\it style} \centerline{x}
\bibliographystyle{plain}
\bibliography{refs}
\end{document}
""",
    # 7: one long line, the same faults many times.
    b" ".join([b'word  "q" ,  x...'] * 200) + b"\n",
]

# A log file as a TeX run writes it, made by hand. When a file of this name
# lies beside the text, the plain run takes another branch.
LOG_TEXT = (
    b"This is pdfTeX, Version 3.141592653-2.6-1.40.25 (TeX Live 2023) "
    b"(preloaded format=pdflatex 2023.5.1)  1 JAN 2024 10:00\n"
    b"entering extended mode\n restricted \\write18 enabled.\n"
    b" %&-line parsing enabled.\n**input.tex\n(./input.tex\n"
    b"LaTeX2e <2023-06-01> patch level 1\n"
    b"(/usr/share/texmf/tex/latex/base/article.cls\n"
    b"Document Class: article 2023/05/17 v1.4n Standard LaTeX document class\n)\n"
    b"\nLaTeX Warning: Reference `sec:two' on page 1 undefined on input line 11.\n\n"
    b"\nLaTeX Warning: Citation `a' on page 1 undefined on input line 12.\n\n"
    b"Overfull \\hbox (12.34pt too wide) in paragraph at lines 11--12\n"
    b"[]\\OT1/cmr/m/n/10 Hello world\n"
    b"Underfull \\hbox (badness 10000) in paragraph at lines 13--14\n"
    b"\nLaTeX Font Warning: Font shape `OT1/cmr/m/sc' undefined\n"
    b"(Font)              using `OT1/cmr/m/n' instead on input line 15.\n\n"
    b"! Undefined control sequence.\nl.16 \\foo\n            {bold}\n"
    b"\nLaTeX Warning: There were undefined references.\n\n"
    b"\nLaTeX Warning: Label(s) may have changed. Rerun to get cross-references right.\n\n"
    b"Output written on input.pdf (1 page, 12345 bytes).\n"
)

# A policy file and a file of rule weights, made by hand. The rule of the text
# is written in where NAME stands.
POLICY_TEXT = "# hand-made policy\ndisable TYPO-018\nseverity NAME error\n"
# A policy file that sets findings aside ("waive"). With --audit the program
# writes one record per finding set aside into a file; the comparison of the
# files left behind covers that file.
POLICY_AUDIT_TEXT = (
    "# hand-made policy with waivers\ndisable TYPO-018\n"
    'waive NAME reason="hand-made"\n'
    'waive STRUCT-003 file=input.tex reason="tabs wanted"\n'
    "severity TYPO-001 warning\n"
)
# A file of review states, made by hand: who owns a finding and in which
# state it is. The last line is wrong on purpose; the program reports it.
REVIEW_TEXT = (
    "# hand-made review states\n"
    'review NAME acknowledged owner=me reason="fine"\n'
    "review STRUCT-003 resolved owner=you file=input.tex\n"
    "review TYPO-010 wontfix owner=me scope=intro\n"
    "review TYPO-018 fixed owner=me\n"
    "not a directive\n"
)
WEIGHTS_TEXT = (
    '{"NAME": {"precision": 0.5, "weight": 0.5, "suppress": false},'
    ' "STRUCT-005": {"precision": 0.1, "weight": 0.1, "suppress": true},'
    ' "TYPO-001": {"precision": 0.9, "weight": 0.2, "suppress": false}}\n'
)


class Mode:
    """One way of running the program on a text."""

    def __init__(self, name, args, env=None, files=None, wrong=False,
                 mask_layer=False, group="asked"):
        self.name = name
        # Arguments after the program name. FILE is the text, RULE is the
        # rule the text was written for.
        self.args = args
        self.env = env or {}
        # Extra files written beside the text: name -> bytes or str with NAME.
        self.files = files or {}
        # A wrong command line: the program is expected to refuse it.
        self.wrong = wrong
        self.mask_layer = mask_layer
        # "asked": the modes the design of the change lists. "more": added
        # because they are cheap. "option": the new option itself.
        self.group = group


PILOT = {"L0_VALIDATORS": "pilot"}

MODES: list[Mode] = [
    # The modes the design lists.
    Mode("plain", ["FILE"]),
    Mode("pilot", ["FILE"], env=PILOT),
    Mode("advisory", ["--advisory", "FILE"]),
    Mode("layer-l0", ["--layer", "l0", "FILE"], mask_layer=True),
    Mode("layer-l1", ["--layer", "l1", "FILE"], mask_layer=True),
    Mode("layer-l2", ["--layer", "l2", "FILE"], mask_layer=True),
    Mode("layer-l3", ["--layer", "l3", "FILE"], mask_layer=True),
    Mode("layer-l4", ["--layer", "l4", "FILE"], mask_layer=True),
    Mode("list-candidate-fixes", ["--list-candidate-fixes", "FILE"]),
    Mode("apply-fixes-for", ["--apply-fixes-for", "RULE", "FILE"]),
    Mode("apply-fixes", ["--apply-fixes", "FILE"]),
    Mode("compile-check", ["--compile-check", "FILE"]),
    Mode("profile-auto", ["--profile", "auto", "FILE"]),
    Mode("wrong-unknown-option", ["--no-such-option", "FILE"], wrong=True),
    Mode("wrong-two-files", ["FILE", "FILE"], wrong=True),
    Mode("wrong-no-argument", [], wrong=True),
    # More modes, added because a run is cheap.
    Mode("advisory+pilot", ["--advisory", "FILE"], env=PILOT, group="more"),
    Mode("list-candidate-fixes+pilot", ["--list-candidate-fixes", "FILE"],
         env=PILOT, group="more"),
    Mode("apply-fixes-for+pilot", ["--apply-fixes-for", "RULE", "FILE"],
         env=PILOT, group="more"),
    Mode("apply-fixes+pilot", ["--apply-fixes", "FILE"], env=PILOT,
         group="more"),
    Mode("apply-fixes-all", ["--apply-fixes-all", "FILE"], group="more"),
    Mode("apply-fixes-all+pilot", ["--apply-fixes-all", "FILE"], env=PILOT,
         group="more"),
    Mode("apply-fixes-best-effort", ["--apply-fixes-best-effort", "FILE"],
         group="more"),
    Mode("apply-fixes-best-effort-all",
         ["--apply-fixes-best-effort-all", "FILE"], group="more"),
    Mode("apply-fixes-best-effort-for",
         ["--apply-fixes-best-effort-for", "RULE", "FILE"], group="more"),
    Mode("apply-fixes-by-variable", ["FILE"], env={"L0_APPLY_FIXES": "1"},
         group="more"),
    Mode("compile-check-full", ["--compile-check-full", "FILE"], group="more"),
    Mode("compile-check-require-proof",
         ["--compile-check", "--require-proof", "FILE"], group="more"),
    Mode("strict-boundary", ["--strict-boundary", "FILE"], group="more"),
    Mode("profile-lp-core", ["--profile", "lp-core", "FILE"], group="more"),
    Mode("profile-lp-extended", ["--profile", "lp-extended", "FILE"],
         group="more"),
    Mode("profile-lp-foreign", ["--profile", "lp-foreign", "FILE"],
         group="more"),
    Mode("plain-with-log-beside", ["FILE"], files={"input.log": LOG_TEXT},
         group="more"),
    Mode("log", ["--log", "other.log", "FILE"], files={"other.log": LOG_TEXT},
         group="more"),
    Mode("policy", ["--policy", "p.lppolicy", "FILE"],
         files={"p.lppolicy": POLICY_TEXT}, group="more"),
    Mode("policy-with-audit",
         ["--policy", "p.lppolicy", "--audit", "audit.txt", "FILE"],
         files={"p.lppolicy": POLICY_AUDIT_TEXT}, group="more"),
    Mode("review", ["--review", "s.lpreview", "FILE"],
         files={"s.lpreview": REVIEW_TEXT}, group="more"),
    Mode("plain-with-weights", ["FILE"],
         env={"LP_ML_CONFIDENCE_MAP": "weights.json"},
         files={"weights.json": WEIGHTS_TEXT}, group="more"),
    Mode("explain", ["--explain", "RULE"], group="more"),
    Mode("report", ["--report", "FILE"], group="more"),
    Mode("report-json", ["--report", "--json", "FILE"], group="more"),
    Mode("project", ["--project", "FILE"], group="more"),
    Mode("extensions-registry", ["--extensions-registry"], group="more"),
    # This option wants a file of another kind and refuses a text.
    Mode("wrong-extensions-on-a-text", ["--extensions", "FILE"], wrong=True,
         group="more"),
    Mode("wrong-missing-file", ["no-such-file.tex"], wrong=True, group="more"),
    Mode("wrong-review-without-a-text", ["--review", "s.lpreview"],
         files={"s.lpreview": REVIEW_TEXT}, wrong=True, group="more"),
    # Wrong command lines near the new option. Both programs must refuse
    # them in the same way.
    Mode("wrong-places-alone", ["--places"], wrong=True, group="more"),
    Mode("wrong-places-three", ["--places", "FILE", "FILE"], wrong=True,
         group="more"),
    Mode("wrong-places-after-advisory", ["--advisory", "--places", "FILE"],
         wrong=True, group="more"),
    Mode("wrong-places-advisory-two-files",
         ["--places", "--advisory", "FILE", "FILE"], wrong=True, group="more"),
    # The new option. Not in the default set: see the head of this file.
    Mode("places", ["--places", "FILE"], group="option"),
    Mode("places-advisory", ["--places", "--advisory", "FILE"],
         group="option"),
]

LAYER_HEAD = re.compile(rb"^(# layer=[^\t\n]*\ttotal_ms=)[0-9.]+$", re.M)
LAYER_RULE = re.compile(rb"^(# [^\t\n]+\t)[0-9.]+$", re.M)


def mask_layer_times(out: bytes) -> bytes:
    """Replace the digits of the times the --layer mode prints."""
    out = LAYER_HEAD.sub(rb"\1<ms>", out)
    return LAYER_RULE.sub(rb"\1<ms>", out)


def die(msg: str) -> None:
    sys.stdout.flush()
    print(f"diff_cli_outputs: {msg}", file=sys.stderr)
    sys.exit(2)


def sha256_of(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read_inputs(p: Path) -> list[tuple[str, str, bytes]]:
    """The texts of the input file: (rule, origin, text)."""
    texts = []
    for n, line in enumerate(p.read_text(encoding="ascii").split("\n"), 1):
        if line == "" or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 4:
            die(f"{p}:{n}: expected four fields, found {len(fields)}")
        rule, _kind, origin, hexed = fields
        texts.append((rule, origin, bytes.fromhex(hexed)))
    return texts


def run_one(binary: Path, data: dict[str, str], scratch: Path, mode: Mode,
            rule: str, text: bytes):
    """Run one program once. Gives (stdout, stderr, exit code, files)."""
    folder = Path(tempfile.mkdtemp(dir=scratch))
    try:
        (folder / TEXT_NAME).write_bytes(text)
        # A fixed age for the text, and a later one for the other files. The
        # program compares the age of a log file with the age of the text.
        os.utime(folder / TEXT_NAME, (1_700_000_000, 1_700_000_000))
        for name, content in mode.files.items():
            if isinstance(content, str):
                content = content.replace("NAME", rule).encode("utf-8")
            (folder / name).write_bytes(content)
            os.utime(folder / name, (1_700_000_100, 1_700_000_100))
        env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
        env.update(data)
        env.update(mode.env)
        args = [PROGRAM_NAME] + [
            TEXT_NAME if a == "FILE" else rule if a == "RULE" else a
            for a in mode.args
        ]
        try:
            p = subprocess.run(args, executable=str(binary), cwd=folder,
                               env=env, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=RUN_TIMEOUT_S)
        except subprocess.TimeoutExpired:
            return None
        files = {}

        # A listing that fails must stop the script. A listing that fails
        # without a word would look like an empty folder.
        def fail(err):
            raise err

        for top, _dirs, names in os.walk(folder, onerror=fail):
            for name in sorted(names):
                f = Path(top) / name
                files[str(f.relative_to(folder))] = f.read_bytes()
        out = p.stdout
        if mode.mask_layer:
            out = mask_layer_times(out)
        return (out, p.stderr, p.returncode, files)
    finally:
        shutil.rmtree(folder)


PARTS = ("standard output", "error output", "exit code", "files")


def differing_parts(a, b) -> list[str]:
    """The names of the parts in which two results differ."""
    return [PARTS[i] for i in range(4) if a[i] != b[i]]


def show(value, limit: int = 300) -> str:
    if isinstance(value, bytes):
        text = repr(value[:limit])
        return text + (" ..." if len(value) > limit else "")
    if isinstance(value, dict):
        return repr({k: len(v) for k, v in value.items()}) + " (name: bytes)"
    return repr(value)


def first_difference(a: bytes, b: bytes) -> int:
    n = min(len(a), len(b))
    for i in range(n):
        if a[i] != b[i]:
            return i
    return n


def describe(old, new) -> list[str]:
    lines = []
    for i, part in enumerate(PARTS):
        if old[i] == new[i]:
            continue
        lines.append(f"    {part} differs")
        if isinstance(old[i], bytes):
            at = first_difference(old[i], new[i])
            start = max(0, at - 60)
            lines.append(f"      first different byte: {at}")
            lines.append(f"      old from byte {start}: {show(old[i][start:])}")
            lines.append(f"      new from byte {start}: {show(new[i][start:])}")
        else:
            lines.append(f"      old: {show(old[i])}")
            lines.append(f"      new: {show(new[i])}")
    return lines


def self_test() -> None:
    """Made-up results that differ must be seen to differ."""
    base = (b"A-1\tinfo\t1\tm\n", b"# profile=lp-core\n", 0, {TEXT_NAME: b"x"})
    cases = [
        ("the same result", base, []),
        ("one byte of standard output",
         (b"A-1\tinfo\t2\tm\n", base[1], base[2], base[3]),
         ["standard output"]),
        ("one more line of standard output",
         (base[0] + b"  AT\t0\t1\tinput.tex:1:1\n", base[1], base[2], base[3]),
         ["standard output"]),
        ("error output", (base[0], b"", base[2], base[3]), ["error output"]),
        ("exit code", (base[0], base[1], 2, base[3]), ["exit code"]),
        ("a changed file", (base[0], base[1], base[2], {TEXT_NAME: b"y"}),
         ["files"]),
        ("a file left behind",
         (base[0], base[1], base[2], {TEXT_NAME: b"x", "extra": b""}),
         ["files"]),
        ("everything", (b"", b"x", 1, {}), list(PARTS)),
    ]
    for name, other, expected in cases:
        found = differing_parts(base, other)
        if found != expected:
            die(f"self-test failed on '{name}': found {found}, "
                f"expected {expected}")
    masked = mask_layer_times(
        b"# layer=l0\ttotal_ms=1.234\n# TYPO-001\t0.010\nTYPO-001\tinfo\t1\tm\n")
    if masked != (b"# layer=l0\ttotal_ms=<ms>\n# TYPO-001\t<ms>\n"
                  b"TYPO-001\tinfo\t1\tm\n"):
        die("self-test failed: the times of the --layer mode are not masked "
            "as expected")
    if mask_layer_times(b"# TYPO-001\t0.010\n") == mask_layer_times(
            b"# TYPO-002\t0.010\n"):
        die("self-test failed: masking hides the name of a rule")
    print(f"self-test: {len(cases) + 2} checks passed")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=".", help="root of the working copy")
    ap.add_argument("--old", required=True, help="the program before the change")
    ap.add_argument("--new", required=True, help="the program after the change")
    ap.add_argument("--modes", default="default",
                    help="'default' (every mode but the new option), 'asked' "
                    "(only the modes the design lists), or names with commas")
    ap.add_argument("--limit", type=int, default=0,
                    help="use only the first N texts of the input file")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--show", type=int, default=20,
                    help="how many differences to print in full")
    ap.add_argument("--allow-same", action="store_true",
                    help="allow the two programs to be the same file")
    ap.add_argument("--list-modes", action="store_true")
    args = ap.parse_args()

    if args.list_modes:
        for m in MODES:
            print(f"{m.group}\t{m.name}\t{' '.join(m.args)}\t{m.env or ''}")
        return 0

    self_test()

    repo = Path(args.repo).resolve()
    old, new = Path(args.old).resolve(), Path(args.new).resolve()
    data = {var: str(repo / rel) for var, rel in DATA_FILES.items()}
    for p in [old, new, repo / INPUTS] + [Path(v) for v in data.values()]:
        if not p.is_file():
            die(f"not found: {p}")
    old_sum, new_sum = sha256_of(old), sha256_of(new)
    print(f"old program: {old}\n  sha256 {old_sum}")
    print(f"new program: {new}\n  sha256 {new_sum}")
    if old_sum == new_sum and not args.allow_same:
        die("the two programs are the same file; a comparison would show "
            "nothing (use --allow-same to compare a program with itself)")

    if args.modes == "default":
        modes = [m for m in MODES if m.group != "option"]
    elif args.modes == "asked":
        modes = [m for m in MODES if m.group == "asked"]
    else:
        by_name = {m.name: m for m in MODES}
        unknown = [n for n in args.modes.split(",") if n not in by_name]
        if unknown:
            die(f"unknown mode: {', '.join(unknown)}")
        modes = [by_name[n] for n in args.modes.split(",")]

    texts = read_inputs(repo / INPUTS)
    from_file = len(texts)
    if args.limit:
        texts = texts[:args.limit]
    texts += [("TYPO-001", f"document:{i}", d) for i, d in enumerate(DOCUMENTS)]
    print(f"texts: {len(texts)} ({from_file} in {INPUTS}"
          + (f", the first {args.limit} used" if args.limit else "")
          + f"; {len(DOCUMENTS)} documents written for this script)")
    print(f"modes: {len(modes)}")

    scratch = Path(tempfile.mkdtemp(prefix="diff_cli_outputs_"))
    jobs = [(t, m) for m in modes for t in texts]

    def compare(job):
        (rule, _origin, text), mode = job
        a = run_one(old, data, scratch, mode, rule, text)
        b = run_one(new, data, scratch, mode, rule, text)
        return a, b

    started = time.time()
    stats = {m.name: {"compared": 0, "different": 0, "with output": 0,
                      "exit 0": 0, "bytes": 0} for m in modes}
    differences = []
    late = []
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for job, (a, b) in zip(jobs, pool.map(compare, jobs)):
                (rule, origin, _text), mode = job
                if a is None or b is None:
                    late.append((mode.name, rule, origin))
                    continue
                s = stats[mode.name]
                s["compared"] += 1
                s["bytes"] += len(a[0]) + len(a[1])
                if (a[1] if mode.wrong else a[0]) != b"":
                    s["with output"] += 1
                if a[2] == 0:
                    s["exit 0"] += 1
                if differing_parts(a, b):
                    s["different"] += 1
                    differences.append((mode.name, rule, origin, a, b))
    finally:
        shutil.rmtree(scratch, ignore_errors=True)

    print("\nmode\tcomparisons\tdifferent\truns that printed\t"
          "runs with exit code 0\tbytes printed by the old program")
    for m in modes:
        s = stats[m.name]
        print(f"{m.name}\t{s['compared']}\t{s['different']}\t"
              f"{s['with output']}\t{s['exit 0']}\t{s['bytes']}")

    for name, rule, origin, a, b in differences[:args.show]:
        print(f"\nDIFFERENT: mode {name}, text of {rule} ({origin})")
        print("\n".join(describe(a, b)))
    if len(differences) > args.show:
        print(f"\n... and {len(differences) - args.show} more differences, "
              "not printed in full:")
        for name, rule, origin, a, b in differences[args.show:]:
            print(f"  mode {name}, text of {rule} ({origin}): "
                  f"{', '.join(differing_parts(a, b))}")

    compared = sum(s["compared"] for s in stats.values())
    print(f"\ncomparisons made: {compared}")
    print(f"differences found: {len(differences)}")
    print(f"runs of a program: {2 * compared}; "
          f"time: about {time.time() - started:.0f} s")

    problems = []
    if compared == 0:
        problems.append("no comparison was made")
    if late:
        problems.append(f"{len(late)} runs did not end within "
                        f"{RUN_TIMEOUT_S} s, the first: {late[0]}")
    for m in modes:
        s = stats[m.name]
        if s["compared"] and s["with output"] == 0:
            problems.append(f"mode {m.name}: the old program printed nothing "
                            "on any text, so the mode compared nothing")
    for p in problems:
        print(f"CANNOT CONCLUDE: {p}")
    if differences:
        print("RESULT: DIFFERENT")
        return 1
    if problems:
        return 2
    print("RESULT: the two programs gave the same output in every comparison")
    return 0


if __name__ == "__main__":
    sys.exit(main())
