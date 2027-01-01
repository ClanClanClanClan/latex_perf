#!/usr/bin/env python3
"""Make, or re-read, the frozen input texts for the places of findings.

The file `latex-parse/live/places_inputs.txt` holds short hand-made texts, one
per line. A later test runs the command line on each of them and checks the
place that each finding prints. The file is frozen: once written it is not
made again by any test or workflow, so that an unrelated change of a test file
cannot change what the places are checked on.

A line of the file has four fields with a tab between them:

    rule name, run kind, origin, text in hex

  * rule name: the rule the text was written for.
  * run kind: how the command line must be run to reach that rule. One of
    `plain`, `pilot`, `advisory`, `advisory+pilot`. "pilot" means the
    environment variable L0_VALIDATORS is set to `pilot`. "advisory" means the
    option `--advisory`.
  * origin: where the text comes from (see below). It has no space and no tab.
  * text in hex: the bytes of the text, two hex digits per byte.

Lines that start with `#` are comments. There is no empty line.

The rules this file must cover are the rules that offer a correction or a
suggestion. A rule offers one when its code calls one of the four building
functions with a correction or a suggestion; the script finds those calls by
reading the rule files as text.

Where the texts come from. Nothing comes from a real paper.

  1. Every text of `specs/v27/producer_triggers.json`, the hand-made file of
     the correction rules. Origin `triggers:<kind>:<index>`.
  2. For each rule that offers suggestions: texts written as string literals
     in the test files of `latex-parse/src`, taken where a test hands the
     rule name and then the text to a helper. Origin `<file>:<line>`.
  3. Texts written for this file, in WRITTEN below, for the suggestion rules
     that have no usable text in the tests. Origin `written:<index>`.
  4. For a suggestion rule that reports one item only on each of its texts:
     one of its texts written twice, when the rule then reports two items or
     more. A check that removes one item and counts the rest says more on
     such a text. Origin `doubled:<origin of the text>`.
  5. Every text of kinds 1 to 4 once more, written twice with an empty line
     between the two copies. Origin `twice:<origin of the text>`. Such a
     text is kept whatever the rule then reports. The reason: some rules
     report a count of one however many items the text holds. On a text with
     two items such a rule shows two places for a count of one, and that is
     the fault the check of the places must see. Kind 4 keeps a doubled text
     only when the count rises, so it drops exactly the texts that show this
     fault.
  6. Every text of kinds 1 to 4 seven times more, each time as two copies
     with something between them. The first copy loses the line ends at its
     end. What stands between the copies gives the origin its first word:
       `cdollar`   a comment that holds a dollar sign, then a line end;
       `venv`      a verbatim block that holds a dollar sign;
       `cparen`    a comment that holds a backslash and `(`, then a line end;
       `cbegin`    a comment that holds the start of an equation block, then
                   a line end;
       `vpercent`  a percent sign in a short verbatim piece, on the same line;
       `citem`     a comment that holds the text itself, then a line end;
       `sameline`  one space, so that the two copies stand on one line.
     Origin `<word>:<origin of the text>`. The reason: many rules count their
     items with a reader of formulas that does not know comments or verbatim
     text, and build their corrections with a reader that does. One dollar
     sign in a comment makes the two disagree on all that follows, and such
     a rule then shows more places than its count. Other rules give one
     place to two items of one line. The texts of kind 5 show neither fault.
  7. For four rules, their own texts of kinds 1 to 4 once more with
     protected text around or between them. Each of these rules holds on all
     the texts above and fails on these:
       `inlisting`      VERB-002, VERB-003, VERB-004: the text inside a
                        listing block, then the text;
       `inverbatim`     the same three rules: the text inside a verbatim
                        block, then the text;
       `inverb`         TYPO-039: the text inside a short verbatim piece,
                        then the text;
       `inlstinline`    TYPO-039: the text inside a short listing piece,
                        then the text;
       `lstdollar`      TYPO-039: two copies with a dollar sign in a short
                        listing piece between them;
       `iffalsedollar`  TYPO-039: two copies with a line between them that
                        holds a dollar sign in a skipped part.
     Origin `<word>:<origin of the text>`. The two kinds with a short piece
     around the text are left out for a text that holds a bar, because the
     bar would end the piece.
  8. Texts written for this file, in SHOWN_FAULTS below, for a rule that
     holds on all the texts above although a review found a fault in its
     places. Each text shows that fault, so the rule shows no place. One
     text is of another sort, that of TYPO-002: this rule shows its places,
     and the text fails it on the day another rule stops hiding its fault.
     Origin `fault:<index>`.

The exact bytes of kinds 6 and 7 are in SURROUNDINGS below.

A text of kind 2, 3 or 4 is kept only if the built command line, run in the
text's run kind, reports the rule, and `--list-candidate-fixes` lists a
suggestion of the rule. So making the file needs a built command line. A text
of kinds 5 to 7 is made from the other lines alone, and a text of kind 8 is
kept as it is written.

The order of the file: the texts of kinds 1 to 5, rule by rule; then the
texts of kind 6, in the order of the texts they are made from; then kind 7
in the same way; then kind 8.

Two ways to run it:

    collect_places_inputs.py --repo . --bin PATH/validators_cli.exe --write
        makes the file again and prints the count of texts per rule;
    collect_places_inputs.py --repo .
        only reads the existing file, checks it and prints the same counts.

Both end with an error if a rule that offers a correction or a suggestion has
no text, or if a text of the trigger file is missing.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

INPUTS = "latex-parse/live/places_inputs.txt"
TRIGGERS = "specs/v27/producer_triggers.json"
CONTRACTS = "specs/rules/rule_contracts.json"
SRC = "latex-parse/src"

# The most texts kept per suggestion rule from the test files. The first ones
# in the order of the files are kept.
MAX_PER_RULE = 8

# The name each text is written under, alone in a new folder, when it is
# tried. The plain run looks for a log file and other files beside the text.
TEXT_NAME = "input.tex"

CORRECTION_BUILDERS = (
    "mk_result_with_fix_vcu_exempt",
    "mk_result_with_fix_exempt",
    "mk_result_with_fix",
)
SUGGESTION_BUILDER = "mk_result_with_candidates"

RUN_KINDS = ("plain", "pilot", "advisory", "advisory+pilot")

# Texts written for this file. Each makes its rule report a suggestion.
WRITTEN: dict[str, list[bytes]] = {
    # A code block of more than 20 lines without line numbers. The tests
    # build this text with a loop, so they hold no literal for it. The second
    # text has an option list already.
    "VERB-017": [
        b"\\begin{minted}{python}\n" + b"x\n" * 25 + b"\\end{minted}\n",
        b"\\begin{minted}[frame=single]{python}\n" + b"y = 1\n" * 22
        + b"\\end{minted}\n",
    ],
}

# What is put between the two copies of a text when it is doubled (see 4 in
# the text at the top). The first one that works is used.
DOUBLING_SEPARATORS = (b"\n\n", b"\n", b" ")

# Kind 5 of the text at the top: every text once more, written twice. The
# word the origin of such a text starts with, and what stands between the
# two copies.
TWICE = "twice:"
TWICE_SEPARATOR = b"\n\n"


def twice_of(text: bytes) -> bytes:
    return text + TWICE_SEPARATOR + text


def with_twice(lines: list[tuple[str, str, str, bytes]]
               ) -> list[tuple[str, str, str, bytes]]:
    """The lines, then each of them once more with its text written twice."""
    if not all(is_base(o) for _r, _k, o, _t in lines):
        die("a text made from another text would be written twice")
    return lines + [(r, k, TWICE + o, twice_of(t)) for r, k, o, t in lines]


def die(msg: str) -> None:
    print(f"collect_places_inputs: {msg}", file=sys.stderr)
    raise SystemExit(1)


# Kinds 6 and 7 of the text at the top: a text put into other surroundings.

def core_of(text: bytes) -> bytes:
    """The text without the line ends at its end."""
    return text.rstrip(b"\r\n")


def one_line_of(text: bytes) -> bytes:
    """The text on one line: no line end at its end, a space for each other
    line end."""
    return core_of(text).replace(b"\r", b" ").replace(b"\n", b" ")


def between(middle: bytes):
    """Two copies of the text with `middle` between them."""
    return lambda t: core_of(t) + middle + t


def inside_bars(command: bytes):
    """The text on one line inside `command|...|`, then the text. Nothing
    for a text that holds a bar."""
    def make(t: bytes) -> bytes | None:
        one = one_line_of(t)
        return None if b"|" in one else command + b"|" + one + b"| " + t
    return make


def inside_block(name: bytes):
    """The text inside the block `name`, then the text."""
    return lambda t: (b"\\begin{" + name + b"}\n" + core_of(t) + b"\n\\end{"
                      + name + b"}\n" + t)


# Each entry: the first word of the origin, the function that makes the text
# (it gives None when the text cannot be written), and the rules whose texts
# are used (None for every rule).
LISTING_RULES = frozenset({"VERB-002", "VERB-003", "VERB-004"})
LINK_RULES = frozenset({"TYPO-039"})
SURROUNDINGS = (
    # Kind 6, in the order of the file.
    ("cdollar", between(b" % a $ in a comment\n"), None),
    ("venv", between(b"\n\\begin{verbatim}\n$\n\\end{verbatim}\n"), None),
    ("cparen", between(b" % a \\( in a comment\n"), None),
    ("cbegin", between(b" % \\begin{equation}\n"), None),
    ("vpercent", between(b" \\verb|%| "), None),
    ("citem", lambda t: (core_of(t) + b" % "
                         + core_of(t).replace(b"\n", b" ") + b"\n" + t), None),
    ("sameline", between(b" "), None),
    # Kind 7.
    ("inlisting", inside_block(b"lstlisting"), LISTING_RULES),
    ("inverbatim", inside_block(b"verbatim"), LISTING_RULES),
    ("inverb", inside_bars(b"\\verb"), LINK_RULES),
    ("inlstinline", inside_bars(b"\\lstinline"), LINK_RULES),
    ("lstdollar", between(b" \\lstinline|$| "), LINK_RULES),
    ("iffalsedollar", between(b"\n\\iffalse $ \\fi\n"), LINK_RULES),
)
KIND_6 = tuple(w for w, _f, rules in SURROUNDINGS if rules is None)
KIND_7 = tuple(w for w, _f, rules in SURROUNDINGS if rules is not None)

# Kind 8 of the text at the top: the word its origin starts with, and the
# texts. The comment of each entry says which review found the fault and what
# the text shows.
FAULT = "fault"
SHOWN_FAULTS: dict[str, list[bytes]] = {
    # Found by the second review of the places. Two definitions on one line:
    # the rule counts two items and gives them one place, the whole line. No
    # text of kinds 1 to 7 has two definitions on one line, because the texts
    # of this rule have several lines.
    "CMD-011": [b"\\def\\foo{bar} \\def\\foo{bar}"],
    # The twelve that follow were found by the third review of the places.
    # For each, blanking one place does not make the count drop by one.
    # Three digits joined by two hyphens: one item is counted, because the
    # first match takes the digit that the second hyphen needs.
    "AR-002": [b"\xd9\xa5-\xd9\xa5-\xd9\xa5"],
    # Two fields that are not closed end at the same full stop: two items,
    # one place.
    "BIB-015": [b"title={note={a."],
    # An equation block between \[ and \]: the rule reads the text twice and
    # counts the one delimiter in both readings.
    "DELIM-010": [b"\\[\\begin{equation}\\big(\\end{equation}\\]"],
    # The rule's word list holds both "oeuvre" and "manoeuvre", so this one
    # word is counted twice.
    "FR-008": [b"manoeuvre"],
    # A small matrix inside a small matrix: two places, one inside the other.
    "MATH-032": [b"$[\\begin{smallmatrix} [\\begin{smallmatrix} a "
                 b"\\end{smallmatrix}] & b \\end{smallmatrix}]$"],
    # The same with \eqalign.
    "MATH-064": [b"$$\\eqalign{a &= \\eqalign{b &= c}}$$"],
    # Two starts and one end: both places stop at the same \end.
    "MATH-102": [b"\\begin{eqnarray}a\\begin{eqnarray}b\\end{eqnarray}"],
    # The first match takes the space that the second item needs.
    "PL-001": [b" nr r."],
    # The second item exists only while the line before it is blank.
    "SPC-008": [b"\n \n x\n"],
    # A list inside a list: one indented line is the one place of two lists.
    "SPC-026": [b"\\begin{itemize}\n\\item a\n\\begin{enumerate}\n\\item b\n"
                b"  \\item c\n\\end{enumerate}\n\\end{itemize}\n"],
    # Two old keys in one block: the block is counted once, and blanking one
    # key leaves the other.
    "TIKZ-010": [b"\\pgfplotsset{every axis,compat=1.5}\n"],
    # Three apostrophes: the count takes pairs that overlap, the places do not.
    "TYPO-004": [b"'''\n"],
    # Of another sort: TYPO-002 shows its places. It counts two pairs in three
    # hyphens and has one correction for them. Today nothing is printed for
    # this text, because TYPO-003 reports the three hyphens and the program
    # then drops the finding of TYPO-002 (the two rules are declared rivals in
    # specs/rules/rule_contracts.json). If that ever stops, the counting
    # program fails TYPO-002 on this text.
    "TYPO-002": [b"a---b"],
}
# The rules of SHOWN_FAULTS whose text is run with the pilot rules, as their
# texts of the trigger file are.
FAULTS_WITH_PILOT = frozenset({"AR-002"})

# The first words of the origins of kinds 5 to 8. A text whose origin starts
# with none of them is of kinds 1 to 4.
NOT_BASE = (TWICE[:-1],) + KIND_6 + KIND_7 + (FAULT,)


def first_word(origin: str) -> str:
    return origin.split(":")[0]


def is_base(origin: str) -> bool:
    """True for a text of kinds 1 to 4."""
    return first_word(origin) not in NOT_BASE


def surrounded(base: list[tuple[str, str, str, bytes]],
               words: tuple[str, ...]) -> list[tuple[str, str, str, bytes]]:
    """For each text of `base`, in order, its texts of the kinds `words`."""
    out = []
    for r, k, o, t in base:
        for word, make, rules in SURROUNDINGS:
            if word not in words or (rules is not None and r not in rules):
                continue
            made = make(t)
            if made is not None:
                out.append((r, k, f"{word}:{o}", made))
    return out


def fault_lines(advisory: set[str], pilot_only: set[str]
                ) -> list[tuple[str, str, str, bytes]]:
    """The texts of kind 8, each with the run kind its rule asks for."""
    return [(rule, run_kind(rule, rule in FAULTS_WITH_PILOT, advisory,
                            pilot_only),
             f"{FAULT}:{k}", text)
            for rule in sorted(SHOWN_FAULTS)
            for k, text in enumerate(SHOWN_FAULTS[rule])]


# ── Reading OCaml source as text ─────────────────────────────────────────

_ESCAPES = {"\\": "\\", '"': '"', "'": "'", "n": "\n", "t": "\t", "b": "\b",
            "r": "\r", " ": " "}


def ocaml_tokens(text: str):
    """Yield the string literals and the names of an OCaml source, in order.

    Each item is (kind, value, line): kind is "str" (value is the bytes of
    the literal), "name" (a name, with its dots) or "sym" (any other
    character that is not a blank). Comments are skipped; a string inside a
    comment is read as one, as OCaml's lexer does. `text` holds one character
    per byte of the file.
    """
    i, n, line = 0, len(text), 1
    depth = 0
    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
            continue
        if text.startswith("(*", i) and not text.startswith("(*)", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith("*)", i):
            depth -= 1
            i += 2
            continue
        if c == '"':
            start_line = line
            out = bytearray()
            i += 1
            while i < n and text[i] != '"':
                ch = text[i]
                if ch == "\\":
                    nx = text[i + 1]
                    rest = text[i + 1:i + 12]
                    uni = re.match(r"u\{([0-9A-Fa-f]{1,6})\}", rest)
                    if nx in _ESCAPES:
                        out += _ESCAPES[nx].encode("latin-1")
                        i += 2
                    elif re.match(r"x[0-9A-Fa-f]{2}", rest):
                        out.append(int(rest[1:3], 16))
                        i += 4
                    elif re.match(r"o[0-3][0-7]{2}", rest):
                        out.append(int(rest[1:4], 8))
                        i += 5
                    elif re.match(r"[0-9]{3}", rest):
                        out.append(int(rest[0:3]))
                        i += 4
                    elif uni:
                        out += chr(int(uni.group(1), 16)).encode("utf-8")
                        i += 1 + len(uni.group(0))
                    elif nx == "\n":
                        # A backslash at the end of a line: the line break
                        # and the blanks that start the next line are skipped.
                        line += 1
                        i += 2
                        while i < n and text[i] in " \t":
                            i += 1
                    else:
                        out += ch.encode("latin-1")
                        i += 1
                else:
                    if ch == "\n":
                        line += 1
                    out += ch.encode("latin-1")
                    i += 1
            i += 1
            if depth == 0:
                yield ("str", bytes(out), start_line)
            continue
        if c == "{":
            m = re.match(r"\{([a-z_]*)\|", text[i:i + 40])
            if m:
                close = "|" + m.group(1) + "}"
                j = text.find(close, i + len(m.group(0)))
                if j < 0:
                    die("a quoted string does not end")
                body = text[i + len(m.group(0)):j]
                if depth == 0:
                    yield ("str", body.encode("latin-1"), line)
                line += body.count("\n")
                i = j + len(close)
                continue
        if c == "'":
            # A character literal, so that '"' starts no string.
            m = re.match(r"'(?:[^\\'\n]|\\[\\\"'ntbr ]|\\[0-9]{3}|\\x[0-9A-Fa-f]{2}"
                         r"|\\o[0-3][0-7]{2})'", text[i:i + 8])
            if m:
                if depth == 0:
                    yield ("sym", m.group(0), line)
                i += len(m.group(0))
                continue
        m = re.match(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*",
                     text[i:i + 200])
        if m:
            if depth == 0:
                yield ("name", m.group(0), line)
            i += len(m.group(0))
            continue
        if depth == 0 and not c.isspace():
            yield ("sym", c, line)
        i += 1
    if depth != 0:
        die("a comment does not end")


def strip_comments_keep_strings(text: str) -> str:
    """Return the source without its comments, each string literal written
    back between double quotes."""
    out = []
    for kind, value, _line in ocaml_tokens(text):
        if kind == "str":
            out.append('"' + value.decode("latin-1") + '"')
        else:
            out.append(value)
        out.append(" ")
    return "".join(out)


RULE_NAME = re.compile(r"[A-Z][A-Z0-9]*-[0-9]{3}")


def rules_by_builder(repo: Path) -> dict[str, set[str]]:
    """The rule names handed to each building function in the rule files.

    A call is read as: the name of the function, then, among the tokens that
    follow it, the first `~id:` with a string literal.
    """
    found: dict[str, set[str]] = {b: set() for b in
                                  CORRECTION_BUILDERS + (SUGGESTION_BUILDER,)}
    files = sorted((repo / SRC).glob("validators*.ml"))
    files = [f for f in files if f.name not in ("validators_cli.ml",
                                                "validators_common.ml")]
    if len(files) < 5:
        die(f"only {len(files)} rule file(s) found under {SRC}")
    for f in files:
        toks = list(ocaml_tokens(f.read_bytes().decode("latin-1")))
        for k, (kind, value, _line) in enumerate(toks):
            if kind != "name" or value not in found:
                continue
            for j in range(k + 1, min(k + 60, len(toks) - 3)):
                if (toks[j] == ("sym", "~", toks[j][2])
                        and toks[j + 1][:2] == ("name", "id")
                        and toks[j + 2][:2] == ("sym", ":")
                        and toks[j + 3][0] == "str"):
                    name = toks[j + 3][1].decode("latin-1")
                    if RULE_NAME.fullmatch(name):
                        found[value].add(name)
                    break
                if toks[j][:2] == ("sym", ";"):
                    break
    return found


def advisory_rules(repo: Path) -> set[str]:
    rows = json.loads((repo / CONTRACTS).read_text())["rules"]
    return {r["rule_id"] for r in rows if r["execution_class"] == "D"}


def pilot_only_rules(repo: Path) -> set[str]:
    """The rules that run only when L0_VALIDATORS is `pilot`: named in the
    two pilot lists of validators_l0_typo.ml and not in its promoted list."""
    text = strip_comments_keep_strings(
        (repo / SRC / "validators_l0_typo.ml").read_bytes().decode("latin-1"))

    def names(list_name: str) -> set[str]:
        m = re.search(r"let " + list_name + r"\s*(?::[^=]*)?=\s*\[(.*?)\]",
                      text, re.S)
        if not m:
            die(f"the list {list_name} was not found in validators_l0_typo.ml")
        return set(re.findall(r"\br_([a-z0-9]+_\d+)", m.group(1)))

    only = (names("rules_pilot") | names("rules_vpd_gen")) - names(
        "rules_typo_promoted")
    return {n.split("_")[0].upper() + "-" + n.split("_")[1] for n in only}


def run_kind(rule: str, pilot_flag: bool, advisory: set[str],
             pilot_only: set[str]) -> str:
    adv = rule in advisory
    pil = pilot_flag or rule in pilot_only
    return {(False, False): "plain", (False, True): "pilot",
            (True, False): "advisory", (True, True): "advisory+pilot"}[
                (adv, pil)]


# ── The three sources of texts ───────────────────────────────────────────

def trigger_lines(repo: Path, advisory: set[str],
                  pilot_only: set[str]) -> list[tuple[str, str, str, bytes]]:
    data = json.loads((repo / TRIGGERS).read_text())
    out = []
    for rule in sorted(data):
        for k, v in enumerate(data[rule]["variants"]):
            out.append((rule, run_kind(rule, bool(v["pilot"]), advisory,
                                       pilot_only),
                        f"triggers:{v['kind']}:{k}", bytes.fromhex(v["hex"])))
    return out


def test_file_texts(repo: Path, wanted: set[str]
                    ) -> dict[str, list[tuple[str, bytes]]]:
    """For each wanted rule, the texts the test files hand to a helper just
    after the rule's name: `helper "RULE" "text"` or `helper "RULE" name`,
    where `name` was bound to one string literal by the nearest `let` above.
    """
    out: dict[str, list[tuple[str, bytes]]] = {r: [] for r in wanted}
    files = sorted((repo / SRC).glob("test_*.ml"))
    if len(files) < 20:
        die(f"only {len(files)} test file(s) found under {SRC}")
    for f in files:
        toks = list(ocaml_tokens(f.read_bytes().decode("latin-1")))
        bound: dict[str, tuple[bytes, int]] = {}
        for k, (kind, value, line) in enumerate(toks):
            # let NAME = "literal" in, or let NAME = "one" ^ "two" in: string
            # literals joined by ^ and nothing else on the right side.
            if (kind == "name" and value == "let" and k + 4 < len(toks)
                    and toks[k + 1][0] == "name"
                    and toks[k + 2][:2] == ("sym", "=")
                    and toks[k + 3][0] == "str"):
                parts, j = [toks[k + 3][1]], k + 4
                while (j + 1 < len(toks) and toks[j][:2] == ("sym", "^")
                       and toks[j + 1][0] == "str"):
                    parts.append(toks[j + 1][1])
                    j += 2
                if j < len(toks) and toks[j][:2] in (("name", "in"),
                                                     ("name", "let")):
                    bound[toks[k + 1][1]] = (b"".join(parts), toks[k + 3][2])
            if kind != "str" or k + 1 >= len(toks):
                continue
            rule = value.decode("latin-1")
            if rule not in wanted:
                continue
            nk, nv, nline = toks[k + 1]
            if nk == "str":
                text, at = nv, nline
            elif nk == "name" and nv in bound:
                text, at = bound[nv]
            else:
                continue
            if not text or RULE_NAME.fullmatch(text.decode("latin-1")):
                continue
            item = (f"{f.name}:{at}", text)
            if text not in [t for _o, t in out[rule]]:
                out[rule].append(item)
    return out


# ── Trying a text on the built command line ──────────────────────────────

def try_text(binary: Path, contracts: Path, scratch: Path, rule: str,
             kind: str, text: bytes) -> tuple[int, bool]:
    """Run the command line on the text. Returns (count, suggested): the
    count the rule reports in the run of this kind, 0 if it is not reported;
    whether a suggestion of the rule is listed."""
    folder = Path(tempfile.mkdtemp(dir=scratch))
    try:
        (folder / TEXT_NAME).write_bytes(text)
        env = dict(os.environ)
        env.pop("L0_VALIDATORS", None)
        env.pop("L0_APPLY_FIXES", None)
        env["LP_RULE_CONTRACTS_JSON"] = str(contracts)
        if "pilot" in kind:
            env["L0_VALIDATORS"] = "pilot"
        args = ["--advisory"] if "advisory" in kind else []
        run = subprocess.run([str(binary), *args, TEXT_NAME], cwd=folder,
                             env=env, capture_output=True, timeout=120)
        if run.returncode != 0:
            die(f"{rule}: the run ended with code {run.returncode}: "
                f"{run.stderr[-300:]!r}")
        count = 0
        for line in run.stdout.split(b"\n"):
            fields = line.split(b"\t")
            if fields[0] == rule.encode() and len(fields) >= 4:
                count = int(fields[2])
        lst = subprocess.run([str(binary), "--list-candidate-fixes",
                              TEXT_NAME], cwd=folder, env=env,
                             capture_output=True, timeout=120)
        if lst.returncode != 0:
            die(f"{rule}: the listing ended with code {lst.returncode}: "
                f"{lst.stderr[-300:]!r}")
        suggested = any(
            line.startswith(b"CANDIDATE\t" + rule.encode() + b"\t")
            for line in lst.stdout.split(b"\n"))
        return count, suggested
    finally:
        shutil.rmtree(folder)


def collect(repo: Path, binary: Path) -> list[tuple[str, str, str, bytes]]:
    builders = rules_by_builder(repo)
    suggestion_rules = builders[SUGGESTION_BUILDER]
    advisory = advisory_rules(repo)
    pilot_only = pilot_only_rules(repo)
    lines = trigger_lines(repo, advisory, pilot_only)

    from_tests = test_file_texts(repo, suggestion_rules)
    jobs = []
    for rule in sorted(suggestion_rules):
        kind = run_kind(rule, False, advisory, pilot_only)
        for origin, text in from_tests[rule]:
            jobs.append((rule, kind, origin, text))
        for k, text in enumerate(WRITTEN.get(rule, [])):
            jobs.append((rule, kind, f"written:{k}", text))

    contracts = (repo / CONTRACTS).resolve()
    scratch = Path(tempfile.mkdtemp(prefix="places_inputs_"))
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(
                lambda j: try_text(binary, contracts, scratch, j[0], j[1],
                                   j[3]), jobs))

        kept: dict[str, list[tuple[str, bytes, int]]] = {}
        tried = rejected = 0
        for (rule, kind, origin, text), (count, suggested) in zip(jobs,
                                                                  results):
            tried += 1
            if not (count > 0 and suggested):
                rejected += 1
                if origin.startswith("written:"):
                    die(f"{rule} {origin}: the written text does not make "
                        f"the rule report a suggestion (count={count}, "
                        f"suggested={suggested})")
                continue
            have = kept.setdefault(rule, [])
            if (not origin.startswith("written:")
                    and len(have) >= MAX_PER_RULE):
                continue
            if any(t == text for _o, t, _c in have):
                continue
            have.append((origin, text, count))
            lines.append((rule, kind, origin, text))
        print(f"texts tried for the suggestion rules: {tried}; not kept "
              f"because the rule did not report a suggestion: {rejected}")

        # A rule that reports one item on each of its texts: try one of its
        # texts written twice.
        single = sorted(r for r, have in kept.items()
                        if max(c for _o, _t, c in have) == 1)
        doubled = 0
        for rule in single:
            kind = run_kind(rule, False, advisory, pilot_only)
            done = False
            for origin, text, _count in kept[rule]:
                for sep in DOUBLING_SEPARATORS:
                    twice = text + sep + text
                    count, suggested = try_text(binary, contracts, scratch,
                                                rule, kind, twice)
                    if count >= 2 and suggested:
                        lines.append((rule, kind, f"doubled:{origin}", twice))
                        doubled += 1
                        done = True
                        break
                if done:
                    break
        print(f"suggestion rules that report one item on each text: "
              f"{len(single)}; of these, given a doubled text on which they "
              f"report two or more: {doubled}")
    finally:
        shutil.rmtree(scratch)
    # The texts of kinds 1 to 4. The other kinds are made from them.
    return lines


# ── The file ──────────────────────────────────────────────────────────────

HEADER = """\
# Frozen input texts for the places of findings. Hand-made texts only.
# One text per line, four fields with a tab between them:
#   rule name, run kind, origin, text in hex.
# Run kind: plain, pilot (L0_VALIDATORS=pilot), advisory (--advisory),
# advisory+pilot. Made by scripts/tools/collect_places_inputs.py, whose head
# says more on each origin. Do not make this file again without a reason:
# tests read it as it is.
#
# The origin says where a text comes from. Its first word, up to the colon:
#   triggers       a text of specs/v27/producer_triggers.json
#   test_....ml    a text of that test file of latex-parse/src; the line
#                  number follows
#   written        a text written for this file
#   doubled        one of the texts above written twice, for a rule that
#                  reports one item on each of its texts
# A text with one of these four origins is called a first text below. After
# each of the next words comes the origin of the first text it is made from.
#   twice          the first text, an empty line, the first text again
# The next seven are two copies of the first text with something between
# them. They show rules that count their items with one reader of the text
# and place them with another, and rules that give one place to two items
# of one line.
#   cdollar        a comment that holds a dollar sign
#   venv           a verbatim block that holds a dollar sign
#   cparen         a comment that holds a backslash and an opening parenthesis
#   cbegin         a comment that holds the start of an equation block
#   vpercent       a percent sign in a short verbatim piece, on the same line
#   citem          a comment that holds the first text itself
#   sameline       one space: the two copies stand on one line
# The next six exist for four rules only, on their own first texts. Each of
# the four holds on all the texts above and fails on these.
#   inlisting      VERB-002, VERB-003, VERB-004: the first text inside a
#                  listing block, then the first text
#   inverbatim     the same three rules: the first text inside a verbatim
#                  block, then the first text
#   inverb         TYPO-039: the first text inside a short verbatim piece,
#                  then the first text
#   inlstinline    TYPO-039: the first text inside a short listing piece,
#                  then the first text
#   lstdollar      TYPO-039: two copies with a dollar sign in a short listing
#                  piece between them
#   iffalsedollar  TYPO-039: two copies with a line between them that holds a
#                  dollar sign in a skipped part
# The last word stands alone, with a number after it.
#   fault          a text written for this file that shows a fault a review
#                  found in the places of its rule. The text of TYPO-002
#                  shows nothing today: it fails that rule on the day
#                  TYPO-003 stops hiding its finding on three hyphens
"""


def whole_file(base: list[tuple[str, str, str, bytes]], advisory: set[str],
               pilot_only: set[str]) -> list[tuple[str, str, str, bytes]]:
    """Every line of the file, in its order, from the texts of kinds 1 to 4."""
    first = sorted(with_twice(base),
                   key=lambda l: (l[0], first_word(l[2]) != "triggers"))
    base = [l for l in first if is_base(l[2])]
    return (first + surrounded(base, KIND_6) + surrounded(base, KIND_7)
            + fault_lines(advisory, pilot_only))


def write_file(repo: Path, base: list[tuple[str, str, str, bytes]]) -> None:
    lines = whole_file(base, advisory_rules(repo), pilot_only_rules(repo))
    body = "".join(f"{r}\t{k}\t{o}\t{t.hex()}\n" for r, k, o, t in lines)
    (repo / INPUTS).write_text(HEADER + body)


def read_file(repo: Path) -> list[tuple[str, str, str, bytes]]:
    p = repo / INPUTS
    if not p.is_file():
        die(f"{INPUTS} does not exist")
    out = []
    for n, line in enumerate(p.read_text().split("\n")[:-1], 1):
        if line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 4:
            die(f"{INPUTS}:{n}: {len(fields)} field(s), expected 4")
        rule, kind, origin, hexa = fields
        if not RULE_NAME.fullmatch(rule):
            die(f"{INPUTS}:{n}: {rule!r} is not a rule name")
        if kind not in RUN_KINDS:
            die(f"{INPUTS}:{n}: unknown run kind {kind!r}")
        if not origin or " " in origin:
            die(f"{INPUTS}:{n}: bad origin {origin!r}")
        if not re.fullmatch(r"(?:[0-9a-f]{2})+", hexa):
            die(f"{INPUTS}:{n}: the text is empty or not in hex")
        out.append((rule, kind, origin, bytes.fromhex(hexa)))
    return out


def check_and_print(repo: Path, lines: list[tuple[str, str, str, bytes]]
                    ) -> None:
    builders = rules_by_builder(repo)
    corrections = set().union(*(builders[b] for b in CORRECTION_BUILDERS))
    suggestions = builders[SUGGESTION_BUILDER]
    advisory = advisory_rules(repo)
    pilot_only = pilot_only_rules(repo)
    problems: list[str] = []

    if corrections & suggestions:
        problems.append("a rule offers both corrections and suggestions: "
                        + " ".join(sorted(corrections & suggestions)))

    # Every text of the trigger file is there, with the run kind its rule and
    # its pilot flag give.
    have = {(r, o): (k, t) for r, k, o, t in lines}
    if len(have) != len(lines):
        problems.append("two lines have the same rule and origin")
    triggers = trigger_lines(repo, advisory, pilot_only)
    missing = [(r, o) for r, k, o, t in triggers if have.get((r, o)) != (k, t)]
    if missing:
        problems.append(f"{len(missing)} text(s) of {TRIGGERS} are missing or "
                        f"differ, the first: {missing[0]}")

    # Every text is there once more, written twice, under the same rule and
    # run kind; and a text written twice has the text it was made from.
    singles = [l for l in lines if is_base(l[2])]
    without = [(r, o) for r, k, o, t in singles
               if have.get((r, TWICE + o)) != (k, twice_of(t))]
    if without:
        problems.append(f"{len(without)} text(s) are not there a second time, "
                        f"written twice, the first: {without[0]}")
    single_keys = {(r, o) for r, _k, o, _t in singles}
    orphans = [(r, o) for r, _k, o, _t in lines
               if o.startswith(TWICE) and (r, o[len(TWICE):]) not in single_keys]
    if orphans:
        problems.append(f"{len(orphans)} text(s) written twice have no text "
                        f"they were made from, the first: {orphans[0]}")

    # The whole file is what the texts of kinds 1 to 4 give: every text made
    # from another one is there with the right bytes, none is there without
    # the text it was made from, the texts of kind 8 are those of
    # SHOWN_FAULTS, and the lines stand in the order of the file.
    wanted = whole_file(singles, advisory, pilot_only)
    wanted_by_key = {(r, o): (k, t) for r, k, o, t in wanted}
    absent = [(r, o) for r, _k, o, _t in wanted if (r, o) not in have]
    if absent:
        problems.append(f"{len(absent)} text(s) made from another text or "
                        f"written to show a fault are missing, the first: "
                        f"{absent[0]}")
    changed = [(r, o) for (r, o), v in have.items()
               if (r, o) in wanted_by_key and wanted_by_key[(r, o)] != v]
    if changed:
        problems.append(f"{len(changed)} text(s) do not have the bytes or the "
                        f"run kind they should have, the first: {changed[0]}")
    extra = [(r, o) for (r, o) in have if (r, o) not in wanted_by_key]
    if extra:
        problems.append(f"{len(extra)} text(s) have an origin that nothing "
                        f"explains, the first: {extra[0]}")
    if not (absent or changed or extra) and lines != wanted:
        problems.append("the lines are not in the order of the file")

    # The run kind of every line is the one its rule asks for.
    for r, k, o, _t in lines:
        if ("advisory" in k) != (r in advisory):
            problems.append(f"{r} {o}: run kind {k}, but the rule is "
                            f"{'' if r in advisory else 'not '}advisory")
        if r in pilot_only and "pilot" not in k:
            problems.append(f"{r} {o}: run kind {k}, but the rule runs only "
                            f"with the pilot switch")

    zero = {"triggers": 0, "tests": 0, "written": 0, "doubled": 0,
            "twice": 0, "kind6": 0, "kind7": 0, "fault": 0}
    per_rule: dict[str, dict[str, int]] = {}
    for r, _k, o, _t in lines:
        src = first_word(o)
        src = ("kind6" if src in KIND_6 else "kind7" if src in KIND_7 else
               src if src in ("triggers", "written", "doubled", "twice",
                              FAULT) else "tests")
        per_rule.setdefault(r, dict(zero))[src] += 1

    print("rule\toffers\trun kind\ttexts\tfrom the trigger file\t"
          "from the tests\twritten for this file\tdoubled\t"
          "written twice\tin one of the seven surroundings\t"
          "in a surrounding for its rule\twritten to show a fault")
    for r in sorted(set(per_rule) | corrections | suggestions):
        c = per_rule.get(r, zero)
        offers = ("correction" if r in corrections else
                  "suggestion" if r in suggestions else "neither")
        kinds = sorted({k for rr, k, _o, _t in lines if rr == r})
        print(f"{r}\t{offers}\t{','.join(kinds) or '-'}\t{sum(c.values())}\t"
              f"{c['triggers']}\t{c['tests']}\t{c['written']}\t{c['doubled']}"
              f"\t{c['twice']}\t{c['kind6']}\t{c['kind7']}\t{c['fault']}")
        if offers != "neither" and sum(c.values()) == 0:
            problems.append(f"{r} offers a {offers} and has no text")

    n_trig = sum(1 for l in lines if l[2].startswith("triggers:"))
    print(f"\nrules that offer a correction: {len(corrections)}")
    print(f"rules that offer a suggestion: {len(suggestions)}")
    print(f"rules that offer one or the other: "
          f"{len(corrections | suggestions)}")
    print(f"of these, with no text: "
          f"{sum(1 for r in corrections | suggestions if r not in per_rule)}")
    print(f"rules with one text or more: {len(per_rule)}")
    print(f"texts: {len(lines)} ({n_trig} from the trigger file, which holds "
          f"{len(triggers)}; {len(singles) - n_trig} for the suggestion rules; "
          f"{len(lines) - len(singles)} made from one of these or written to "
          f"show a fault)")
    for src, label in (("tests", "from the tests"),
                       ("written", "written for this file"),
                       ("doubled", "doubled"),
                       ("twice", "that are another text written twice"),
                       ("kind6", "that are another text in one of the seven "
                                 "surroundings"),
                       ("kind7", "that are another text in a surrounding for "
                                 "its rule"),
                       ("fault", "written to show a fault")):
        print(f"texts {label}: {sum(c[src] for c in per_rule.values())}")
    for word in KIND_6 + KIND_7:
        print(f"texts of origin {word}: "
              f"{sum(1 for l in lines if first_word(l[2]) == word)}")
    for kind in RUN_KINDS:
        print(f"texts of run kind {kind}: "
              f"{sum(1 for l in lines if l[1] == kind)}")
    print(f"fewest texts for one rule: "
          f"{min(sum(c.values()) for c in per_rule.values()) if per_rule else 0}")

    # A check that read nothing must not pass.
    if len(corrections) < 100 or len(suggestions) < 100:
        problems.append(f"too few rules found in the rule files "
                        f"({len(corrections)} with corrections, "
                        f"{len(suggestions)} with suggestions): the search "
                        f"for the building functions is broken")
    if len(triggers) < 1000:
        problems.append(f"only {len(triggers)} texts in {TRIGGERS}")
    if problems:
        for p in problems[:40]:
            print(f"PROBLEM: {p}", file=sys.stderr)
        die(f"{len(problems)} problem(s)")
    print("OK: every rule that offers a correction or a suggestion has a text")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--repo", default=".")
    ap.add_argument("--bin", help="the built validators_cli.exe")
    ap.add_argument("--write", action="store_true",
                    help="make the file again (needs --bin)")
    args = ap.parse_args()
    repo = Path(args.repo).resolve()
    if args.write:
        if not args.bin:
            die("--write needs --bin")
        binary = Path(args.bin).resolve()
        if not binary.is_file():
            die(f"{binary} does not exist")
        write_file(repo, collect(repo, binary))
    lines = read_file(repo)
    check_and_print(repo, lines)
    return 0


if __name__ == "__main__":
    sys.exit(main())
