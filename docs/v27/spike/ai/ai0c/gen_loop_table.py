#!/usr/bin/env python3
"""Generate LoopTable.v: the protocol loop's expected verdict on every pass sequence of
length 1 to 4, computed by RUNNING the oracle's own run_to_fixpoint (and its OracleRun)
on mocked passes (review 5, R5C-4, A5-2).

Each pass i (from 0) either has rc 0 or rc i+1, writes a PDF or not, and carries its own
error tag i. A pass the sequence does not have is Outside (the Coq toy returns
POutside WUndecided, and an EOut row expects KOutside WUndecided, so the reason a
confirming pass is Outside is checked too: review 6, A6-5), so a loop that runs one pass
too many, reports another pass's result, or drops an Outside pass's reason, disagrees with
some row.

    python3 -I -S gen_loop_table.py [OUT]  # from the committed excerpt; OUT defaults to
                                           # LoopTable.v
    python3 -I -S gen_loop_table.py --extract REV OUT SRC  # re-extract the excerpt from SRC,
                                               # the bytes of REV:scripts/tools/_oracle.py
                                               # (build.sh writes them from the blob it
                                               # re-hashed)

The excerpt, oracle_excerpt.py, holds the oracle's MAX_PASSES, PROTOCOL_CLOCK, OracleRun
(with its decorator) and run_to_fixpoint VERBATIM (ast.get_source_segment, the method
dedented), under a header that names the revision and the sha256 of the text below it.
Nothing is stubbed: PROTOCOL_CLOCK, the default of run_to_fixpoint's `clock`, is the
oracle's own (review 6, A6-6), and every mocked pass must receive it. Path and dataclass
are the standard library's, as the oracle imports them. Neither generating nor extracting runs
git (version 20: --extract read `git show REV:...` until version 19); build.sh re-extracts and
compares wherever git can see the revision, from the blob its perl walk re-hashed.

Version 21 (brief §0.1): its lookups are python3's module search (sys.path) and the files it opens by
name, oracle_excerpt.py (relative to the working directory, which build.sh's treerun makes the build
directory) and its arguments; it runs no program. It must run under python3 -I -S (-I: no script directory,
no working directory, no user site, no PYTHON* variable on sys.path; -S, version 21's fix part: no site, so
no .pth file runs), and every element of sys.path must be an absolute path, checked here before this script
imports any module itself; the modules python3's own startup imports before its first line (without site,
the standard library's) are the installation's, TRUSTED (build.sh prints python3 -I -S's sys.path and checks
it is the installation's: the design check's R21D-2; version 21's text said "before any other module is
imported", which startup's imports made false).

Version 22 (brief §0, rule 1; review 21, R21T-1, R21T-2): build.sh runs this file with the python3 it resolved,
stat-ed, hashed and printed before any program ran (its pin line), by that file's own path, whose prefix must be
the one python3's bytes hold (so the standard library python3's startup reads is the installation's, not a
hard link's or a copy's directory's); and the census (build.sh's lookup row L19) logged no program this file runs.

Version 23 (brief §0, rules 1 and 2; review 22, R22T-3, VCSDP-1): what this file prints (its last line, an excerpt's error)
reaches build.sh's log through build.sh's escape filter, which writes every control byte as \\xHH, so no byte of the
excerpt or of an argument reaches the log raw; and it runs with PATH one empty directory, /private/var/empty (it runs no
program, and none could be found by name: build.sh's sandbox census, L19).
Version 25 (brief section 0, rule 1; review 24, R24T-1): it prints with print() and write() of str values, and no value is
ever a format (its formats are literals: the decoding-site list's row Y1, ~/.cache/lp-ai0c/v25/build/decode/decode.txt);
build.sh's filter is now run by build.sh's own zsh, which renders every byte outside printable ASCII as \\xHH and checks
every line before it prints it.
Version 25, fix part (the design check of parts 1 and 2, B R25D-5 LOW): a refusal's text that shows a value as python's repr (the
!r conversion, and the text of a list, a tuple or a record) says so on its line, "(python's repr)": repr quotes a str and writes
\\xNN, \\n, \\t and \\\\ for the characters it escapes, so such a line is not the value's bytes (the decoding-site list's row Y3).
"""
import sys

if not sys.flags.isolated or not sys.flags.no_site or [p for p in sys.path if not p.startswith("/")]:
    sys.exit("gen_loop_table.py: run it as python3 -I -S gen_loop_table.py: sys.path must hold absolute paths alone, "
             f"not {sys.path!r} (python's repr)")

import ast
import dataclasses
import hashlib
import itertools
import pathlib
import textwrap

EXCERPT = "oracle_excerpt.py"
HDR = "# VERBATIM from {rev}:scripts/tools/_oracle.py by gen_loop_table.py --extract; do not edit.\n"


def extract(rev, path):
    with open(path, encoding="utf-8") as h:
        src = h.read()
    tree = ast.parse(src)

    def one(pred, what):
        hits = [n for n in ast.walk(tree) if pred(n)]
        if len(hits) != 1:
            sys.exit(f"expected exactly one {what}, found {len(hits)}")
        return hits[0]

    cls = one(lambda n: isinstance(n, ast.ClassDef) and n.name == "OracleRun", "class OracleRun")
    fn = one(lambda n: isinstance(n, ast.FunctionDef) and n.name == "run_to_fixpoint",
             "def run_to_fixpoint")
    def assign(name):
        return one(lambda n: isinstance(n, (ast.Assign, ast.AnnAssign, ast.AugAssign)) and any(
            isinstance(t, ast.Name) and t.id == name
            for t in (n.targets if isinstance(n, ast.Assign) else [n.target])), f"{name} =")

    mp, pc = assign("MAX_PASSES"), assign("PROTOCOL_CLOCK")
    for a in (mp, pc):
        if not isinstance(a, ast.Assign):
            sys.exit(f"{ast.get_source_segment(src, a)}: expected a plain assignment")
    decos = [ast.get_source_segment(src, d) for d in cls.decorator_list]
    body = (ast.get_source_segment(src, mp) + "\n" + ast.get_source_segment(src, pc) + "\n\n"
            + "\n".join("@" + d for d in decos) + "\n"
            + ast.get_source_segment(src, cls) + "\n\n"
            + textwrap.dedent(ast.get_source_segment(src, fn)) + "\n")
    return (HDR.format(rev=rev) + "# sha256 of the text below this line: "
            + hashlib.sha256(body.encode()).hexdigest() + "\n" + body)


if len(sys.argv) > 1 and sys.argv[1] == "--extract":
    if len(sys.argv) != 5:
        sys.exit("usage: gen_loop_table.py --extract REV OUT SRC")
    open(sys.argv[3], "w").write(extract(sys.argv[2], sys.argv[4]))
    sys.exit(0)

text = open(EXCERPT).read()
lines = text.split("\n", 2)
if not (lines[0].startswith("# VERBATIM from ") and lines[1].startswith("# sha256 of the text below this line: ")):
    sys.exit(f"{EXCERPT}: bad header")
REV = lines[0][len("# VERBATIM from "):].split(":", 1)[0]
digest = lines[1].rsplit(" ", 1)[1]
used = lines[2]
if hashlib.sha256(used.encode()).hexdigest() != digest:
    sys.exit(f"{EXCERPT}: the text does not match its header's sha256")

ns = {"dataclass": dataclasses.dataclass, "Path": pathlib.Path}
exec(compile("from __future__ import annotations\n" + used, EXCERPT, "exec"), ns)
OracleRun, run_to_fixpoint, max_passes = ns["OracleRun"], ns["run_to_fixpoint"], ns["MAX_PASSES"]
clock = ns["PROTOCOL_CLOCK"]
if not isinstance(clock, str):
    sys.exit(f"PROTOCOL_CLOCK is {clock!r} (python's repr), not a string")
fields = [f.name for f in dataclasses.fields(OracleRun)]
if fields != ["rc", "passes", "pdf", "timed_out"]:
    sys.exit(f"OracleRun's fields changed: {fields} (python's repr)")


class Outside(Exception):
    pass


class Mock:
    def __init__(self, seq):
        self.seq, self.i, self.last = seq, 0, None

    def run_pass(self, work, toplevel, env, timeout, halt=True, clock=None):
        if clock != ns["PROTOCOL_CLOCK"]:
            sys.exit(f"a pass ran with clock {clock!r}, not the protocol's {ns['PROTOCOL_CLOCK']!r} (python's repr)")
        i = self.i
        self.i += 1
        if i >= len(self.seq):
            raise Outside
        z, pdf = self.seq[i]
        self.last = i
        return OracleRun(0 if z else i + 1, 1, pdf, False)


OUTCOMES = [(True, True), (True, False), (False, True), (False, False)]
rows = []
for n in range(1, 5):
    for seq in itertools.product(OUTCOMES, repeat=n):
        m = Mock(list(seq))
        try:
            r = run_to_fixpoint(m, "work", "main", None, 300)
        except Outside:
            rows.append((seq, "EOut"))
            continue
        if r.timed_out or r.passes != m.last + 1:
            sys.exit(f"unexpected run {r} on {seq} (python's repr)")
        exp = "EReady" if r.compiles else f"ENot {r.rc} {str(r.pdf).lower()} {m.last}"
        rows.append((seq, exp))

if len(rows) != 340:
    sys.exit(f"{len(rows)} rows, expected 340")


def coq_seq(seq):
    return "[" + "; ".join(f"({str(z).lower()}, {str(p).lower()})" for z, p in seq) + "]"


counts = {}
for _, e in rows:
    k = e.split()[0]
    counts[k] = counts.get(k, 0) + 1

out = [
    f"(* GENERATED by gen_loop_table.py from oracle_excerpt.py, verbatim from",
    f"   {REV}:scripts/tools/_oracle.py; do not edit. It ran the oracle's own OracleRun and",
    f'   run_to_fixpoint (MAX_PASSES = {max_passes}, PROTOCOL_CLOCK = "{clock}"; excerpt sha256',
    f"   {digest}) on mocked passes.",
    "   A row is (pass outcomes, expected verdict): each outcome is (rc is 0, a PDF was",
    "   written); pass i (from 0) has rc 0 or i+1 and error tag i, and a pass past the",
    "   sequence is Outside with the reason WUndecided, which an EOut row expects, so the",
    "   reason is checked on the first pass and on the confirming one alike.",
    "   Rows: " + ", ".join(f"{v} {k}" for k, v in sorted(counts.items()))
    + f", {len(rows)} in all. *)",
    "From Coq Require Import ZArith List Bool.",
    "From AI0c Require Import AI0c.",
    "Import ListNotations.",
    "Local Open Scope Z_scope.",
    "",
    "Inductive Expect : Type := EReady | ENot (rc : Z) (pdf : bool) (tag : Z) | EOut.",
    "",
    "Definition toy_seq (outs : list (bool * bool)) (f : nat) : PassRes nat :=",
    "  match nth_error outs f with",
    "  | Some (z, p) =>",
    "      PEnded (if z then 0 else Z.of_nat f + 1) p (Some (mkErr [Z.of_nat f] [] None)) (S f)",
    "  | None => POutside WUndecided",
    "  end.",
    "",
    "Definition agrees (v : KVerdict) (e : Expect) : bool :=",
    "  match v, e with",
    "  | KReady, EReady => true",
    "  | KNotReady rc pdf (Some (mkErr [t] [] None)), ENot rc' pdf' t' =>",
    "      (rc =? rc') && Bool.eqb pdf pdf' && (t =? t')",
    "  | KOutside WUndecided, EOut => true",
    "  | _, _ => false",
    "  end.",
    "",
    "Definition loop_table : list (list (bool * bool) * Expect) := [",
]
for k, (seq, e) in enumerate(rows):
    out.append(f"  ({coq_seq(seq)}, {e}){';' if k + 1 < len(rows) else ''}")
out += [
    "].",
    "",
    "Definition table_failures : list (list (bool * bool) * Expect) :=",
    "  filter (fun r => negb (agrees (protocol_loop (toy_seq (fst r)) O) (snd r))) loop_table.",
    "",
    "Example table_size : List.length loop_table = 340%nat := eq_refl.",
    "Example loop_table_ok : table_failures = [] := eq_refl.",
    "",
]
open(sys.argv[1] if len(sys.argv) > 1 else "LoopTable.v", "w").write("\n".join(out))
print(f"LoopTable.v: {len(rows)} rows ({counts}); oracle source sha256 {digest}")
