#!/usr/bin/env python3
"""Kill-tests of verify_h2.py's pure mode (C-167). Each test copies docs/v27/spike to a temporary
directory, plants one error, and runs the copy's verify_h2.py, which must FAIL; the unplanted copy
must PASS. The first seventeen are the independent review's plants (2026-11-04,
~/.cache/lp-review-C/tools/plant.py); seven of them passed the verifier as it was.

usage: python3 docs/v27/spike/h2/verify_h2_kill.py     prints one line per test, `kill-tests: N/N`"""
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SRC = Path(__file__).resolve().parent.parent      # docs/v27/spike


def sub(p, old, new):
    b = isinstance(old, bytes)
    s = p.read_bytes() if b else p.read_text()
    assert s.count(old) >= 1, (p.name, old[:60])
    (p.write_bytes if b else p.write_text)(s.replace(old, new, 1))


def tsvset(p, name, col, val):
    lines = p.read_text().splitlines()
    hdr = lines[0].split("\t")
    i = hdr.index(col) if isinstance(col, str) else col
    out, hit = [lines[0]], 0
    for l in lines[1:]:
        f = l.split("\t")
        if f[0] == name:
            f[i], hit = val, hit + 1
        out.append("\t".join(f))
    assert hit == 1, (name, col)
    p.write_text("\n".join(out) + "\n")


def droprow(p, prefix):
    s = p.read_text()
    assert any(l.startswith(prefix) for l in s.splitlines(True)), prefix
    p.write_text("".join(l for l in s.splitlines(True) if not l.startswith(prefix)))


def first_line(p, pred):
    return next(l for l in p.read_text().splitlines() if pred(l))


def plants(S):
    BR, H2R = S / "H-boundary-report.md", S / "H2-report.md"
    T = {a: S / f"h2/diff/results-{a}.tsv" for a in ("arm64", "amd64")}
    kprow = lambda n: first_line(BR, lambda l: l.startswith(f"| `{n}` |"))
    tot = first_line(BR, lambda l: l.startswith("- **Differential** (generated"))
    n_in, a_ident = re.search(r"arm64: (\d+) inputs, (\d+) identical", tot).groups()
    return {
        # the review's plants
        "report class wrong": lambda: sub(BR, kprow("kp-input"), kprow("kp-input").replace("| IDENTICAL |", "| STUCK |", 1)),
        "report row missing": lambda: droprow(BR, "| `kp-rel` |"),
        "report row duplicated": lambda: sub(BR, kprow("kp-rel") + "\n", kprow("kp-rel") + "\n" + kprow("kp-rel") + "\n"),
        "tsv class wrong (boundary)": lambda: tsvset(T["amd64"], "kp-input", "class", "STUCK"),
        "report total wrong": lambda: sub(BR, f"arm64: {n_in} inputs, {a_ident} identical", f"arm64: {n_in} inputs, {int(a_ident) + 1} identical"),
        "model aux not prefix": lambda: sub(S / "hb/article/model.doc.aux", b"\\relax", b"\\relaX"),
        "report size wrong": lambda: sub(BR, "(749, 2,764", "(750, 2,764"),
        "tsv ps wrong (non-boundary)": lambda: tsvset(T["arm64"], "t0", "ps_exe_sha256_16", "cae7a953b5a3822f"),
        "tsv swap non-boundary (totals kept)": lambda: (tsvset(T["arm64"], "chr3", "class", "STUCK"),
                                                        tsvset(T["arm64"], "box2", "class", "IDENTICAL")),
        "report cm prose count wrong": lambda: sub(BR, "the `cm-*` inputs: 13 inputs; in each configuration 11 IDENTICAL, 2 STUCK",
                                                   "the `cm-*` inputs: 13 inputs; in each configuration 12 IDENTICAL, 1 STUCK"),
        "report STUCK->IDENTICAL list wrong": lambda: sub(BR, "`chr3`, `font1`,", "`chr2`, `font1`,"),
        "report reason wrong": lambda: sub(BR, kprow("kp-dollar"), "| `kp-dollar` | STUCK | STUCK | a time-out |"),
        "tsv row dropped (boundary, amd64)": lambda: droprow(T["amd64"], "kp-rel\t"),
        "report row mangled class": lambda: sub(BR, kprow("kp-rel"), kprow("kp-rel").replace("| IDENTICAL |", "| IDENTICAL (arm64) |", 1)),
        "tsv divergent row": lambda: tsvset(T["arm64"], "t0", "class", "DIVERGENT"),
        "kp table row also in prose": lambda: sub(BR, "## Checkpoint 2: TFM loading", "| `kp-rel` | STUCK | STUCK | note |\n\n## Checkpoint 2: TFM loading"),
        "driver.out not kpseinitprog": lambda: sub(S / "hb/article/model.driver.out", "unmodelled external: kpseinitprog", "unmodelled external: kpseinitproh"),
        # C-166..C-169
        "kp count wrong": lambda: sub(BR, "the `kp-*` inputs below (23 inputs;", "the `kp-*` inputs below (24 inputs;"),
        "tf count wrong": lambda: sub(BR, "the `tf-*` inputs below (5 inputs;", "the `tf-*` inputs below (6 inputs;"),
        "no-change claim false": lambda: tsvset(T["arm64"], "t0", "binary_stdout_sha256_16", "0000000000000000"),
        "STUCK prefix sentence wrong": lambda: sub(BR, " not a prefix.", " not a prefix, all checked."),
        "STUCK row not a prefix": lambda: tsvset(T["arm64"], "kp-dollar", "stuck_prefix", "NOT A PREFIX"),
        "binary ran with another stdin": lambda: tsvset(T["amd64"], "t0", "bin_stdin_sha256_16", "0123456789abcdef"),
        "binary ran with another environment": lambda: tsvset(T["arm64"], "env-sde-unset", "bin_env_sha256_16", "0123456789abcdef"),
        "binary ran with another working directory": lambda: tsvset(T["arm64"], "kp-casefold", "bin_cwd_sha256_16", "0123456789abcdef"),
        "binary is not the pinned engine": lambda: tsvset(T["amd64"], "t0", "bin_exe_sha256_16", "cee621bf5fc41d15"),
        "an input changed after the run": lambda: sub(S / "h2/diff/inputs/t0.tex", b"\\relax", b"\\relax "),
        "H2 totals wrong": lambda: sub(H2R, f"arm64: {n_in} inputs, {a_ident} identical", f"arm64: {n_in} inputs, {int(a_ident) - 1} identical"),
        "history row changed": lambda: tsvset(S / "h2/diff/history/results-arm64-B2.tsv", "chr3", "class", "IDENTICAL"),
        "IDENTICAL row with a model stdout unlike the binary's": lambda: tsvset(T["arm64"], "t0", "model_stdout_sha256_16", "0000000000000000"),
    }


def run(S):
    r = subprocess.run([sys.executable, str(S / "h2/verify_h2.py")], capture_output=True, text=True)
    fl = [l for l in r.stdout.splitlines() if l.startswith("FAIL")]
    return r.returncode, fl


def main():
    ok = n = 0
    with tempfile.TemporaryDirectory(prefix="vh2kill.") as tmp:
        S = Path(tmp) / "spike"
        shutil.copytree(SRC, S, ignore=shutil.ignore_patterns("__pycache__"))
        rc, fl = run(S)
        n += 1
        if rc == 0:
            ok += 1
            print("ok   the unplanted copy passes")
        else:
            print("BAD  the unplanted copy FAILS:", fl[:3])
        names = list(plants(S))
        for name in names:
            shutil.rmtree(S)
            shutil.copytree(SRC, S, ignore=shutil.ignore_patterns("__pycache__"))
            plants(S)[name]()
            rc, fl = run(S)
            n += 1
            good = rc != 0
            ok += good
            print(("ok   " if good else "BAD  ") + name + " | " + (fl[0][:150] if fl else "(no FAIL line)"))
    print(f"kill-tests: {ok}/{n}")
    sys.exit(0 if ok == n else 1)


if __name__ == "__main__":
    main()
