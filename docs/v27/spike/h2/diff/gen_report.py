#!/usr/bin/env python3
"""The generated parts of H-boundary-report.md and H2-report.md (C-167): every count, class, name
list, reason and sentence about the differential that the reports state is written here, from
results-ARCH.tsv and history/results-ARCH-B2.tsv, between markers

    <!-- gen:ID -->
    ...
    <!-- /gen:ID -->

usage: gen_report.py --write    rewrite every block in both reports
       gen_report.py            exit 1 if any block differs from what this file generates
verify_h2.py pure mode runs the second form. Nothing here is typed by hand into a report."""
import re
import sys
from pathlib import Path

H = Path(__file__).resolve().parent
SPIKE = H.parent.parent
CONFIGS = ("arm64", "amd64")
# checkpoint 4's row: no number in it comes from the differential (its counts are hb/funcs2.json's)
ROW4 = ("| 4 | the PDF back end: scope only | measured: 137 C functions (61,720 bytes of machine code) first run "
        "after PDF output starts on the one-line article; deflate, MD5, the 5.6 MB map file, Type 1 subsetting; "
        "no libpng, no xpdf |")
REPORTS = {"H-boundary-report.md": SPIKE / "H-boundary-report.md", "H2-report.md": SPIKE / "H2-report.md"}


def rows(path):
    lines = path.read_text().splitlines()
    hdr = lines[0].split("\t")
    return {l.split("\t")[0]: dict(zip(hdr, l.split("\t"))) for l in lines[1:]}


def load():
    cur = {a: rows(H / f"results-{a}.tsv") for a in CONFIGS}
    old = {a: rows(H / "history" / f"results-{a}-B2.tsv") for a in CONFIGS}
    return cur, old


def totals(r):
    c = lambda k: sum(1 for x in r.values() if x["class"] == k)
    return (f"{len(r)} inputs, {c('IDENTICAL')} identical, {c('STUCK')} Stuck, {c('LIMIT')} without a result, "
            f"{c('DIVERGENT')} divergent")


def names(xs):
    xs = sorted(xs)
    return ", ".join(f"`{x}`" for x in xs) if xs else "none"


def reason(r):
    """the Stuck reason as the model states it: the text after the last `unmodelled external: `"""
    if r["class"] != "STUCK":
        return ""
    t = r["reason"]
    return t.rsplit("unmodelled external: ", 1)[-1] if "unmodelled external: " in t else t.rsplit(" > ", 1)[-1]


def table(cur, prefix):
    out = ["| input | arm64 | amd64 (qemu) | reason (the model's own) |", "|---|---|---|---|"]
    for n in sorted(x for x in cur["arm64"] if x.startswith(prefix)):
        ra, rb = cur["arm64"][n], cur["amd64"][n]
        rs = {reason(ra), reason(rb)} - {""}
        out.append(f"| `{n}` | {ra['class']} | {rb['class']} | {' / '.join(sorted(rs))} |")
    return "\n".join(out)


def counts(cur, prefix):
    per = []
    for a in CONFIGS:
        rs = [r for n, r in cur[a].items() if n.startswith(prefix)]
        c = {k: sum(1 for r in rs if r["class"] == k) for k in ("IDENTICAL", "STUCK", "LIMIT", "DIVERGENT")}
        per.append((len(rs), c))
    return per


def count_text(per):
    (n0, c0), (n1, c1) = per
    f = lambda c: ", ".join(f"{v} {k}" for k, v in c.items() if v) or "none"
    if c0 == c1:
        return f"{n0} inputs; in each configuration {f(c0)}"
    return f"{n0} inputs; arm64 {f(c0)}; amd64 {f(c1)}"


COLS_SAME = ("binary_rc", "model_result", "binary_stdout_sha256_16", "binary_files_sha256_16", "binary_clock_readings")


def transitions(cur, old):
    out = {}
    for a in CONFIGS:
        t, changed = {}, []
        for n, o in old[a].items():
            c = cur[a][n]
            if o["class"] != c["class"]:
                t.setdefault((o["class"], c["class"]), []).append(n)
            elif o["class"] == "IDENTICAL" and any(o[k] != c[k] for k in COLS_SAME):
                changed.append(n)
        out[a] = (t, changed)
    return out


def prefix_text(cur):
    parts = []
    for a in CONFIGS:
        st = [r for r in cur[a].values() if r["class"] == "STUCK"]
        plain = [r["input"] for r in st if r["stuck_prefix"] == "prefix"]
        vac = [r["input"] for r in st if r["stuck_prefix"].startswith("prefix (vacuous")]
        noted = [(r["input"], r["stuck_prefix"][len("prefix ("):-1]) for r in st
                 if r["stuck_prefix"].startswith("prefix (") and not r["stuck_prefix"].startswith("prefix (vacuous")]
        bad = [r["input"] for r in st if not r["stuck_prefix"].startswith("prefix")]
        parts.append(f"{a}: {len(st)} STUCK rows, {len(plain)} a plain byte prefix, {len(vac)} vacuous (the model "
                     f"wrote nothing before it was Stuck: {names(vac)}), {len(noted)} explained ("
                     + ("; ".join(f"`{n}`: {w}" for n, w in sorted(noted)) or "none") + f"), {len(bad)} not a prefix")
    return "; ".join(parts)


def blocks():
    cur, old = load()
    ps = {r["ps_exe_sha256_16"] for a in CONFIGS for r in cur[a].values()}
    exe = {a: sorted({r["bin_exe_sha256_16"] for r in cur[a].values()}) for a in CONFIGS}
    dates = sorted({r["bin_run_date"][:10] for a in CONFIGS for r in cur[a].values()})
    tr = transitions(cur, old)
    kp, tf, cm = counts(cur, "kp-"), counts(cur, "tf-"), counts(cur, "cm-")
    b = {}
    b["checkpoint-rows"] = "\n".join([
        "| # | what | result |", "|---|---|---|",
        f"| 1 | kpathsea file input: `\\input`, `\\openin`/`\\read`, a missing file, `\\openout` and its paranoia check | done: the `kp-*` inputs below ({count_text(kp)}), on the final build; one divergence found and fixed in H.2's `input_line` (C-160) |",
        f"| 2 | TFM loading: `\\font`, `\\showbox` of a typeset `\\hbox` | done: the `tf-*` inputs below ({count_text(tf)}), on the final build; no external beyond checkpoint 1's was needed |",
        f"| 3 | the general C-main command line; `pdflatex.fmt` and a one-line `\\documentclass{{article}}` run up to PDF output | done: C main modelled for the allow-listed argv (the `cm-*` inputs: {count_text(cm)}, final build); the one-line article: see checkpoint 3 |",
        ROW4,
        f"| 5 | what common packages need before the first page | done: 23 more C functions; the `bp-*` inputs below ({count_text(counts(cur, 'bp-'))}, final build) |",
    ])
    b["bp-table"] = table(cur, "bp-")
    b["kp-table"] = table(cur, "kp-")
    b["tf-table"] = table(cur, "tf-")
    b["cm-table"] = table(cur, "cm-")
    lines = []
    for a in CONFIGS:
        t, changed = tr[a]
        lines.append(f"{a}: " + ("; ".join(f"{len(v)} {x} -> {y} ({names(v)})" for (x, y), v in sorted(t.items()))
                                 or "no class changed")
                     + (f"; {len(changed)} IDENTICAL rows changed in a binary or result column ({names(changed)})"
                        if changed else "; no IDENTICAL row changed in any binary or result column"))
    limits = {a: [(n, r["reason"]) for n, r in cur[a].items() if r["class"] == "LIMIT"] for a in CONFIGS}
    b["fidelity-differential"] = (
        f"- **Differential** (generated from `h2/diff/results-*.tsv` by `h2/diff/gen_report.py`): every row "
        f"run by `ps.exe` {names(ps)}; the binary side re-run for every row on {', '.join(dates)} with a "
        f"container-local working directory (C-161, C-166), engine sha256 prefix {names(exe['arm64'])} (arm64) and "
        f"{names(exe['amd64'])} (amd64), each row's stdin, environment, command line and working directory recorded "
        f"by sha256 and checked against today's `prepare` by `verify_h2.py`. Totals: "
        + "; ".join(f"{a}: {totals(cur[a])}" for a in CONFIGS) + ".\n"
        f"  Against the B2 build's {len(old['arm64'])} rows (`h2/diff/history/results-*-B2.tsv`): "
        + "; ".join(lines) + ".\n"
        f"  Without a result: " + "; ".join(f"{a} {names(n for n, _ in limits[a])}" for a in CONFIGS) + ".\n"
        f"  Before each Stuck point, the model's output against the binary's (`diff.py compare`, column "
        f"`stuck_prefix`): {prefix_text(cur)}.")
    b["h2-totals"] = "  " + "; ".join(f"{a}: {totals(cur[a])}" for a in CONFIGS) + \
        " (generated; the details in `H-boundary-report.md`, Fidelity)."
    where = {"checkpoint-rows": "H-boundary-report.md", "kp-table": "H-boundary-report.md",
             "tf-table": "H-boundary-report.md", "cm-table": "H-boundary-report.md",
             "bp-table": "H-boundary-report.md",
             "fidelity-differential": "H-boundary-report.md", "h2-totals": "H2-report.md"}
    return b, where


def apply(write):
    b, where = blocks()
    bad = []
    for rep, path in REPORTS.items():
        s = path.read_text()
        for k, text in b.items():
            if where[k] != rep:
                continue
            pat = re.compile(r"<!-- gen:" + re.escape(k) + r" -->\n(.*?)<!-- /gen:" + re.escape(k) + r" -->", re.S)
            ms = list(pat.finditer(s))
            if len(ms) != 1:
                bad.append(f"{rep}: {len(ms)} blocks gen:{k} (one expected)")
                continue
            # a blank line on each side, so that a table or list in the block renders
            if ms[0].group(1) != "\n" + text + "\n\n":
                if write:
                    s = s[:ms[0].start(1)] + "\n" + text + "\n\n" + s[ms[0].end(1):]
                else:
                    bad.append(f"{rep}: block gen:{k} is not what gen_report.py generates")
        if write:
            path.write_text(s)
    return bad, len(b)


if __name__ == "__main__":
    bad, n = apply("--write" in sys.argv)
    for x in bad:
        print("FAIL", x)
    print(f"gen_report: {n} blocks, {len(bad)} differing")
    sys.exit(1 if bad else 0)
