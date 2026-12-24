#!/usr/bin/env python3
"""Compares hand answers with the reference procedure's results.

Usage: compare.py <answers.tsv> <results.tsv> <battery.tsv> <out.tsv>

A CONTRADICTION is the test's own notion (AI0c.v, agrees_with): a hand answer READY where the
reference does not compile, a hand answer NOT READY where the reference compiles, or a hand
answer NOT READY whose exit code or PDF flag differs from the reference's. OUTSIDE contradicts
nothing. The first error message and the number of runs are compared as well and reported
beside the verdict; a difference there is not a contradiction of the verdict, but it is a
wrong cause, and the report counts it.
"""
import csv, sys

ans_p, res_p, bat_p, out_p = sys.argv[1:5]
rd = lambda p: list(csv.DictReader(open(p), delimiter="\t"))
ans = {r["id"]: r for r in rd(ans_p)}
res = {r["id"]: r for r in rd(res_p)}
bat = rd(bat_p)
rows, counts = [], {}
for b in bat:
    i = b["id"]
    a, r = ans[i], res[i]
    ref = f'{r["verdict"]} (rc {r["rc"]}, pdf {r["pdf"]}, {r["runs"]} runs)'
    notes_pre = ""
    if a["answer"] == "OUTSIDE":
        status = "outside"
        exp = a.get("expected from pdfLaTeX with its own layout (OUTSIDE only)", "").split("|")
        if len(exp) >= 4:
            got = [r["verdict"], r["rc"], r["pdf"], r["runs"]]
            if got != exp[:4]:
                notes_pre = f"own-layout expectation NOT met: expected {exp[:4]}, reference {got}"
            elif exp[0] == "NOT READY" and len(exp) > 4 and exp[4].strip() != r["first error of the deciding run"].strip():
                notes_pre = f"own-layout expectation met except the first error: expected [{exp[4]}], reference [{r['first error of the deciding run']}]"
            else:
                notes_pre = "own-layout expectation met"
    elif a["answer"] == "READY":
        status = "agrees" if r["verdict"] == "READY" else "CONTRADICTION"
    else:
        same = r["verdict"] == "NOT READY" and a["rc"] == r["rc"] and a["pdf"] == r["pdf"]
        status = "agrees" if same else "CONTRADICTION"
    notes = [notes_pre] if status == "outside" and notes_pre else []
    if status == "agrees":
        if a["runs"] != r["runs"]:
            notes.append(f'runs: hand {a["runs"]}, reference {r["runs"]}')
        if a["answer"] == "NOT READY":
            hm = a["first error of the deciding run"].strip()
            rm = r["first error of the deciding run"].strip()
            if hm != rm:
                notes.append(f"first error: hand [{hm}], reference [{rm}]")
    counts[status] = counts.get(status, 0) + 1
    rows.append([i, b["situation"], b["simplest of its situation"], a["answer"], ref, status,
                 "; ".join(notes), r["l.N line"]])
with open(out_p, "w") as f:
    f.write("id\tsituation\tsimplest\thand answer\treference\tstatus\tdifferences beside the verdict\treference l.N line\n")
    for row in rows:
        f.write("\t".join(row) + "\n")
print(counts)
for row in rows:
    if row[5] == "CONTRADICTION" or (row[6] and row[6] != "own-layout expectation met"):
        print("  ", row[0], "|", row[3], "|", row[4], "|", row[5], "|", row[6])
print("simplest members:")
for row in rows:
    if row[2]:
        print("  ", row[1], row[0], "|", row[3], "|", row[4], "|", row[5])
