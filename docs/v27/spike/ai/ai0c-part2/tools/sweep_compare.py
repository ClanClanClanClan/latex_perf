"""Compares each forced layout with the plain run. A DECIDED answer (READY or NOT READY)
must keep its verdict, exit code, PDF flag, first error and error line under every layout."""
import csv, pathlib, sys
root = pathlib.Path(__file__).resolve().parent
rd = lambda p: {r["id"]: r for r in csv.DictReader(open(p), delimiter="\t")}
base = rd(root / "results/battery/results.tsv")
ans = {r["id"]: r["answer"] for r in csv.DictReader(open(root / "answers-agreed.tsv"), delimiter="\t")}
for k in sys.argv[1:]:
    p = root / "sweep" / ("out-" + k) / "results.tsv"
    if not p.exists(): print("==", k, "not finished"); continue
    t = rd(p); same = 0; print("==", k, len(t), "documents")
    for i, r in t.items():
        b = base[i]
        diffs = [c for c in ("verdict", "rc", "pdf", "first error of the deciding run", "l.N line") if (r[c] or "").strip() != (b[c] or "").strip()]
        if not diffs: same += 1; continue
        mark = "outside " if ans[i] == "OUTSIDE" else "DECIDED "
        print("  ", mark, i, "|", "; ".join(f"{c}: [{(b[c] or '')[:60]}] -> [{(r[c] or '')[:60]}]" for c in diffs))
    print("   unchanged:", same)
