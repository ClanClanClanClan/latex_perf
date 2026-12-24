"""For every document that fails, compares the WHOLE first error as TeX prints it (message, every
quoted context line, the l.N line and the rest of the source line) between the plain run and each
forced layout. The Coq's ErrInfo holds exactly these: er_msg, er_context, er_line."""
import csv, pathlib, sys
root = pathlib.Path(__file__).resolve().parent
rd = lambda p: {r["id"]: r for r in csv.DictReader(open(p), delimiter="\t")}
ans = {r["id"]: r["answer"] for r in csv.DictReader(open(root / "answers-agreed.tsv"), delimiter="\t")}
def block(d, n):
    p = d / f"run{n}.log"
    if not p.is_file(): return None
    ls = p.read_text(errors="replace").split("\n")
    for i, l in enumerate(ls):
        if l.startswith("!"):
            out = []
            for m in ls[i:i + 30]:
                if m.startswith("Here is how much") or m.startswith("!  ==>") and out: break
                out.append(m.rstrip())
            while out and not out[-1]: out.pop()
            return "\n".join(out)
    return ""
base = rd(root / "results/battery/results.tsv"); moved = {}
fails = [i for i in base if base[i]["verdict"] == "NOT READY" and base[i]["rc"] == "1"]
print("failing documents:", len(fails), "of which decided:", sum(ans[i] != "OUTSIDE" for i in fails))
for k in sys.argv[1:]:
    t = rd(root / "sweep" / ("out-" + k) / "results.tsv"); n = 0
    for i in fails:
        b = block(root / "results/battery/runs" / i, base[i]["runs"]); r = block(root / "sweep" / ("out-" + k) / "runs" / i, t[i]["runs"])
        assert b, i
        n += 1
        if b != r: moved.setdefault(i, []).append((k, b, r))
    print(k, "compared", n)
for i, m in sorted(moved.items(), key=lambda x: (ans[x[0]] == "OUTSIDE", x[0])):
    print("\n==", ans[i], i, "moved under", [k for k, _, _ in m])
    if ans[i] != "OUTSIDE":
        print("--- plain:"); print(m[0][1]); print("--- forced", m[0][0] + ":"); print(m[0][2])
