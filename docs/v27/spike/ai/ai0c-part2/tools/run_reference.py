#!/usr/bin/env python3
"""Runs every document of a battery through the project's reference procedure.

The procedure is _oracle.get_oracle().run_to_fixpoint of origin/main: the pinned TeX Live
image in a container, up to three runs to the first exit code 0, then one confirming run.
This script adds nothing to it. It wraps run_pass only to keep a copy of each run's .log
and .aux, and it records the result of run_to_fixpoint itself.

Usage: run_reference.py <tree holding scripts/tools/_oracle.py> <battery dir> <battery.tsv> <out dir>
"""
import csv, json, pathlib, shutil, sys

tree, bat, lst, out = (pathlib.Path(a).expanduser().resolve() for a in sys.argv[1:5])
sys.path.insert(0, str(tree / "scripts" / "tools"))
import _oracle  # noqa: E402

TIMEOUT = 300


def error_block(log):
    """The first error of a log: its '!' line and the context lines up to the 'l.N' line and
    the line after it. A diagnostic only, as _oracle.first_error_block says."""
    if not log.is_file():
        return []
    ll = log.read_text(errors="replace").split("\n")
    for i, line in enumerate(ll):
        if line.startswith("!"):
            blk = []
            for j in range(i, min(i + 40, len(ll))):
                blk.append(ll[j])
                if ll[j].startswith("l.") and ll[j][2:3].isdigit():
                    if j + 1 < len(ll):
                        blk.append(ll[j + 1])
                    break
            return blk
    return []


def main():
    o = _oracle.get_oracle()
    out.mkdir(parents=True, exist_ok=True)
    (out / "provenance.json").write_text(json.dumps(o.provenance(), indent=1, default=str))
    ids = [r["id"] for r in csv.DictReader(open(lst), delimiter="\t")]
    results = []
    for i in ids:
        top = i + ".tex"
        keep = out / "runs" / i
        shutil.rmtree(keep, ignore_errors=True)
        keep.mkdir(parents=True)
        runs = []
        real = o.run_pass

        def wrapped(w, t, env, timeout, *a, **k):
            r = real(w, t, env, timeout, *a, **k)
            n = len(runs) + 1
            for ext in (".log", ".aux"):
                f = pathlib.Path(w) / (i + ext)
                if f.is_file():
                    shutil.copyfile(f, keep / f"run{n}{ext}")
            runs.append(dict(run=n, rc=r.rc, pdf=r.pdf, timed_out=r.timed_out,
                             error=error_block(keep / f"run{n}.log")))
            return r

        with o.tempdir() as td:
            work = pathlib.Path(td) / "w"
            work.mkdir()
            shutil.copyfile(bat / top, work / top)
            o.run_pass = wrapped
            try:
                r = o.run_to_fixpoint(work, top, o.tex_env(td), TIMEOUT)
            finally:
                del o.run_pass
        verdict = "READY" if (r.rc == 0 and r.pdf) else ("TIMEOUT" if r.timed_out else "NOT READY")
        res = dict(id=i, verdict=verdict, rc=r.rc, pdf=r.pdf, runs=r.passes, per_run=runs)
        results.append(res)
        print(f"{i}\t{verdict}\trc {r.rc}\tpdf {r.pdf}\truns {r.passes}\t"
              + " | ".join(f"{x['rc']}:{(x['error'] or [''])[0][:50]}" for x in runs), flush=True)
    (out / "results.json").write_text(json.dumps(results, indent=1))
    with open(out / "results.tsv", "w") as f:
        f.write("id\tverdict\trc\tpdf\truns\trc of each run\tfirst error of the deciding run\tl.N line\n")
        for res in results:
            last = res["per_run"][-1]["error"] if res["per_run"] else []
            ln = next((x for x in last if x.startswith("l.")), "")
            f.write("\t".join([res["id"], res["verdict"], str(res["rc"]), "yes" if res["pdf"] else "no",
                               str(res["runs"]), ",".join(str(x["rc"]) for x in res["per_run"]),
                               (last[0][2:] if last else "(none)"), ln]) + "\n")


if __name__ == "__main__":
    main()
