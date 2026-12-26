#!/usr/bin/env python3
"""sample.py PREAMBLE OUT: write OUT/doc.tex, an article with this preamble that uses each of the
ten commands three times, and OUT/plan, which tells the recorder where each use starts and ends
(line and column of the source; column = characters before it on its line)."""
import pathlib, sys

COPIES = 3
BEGIN = 2000      # \begin{document} stands on this line, whatever the length of the preamble
INLINE = [("emph", r"\emph{x}"), ("textbf", r"\textbf{x}"), ("math", "$x+1$"), ("cite", r"\cite{k}"),
          ("ref", r"\ref{k}"), ("label", r"\label{k}"), ("footnote", r"\footnote{x}")]

def sample(preamble):
    lines, plan = preamble.rstrip("\n").split("\n"), []
    if len(lines) >= BEGIN: sys.exit(f"the preamble has {len(lines)} lines, more than {BEGIN - 1}")
    lines += ["%"] * (BEGIN - 1 - len(lines)) + [r"\begin{document}"]
    def here(): return len(lines), len(lines[-1]) + 1      # just after the end of the last line
    for n in range(1, COPIES + 1):
        for name, tex in INLINE:
            lines.append(f"A {tex} b")
            plan.append((f"{name}.{n}", len(lines), 2, len(lines), 3 + len(tex)))
        lines.append("")
        lines.append("E f.")
        start = here(); lines.append("")
        plan.append((f"par.{n}", *start, start[0] + 1, 0))
        start = (len(lines), 1); lines.append(r"\section{T}")
        plan.append((f"section.{n}", *start, len(lines) + 1, 0))
        lines += ["C d", r"\begin{itemize}\item y"]
        start = here(); lines.append(r"\item x")
        plan.append((f"item.{n}", *start, len(lines), 6))
        lines += [r"\end{itemize}", "G h.", ""]
    # a full entry: natbib wants author and year, hyperref's pagebackref a blank line after it
    lines += [r"\begin{thebibliography}{9}", r"\bibitem[R(2020)]{k} R.", "", r"\end{thebibliography}"]
    return "\n".join(lines + [r"\end{document}", ""]), "".join("%s %d %d %d %d\n" % p for p in plan)

if __name__ == "__main__":
    out = pathlib.Path(sys.argv[2]); out.mkdir(parents=True, exist_ok=True)
    # latin-1: every byte stays as it is, whatever the encoding of the paper
    tex, plan = sample(pathlib.Path(sys.argv[1]).read_text(encoding="latin-1"))
    (out / "doc.tex").write_text(tex, encoding="latin-1"); (out / "plan").write_text(plan)
