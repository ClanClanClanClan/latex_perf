#!/usr/bin/env python3
"""Writes the 56 test documents under the seven forced layouts of REPORT.md.
Usage: forced_layouts.py <folder that holds battery/ and battery.tsv> <output folder>
Every change is made on an existing line, so the line numbers in error messages do not move."""
import csv, pathlib, sys
src, out = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
def height(d):   # LaTeX's two records of the column height, and TeX's own page height
    return ("\\csname @colht\\endcsname=%s\\relax\\csname @colroom\\endcsname=%s\\relax\\vsize=%s\\relax" % (d, d, d))
LAYOUTS = {   # name: (text before \\documentclass, text after \\begin{document})
    "h5": ("", height("5pt")), "h15": ("", height("15pt")), "h100": ("", height("100pt")),
    "w1": ("", "\\hsize=1pt\\relax"), "h15w1": ("", height("15pt") + "\\hsize=1pt\\relax"),
    "pre": ("\\vsize=5pt\\relax", ""), "preh5": ("\\vsize=5pt\\relax", height("5pt"))}
dc, bd = "\\documentclass", "\\begin{document}"
for name, (before, after) in LAYOUTS.items():
    (out / name).mkdir(parents=True, exist_ok=True)
    for row in csv.DictReader(open(src / "battery.tsv"), delimiter="\t"):
        text = (src / "battery" / (row["id"] + ".tex")).read_text()
        assert text.count(dc) == 1 and text.count(bd) == 1, row["id"]
        (out / name / (row["id"] + ".tex")).write_text(text.replace(dc, before + dc).replace(bd, bd + after))
