#!/usr/bin/env python3
"""choose.py LIST PAPERS: the package combinations of sample 1, most frequent first (RULES.md, "How
the 20 papers are chosen").

LIST is the project's record of sample 1 (corpora/real_roots/results.json), PAPERS the folder that
holds one folder per paper. Only the 200 folders named in LIST are opened. Papers are printed by
their place in the sample, 1 to 200, never by name.

The reading is the one of census.py (branch spike/v27165-ai-scoping, its key A): every .tex file of
the paper, comments removed; the class; the packages in EMPH; whether the paper brings a class file or
a package file of its own. One thing is made definite: the main file is read first and the others in
the order of their names, so that the class is the one of the main file."""
import collections, glob, hashlib, json, os, re, sys

EMPH = set("""fontenc lmodern times mathptmx newtxtext txfonts pxfonts palatino mathpazo microtype
helvet charter libertine kpfonts fourier tgtermes newpxtext cmbright fontspec ebgaramond stix stix2
XCharter mlmodern ae pslatex bookman utopia fbb libertinus ulem tgpagella courier bera beramono
inconsolata sourcesanspro lato cm-super""".split())

def papers(listing, root):
    docs = json.load(open(listing))["docs"]
    ids = [r["arxiv_id"] for r in docs]
    order = [hashlib.sha256(i.encode()).hexdigest() for i in ids]
    if len(set(ids)) != 200 or order != sorted(order): sys.exit("LIST is not sample 1")
    for place, r in enumerate(docs, 1):
        d = os.path.join(root, r["arxiv_id"]); main = os.path.join(d, r["toplevel"])
        if hashlib.sha256(open(main, "rb").read()).hexdigest() != r["sha256_toplevel"]:
            sys.exit(f"paper {place}: the main file is not the recorded one")
        yield place, d, main

def combination(d, main):
    files = [main] + sorted(f for f in glob.glob(d + "/**/*.tex", recursive=True) if f != main)
    src = "".join(open(f, errors="replace").read() + "\n" for f in files if os.path.isfile(f))
    src = "\n".join(line.split("%")[0] for line in src.splitlines())
    c = re.findall(r"\\documentclass\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}", src)
    pkgs = {x.strip() for m in re.findall(r"\\(?:usepackage|RequirePackage)\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}", src)
            for x in m.split(",")}
    own = {}
    for ext in (".cls", ".sty"):
        for f in glob.glob(d + "/**/*" + ext, recursive=True):
            own[os.path.splitext(os.path.basename(f))[0]] = ext
    cls = "(own class file)" if ".cls" in own.values() else c[0].strip() if c else "?"
    return cls, tuple(sorted(pkgs & EMPH)), ".sty" in own.values()

def ranking(listing, root):
    seen = collections.defaultdict(list)          # keeps the order of first appearance
    for place, d, main in papers(listing, root): seen[combination(d, main)].append(place)
    return sorted(seen.items(), key=lambda kv: -len(kv[1]))      # stable: ties stay in that order

if __name__ == "__main__":
    table = ranking(*sys.argv[1:3])
    print(f"# {sum(len(p) for _, p in table)} papers, {len(table)} combinations")
    print("rank\tpapers\tclass\tfont packages\town package files\tplaces in sample 1")
    for n, ((c, s, l), p) in enumerate(table, 1):
        print(n, len(p), c, " ".join(s) or "-", "yes" if l else "no", " ".join(map(str, p)), sep="\t")
