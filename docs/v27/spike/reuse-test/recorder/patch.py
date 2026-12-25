#!/usr/bin/env python3
"""patch.py BUILD OUT: copy the extracted OCaml of a finished build (BUILD/build/ml) to the new
folder OUT and insert the recorder's calls. Every replacement must match the expected number of
times, else it stops: a changed extraction must be looked at again."""
import json, pathlib, re, shutil, sys

build, out = map(pathlib.Path, sys.argv[1:3])
here = pathlib.Path(__file__).resolve().parent
if out.exists(): sys.exit(f"{out} exists already")
out.mkdir(parents=True)
for f in (build / "build/ml").iterdir():
    if f.suffix in (".ml", ".mli"): shutil.copy(f, out / f.name)
for f in ("rec.ml", "tick.ml"): shutil.copy(here / f, out / f)

# the numbers of the variables and procedures the recorder names
glob = json.loads((build / "gen/manifest.json").read_text())["globals"]
gen = (build / "gen/ProgGlobals.v").read_text()
def number(kind, name):
    m = re.search(rf"^Definition {kind}_{name} : Z := (\d+)\.$", gen, re.M)
    if not m: sys.exit(f"no {kind}_{name}")
    return int(m.group(1))
def g(name):
    n = number("G", name)
    if glob[n] != name: sys.exit(f"{name}: block {n} is {glob[n]} in the manifest")
    return n
plain = """line curinput inputstack inputptr zmem avail rover hash strpool strstart strptr eqtbtop fontname
fontsize fontptr charbase fontbc""".split()
scalars = """inputptr baseptr saveptr nestptr paramptr curlevel curgroup strptr poolptr hashused hashhigh
avail rover dynused varused lomemmax himemmin memend fontptr fmemptr inopen line eqtbtop hashtop
memtop objptr pdfmemptr pdfdestnamesptr""".split()
known = set(glob)
lines = [f"let {n} = {g(n)}" for n in plain]
lines += [f"let p_{n} = {number('P', n)}" for n in ("maincontrol", "getxtoken", "getnext", "getnode", "getavail", "freenode", "flushlist")]
lines += [f"let count = {len(glob)}"]
hidden = "getavail getnode freenode flushlist idlookup searchstring".split()
lines += ["let hidden = [" + "; ".join(str(number("P", n)) for n in hidden) + "]",
          "let scalars = [" + "; ".join(f'("{n}", {g(n)})' for n in scalars if n in known) + "]",
          "let all = [" + "; ".join(f'("{n}", {i})' for i, n in enumerate(glob)) + "]"]
(out / "g.ml").write_text("\n".join(lines) + "\n")
missing = [n for n in scalars if n not in known]
if missing: sys.exit(f"unknown variables {missing}")

def sub(name, old, new, count):
    p = out / name; s = p.read_text(); n = s.count(old)
    if n != count: sys.exit(f"{name}: {n} matches, {count} expected, for {old[:70]!r}")
    p.write_text(s.replace(old, new))
def resub(name, old, new, count):
    p = out / name; s, n = re.subn(old, new, p.read_text())
    if n != count: sys.exit(f"{name}: {n} matches, {count} expected, for {old[:70]!r}")
    p.write_text(s)

I = "Interp.ml"
# a read of a slice of a word reads those bytes only; a write of a slice reads the rest of the
# word only to put it back, which is no observation
sub(I, "       let (boff, nb) = p0 in\n       (match word_of k with\n",
       "       let (boff, nb) = p0 in\n       let () = Tick.read l.lb l.lo (Tick.mask boff nb) k in\n       (match word_of k with\n", 1)
sub(I, "     | None -> load_cell st.st_io.io_char_signed t k)\n",
       "     | None -> Tick.read l.lb l.lo 255 k; load_cell st.st_io.io_char_signed t k)\n", 1)
sub(I, "             (match put_cell st l.lb l.lo (KWord (b', m')) with\n",
       "             let () = Tick.write l.lb l.lo (Tick.mask boff nb) (KWord (b', m')) in\n             (match put_cell st l.lb l.lo (KWord (b', m')) with\n", 1)
sub(I, "       (match put_cell st l.lb l.lo k with\n",
       "       let () = Tick.write l.lb l.lo 255 k in\n       (match put_cell st l.lb l.lo k with\n", 1)
# every other read and write of a cell takes the whole cell
s = (out / I).read_text(); head, tail = s.split("(** val copy_cells :", 1)
if head.count("cell_at") != 2: sys.exit("Interp.ml: read_loc and write_loc changed")
n = [len(re.findall(rf"\b{f}\b", tail)) for f in ("cell_at", "put_cell")]
if n != [4, 2]: sys.exit(f"Interp.ml: cell_at, put_cell used {n} times")
tail = re.sub(r"\b(cell_at|put_cell)\b", r"Tick.\1", tail)
(out / I).write_text(head + "(** val copy_cells :" + tail)
# growing a block copies it: one event, not one per cell
sub(I, "                       (match copy_cells (Z.to_nat (Z.min size osize)) ob\n",
       "                       Tick.grow ob b size;\n                       (match Tick.quietly (fun () -> copy_cells (Z.to_nat (Z.min size osize)) ob\n", 1)
sub(I, "                                Big_int_Z.zero_big_int st3 with\n", "                                Big_int_Z.zero_big_int st3) with\n", 1)
# procedures, externals, tests
sub(I, "  let pr = get procs (of_Z p) in\n  let fb = st.fsp in\n", "  let () = Tick.enter p st in\n  let pr = get procs (of_Z p) in\n  let fb = st.fsp in\n", 1)
sub(I, "          let finish = fun st3 ->\n            let res =\n", "          let finish = fun st3 ->\n            let () = Tick.leave st3 fb (match pr.p_result with Some (o, _) -> Some (zi o) | None -> None) in\n            let res =\n", 1)
sub(I, "ext (fun p cs st' -> callp0 f p cs st') (zi x) xs st1", "Tick.ext (function EOk (v, _) -> Some v | _ -> None) (zi x) (ext (fun p cs st' -> callp0 f p cs st') (zi x) xs) st1", 2)
sub(I, "        | Some b0 -> if b0 then exec f a st1 else exec f b st1\n", "        | Some b0 -> if Rec.test b0 then exec f a st1 else exec f b st1\n", 1)
sub(I, "          if b0\n          then (match exec f b st1 with\n", "          if Rec.test b0\n          then (match exec f b st1 with\n", 1)
sub(I, "           | Some b0 -> if b0 then SNorm st2 else exec f (SRepeat (b, c)) st2\n", "           | Some b0 -> if Rec.test b0 then SNorm st2 else exec f (SRepeat (b, c)) st2\n", 1)
sub(I, "                            if if up then Z.leb v0 fe else Z.leb fe v0\n", "                            if Rec.test (if up then Z.leb v0 fe else Z.leb fe v0)\n", 1)
sub(I, "                  if if up then Z.ltb v fe else Z.ltb fe v\n", "                  if Rec.test (if up then Z.ltb v fe else Z.ltb fe v)\n", 1)
sub(I, "           | Some p -> let (_, body) = p in exec f body st1\n           | None -> (match d with\n",
       "           | Some p -> let (_, body) = p in Tick.arm arms p; exec f body st1\n           | None -> Rec.arm 9999; (match d with\n", 1)
# the modelled C functions
s = (out / "Boundary.ml").read_text()
for f in ("bget", "bsize"):
    if re.search(rf"\b{f}\b", s): sys.exit(f"Boundary.ml reads a block with {f}")
(out / "Boundary.ml").write_text(re.sub(r"\b(cell_at|put_cell)\b", r"Tick.\1", s))
sub("driver.ml", "  let t1 = Unix.gettimeofday () in\n",
    "  let t1 = Unix.gettimeofday () in\n  let () = Tick.finish (match r with Interp.EOk (_, s) | Interp.EHalt (_, s) | Interp.EStk (_, s) -> s) in\n", 1)
print("patched", out)
