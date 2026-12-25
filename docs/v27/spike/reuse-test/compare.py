#!/usr/bin/env python3
"""compare.py BUILD [--approved] DIR [DIR...]: compare the recordings in the folders DIR (one per
document) under the rules of RULES.md. BUILD is the build the recorder was made from (its variable
and procedure names). --approved leaves out the two rules added later (fonts, PDF objects).

  --pair DIR1/NAME DIR2/NAME   show where two recordings first differ
  --across DIR DIR [DIR...]    for each command and use, which documents agree with one another

Two recordings are "the same work" if they have the same procedures, tests and C functions, and
read and write the same places. They are "the same work and values" if every value read is the
same too. Both after removing the differences that RULES.md lists.
"""
import bisect, collections, hashlib, json, pathlib, sys
from concurrent.futures import ProcessPoolExecutor

ADDED = "--approved" not in sys.argv
NULL = -268435455
# places in the table of meanings (eqtb): names, pdfTeX's own unnamed slots (FROZEN to PRIM), fonts
HASH, FROZEN, FONTID, CSTOKEN = 514, 15514, 17626, 4095
CURFONT, MATHFONTS = 27689, range(27693, 27741)
FRAMES = 524288
ALIAS = {"yzmem", "yhash", "yzeqtb"}      # a second name for a block that has one already
FONT_ARRAYS = set("""bcharlabel charbase depthbase extenbase fontarea fontbc fontbchar fontcheck fontdsize fontec
fontfalsebchar fontglue fontname fontparams fontsize heightbase hyphenchar italicbase kernbase ligkernbase
parambase skewchar widthbase vfdefaultfont vfefnts vfifnts vflocalfontnum vfpacketbase pdfcharused
pdffontattr pdffontautoexpand pdffontblink pdffontefbase pdffontelink pdffontexpandratio
pdffonthasspacechar pdffontknacbase pdffontknbcbase pdffontknbsbase pdffontlpbase pdffontmap
pdffontnobuiltintounicode pdffontnum pdffontrpbase pdffontshbsbase pdffontshrink pdffontsize
pdffontstbsbase pdffontstep pdffontstretch pdffonttype""".split())
# these hold, for each font, a place in fontinfo
FONT_BASES = set("""bcharlabel charbase depthbase extenbase heightbase italicbase kernbase ligkernbase parambase
widthbase""".split())
FONT_NUMBERS = {"mainf", "curf"}
ALLOC = set("avail rover dynused varused lomemmax himemmin memend hashused hashhigh strptr poolptr fmemptr".split())
if ADDED: ALLOC |= {"objptr", "sysobjptr", "pdfmemptr", "pdfdestnamesptr"}
# block of records counted from where the stack stood: pointer variable -> (its height, record size)
STACKS = {"inputstack": ("inputptr", 7), "paramstack": ("paramptr", 1), "savestack": ("saveptr", 1), "nest": ("nestptr", 7)}
# variables that hold a height; field 4 of an input record is one too (where its arguments start)
HEIGHTS = {"inputptr": "inputptr", "paramptr": "paramptr", "nestptr": "nestptr", "saveptr": "saveptr",
           "curboundary": "saveptr", "savestack": "saveptr"}
# filled from the bottom: what lies from the mark on is new and counted from it.
# block -> (kind, variable that holds the mark, record size, how far the first new record is above it)
GROWING = {"strpool": ("pool", "poolptr", 1, 0), "strstart": ("string", "strptr", 1, 0)}
if ADDED: GROWING.update({"objtab": ("object", "objptr", 5, 1), "pdfmem": ("pdfmem", "pdfmemptr", 1, 0),
                          "destnames": ("destination", "pdfdestnamesptr", 2, 0)})

class Doc:
    """the tables of one document: what a slot, a string or a font number stands for"""
    def __init__(self, d):
        self.names, self.fonts, self.starts = {}, {}, {}
        text = lambda h: bytes.fromhex(h).decode("latin-1") if h != "?" else "?"
        for l in (d / "names").read_text().splitlines():
            w = l.split()
            if w[0] == "name": self.names[int(w[1])] = text(w[2]) if len(w) > 2 else ""
            if w[0] == "font": self.fonts[int(w[1])] = f"{text(w[2])}@{w[3]}"; self.starts[int(w[1])] = int(w[4])
        self.order = sorted((s, f) for f, s in self.starts.items())
    def font(self, f): return self.fonts.get(f, "?%d" % f) if ADDED else f
    def slot(self, c):
        if FONTID <= c < FONTID + 9000: return f"fontid {self.font(c - FONTID)}"
        if (HASH <= c < FROZEN or c > 30192) and c in self.names: return "\\" + self.names[c]
        return c
    def fontcell(self, i):
        """a cell of fontinfo: which font it belongs to, and the how-manieth of that font it is"""
        k = bisect.bisect_right(self.order, (i, 1 << 30)) - 1
        if not ADDED or k < 0: return (i,)
        s, f = self.order[k]; return (self.font(f), i - s)

class Recording:
    def __init__(self, build, doc, d, name):
        self.name, self.doc, self.B = f"{d}/{name}", doc, build
        head = (d / (name + ".head")).read_text().splitlines()
        self.blocks, self.scalar = {}, {}
        for l in head:
            w = l.split()
            if w[0] == "pointer" and w[1] in ALIAS: continue
            if w[0] == "pointer": self.blocks.setdefault(int(w[3]), (w[1], int(w[4])))
            elif w[0] == "scalar": self.scalar[w[1]] = int(w[2])
            elif w[0] in ("plan", "start", "end", "hp"): setattr(self, w[0], tuple(map(int, w[1:])))
        self.raw = (d / (name + ".log")).read_bytes()
        self.rename = collections.defaultdict(dict); self.count = collections.Counter()
        self.known = collections.defaultdict(set)      # every name a number has had, for `same`
        l, c, m, e = self.plan
        # where it really started and ended, seen from where it should have
        span = ("span", (self.start[0] - l, self.start[1] - c), (self.end[0] - m, self.end[1] - e))
        self.events = [span, *self.read()]

    def new(self, kind, x):
        t = self.rename[kind]
        if x not in t:
            t[x] = self.count[kind]; self.count[kind] += 1; self.known[kind, x].add(t[x])
        return (kind, t[x])
    def taken(self, p, n):
        """n cells of memory are handed out at p: from now on they are new cells"""
        for x in range(p, p + n): self.rename["mem"].pop(x, None)
    def mem(self, i):
        """a memory cell; those at both ends of the memory have a fixed meaning and keep their number"""
        top = self.scalar["memtop"]
        if i < 20: return ("mem fixed", i)
        if top - 14 <= i <= top: return ("mem fixed", i - top - 1)
        return self.new("mem", i)

    def place(self, b, o):
        """(the name of a cell, free of the ignored differences; the array and the index), or
        (None, None) for a cell that is dropped"""
        if b in self.B.globals and b not in self.blocks:
            n = self.B.globals[b]
            return (None, None) if n in ALLOC else ((n, o), (n, o))
        if b not in self.blocks: return ("block", self.new("block", b)[1], o), ("block", o)
        n, base = self.blocks[b]; i = o - base; raw = (n, i)
        if n == "zmem": return self.mem(i), raw
        if n in ("zeqtb", "hash"): return (n, self.doc.slot(i)), raw
        if n in STACKS:
            h, size = STACKS[n]; return (n, i - size * self.scalar[h]), raw
        if n in GROWING:
            kind, top, size, first = GROWING[n]; r, field = divmod(i, size); up = r - self.scalar[top] - first
            if up >= 0: return (kind + " new", up, field), raw
            if n == "strstart" and r < 256: return (n, r), raw
            return self.new(kind, r) + (field,), raw
        if n == "fontinfo": return (n, *self.doc.fontcell(i)), raw
        if n in FONT_ARRAYS: return (n, self.doc.font(i)), raw
        return (n, i), raw

    def read(self):
        r, i, n = self.raw, 0, len(self.raw)
        def uv():
            nonlocal i; s = v = 0
            while True:
                c = r[i]; i += 1; v |= (c & 127) << s; s += 7
                if c < 128: return v
        def sv(): v = uv(); return -(v >> 1) - 1 if v & 1 else v >> 1
        def st():
            nonlocal i; k = uv(); s = r[i:i + k]; i += k; return s.decode()
        def value():
            nonlocal i; k = chr(r[i]); i += 1
            return k, {"u": lambda: None, "n": lambda: "null", "l": lambda: "var", "i": sv, "d": st,
                       "p": lambda: (uv(), sv()), "w": lambda: int(st(), 16), "f": uv}[k]()
        head = None                              # the free cell that is being taken
        while i < n:
            t = chr(r[i]); i += 1
            if t == "P": yield ("in", self.B.procs[uv()])
            elif t == "Q": yield ("out",)
            elif t == "A": p, k = sv(), uv(); self.taken(p, k); yield ("given", k)
            elif t == "F": p, k = sv(), uv(); yield ("freed", "null" if p == NULL else self.mem(p), k)
            elif t == "Z": yield ("answer", None, None, "i", sv(), ("answer", 0))
            elif t == "E": yield ("answer", None, None, *value(), ("answer", 0))
            elif t == "V":
                head = sv()
                if head != NULL: self.taken(head, 1)
            elif t in "YN": yield ("test", t == "Y")
            elif t == "C": yield ("case", uv())
            elif t == "X": yield ("C function", self.B.externals[uv()])
            elif t == "G": uv(); uv(); yield ("grow",)
            elif t in "WwRr":
                b, o, m = uv(), uv(), uv(); v = value() if t in "Rw" else None
                if t in "Rr" and head is not None and self.blocks.get(b) == ("zmem", o - head):
                    head = None; continue        # the link of a free cell: the next free cell
                p, raw = self.place(b, o)
                if p is None: continue
                kind = "write" if t in "Ww" else "read"
                yield (kind, p, m) if v is None else (kind, p, m, *v, raw)
            else: raise SystemExit(f"{self.name}: byte {t!r} at {i}")

    def path(self):
        """what was done, without the values read"""
        return [e[:3] for e in self.events]

class Build:
    def __init__(self, d):
        m = json.loads((d / "gen/manifest.json").read_text())
        self.globals = dict(enumerate(m["globals"])); self.procs = m["proc_names"]; self.externals = m["externals"]

def values(a, b):
    """the values that differ between two recordings with the same path and are not one of the
    ignored differences, by place"""
    out = []
    for x, y in zip(a.events, b.events):
        if len(x) == 3 and len(y) == 3 or len(x) < 3 or x[3:5] == y[3:5] and x[3] != "p": continue
        # a cell read for the first time in one of them only: its value follows from the rest there
        if len(x) != len(y): out.append((x[0], x[1], x[2], x[3:5], y[3:5])); continue
        (k, v), (l, w) = x[3:5], y[3:5]
        if k == l == "p":
            if a.blocks.get(v[0], ("?",))[0] == b.blocks.get(w[0], ("?",))[0] and (v[1] == w[1] or v[0] in a.blocks and v[1] - a.blocks[v[0]][1] == w[1] - b.blocks[w[0]][1]): continue
        elif k == l == "i":
            if same(a, b, x[5], y[5], v, w, 0): continue
        elif k == l == "w":
            half = lambda n, s: (n >> s) & (2**32 - 1)
            if all(half(v, s) == half(w, s) or same(a, b, x[5], y[5], half(v, s), half(w, s), m)
                   for s, m in ((0, x[2] & 15), (32, x[2] & 240)) if m): continue
        out.append((x[0], x[1], x[2], (k, v), (l, w)))
    return out

def same(a, b, x, y, p, q, m):
    """do the different numbers p and q, read at x and y (array, index), stand for the same thing?
    m: which half of a memory word they are (its bytes), or 0"""
    for kind in ("mem", "string", "pool", "object", "pdfmem", "destination"):
        if a.known.get((kind, p), set()) & b.known.get((kind, q), set()): return True
    # the slot of a name, as such or as a token
    for off in (0, CSTOKEN):
        s, t = a.doc.slot(p - off), b.doc.slot(q - off)
        if isinstance(s, str) and s == t: return True
    n, i = x
    if n != y[0]: return False
    h = HEIGHTS.get(n) or ("paramptr" if n in ("curinput", "inputstack") and i % 7 == 4 else None)
    if h and p - a.scalar[h] == q - b.scalar[h]: return True
    if not ADDED: return False
    if n in FONT_BASES:
        f, g = i, y[1]; return p - a.doc.starts.get(f, 0) == q - b.doc.starts.get(g, 0)
    if n == "zeqtb" and m > 15:
        s = a.doc.slot(i); fonts = i == CURFONT or i in MATHFONTS or isinstance(s, str) and (s.startswith("fontid ") or s.count("/") > 3)
    elif n == "zmem" and m == 12 and i >= a.scalar["himemmin"] and y[1] >= b.scalar["himemmin"]:
        p, q, fonts = p >> 16, q >> 16, True     # a character in a list: its font
    else: fonts = n in FONT_NUMBERS
    return fonts and p in a.doc.fonts and a.doc.font(p) == b.doc.fonts.get(q)

def first(a, b):
    p, q = a.path(), b.path()
    for i, (x, y) in enumerate(zip(p, q)):
        if x != y: return i
    return None if len(p) == len(q) else min(len(p), len(q))

def steps(a, b):
    """at how many steps two recordings of the same length differ in what was done; None: other length"""
    p, q = a.path(), b.path()
    return sum(x != y for x, y in zip(p, q)) if len(p) == len(q) else None

def show(a, b, i, k=6):
    stack = []
    for e in a.events[:i]:
        if e[0] == "in": stack.append(e[1])
        elif e[0] == "out" and stack: stack.pop()
    print("  inside", " > ".join(stack[-8:]))
    for j in range(max(0, i - k), i + 3):
        for r, m in ((a, "1"), (b, "2")):
            if j < len(r.events) and (j >= i or m == "1"): print("   ", " " if j < i else m, r.events[j])

def load(build, d):
    d = pathlib.Path(d); doc = Doc(d)
    return {p.name[:-5]: Recording(build, doc, d, p.name[:-5]) for p in sorted(d.glob("*.head"))}

def digest(job):
    build, d, name = job
    r = Recording(build, Doc(d), d, name); h = hashlib.sha256()
    for e in r.path(): h.update(repr(e).encode())
    return h.hexdigest(), len(r.events)

def across(build, dirs):
    dirs = [pathlib.Path(d) for d in dirs]
    names = list(dict.fromkeys(p.name[:-5] for d in dirs for p in sorted(d.glob("*.head"))))
    jobs = [(build, d, n) for n in names for d in dirs if (d / (n + ".log")).exists()]
    with ProcessPoolExecutor(4) as ex: got = dict(zip(((d, n) for _, d, n in jobs), ex.map(digest, jobs)))
    for n in names:
        g = collections.defaultdict(list)
        for d in dirs:
            if (d, n) in got: g[got[d, n][0]].append(d)
        shared = sum(len(v) for v in g.values() if len(v) > 1); exact = 0
        for v in g.values():
            if len(v) < 2: continue
            R = [Recording(build, Doc(d), d, n) for d in v]
            exact += sum(any(a is not b and not values(a, b) for b in R) for a in R)
        have = sum(len(v) for v in g.values())
        print(f"  {n:12} {have:3} recorded of {len(dirs)}; same work as another: {shared:3}; same work and values: {exact:3}; groups "
              + " ".join("+".join(d.parent.name for d in v) for v in sorted(g.values(), key=len, reverse=True)))

if __name__ == "__main__":
    args = [x for x in sys.argv[1:] if x != "--approved"]; build = Build(pathlib.Path(args.pop(0)))
    if args[0] == "--pair":
        r = []
        for x in args[1:3]:
            d, n = x.rsplit("/", 1); r.append(Recording(build, Doc(pathlib.Path(d)), pathlib.Path(d), n))
        i = first(*r); print(len(r[0].events), len(r[1].events), "events; first difference in what was done:", i)
        if i is not None: show(*r, i)
        else:
            v = values(*r); print(len(v), "values differ")
            for x in v[:40]: print("  ", x)
        sys.exit()
    if args[0] == "--across": across(build, args[1:]); sys.exit()
    for d in args:
        R = load(build, d); print(d)
        for c in dict.fromkeys(n.split(".")[0] for n in R):
            r = [R.get(f"{c}.{i}") for i in (1, 2, 3)]
            line = f"  {c:9}" + " ".join(f"{len(x.events):7}" if x else "missing" for x in r)
            for i, j in ((0, 1), (1, 2)):
                if r[i] and r[j]:
                    k = first(r[i], r[j]); n = None if k is None else steps(r[i], r[j]); v = values(r[i], r[j]) if k is None else None
                    line += f" | {i+1} and {j+1}: " + ((f"differ at {n} steps" if n else f"differ from step {k} on") if k is not None else "same work, " + (f"{len(v)} values differ" if v else "same values"))
            print(line)
