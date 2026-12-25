"""C's unspecified evaluation order, checked (spike H.2).

C leaves unspecified the order in which an operator's operands, a call's arguments,
and an assignment's target address and value are evaluated (C11 6.5p3, 6.5.2.2p10,
6.5.16p3). PS evaluates left to right, target first. That is exact only where the
order cannot matter: where neither side writes what the other side reads or writes.

This module computes, for every procedure, the regions it may read and write
(transitively through its callees), and checks every unsequenced pair in the IR.
Regions: ('g', gid) a global's own cells; ('h', gid) the heap block(s) reached through
the pointer global gid (mem and eqtb, which web2c copies into locals, count as zmem
and zeqtb); ('l',) the current frame; ANY for an external whose effects are not
declared here. A pair conflicts if W1 meets R2 u W2 or W2 meets R1 (ANY meets every
non-empty set). `check(L, procs)` returns (conflicts, pairs checked, the statements to emit
with a test or an undefined global, the pairs `refine` settled)."""
ANY = ("ANY",)

# Externals. An external the boundary model (Boundary.v) does not model makes the run
# Stuck, so on every run that is not Stuck it was never called: its effect is empty.
# A modelled external's effect is declared here from its C source, and `modelled()`
# checks that this table and Boundary.v name the same externals. Every argument that
# is a variable, or the address of one, counts as read and written (a C macro may
# assign it).
#   name: (globals read, globals written, heap blocks read, heap blocks written, calls)
EXT_EFFECTS = {
    "setupboundvariable": ((), (), (), (), ()),
    "stdout": ((), (), (), (), ()), "stderr": ((), (), (), (), ()), "stdin": ((), (), (), (), ()),
    "fflush": ((), (), (), (), ()), "initstarttime": ((), (), (), (), ()),
    "pdfinitmapfile": ((), (), (), (), ()), "uexit": ((), (), (), (), ()),
    "inputln": (("first", "bufsize", "buffer", "maxbufstack", "xord"), ("last", "maxbufstack"),
                ("buffer",), ("buffer",), ()),
    "topenin": (("first", "buffer"), (), (), ("buffer",), ()),
    "loadpoolstrings": (("strpool", "poolptr"), ("poolptr",), (), ("strpool",), ("makestring",)),
    "dateandtime": ((), (), (), (), ()), "secondsandmicros": ((), (), (), (), ()),
    "synctexinitcommand": (("synctexoption", "synctexoffset", "zeqtb"), (), (), ("zeqtb",), ()),
    "getjobname": ((), (), (), (), ()), "recorderchangefilename": ((), (), (), (), ()),
    "stringcast": ((), (), (), (), ()), "libcfree": ((), (), (), (), ()), "ISDIRSEP": ((), (), (), (), ()), "synctexterminate": ((), (), (), (), ()), "aclose": ((), (), (), (), ()),
    "aopenout": (("nameoffile", "shellenabledp"), (), ("nameoffile",), (), ()),
    "makepdftexbanner": (("versionstring", "strpool", "poolptr", "poolsize"), ("poolptr", "pdftexbanner"), (),
                         ("strpool",), ("makestring", "getnullstr")),
    # spike H.3, the format file (Boundary.v): the (un)dump macros use the global fmtfile;
    # their base argument is a variable, counted read and written below
    "wopenin": (("nameoffile", "texinputtype"), ("nameoffile", "namelength"), ("nameoffile",), ("nameoffile",), ()),
    "wopenout": (("nameoffile",), (), ("nameoffile",), (), ()),
    "wclose": ((), (), (), (), ()),
    "undumpthings": (("fmtfile",), (), (), (), ()), "undumpint": (("fmtfile",), (), (), (), ()),
    "undumphh": (("fmtfile",), (), (), (), ()), "undumpcheckedthings": (("fmtfile",), (), (), (), ()),
    "undumpuppercheckthings": (("fmtfile",), (), (), (), ()),
    "dumpthings": (("fmtfile",), (), (), (), ()), "dumpint": (("fmtfile",), (), (), (), ()),
    "dumphh": (("fmtfile",), (), (), (), ()),
    "undumpimagemeta": (("fmtfile",), (), (), (), ()), "dumpimagemeta": (("fmtfile",), (), (), (), ()),
    "undumptounicode": (("fmtfile",), (), (), (), ()), "dumptounicode": (("fmtfile",), (), (), (), ()),
    # strcmp reads the two strings its pointer arguments point to: any heap block
    "strcmp": ((), (), ("*",), (), ()),
    "ucharcast": ((), (), (), (), ()),
    "getcreationdate": (("strpool", "poolptr", "poolsize"), ("poolptr",), (), ("strpool",), ()),
    "strlen": ((), (), ("*",), (), ()),
    # strcpy writes the block its first argument points to: any heap block
    "strcpy": ((), (), ("*",), ("*",), ()),
    # boundary step, file input (Boundary.v open_input, Kpse.v): open_input reads
    # nameoffile (and its block), texinputtype and (open_in_or_pipe) shellenabledp, and
    # replaces nameoffile and namelength; bopenin also sets tfmtemp (the first getc);
    # kpathsea's own state and the streams are the I/O state
    "kpseinnameok": ((), (), ("*",), (), ()),
    "kpsetexformat": ((), (), (), (), ()),
    "aopenin": (("nameoffile", "shellenabledp", "texinputtype"), ("nameoffile", "namelength"),
                ("nameoffile",), ("nameoffile",), ()),
    "bopenin": (("nameoffile", "texinputtype"), ("nameoffile", "namelength", "tfmtemp"),
                ("nameoffile",), ("nameoffile",), ()),
    "makefullnamestring": (("strpool", "poolptr", "poolsize"), ("poolptr",), (), ("strpool",),
                           ("makestring", "getnullstr")),
    "synctexstartinput": (("synctexoption", "synctexoffset", "zeqtb", "curinput"), ("curinput",),
                          ("zeqtb",), ("zeqtb",), ()),
    "getc": ((), (), (), (), ()), "feof": ((), (), (), (), ()), "eof": ((), (), (), (), ()),
    "bclose": ((), (), (), (), ()),
    "kpseoutnameok": ((), (), ("*",), (), ()),
    "texmfyesno": ((), (), ("*",), (), ()),
    # pdftex.h pdfassert = assert: reads its condition (a value); a false one aborts (Stuck)
    "pdfassert": ((), (), (), (), ()),
    # cpascal.h: a string literal; printcstring calls printchar on each byte of its argument
    "promptfilenamehelpmsg": ((), (), (), (), ()),
    "printcstring": ((), (), ("*",), (), ("printchar",)),
    # checkpoint 3: getfilesize reads its string (strstart, strpool) and nameoffile is not
    # touched (it searches by a C string); it appends to the pool
    "removepdffile": (("outputfilename", "fixedpdfdraftmode"), (), (), (), ()),
    "synctexabort": ((), (), (), (), ()),
    "getfilesize": (("strstart", "strpool", "poolptr", "poolsize"), ("poolptr",), ("strstart", "strpool"), ("strpool",), ()),
    # before the first page: the macros getlpcode ... read one base array and pdfmem; the escape
    # functions, getmd5sum and matchstrings read the pool and append to it; the object trees
    # (avlstuff.c) and the colour stacks are C-internal state, avlputobj reads objtab
    **{n: ((b, "pdfmem"), (), (b, "pdfmem"), (), ()) for n, b in (
        ("getlpcode", "pdffontlpbase"), ("getrpcode", "pdffontrpbase"), ("getefcode", "pdffontefbase"),
        ("getknbscode", "pdffontknbsbase"), ("getstbscode", "pdffontstbsbase"), ("getshbscode", "pdffontshbsbase"),
        ("getknbccode", "pdffontknbcbase"), ("getknaccode", "pdffontknacbase"))},
    "extxnoverd": ((), (), (), (), ()), "round": ((), (), (), (), ()), "fabs": ((), (), (), (), ()),
    "colorstackused": ((), (), (), (), ()),
    "newcolorstack": (("strstart", "strpool"), (), ("strstart", "strpool"), (), ()),
    **{n: (("strpool", "poolptr", "poolsize"), ("poolptr",), ("strpool",), ("strpool",), ())
       for n in ("escapestring", "escapename", "escapehex", "unescapehex")},
    **{n: (("strstart", "strpool", "poolptr", "poolsize"), ("poolptr",), ("strstart", "strpool"), ("strpool",), ())
       for n in ("getmd5sum", "matchstrings")},
    "avlputobj": (("objtab", "strstart", "strpool"), (), ("objtab", "strstart", "strpool"), (), ()),
    "avlfindobj": (("strstart", "strpool"), (), ("strstart", "strpool"), (), ()),
    "bopenout": (("nameoffile",), (), ("nameoffile",), (), ()),
    "deftounicode": (("strstart", "strpool"), (), ("strstart", "strpool"), (), ()),
}


# Externals with no effect on the I/O state: a handle constant, a cast, a string read
# (spike H.3; before, every modelled external counted as writing the I/O state, which made
# `write(stdout, ..., stringcast(nameoffile+1))` an unsequenced conflict)
PURE_EXTS = {"stdout", "stderr", "stdin", "stringcast", "ucharcast", "ISDIRSEP", "strcmp", "strlen",
             "kpseinnameok", "kpsetexformat", "pdfassert", "getlpcode", "getrpcode", "getefcode", "getknbscode",
             "getstbscode", "getshbscode", "getknbccode", "getknaccode", "extxnoverd", "round", "fabs"}
# Externals that are C functions (or macros) reading their arguments' values only: a variable
# argument is read, not written (undumpimagemeta(integer, integer, integer) is a function)
VALUE_ARG_EXTS = {"undumpimagemeta", "strcmp", "strlen", "stringcast", "ucharcast", "ISDIRSEP", "dumpint",
                  "kpseinnameok", "kpseoutnameok", "texmfyesno", "getc", "feof", "eof", "pdfassert", "printcstring",
                  "getlpcode", "getrpcode", "getefcode", "getknbscode", "getstbscode", "getshbscode", "getknbccode",
                  "getknaccode", "extxnoverd", "round", "fabs", "colorstackused", "newcolorstack", "escapestring", "escapename",
                  "escapehex", "unescapehex", "getmd5sum", "matchstrings", "avlputobj", "avlfindobj", "deftounicode"}


# Procedures that never return (boundary step, H-boundary-report.md): the four the source
# declares `noreturn` (tex.ch; web2c gives them C's noreturn attribute), each VERIFIED here:
# its body has no return, goto or label, and cannot complete normally (it ends in uexit, or
# in a call to one of these, on every branch). Effects on paths that end in such a call never
# return to an unsequenced neighbour; `check` uses that (rule (b) there).
NORETURN_DECLARED = ("jumpout", "overflow", "fatalerror", "confusion")


def _jumps(s):
    if not isinstance(s, tuple) or not s:
        return False
    if s[0] in ("return", "goto", "label"):
        return True
    return any(_jumps(x) for x in s[1:] if isinstance(x, tuple)) or \
        any(_jumps(y) for x in s[1:] if isinstance(x, list) for y in x if isinstance(y, tuple))


def _cannot_complete(s, nr):
    k = s[0]
    if k == "pcall":
        return s[1] in nr
    if k == "ext":
        return s[1] == "uexit"
    if k == "seq":
        return any(_cannot_complete(x, nr) for x in s[1])
    if k == "if":
        return _cannot_complete(s[2], nr) and _cannot_complete(s[3], nr)
    return False


def noreturn_procs(L, procs):
    byname = {p["name"]: p for p in procs}
    nr = set()
    changed = True
    while changed:
        changed = False
        for n in NORETURN_DECLARED:
            pid = byname[n]["id"]
            if pid not in nr and not _jumps(byname[n]["body"]) and _cannot_complete(byname[n]["body"], nr):
                nr.add(pid)
                changed = True
    if len(nr) != len(NORETURN_DECLARED):
        raise SystemExit(f"a declared noreturn procedure is not shown to never return: "
                         f"{sorted(set(NORETURN_DECLARED) - {p['name'] for p in procs if p['id'] in nr})}")
    return frozenset(nr)


def _nodes(x):
    """every tuple node under x (lists included)"""
    if isinstance(x, tuple):
        yield x
        for y in x[1:]:
            yield from _nodes(y)
    elif isinstance(x, list):
        for y in x:
            yield from _nodes(y)


def exiting_procs(L, procs):
    """procedures that may end the run on some path (C-165): they call uexit, a procedure that
    may, or a modelled external whose own calls include one (least fixpoint)"""
    ex = set()
    changed = True
    while changed:
        changed = False
        for p in procs:
            if p["id"] in ex:
                continue
            for n in _nodes(p["body"]):
                if (n[0] in ("pcall", "call") and n[1] in ex) or (n[0] == "ext" and (
                        n[1] == "uexit" or any(L.procs[c]["id"] in ex for c in EXT_EFFECTS.get(n[1], ((),) * 5)[4]))):
                    ex.add(p["id"])
                    changed = True
                    break
    return frozenset(ex)


def may_exit(part, ex, L):
    return any((n[0] in ("pcall", "call") and n[1] in ex) or (n[0] == "ext" and (
        n[1] == "uexit" or any(L.procs[c]["id"] in ex for c in EXT_EFFECTS.get(n[1], ((),) * 5)[4])))
        for n in _nodes(part))


# A part is CLEAN when its evaluation provably completes without being Stuck in PS and without a
# trap, a non-termination or an exit in C (C-165): constants, the address of a global or of a
# frame cell, the value of a global scalar (C initialises every global), and comparisons and
# negations (`not`) of clean non-real values. Everything else (a call, an external, arithmetic,
# which can overflow or divide by zero, a conversion, an index, which is bounds-checked, a local's
# value, which may be uninitialised, a pointer access) is not shown clean.
def clean_e(e):
    if not isinstance(e, tuple) or not e:
        return False
    k = e[0]
    if k in ("int", "str"):
        return True
    if k == "load":
        return e[2][0] == "glob"
    if k == "addr":
        return clean_l(e[1])
    if k == "not":
        return clean_e(e[1])
    if k == "cmp":
        return e[2] not in ("real", "f64") and clean_e(e[3]) and clean_e(e[4])
    return False


def clean_l(l):
    k = l[0]
    if k in ("glob", "loc", "ref"):
        return True
    if k in ("fld", "sl"):
        return clean_l(l[1])
    return False


def clean_arg(a, xt):
    if a[0] == "val":
        return clean_e(a[2])
    if a[0] in ("ref", "lv"):
        return clean_l(a[1])
    return False


def modelled(boundary_v_text):
    import re
    return set(re.findall(r"x =\? X_(\w+)", boundary_v_text))


class Effects:
    def __init__(self, L, procs, nr=None):
        """nr = None: every path; nr = the noreturn procedures: the effects on the paths that
        return (a call to one of nr, and uexit, contribute nothing: they never return)"""
        self.L = L
        self.nr = nr
        self.procs = {p["id"]: p for p in procs}
        self.gname = {gid: n for n, (gid, _) in L.globals.items()}
        self.mem_loc = {}   # proc id -> {local offset: region} for mem/eqtb register copies
        for p in procs:
            m = {}
            for n, off, _, _, _ in p["layout"]:
                if n in ("mem", "eqtb"):
                    m[off] = ("h", L.globals["zmem" if n == "mem" else "zeqtb"][0])
            self.mem_loc[p["id"]] = m
        self.summ = {pid: (set(), set()) for pid in self.procs}
        self.param_offsets = {}
        for p in procs:
            offs, o = [], 0
            for n, kind, size in p["params"]:
                offs.append(o)
                o += size if kind == "copy" else 1
            self.param_offsets[p["id"]] = offs
        changed = True
        while changed:
            changed = False
            for pid, p in self.procs.items():
                self.cur = pid
                r, w = set(), set()
                self.stmt_eff(p["body"], r, w)
                r = {x for x in r if x[0] != "l"}
                w = {x for x in w if x[0] != "l"}
                if (r, w) != self.summ[pid]:
                    if not (r <= self.summ[pid][0] and w <= self.summ[pid][1]):
                        self.summ[pid] = (self.summ[pid][0] | r, self.summ[pid][1] | w)
                        changed = True

    # region of an lvalue
    def lregion(self, l):
        k = l[0]
        if k == "glob":
            return ("g", l[1])
        if k == "loc":
            return ("l", l[1])
        if k == "ref":
            return ("p", l[1])        # the target of the var parameter in frame cell l[1]
        if k in ("idx", "fld", "sl"):
            return self.lregion(l[1])
        if k == "pidx":
            p = l[1]
            if p[0] == "load":
                base = p[2]
                if base[0] == "glob":
                    return ("h", base[1])
                if base[0] == "loc" and base[1] in self.mem_loc.get(self.cur, {}):
                    return self.mem_loc[self.cur][base[1]]
            return ANY
        return ANY

    def lval_eff(self, l, r, w):
        """reads made while computing the address of l"""
        k = l[0]
        if k == "ref":
            r.add(("l", l[1]))
        elif k == "idx":
            self.lval_eff(l[1], r, w)
            self.expr_eff(l[2], r, w)
        elif k in ("fld", "sl"):
            self.lval_eff(l[1], r, w)
        elif k == "pidx":
            self.expr_eff(l[1], r, w)
            self.expr_eff(l[2], r, w)

    def expr_eff(self, e, r, w):
        if not isinstance(e, tuple) or not e:
            return
        k = e[0]
        if k == "load":
            self.lval_eff(e[2], r, w)
            r.add(self.lregion(e[2]))
        elif k == "call":
            self.call_eff(e[1], e[2], r, w)
        elif k == "ext":
            self.ext_eff(e[1], e[2], r, w)
        elif k in ("alloc", "realloc"):
            w.add(("alloc",))
            for x in e[1:]:
                self.expr_eff(x, r, w)
        elif k == "addr":
            self.lval_eff(e[1], r, w)
        else:
            for x in e[1:]:
                if isinstance(x, tuple):
                    self.expr_eff(x, r, w)

    def call_eff(self, pid, args, r, w):
        sr, sw = self.summ.get(pid, (set(), set()))
        if self.nr is not None and pid in self.nr:
            sr, sw = set(), set()
        offs = self.param_offsets[pid]
        amap = {}
        for off, a in zip(offs, args):
            if a[0] == "ref":
                amap[off] = self.lregion(a[1])
        for S, D in ((sr, r), (sw, w)):
            for x in S:
                if x[0] == "p":       # the callee's var parameter: the actual argument
                    D.add(amap.get(x[1], ANY))
                else:
                    D.add(x)
        for a in args:
            self.arg_eff(a, r, w)

    def ext_eff(self, name, args, r, w):
        eff = EXT_EFFECTS.get(name)
        if eff is None:
            return                    # unmodelled: the run is Stuck here
        if self.nr is not None and name == "uexit":
            return                    # it never returns
        gr, gw, hr, hw, calls = eff
        g = self.L.globals
        r.update(("g", g[n][0]) for n in gr)
        w.update(("g", g[n][0]) for n in gw)
        r.update(ANY if n == "*" else ("h", g[n][0]) for n in hr)
        w.update(ANY if n == "*" else ("h", g[n][0]) for n in hw)
        if name not in PURE_EXTS:
            w.add(("io",))
        for c in calls:
            pid = self.L.procs[c]["id"]
            sr, sw = self.summ.get(pid, (set(), set()))
            r |= sr
            w |= sw
        for a in args:
            self.xarg_eff(a, r, w, name in VALUE_ARG_EXTS)

    def arg_eff(self, a, r, w, callee=None):
        if a[0] == "val":
            self.expr_eff(a[2], r, w)
        elif a[0] == "ref":
            self.lval_eff(a[1], r, w)
            reg = self.lregion(a[1])
            r.add(reg)
            w.add(reg)     # the callee may write its var parameter
        elif a[0] == "copy":
            self.lval_eff(a[1], r, w)
            r.add(self.lregion(a[1]))

    def xarg_eff(self, a, r, w, ro=False):
        if a[0] == "lv":
            self.lval_eff(a[1], r, w)
            reg = self.lregion(a[1])
            r.add(reg)
            if not ro:
                w.add(reg)     # a C macro may assign its argument
        elif a[0] == "val":
            self.expr_eff(a[2], r, w)
            if a[2][0] == "addr":      # &x given to a C function, which may write x
                reg = self.lregion(a[2][1])
                r.add(reg)
                w.add(reg)

    def stmt_eff(self, s, r, w):
        k = s[0]
        if k == "asg":
            self.lval_eff(s[1], r, w)
            w.add(self.lregion(s[1]))
            self.expr_eff(s[3], r, w)
        elif k == "copy":
            self.lval_eff(s[1], r, w)
            self.lval_eff(s[2], r, w)
            w.add(self.lregion(s[1]))
            r.add(self.lregion(s[2]))
        elif k == "incr":
            self.lval_eff(s[1], r, w)
            r.add(self.lregion(s[1]))
            w.add(self.lregion(s[1]))
        elif k == "pcall":
            self.call_eff(s[1], s[2], r, w)
        elif k == "ext":
            self.ext_eff(s[1], s[2], r, w)
        elif k == "write":
            w.add(("io",))
            self.expr_eff(s[1], r, w)
            for _, x in s[2]:
                self.expr_eff(x, r, w)
        elif k == "for":
            self.lval_eff(s[1], r, w)
            w.add(self.lregion(s[1]))
            self.expr_eff(s[4], r, w)
            self.expr_eff(s[5], r, w)
            self.stmt_eff(s[6], r, w)
        elif k == "seq":
            for x in s[1]:
                self.stmt_eff(x, r, w)
        elif k == "if":
            self.expr_eff(s[1], r, w)
            self.stmt_eff(s[2], r, w)
            self.stmt_eff(s[3], r, w)
        elif k == "while":
            self.expr_eff(s[1], r, w)
            self.stmt_eff(s[2], r, w)
        elif k == "repeat":
            self.stmt_eff(s[1], r, w)
            self.expr_eff(s[2], r, w)
        elif k == "case":
            self.expr_eff(s[1], r, w)
            for _, b in s[2]:
                self.stmt_eff(b, r, w)
            if s[3] is not None:
                self.stmt_eff(s[3], r, w)


class Refined(Effects):
    """The effects of one unsequenced part, computed again more precisely where `check` finds a
    conflict (character protrusion and font expansion need it). Differences from
    Effects:
    - a call is analysed in its own context: a value parameter that the callee never assigns and
      whose argument is a constant has that value there, and `if` takes the known branch only;
    - `genv` gives the value some globals are assumed to have (the caller must test it at run
      time);
    - a statement that follows a goto or a return in a sequence, with no label in it, is not run;
    - for every scalar global that is written, the constants it is given (None: anything else);
    - ("exit",) is written where the run may end.
    Every shortcut falls back on the summaries of Effects, which contain these effects."""

    EXIT = ("exit",)

    def __init__(self, E, ex, genv):
        self.L, self.procs, self.summ = E.L, E.procs, E.summ
        self.mem_loc, self.param_offsets, self.nr = E.mem_loc, E.param_offsets, None
        self.ex, self.genv = ex, genv
        self.env, self.cw, self.memo, self.active = {}, {}, {}, set()

    def part(self, f, cur):
        self.cur, self.env, self.cw = cur, {}, {}
        r, w = set(), set()
        f(self, r, w)
        return r, w, self.cw

    def fold(self, e):
        k = e[0]
        if k == "int":
            return e[2]
        if k == "load" and e[2][0] == "loc":
            return self.env.get(e[2][1])
        if k == "load" and e[2][0] == "glob":
            return self.genv.get(e[2][1])
        if k == "not":
            v = self.fold(e[1])
            return None if v is None else int(v == 0)
        if k == "cmp" and e[2] in ("i32", "i64"):
            a, b = self.fold(e[3]), self.fold(e[4])
            if a is None or b is None:
                return None
            return int({"=": a == b, "<>": a != b, "<": a < b, ">": a > b, "<=": a <= b, ">=": a >= b}[e[1]])
        return None

    def note(self, regions, c=None):
        for x in regions:
            if x[0] == "g":
                old = self.cw.get(x, set())
                self.cw[x] = None if c is None or old is None else old | {c}

    @staticmethod
    def assigned(body):
        """offsets of the frame cells the body may assign (or whose address it passes on)"""
        out = set()
        for n in _nodes(body):
            if n[0] in ("asg", "copy", "incr", "for", "ref", "lv", "addr") and len(n) > 1:
                l = n[1]
                while isinstance(l, tuple) and l[0] in ("fld", "sl", "idx"):
                    l = l[1]
                if isinstance(l, tuple) and l[0] == "loc":
                    out.add(l[1])
        return out

    def call_eff(self, pid, args, r, w):
        p = self.procs[pid]
        fixed = self.assigned(p["body"])
        consts = {}
        for (_, kind, _), off, a in zip(p["params"], self.param_offsets[pid], args):
            if kind == "val" and a[0] == "val" and off not in fixed:
                v = self.fold(a[2])
                if v is not None and 0 <= v <= 127:       # the same value in every integer type
                    consts[off] = v
        key = (pid, tuple(sorted(consts.items())))
        if key not in self.memo and key not in self.active:
            saved = self.cur, self.env, self.cw
            self.cur, self.env, self.cw = pid, consts, {}
            self.active.add(key)
            sr, sw = set(), set()
            self.stmt_eff(p["body"], sr, sw)
            self.active.discard(key)
            self.memo[key] = ({x for x in sr if x[0] != "l"}, {x for x in sw if x[0] != "l"}, self.cw)
            self.cur, self.env, self.cw = saved
        if key in self.memo:
            sr, sw, scw = self.memo[key]
            for x, cs in scw.items():
                for c in ([None] if cs is None else cs):
                    self.note([x], c)
        else:                                             # recursion: the whole summary
            sr, sw = self.summ[pid]
            sw = sw | ({self.EXIT} if pid in self.ex else set())
            self.note(sw)
        amap = {off: self.lregion(a[1]) for off, a in zip(self.param_offsets[pid], args) if a[0] == "ref"}
        r |= {amap.get(x[1], ANY) if x[0] == "p" else x for x in sr}
        aw = {amap.get(x[1], ANY) if x[0] == "p" else x for x in sw}
        self.note([amap[x[1]] for x in sw if x[0] == "p" and x[1] in amap])
        for a in args:
            self.arg_eff(a, r, aw)
            if a[0] == "ref":
                self.note([self.lregion(a[1])])
        w |= aw

    def ext_eff(self, name, args, r, w):
        w2 = set()
        Effects.ext_eff(self, name, args, r, w2)
        self.note(w2)
        eff = EXT_EFFECTS.get(name)
        if name == "uexit" or (eff and any(self.L.procs[c]["id"] in self.ex for c in eff[4])):
            w2.add(self.EXIT)
        w |= w2

    def stmt_eff(self, s, r, w):
        """as Effects.stmt_eff; returns whether control never reaches the statement after s"""
        k = s[0]
        if k in ("goto", "return"):
            return True
        if k == "seq":
            dead = False
            for x in s[1]:
                if dead and any(n[0] == "label" for n in _nodes(x)):
                    dead = False
                if not dead:
                    dead = self.stmt_eff(x, r, w)
            return dead
        if k == "if":
            self.expr_eff(s[1], r, w)
            c = self.fold(s[1])
            # a branch the constant cuts off can still be entered by a goto, if it holds a label
            if c is not None and not any(n[0] == "label" for n in _nodes(s[3] if c else s[2])):
                return self.stmt_eff(s[2] if c else s[3], r, w)
            a = self.stmt_eff(s[2], r, w)
            b = self.stmt_eff(s[3], r, w)
            return a and b
        if k in ("asg", "copy", "incr", "for"):
            self.note([self.lregion(s[1])], self.fold(s[3]) if k == "asg" and s[1][0] == "glob" else None)
        Effects.stmt_eff(self, s, r, w)
        return False


def meets(a, b):
    """ANY is every region an external can reach: every global, heap block and the I/O
    state, but not the current frame (an external reaches a local only through an
    argument, which xarg_eff records). A var parameter ("p", k) may stand for any global, any
    heap cell or another var parameter."""
    if not a or not b:
        return False
    if ANY in a:
        return any(x[0] != "l" for x in b)
    if ANY in b:
        return any(x[0] != "l" for x in a)
    if a & b:
        return True
    pa, pb = any(x[0] == "p" for x in a), any(x[0] == "p" for x in b)
    return pa and any(x[0] != "l" for x in b) or pb and any(x[0] != "l" for x in a)


def conflict(e1, e2):
    (r1, w1), (r2, w2) = e1, e2
    return meets(w1, r2 | w2) or meets(w2, r1)


def conflict2(x1, x2):
    """x = (effects on every path, effects on the paths that return). Rule (a): the parts do
    not interfere. Rule (b) (boundary step): a part that writes nothing commutes with a part
    whose returning paths write nothing it reads: if the other part returns, the two orders
    reach the same state and values; if it never returns, the part that writes nothing left
    no trace either way."""
    (f1, ret1), (f2, ret2) = x1, x2
    if not conflict(f1, f2):
        return False
    if not f1[1] and not meets(ret2[1], f1[0]):
        return False
    if not f2[1] and not meets(ret1[1], f2[0]):
        return False
    return True


def check(L, procs):
    E = Effects(L, procs)
    ER = Effects(L, procs, noreturn_procs(L, procs))
    EX = exiting_procs(L, procs)
    conflicts, pairs = [], [0]
    exit_stuck = [0]
    fixes, resolved, stmt_now = {}, [], [None]
    mltex = L.globals["mltexenabledp"][0]

    def refine(a, b, where, kind):
        """Two unsequenced parts that rules (a) and (b) leave in conflict. With their effects
        computed again (Refined), the order does not matter if neither part reads what the other
        writes, the first does not end the run before a part not shown clean (C-165), and every
        region both write is
        (c) a scalar global to which every write in both gives one and the same constant, or
        (d) a scalar global that nothing in the enclosing assignment reads: its value afterwards
            is the first part's or the second's. The emitted code then makes it undefined, so
            that reading it before the next write is Stuck.
        (e) If that holds only while the global mltexenabledp is false, the emitted code tests it
            and is Stuck where it is true. The assignment must not write it.
        """
        s = stmt_now[0]
        for guard in (None, mltex):
            R = Refined(E, EX, {} if guard is None else {guard: 0})
            r1, w1, c1 = R.part(a[3], E.cur)
            r2, w2, c2 = R.part(b[3], E.cur)
            exits = R.EXIT in w1 or R.EXIT in w2
            if R.EXIT in w1 and not b[2][1]:
                continue
            w1, w2 = w1 - {R.EXIT}, w2 - {R.EXIT}
            if ANY in w1 or ANY in w2 or meets(w1, r2) or meets(w2, r1):
                continue
            if any(x[0] == "p" for x in w1 | w2) and meets(w1, w2):
                continue               # a var parameter may be one of the globals both write
            undef, ok = set(), True
            for x in w1 & w2:
                scalar = x[0] == "g" and L.globals[E.gname[x[1]]][1].size == 1
                one = c1.get(x) is not None and c2.get(x) is not None and len(c1[x] | c2[x]) == 1
                if scalar and not one:
                    undef.add(x)
                ok = ok and scalar
            if not ok:
                continue
            if undef or guard is not None:
                if s is None or s[0] != "asg":
                    continue
                rs, ws, _ = R.part(lambda X, r, w: X.stmt_eff(s, r, w), E.cur)
                if exits and undef or ANY in rs or ANY in ws or undef & rs or E.lregion(s[1]) in undef:
                    continue
                if guard is not None and ("g", guard) in ws:
                    continue
                fx = fixes.setdefault(id(s), {"proc": E.cur, "undef": set(), "guard": None})
                fx["undef"] |= {x[1] for x in undef}
                fx["guard"] = fx["guard"] if guard is None else guard
            resolved.append([where, kind, ("undefined after it: " + ", ".join(sorted(E.gname[x[1]] for x in undef)))
                             if undef else "no common write" if not (w1 & w2) else "one constant",
                             "" if guard is None else "if mltexenabledp is false"])
            return True
        return False

    def both(f, part, clean):
        out = []
        for X in (E, ER):
            r, w = set(), set()
            f(X, r, w)
            out.append((r, w))
        return (out[0], out[1], (may_exit(part, EX, L), clean), f)

    def eff_e(e):
        return both(lambda X, r, w: X.expr_eff(e, r, w), e, clean_e(e))

    def eff_l(l):
        return both(lambda X, r, w: X.lval_eff(l, r, w), l, clean_l(l))

    def eff_arg(a, xt, ro=False):
        if xt:
            return both(lambda X, r, w: X.xarg_eff(a, r, w, ro), a, clean_arg(a, xt))
        return both(lambda X, r, w: X.arg_eff(a, r, w), a, clean_arg(a, xt))

    def group(kind, effs, where, node=None):
        # every pair of unsequenced parts, in PS's order (left to right, target first)
        for i in range(len(effs)):
            for j in range(i + 1, len(effs)):
                pairs[0] += 1
                if conflict2(effs[i][:2], effs[j][:2]):
                    if refine(effs[i], effs[j], where, kind):
                        continue
                    conflicts.append((where, kind, node, effs[i][0], effs[j][0]))
                    return
                # C-165: PS evaluates part i first. If i may end the run (an exit) and part j is
                # not shown clean, C may evaluate j first and trap, loop or be Stuck where PS
                # reports i's exit: rules (a) and (b) do not apply
                if effs[i][2][0] and not effs[j][2][1]:
                    exit_stuck[0] += 1
                    conflicts.append((where, kind + "/exit-before-unclean", node, effs[i][0], effs[j][0]))
                    return

    def ve(e, where):
        if not isinstance(e, tuple) or not e:
            return
        k = e[0]
        if k in ("bin", "cmp"):
            group(k, [eff_e(e[3]), eff_e(e[4])], where, e)
        elif k == "call":
            group("args", [eff_arg(a, False) for a in e[2]], where, e)
        elif k == "ext":
            group("xargs", [eff_arg(a, True, e[1] in VALUE_ARG_EXTS) for a in e[2]], where, e)
        elif k == "padd":
            group("padd", [eff_e(e[1]), eff_e(e[4])], where, e)
        elif k == "load":
            vl(e[2], where)
        for x in e[1:]:
            if isinstance(x, tuple):
                ve(x, where)
            elif isinstance(x, list):
                for y in x:
                    if isinstance(y, tuple):
                        ve(y if y[0] not in ("val", "ref", "copy", "lv") else
                           (y[2] if y[0] == "val" else ("load", "i32", y[1])), where)

    def vl(l, where):
        if l[0] == "idx":
            group("index", [eff_l(l[1]), eff_e(l[2])], where, l)
            vl(l[1], where)
            ve(l[2], where)
        elif l[0] == "pidx":
            group("pindex", [eff_e(l[1]), eff_e(l[2])], where, l)
            ve(l[1], where)
            ve(l[2], where)
        elif l[0] in ("fld", "sl"):
            vl(l[1], where)

    def vs(s, where):
        k = s[0]
        stmt_now[0] = s                       # the statement the expressions below belong to
        if k == "asg":
            group("assign", [eff_l(s[1]), eff_e(s[3])], where, s)
            vl(s[1], where)
            ve(s[3], where)
        elif k in ("pcall", "ext"):
            group("args", [eff_arg(a, k == "ext", k == "ext" and s[1] in VALUE_ARG_EXTS) for a in s[2]], where, s)
            for a in s[2]:
                if a[0] == "val":
                    ve(a[2], where)
        elif k == "seq":
            for x in s[1]:
                vs(x, where)
        elif k == "if":
            ve(s[1], where)
            vs(s[2], where)
            vs(s[3], where)
        elif k == "while":
            ve(s[1], where)
            vs(s[2], where)
        elif k == "repeat":
            vs(s[1], where)
            stmt_now[0] = s
            ve(s[2], where)
        elif k == "for":
            ve(s[4], where)
            ve(s[5], where)
            vs(s[6], where)
        elif k == "case":
            ve(s[1], where)
            for _, b in s[2]:
                vs(b, where)
            if s[3] is not None:
                vs(s[3], where)
        elif k == "write":
            group("write", [eff_e(s[1])] + [eff_e(x) for _, x in s[2]], where, s)
    for p in procs:
        E.cur = ER.cur = p["id"]
        vs(p["body"], p["name"])
    return conflicts, pairs[0], fixes, resolved
