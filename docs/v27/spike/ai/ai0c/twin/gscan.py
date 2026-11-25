# Version 13 (review 12; G is EVIDENCE of what the decision spans assign, ROOTS below), on version
# 12's scan (review 11, R11F-3; part 2 took param_stack and param_ptr out of the input state): G,
# the globals and eqtb entries that pdfTeX's layout decisions (D1-D3) and their spans assign, with a
# RECALL check: the scan fails (exit 1) when a ":=" inside a scanned body is blanked by the
# cleaner without a reason a second, independent lexer confirms, or is left unparsed.
#   python3 -I -S gscan.py <pdftex.web> <outdir>   (version 21, fix part: build.sh runs every python3 with -I -S)
# METHOD (so a reader can redo it):
#  1. LEXING, as TANGLE reads WEB (tangle.web's get_next and skip_comment). pdftex.web is
#     split into sections (a line starting "@ " or "@*", or a lone "@"). A section's TeX part
#     runs to its first "@d"/"@f" (definition part) or "@p"/"@<name@>=" (Pascal part); the
#     TeX part is not code. In the definition and Pascal parts, in this order of precedence:
#     control texts "@:..@>", "@^..@>", "@...@>", "@t..@>", "@=..@>" and module names
#     "@<..@>" are blanked FIRST (they may hold braces and quotes); "{...}" comments are
#     blanked with TANGLE's rules (braces nest, "\x" and "@x" skip the next character);
#     strings "..." and '...' (doubled quotes inside) become the number 0; "@'" and '@"'
#     constants become 0; "@{...@}" in Pascal text is a Pascal comment in TANGLE's output
#     (dead code) and so is "debug ... gubed" (pdftex.web l.436-437; web2c's tex.ch makes it
#     ifdef('TEXMF_DEBUG'), which web2c/splitup.c does not define); "stat ... tats" and
#     "init ... tini" are KEPT (splitup.c l.118 and l.139 define STAT and INITEX for pdfTeX);
#     "@&" pastes tokens; the other "@x" codes are formatting.
#  2. MACROS. Every "@d name==body", "@d name(#)==body" and "@d name=number" of every
#     definition part, the body running to the next "@d"/"@f" or the Pascal part (so a
#     multi-line body is whole). A body is MACRO-EXPANDED at its uses, with "#" replaced by
#     the argument and "@&" pasted, rescanning the result, as TANGLE does. So "incr(x)" is
#     "x:=x+1", "link(p):=q" is "mem[p].hh.rh:=q", "font_id_text(k):=t" is
#     "hash[font_id_base+k].rh:=t", "prev_graf:=0" is "cur_list.pg_field:=0", and a macro
#     that calls a procedure ("print_err", "dvi_out") calls it.
#  3. MODULES AND BODIES. A module's code is the concatenation of every section that defines
#     it ("@<name@>=", a name ending "..." resolved as the unique full name it prefixes). A
#     procedure's (or function's) body is its section's code from its header to the next
#     header there; every module it names is spliced in at the reference, recursively
#     (a module whose code declares procedures is a declaration, not spliced). An unresolved
#     module name inside a scanned body FAILS the scan.
#  4. ROOTS are the decision spans' routines (since version 13; version 12's were every layout
#     routine, l.505 below); the LAYOUT CLOSURE adds every procedure or function a
#     macro-expanded body names, recursively, but those in STOP (the allocator: twin's clause
#     (i)) and those in INPUT (the scanner and expander, which the closure reaches through
#     error's interaction branch; version 12's roots reached them also through fin_align's
#     display end and ship_out's \write, \special and late-literal expansion). The INPUT
#     routines it reaches start a second closure, the INPUT SIDE,
#     reported apart: [L] marks a global the layout closure assigns, [I] one only the input
#     side assigns.
#  5. ASSIGNMENTS. In each macro-expanded body, every ":=" is parsed: its left side is an
#     identifier followed by any number of "[...]" (nested), ".field" and "^"; the head
#     identifier is the routine's function result, a parameter or local (declared in its
#     header or its declarations, which may come from "@<Local variables...@>"), or a global
#     (declared in a "@<Global variables@>" module); anything else FAILS the scan (unparsed).
#     Also: an argument passed to a "var" parameter of a pdftex.web procedure (a_open_in,
#     input_ln, reverse, ...), and the file argument of Pascal's I/O procedures (reported
#     apart, as file state). A head that came from the body of an allocator macro in STOP
#     (fast_get_avail, free_avail) is an allocation effect (version 12's twin clause (i)), not G.
#     Writes to mem (node-list and token-list contents) are counted, not listed.
#     eqtb sites: every eq_define, eq_word_define, geq_define, geq_word_define call (define
#     and word_define are macros for them) with its location argument, every "eqtb[...]"
#     left side, and e-TeX's sparse-array definers sa_def, sa_w_def, gsa_def, gsa_w_def
#     (registers above 255, held in mem).
#  6. RECALL CHECK. For every line of every scanned body, every ":=" of the raw line is
#     either kept by the cleaner and parsed (step 5), or blanked; a blanked one must also be
#     non-code for lexer B (a separate, regex-driven implementation of step 1), and the two
#     lexers must agree on every ":=" of the whole file. The number of lines checked is
#     printed and must be at least RECALL_FLOOR, so a scan that matched nothing fails.
#  7. Output: for each global, the routines that assign it and the pdftex.web lines (the line
#     of the assigned head), with the INPUT STATE marked (version 12's alignment fixed it;
#     since version 13 G is evidence of what the layout routines assign, AI0c.v §3).
import re, sys, os, json, collections, hashlib, bisect

W, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
T = open(W, encoding='latin-1').read()
L = T.split('\n')
N = len(L)
OFF = [0] * (N + 1)
for k in range(N):
    OFF[k + 1] = OFF[k] + len(L[k]) + 1
def line_of(pos): return bisect.bisect_right(OFF, pos) - 1   # 0-based
LOG = []
def warn(msg): LOG.append(msg)

# ---------------------------------------------------------------- 1. lexer A (state machine)
starts = [k for k, l in enumerate(L) if l.startswith('@ ') or l.startswith('@*') or l == '@' or l.startswith('@\t')]
starts.append(N)
SECS = []   # dict(a, b: lines; s, e: offsets; tex_end, code, mod, defs)
C = [ch if ch == '\n' else ' ' for ch in T]
SPAN = []   # (kind, s, e)
MODREF = []  # (offset, raw name) references in definition and Pascal parts
IDCH = set('ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_')
def norm(n): return ' '.join(n.split())

def tex_end(s, e):
    """end of a section's TeX part: (kind, offset) of its first @d/@f, @p or @<..@>=."""
    i = s
    while i < e:
        j = T.find('@', i, e)
        if j < 0 or j + 1 >= e: return None
        c = T[j + 1]
        if c == '@': i = j + 2; continue
        if c in 'dDfF': return ('def', j)
        if c in 'pP': return ('code', j)
        if c == '<':
            k = T.find('@>', j + 2, e)
            if k < 0: warn('unterminated module name at l.%d' % (line_of(j) + 1)); return None
            if T[k + 2:k + 3] == '=' and T[k + 3:k + 4] != '=': return ('code', j)
            i = k + 2; continue
        if c in ':^.t=':
            k = T.find('@>', j + 2, e); i = (k + 2) if k >= 0 else e; continue
        i = j + 2
    return None

def skip_comment(i, e):
    """i just after '{'; returns the offset just after the matching '}' (tangle's skip_comment)."""
    bal = 0
    while i < e:
        c = T[i]; i += 1
        if c == '@':
            if i < e and T[i] not in ' \t*zZ\n': i += 1
        elif c == '\\' and i < e and T[i] != '@': i += 1
        elif c == '{': bal += 1
        elif c == '}':
            if bal == 0: return i
            bal -= 1
    warn('comment not closed in its section, from l.%d' % (line_of(i) + 1))
    return e

def blank(s, e):
    for q in range(s, e):
        if T[q] != '\n': C[q] = ' '

def lex_pascal(s, e, sec):
    i = s; mode = 'def'; meta = []; cur_def = None
    def close_def(at):
        nonlocal cur_def
        if cur_def is not None:
            sec['defs'].append((cur_def, at)); cur_def = None
    while i < e:
        ch = T[i]
        if ch == '@':
            c = T[i + 1] if i + 1 < e else ''
            if c == '@': blank(i, i + 2); i += 2; continue
            if c in 'dDfF':
                if mode != 'def': warn('@d in Pascal part at l.%d' % (line_of(i) + 1))
                close_def(i); blank(i, i + 2); cur_def = (c.lower(), i + 2); i += 2; continue
            if c in 'pP':
                close_def(i); mode = 'code'; sec['code'] = i; blank(i, i + 2); i += 2; continue
            if c == '<':
                k = T.find('@>', i + 2, e)
                if k < 0: warn('unterminated module name l.%d' % (line_of(i) + 1)); blank(i, e); return
                SPAN.append(('modname', i, k + 2)); blank(i, k + 2)
                if T[k + 2:k + 3] == '=' and T[k + 3:k + 4] != '=':
                    if mode == 'code': warn('module definition inside Pascal part l.%d' % (line_of(i) + 1))
                    close_def(i); mode = 'code'; sec['code'] = i; sec['mod'] = norm(T[i + 2:k])
                    C[k + 2] = ' '; i = k + 3; continue
                MODREF.append((i, T[i + 2:k], 'dead' if meta else mode))
                i = k + 2; continue
            if c in ':^.t=':
                k = T.find('@>', i + 2, e)
                if k < 0: warn('unterminated control text l.%d' % (line_of(i) + 1)); k = e - 2
                SPAN.append(('control', i, k + 2)); blank(i, k + 2); i = k + 2; continue
            if c in '\'"':
                j = i + 2
                digs = '01234567' if c == "'" else '0123456789ABCDEFabcdef'
                while j < e and T[j] in digs: j += 1
                blank(i, j)
                if not meta: C[i] = '0'
                i = j; continue
            if c == '{':
                blank(i, i + 2)
                if mode == 'code': meta.append(i)
                i += 2; continue
            if c == '}':
                blank(i, i + 2)
                if mode == 'code':
                    if meta:
                        s0 = meta.pop()
                        if not meta: SPAN.append(('meta', s0, i + 2))
                    else: warn('@} without @{ at l.%d' % (line_of(i) + 1))
                i += 2; continue
            if c == '&':
                if meta: blank(i, i + 2)
                else: C[i] = C[i + 1] = '\x01'
                i += 2; continue
            if c == '$':
                blank(i, i + 2)
                if not meta: C[i] = '0'
                i += 2; continue
            blank(i, i + 2); i += 2; continue
        if ch == '{':
            j = skip_comment(i + 1, e); SPAN.append(('comment', i, j)); blank(i, j); i = j; continue
        if ch == '"' or ch == "'":
            j = i + 1
            while True:
                k = T.find(ch, j, e)
                nl = T.find('\n', j, e)
                if k < 0 or (0 <= nl < k):
                    warn('string not closed on its line l.%d' % (line_of(i) + 1)); k = (nl if nl >= 0 else e) - 1; break
                if T[k + 1:k + 2] == ch: j = k + 2; continue
                break
            SPAN.append(('string', i, k + 1)); blank(i, k + 1)
            if not meta: C[i] = '0'
            i = k + 1; continue
        if ch == '}':
            warn('stray } at l.%d' % (line_of(i) + 1)); i += 1; continue
        if ch in IDCH and (i == 0 or T[i - 1] not in IDCH):
            j = i
            while j < e and T[j] in IDCH: j += 1
            w = T[i:j]
            # the name right after @d is the macro's name, never a keyword use
            just_def = cur_def is not None and T[cur_def[1]:i].strip() == ''
            if mode == 'code' and not just_def and w == 'debug':
                meta.append(i); i = j; continue
            if mode == 'code' and not just_def and w == 'gubed':
                if meta:
                    s0 = meta.pop()
                    if not meta: SPAN.append(('meta', s0, j))
                else: warn('gubed without debug l.%d' % (line_of(i) + 1))
                i = j; continue
            if not just_def and w in ('stat', 'tats', 'init', 'tini'):
                i = j; continue
            if not meta:
                for q in range(i, j): C[q] = T[q]
            i = j; continue
        if not meta and ch != '\n': C[i] = ch
        i += 1
    close_def(e)
    if meta: warn('dead code not closed in section at l.%d' % (line_of(s) + 1))

for a, b in zip(starts, starts[1:]):
    s, e = OFF[a], OFF[b] if b < N else len(T)
    sec = {'a': a, 'b': b, 's': s, 'e': e, 'code': None, 'mod': None, 'defs': []}
    mark = 1 if L[a] == '@' else 2
    te = tex_end(s + mark, e)
    if te is not None:
        sec['tex_end'] = te[1]
        SPAN.append(('tex', s, te[1]))
        lex_pascal(te[1], e, sec)
    else:
        sec['tex_end'] = e
        SPAN.append(('tex', s, e))
    SECS.append(sec)
CT = ''.join(C)
CL = CT.split('\n')
assert len(CL) == N

# ---------------------------------------------------------------- 1b. lexer B (regex-driven)
def lexer_b():
    """Return the set of offsets of every ':=' that is Pascal code (not blanked), by an
    implementation that shares no code with lexer A: regex tokens over each section."""
    code_assign = set()
    secre = re.compile(r'^(?:@ |@\*|@$|@\t)', re.M)
    bounds = [m.start() for m in secre.finditer(T)] + [len(T)]
    tex_tok = re.compile(r'@@|@<(?:(?!@>).)*@>=(?!=)|@<(?:(?!@>).)*@>|@[:^.t=](?:(?!@>).)*@>|@[dDfFpP]|@.', re.S)
    pas_tok = re.compile(r'''(?P<at2>@@)|(?P<mod>@<(?:(?!@>).)*@>(?P<def>=(?!=))?)|(?P<ctl>@[:^.t=](?:(?!@>).)*@>)
        |(?P<num>@'[0-7]*|@"[0-9A-Fa-f]*)|(?P<mo>@\{)|(?P<mc>@\})|(?P<dp>@[dDfF])|(?P<pp>@[pP])|(?P<at>@[^\n])
        |(?P<s1>"(?:[^"\n]|"")*")|(?P<s2>'(?:[^'\n]|'')*')|(?P<cm>\{)|(?P<asg>:=)
        |(?P<id>[A-Za-z_][A-Za-z0-9_]*)|(?P<oth>[^@"'{:A-Za-z_]+|.)''', re.S | re.X)
    cm_tok = re.compile(r'\\[^@]|@[^ \t*zZ\n]|[{}]|[^\\@{}]+|.', re.S)
    for s, e in zip(bounds, bounds[1:]):
        start = None
        for m in tex_tok.finditer(T, s + 1, e):
            t = m.group(0)
            if t[:2] in ('@d', '@D', '@f', '@F', '@p', '@P') or (t.startswith('@<') and t.endswith('@>=')):
                start = m.start(); break
        if start is None: continue
        pos = start; code = False; dead = 0; after_d = False
        while pos < e:
            m = pas_tok.match(T, pos, e)
            g = m.lastgroup
            if g == 'cm':
                q = m.end(); depth = 0
                while q < e:
                    mm = cm_tok.match(T, q, e); q = mm.end(); t = mm.group(0)
                    if t == '{': depth += 1
                    elif t == '}':
                        if depth == 0: break
                        depth -= 1
                pos = q; continue
            if g == 'mod' and m.group('def'): code = True
            elif g == 'pp': code = True
            elif g == 'dp': after_d = True; pos = m.end(); continue
            elif g == 'mo' and code: dead += 1
            elif g == 'mc' and code and dead: dead -= 1
            elif g == 'id':
                w = m.group(0)
                if code and not after_d and w == 'debug': dead += 1
                elif code and not after_d and w == 'gubed' and dead: dead -= 1
            elif g == 'asg' and not dead: code_assign.add(m.start())
            if g not in ('oth',) or m.group(0).strip(): after_d = False
            pos = m.end()
    return code_assign

# ---------------------------------------------------------------- 2. tokens and macros
TOKRE = re.compile(r'\x01\x01|[A-Za-z_][A-Za-z0-9_]*|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|:=|\.\.|<>|<=|>=|==|[^\s\x01]')
def isid(t): return t[:1].isalpha() or t[:1] == '_'
def toks(s, e):
    return [(m.group(0), m.start()) for m in TOKRE.finditer(CT, s, e)]
MAC = {}   # name -> dict(param, numeric, body tokens [(text, off)], line)
for sec in SECS:
    for (kind, bs), be in sec['defs']:
        if kind != 'd': continue
        m = re.match(r'\s*([A-Za-z_][A-Za-z0-9_]*)\s*(\(\s*#\s*\))?\s*(==|=)', CT[bs:be])
        if not m:
            warn('unparsed @d at l.%d' % (line_of(bs) + 1)); continue
        nm = m.group(1)
        if nm in MAC: warn('macro %s defined twice (l.%d, l.%d)' % (nm, MAC[nm]['line'], line_of(bs) + 1)); continue
        MAC[nm] = {'param': bool(m.group(2)), 'numeric': m.group(3) == '=',
                   'body': toks(bs + m.end(), be), 'line': line_of(bs) + 1}

# Names pdftex.web uses but does not define: web2c's tex.ch defines them, and pdfTeX is built
# from pdftex.web with tex.ch0, tex.ch, tex.ch1 and tex.pch tied in (pdftexdir/change-files.txt).
# This scan reads pdftex.web alone, so it takes these few definitions from tex.ch, cited; the
# recall check is what found them (an unparsed left side).
EXT_MACROS = {   # tex.ch (sha256 590880e6...) l.2406-2407
  'orig_char_info_end': (True, '#].qqqq', 'tex.ch l.2406'),
  'orig_char_info': (True, 'font_info[char_base[#]+orig_char_info_end', 'tex.ch l.2407'),
}
EXT_GLOBALS = {'expand_depth_count': 'tex.ch l.4782'}
for nm, (par, body, where) in EXT_MACROS.items():
    if nm not in MAC:
        MAC[nm] = {'param': par, 'numeric': False, 'line': where,
                   'body': [(m.group(0), -1) for m in TOKRE.finditer(body)]}
# ---------------------------------------------------------------- globals (declarations)
mods = collections.defaultdict(list)   # full name -> [(s, e)] code ranges
fullnames = set()
for off, nm, mode in MODREF:
    n = norm(nm)
    if not n.endswith('...'): fullnames.add(n)
for sec in SECS:
    if sec['mod'] and not sec['mod'].endswith('...'): fullnames.add(sec['mod'])
def resolve(n):
    n = norm(n)
    if n.endswith('...'):
        p = n[:-3]
        c = [f for f in fullnames if f.startswith(p)]
        if len(c) == 1: return c[0]
        return None
    return n if n in fullnames else None
for sec in SECS:
    if sec['code'] is not None and sec['mod']:
        r = resolve(sec['mod'])
        if r is None: warn('module definition name unresolved: %s' % sec['mod']); continue
        mods[r].append((sec['code'], sec['e']))
pcode = [(sec['code'], sec['e']) for sec in SECS if sec['code'] is not None and not sec['mod']]
glob = {}; gtype = {}
for full, rngs in mods.items():
    if full.startswith('Global variables'):
        for (x, y) in rngs:
            tk = toks(x, y); i = 0
            # declarations "a, b, c : type ;"
            while i < len(tk):
                j = i; names = []
                while j < len(tk) and isid(tk[j][0]) and j + 1 < len(tk) and tk[j + 1][0] in (',', ':'):
                    names.append(tk[j]); j += 1
                    if tk[j][0] == ':': break
                    j += 1
                if names and j < len(tk) and tk[j][0] == ':':
                    k = j + 1
                    while k < len(tk) and tk[k][0] != ';': k += 1
                    ty = ' '.join(t for t, o in tk[j + 1:k])
                    for t, o in names:
                        glob.setdefault(t, line_of(o) + 1); gtype.setdefault(t, ty)
                    i = k + 1
                else:
                    i += 1
for g, where in EXT_GLOBALS.items():
    if g not in glob: glob[g] = 0; gtype[g] = 'integer'
FILETYPES = re.compile(r'\b(alpha_file|byte_file|word_file|file|text)\b')

# ---------------------------------------------------------------- 3. procedures and bodies
def is_decl_module(r):
    for (x, y) in mods.get(r, []):
        for t, o in toks(x, y):
            if t in ('procedure', 'function'): return True
    return False
DECLMOD = {r for r in mods if is_decl_module(r)}
procs = {}   # name -> (s, e)
for rngs in list(mods.values()) + [[p] for p in pcode]:
    for (x, y) in rngs:
        tk = toks(x, y); hs = []
        for i, (t, o) in enumerate(tk):
            if t in ('procedure', 'function') and i + 1 < len(tk) and isid(tk[i + 1][0]):
                # forward declaration: "...; forward;"
                d = 0; j = i + 2
                while j < len(tk):
                    if tk[j][0] == '(': d += 1
                    elif tk[j][0] == ')': d -= 1
                    elif tk[j][0] == ';' and d == 0: break
                    j += 1
                if j + 1 < len(tk) and tk[j + 1][0] == 'forward': continue
                hs.append((o, tk[i + 1][0]))
        for j, (o, nm) in enumerate(hs):
            e = hs[j + 1][0] if j + 1 < len(hs) else y
            if nm in procs and procs[nm] != (o, e):
                warn('procedure %s found twice (l.%d, l.%d)' % (nm, line_of(procs[nm][0]) + 1, line_of(o) + 1))
            if nm not in procs or procs[nm][1] - procs[nm][0] < e - o:
                procs[nm] = (o, e)
REFS_AT = collections.defaultdict(list)
for off, nm, mode in MODREF:
    if mode != 'dead': REFS_AT[off] = nm
REF_OFFS = sorted(REFS_AT)
UNRESOLVED = collections.defaultdict(set)
SKIPPED_DECL = collections.defaultdict(set)
def body_tokens(s, e, path, who):
    """tokens of [s, e) with every module reference spliced in, recursively; also the set of
    lines covered."""
    res = []; lines = set()
    i0 = bisect.bisect_left(REF_OFFS, s); pos = s
    refs = [r for r in REF_OFFS[i0:bisect.bisect_left(REF_OFFS, e)]]
    for r in refs + [e]:
        res += toks(pos, r)
        lines.update(range(line_of(pos), line_of(max(pos, r - 1)) + 1))
        if r == e: break
        nm = REFS_AT[r]; rn = resolve(nm)
        endr = T.find('@>', r) + 2
        pos = endr
        if rn is None or rn not in mods:
            UNRESOLVED[who].add((line_of(r) + 1, norm(nm))); continue
        if rn in DECLMOD or rn.startswith('Global variables'):
            SKIPPED_DECL[who].add(rn); continue
        if rn in path:
            warn('module recursion %s' % rn); continue
        for (x, y) in mods[rn]:
            t2, l2 = body_tokens(x, y, path | {rn}, who)
            res += t2; lines |= l2
    return res, lines

# macro expansion: a token is (text, origin offset, depth, src) where src is None for a token
# of the body itself, else the name of the outermost macro whose body produced it
STOP = set('''get_node free_node get_avail flush_list flush_node_list free_avail fast_get_avail
  delete_glue_ref delete_token_ref add_glue_ref add_token_ref new_spec sort_avail
  check_mem search_mem confusion overflow succumb fatal_error'''.split())
def expand(tk):
    out = []; stack = [(t, o, 0, None) for t, o in reversed(tk)]; n = 0
    while stack:
        t, o, d, src = stack.pop()
        if isid(t) and t in MAC and not MAC[t]['numeric'] and d < 64:
            m = MAC[t]; n += 1
            if n > 2000000: raise SystemExit('macro expansion runaway')
            # src: (outermost macro, the STOP macro it passes through or None)
            src2 = (src[0] if src is not None else t,
                    (src[1] if src is not None and src[1] else (t if t in STOP else None)))
            if m['param']:
                if not stack or stack[-1][0] != '(':
                    out.append((t, o, d, src)); continue
                stack.pop(); arg = []; dep = 1
                while stack:
                    u = stack.pop()
                    if u[0] == '(': dep += 1
                    elif u[0] == ')':
                        dep -= 1
                        if dep == 0: break
                    arg.append(u)
                body = []
                for bt, bo in m['body']:
                    if bt == '#': body += arg
                    else: body.append((bt, o, d + 1, src2))
            else:
                body = [(bt, o, d + 1, src2) for bt, bo in m['body']]
            # paste "@&"
            if any(x[0] == '\x01\x01' for x in body):
                pb = []
                for x in body:
                    if x[0] == '\x01\x01': pb.append(x); continue
                    if pb and pb[-1][0] == '\x01\x01' and len(pb) >= 2:
                        pb.pop(); y = pb.pop(); pb.append((y[0] + x[0], y[1], y[2], y[3]))
                    else: pb.append(x)
                body = pb
            stack.extend(reversed(body))
        else:
            out.append((t, o, d, src))
    return out

# parameters, var parameters and locals of a routine, from its spliced (unexpanded) tokens
def decls(name, tk):
    params, varpos, locs = set(), [], set()
    vartypes = []
    i = 0
    while i < len(tk) and tk[i][0] not in ('procedure', 'function'): i += 1
    i += 2
    if i < len(tk) and tk[i][0] == '(':
        d = 1; j = i + 1; grp = []; isvar = False; pos = 0
        while j < len(tk) and d:
            t = tk[j][0]
            if t == '(': d += 1
            elif t == ')': d -= 1
            if d == 0: break
            if t == 'var' and not grp: isvar = True
            elif t == ':' and d == 1:
                ty = tk[j + 1][0] if j + 1 < len(tk) else ''
                for g in grp:
                    params.add(g)
                    if isvar: varpos.append(pos); vartypes.append(ty)
                    pos += 1
                grp = []
                while j < len(tk) and not (tk[j][0] == ';' or (tk[j][0] == ')' and d == 1)): j += 1
                isvar = False
                if j < len(tk) and tk[j][0] == ')': continue
            elif isid(t) and d == 1: grp.append(t)
            j += 1
        i = j
    while i < len(tk) and tk[i][0] != 'begin':
        t = tk[i][0]
        if isid(t) and i + 1 < len(tk) and tk[i + 1][0] in (',', ':'): locs.add(t)
        i += 1
    VARTYPE[name] = vartypes
    return params, varpos, locs
VARTYPE = {}

# version 13, part 3 (brief §2; review 12, R12T-2): the DECISION SPANS' routines only, D1
# line_break (whose span includes post_line_break) and D3 vert_break; D2's choice is code
# inside build_page, read by hand (AI0c.v, twinD's comment). What runs after a decision
# returns (fire_up, the output routine, ship_out) is the run's own computation from it, which
# no twin clause reads. Version 12's roots (line_break build_page fire_up vsplit vert_break
# prune_page_top freeze_page_specs hpack vpackage append_to_vlist mlist_to_hlist app_display
# fin_align init_span fin_col fin_row init_row init_col ship_out) were the layout routines and
# everything downstream. ROOTS, STOP and INPUT are pinned by twin/G.roots, which build.sh
# compares with G.txt's header, and precision_check.py checks the closure against them.
ROOTS = '''line_break vert_break'''.split()
INPUT = set('''get_next get_token get_x_token x_token expand macro_call main_control
  prefixed_command do_assignments scan_toks back_input begin_token_list end_token_list'''.split())
BODY = {}
def body(p):
    if p not in BODY:
        s, e = procs[p]
        tk, lines = body_tokens(s, e, frozenset(), p)
        BODY[p] = {'raw': tk, 'lines': lines, 'exp': expand(tk), 'decl': decls(p, tk)}
    return BODY[p]
parent = {}
def closure(roots, stop):
    seen = set(); order = []; q = collections.deque((r, None) for r in roots)
    while q:
        p, par = q.popleft()
        if p in seen or p not in procs: continue
        seen.add(p); order.append(p)
        if p not in parent: parent[p] = par   # the layout closure's path is kept
        for t, o, d, src in body(p)['exp']:
            if t in procs and t not in seen and t not in stop: q.append((t, (p, line_of(o) + 1)))
    return order
order = closure(ROOTS, STOP | INPUT)
lay = set(order)
reached_in = sorted({t for p in order for t, o, d, src in body(p)['exp'] if t in INPUT})
order_in = [p for p in closure(reached_in, STOP) if p not in lay]
group = {p: 'layout' for p in order}
group.update({p: 'input' for p in order_in})
order = order + order_in
VARP = {}
for p in procs:
    s, e = procs[p]
    tk = toks(s, min(e, s + 4000))
    pr, vp, lc = decls(p, tk)
    if vp: VARP[p] = vp
IOPROC = {'get', 'put', 'reset', 'rewrite', 'write', 'write_ln', 'read', 'read_ln', 'break', 'break_in', 'close', 'erstat'}
EQDEF = {'eq_define', 'eq_word_define', 'geq_define', 'geq_word_define', 'sa_def', 'sa_w_def', 'gsa_def', 'gsa_w_def'}

# ---------------------------------------------------------------- 5. assignments
G = collections.defaultdict(lambda: collections.defaultdict(set))
GV = collections.defaultdict(collections.Counter)      # global -> how (asg, varparam)
EQ = collections.defaultdict(lambda: collections.defaultdict(set))
IO = collections.defaultdict(lambda: collections.defaultdict(set))
IOHOW = collections.defaultdict(set)
MEMW = collections.Counter(); ALLOCW = collections.defaultdict(lambda: collections.defaultdict(set))
LOCALW = collections.Counter()
ALLOCBY = collections.defaultdict(set)
UNPARSED = []
PARSED_RAW = set()    # offsets of raw ':=' tokens parsed
MACRO_ASG = collections.Counter()
SHADOW = collections.defaultdict(set)
def lv_back(ex, i):
    """ex[i] is ':='; return index of the head identifier of its left side, or None."""
    j = i - 1
    while j >= 0:
        t = ex[j][0]
        if t == ']':
            d = 0
            while j >= 0:
                if ex[j][0] == ']': d += 1
                elif ex[j][0] == '[':
                    d -= 1
                    if d == 0: break
                j -= 1
            j -= 1; continue
        if t == '^': j -= 1; continue
        if isid(t):
            if j >= 1 and ex[j - 1][0] == '.': j -= 2; continue
            return j
        return None
    return None
def lv_fwd(arg):
    """arg is a token list; return the head index if the whole list is a variable access."""
    if not arg or not isid(arg[0][0]): return None
    j = 1
    while j < len(arg):
        t = arg[j][0]
        if t == '[':
            d = 0
            while j < len(arg):
                if arg[j][0] == '[': d += 1
                elif arg[j][0] == ']':
                    d -= 1
                    if d == 0: break
                j += 1
            j += 1; continue
        if t == '.' and j + 1 < len(arg) and isid(arg[j + 1][0]): j += 2; continue
        if t == '^': j += 1; continue
        return None
    return 0
def classify(p, head, params, locs):
    if head == p: return 'result'
    if head in params or head in locs:
        if head in glob: SHADOW[head].add(p)
        return 'local'
    if head in glob: return 'global'
    return None
def record(p, kind, ex, hi, lo, hi_end, how):
    head, ho, hd, hsrc = ex[hi]
    ln = line_of(ho) + 1
    if kind == 'result' or kind == 'local': LOCALW[p] += 1; return
    if head == 'mem': MEMW[p] += 1; return
    if hsrc is not None and hsrc[1]:
        ALLOCW[head][p].add(ln); ALLOCBY[head].add(hsrc[1]); return
    if head == 'eqtb':
        site = ' '.join(t for t, o, d, s in ex[hi:hi_end])
        EQ[site][p].add(ln)
    G[head][p].add(ln); GV[head][how] += 1
def args_of(ex, i):
    """ex[i] is '(' ; return (list of arg token lists, index of ')')."""
    d = 0; j = i; args = [[]]
    while j < len(ex):
        t = ex[j][0]
        if t in ('(', '['): d += 1
        elif t in (')', ']'): d -= 1
        if d == 0: return args, j
        if t == ',' and d == 1: args.append([])
        elif not (j == i): args[-1].append(ex[j])
        j += 1
    return args, j
PNAMES = {}
for q in VARP:
    s0, e0 = procs[q]; tk0 = toks(s0, min(e0, s0 + 4000)); i0 = 0
    while i0 < len(tk0) and tk0[i0][0] not in ('procedure', 'function'): i0 += 1
    names = []; j0 = i0 + 3; d0 = 1; grp0 = []
    while j0 < len(tk0) and d0:
        t0 = tk0[j0][0]
        if t0 == '(': d0 += 1
        elif t0 == ')': d0 -= 1
        if d0 == 0: break
        if t0 == ':' and d0 == 1:
            names += grp0; grp0 = []
            while j0 < len(tk0) and tk0[j0][0] not in (';', ')'): j0 += 1
            if tk0[j0][0] == ')': continue
        elif isid(t0) and t0 != 'var' and d0 == 1: grp0.append(t0)
        j0 += 1
    PNAMES[q] = names
MODVAR = {q: set() for q in VARP}
changed = True
while changed:
    changed = False
    for q in VARP:
        exq = expand(body_tokens(*procs[q], frozenset(), q)[0])
        vnames = {PNAMES[q][k]: k for k in VARP[q] if k < len(PNAMES[q])}
        for i, (t, o, d, src) in enumerate(exq):
            hit = None
            if t == ':=':
                hi = lv_back(exq, i) if 'lv_back' in globals() else None
                if hi is not None and exq[hi][0] in vnames: hit = exq[hi][0]
            elif i + 1 < len(exq) and exq[i + 1][0] == '(' and (t in IOPROC or t in VARP):
                if i >= 1 and exq[i - 1][0] in ('procedure', 'function'): continue
                args, _ = args_of(exq, i + 1) if 'args_of' in globals() else ([], 0)
                idx = [0] if t in IOPROC else sorted(MODVAR.get(t, ()))
                for k in idx:
                    if k < len(args) and args[k] and args[k][0][0] in vnames: hit = args[k][0][0]
            if hit is not None and vnames[hit] not in MODVAR[q]:
                MODVAR[q].add(vnames[hit]); changed = True
for p in order:
    B = body(p); ex = B['exp']; params, varpos, locs = B['decl']
    for i, (t, o, d, src) in enumerate(ex):
        if t == ':=':
            hi = lv_back(ex, i)
            if hi is None:
                UNPARSED.append((p, line_of(o) + 1, ' '.join(x[0] for x in ex[max(0, i - 8):i + 1]), src)); continue
            kind = classify(p, ex[hi][0], params, locs)
            if kind is None:
                UNPARSED.append((p, line_of(o) + 1, ' '.join(x[0] for x in ex[hi:i + 1]), src)); continue
            if src is None: PARSED_RAW.add(o)
            else: MACRO_ASG[src[0]] += 1
            record(p, kind, ex, hi, hi, i, 'asg' if src is None else 'macro:' + src[0])
        elif i + 1 < len(ex) and ex[i + 1][0] == '(' and (t in VARP or t in IOPROC or t in EQDEF):
            if i >= 1 and ex[i - 1][0] in ('procedure', 'function'): continue
            args, close = args_of(ex, i + 1)
            if t in EQDEF:
                site = ' '.join(x[0] for x in args[0])
                EQ[site][p].add(line_of(o) + 1)
            if t in VARP:
                for k, ty in zip(VARP[t], VARTYPE.get(t, [])):
                    if k not in MODVAR.get(t, ()): continue      # passed by reference, never changed
                    if FILETYPES.search(ty) and k < len(args):
                        a = args[k]; h = lv_fwd(a)
                        if h is not None and classify(p, a[h][0], params, locs) == 'global':
                            IO[a[h][0]][p].add(line_of(a[h][1]) + 1)
                            IOHOW[a[h][0]].add('var parameter of ' + t)
                            continue
                        if h is not None and classify(p, a[h][0], params, locs) in ('local', 'result'): continue
                    if k < len(args):
                        h = lv_fwd(args[k])
                        if h is None: UNPARSED.append((p, line_of(o) + 1, 'var arg of %s: %s' % (t, ' '.join(x[0] for x in args[k])), src)); continue
                        a = args[k]; kind = classify(p, a[h][0], params, locs)
                        if kind is None: UNPARSED.append((p, line_of(o) + 1, 'var arg of %s: %s' % (t, ' '.join(x[0] for x in a)), src)); continue
                        record(p, kind, a, h, h, len(a), 'varparam:' + t)
            if t in IOPROC and args and args[0]:
                a = args[0]; h = lv_fwd(a)
                if h is not None and classify(p, a[h][0], params, locs) == 'global' and FILETYPES.search(gtype.get(a[h][0], '')):
                    IO[a[h][0]][p].add(line_of(o) + 1); IOHOW[a[h][0]].add(t)
                if t in ('read', 'read_ln'):
                    for a in args[1:]:
                        h = lv_fwd(a)
                        if h is not None:
                            kind = classify(p, a[h][0], params, locs)
                            if kind: record(p, kind, a, h, h, len(a), 'read')

# ---------------------------------------------------------------- 6. recall check
CODE_B = lexer_b()
CODE_A = {m.start() for m in re.finditer(':=', CT)}
disagree = sorted(CODE_A ^ CODE_B)
SPAN.sort(key=lambda x: x[1])
SPAN_S = [s for k, s, e in SPAN]
def kind_at(pos):
    i = bisect.bisect_right(SPAN_S, pos) - 1; best = None
    while i >= 0 and i >= bisect.bisect_right(SPAN_S, pos) - 400:
        k, s, e = SPAN[i]
        if s <= pos < e and (best is None or e - s < best[2] - best[1]): best = (k, s, e)
        i -= 1
    return best[0] if best else 'none'
checked_lines = set(); raw_n = 0; kept_n = 0; blanked = collections.Counter(); blank_list = []
fail_blank = []; fail_kept = []
for p in order:
    for k in sorted(BODY[p]['lines']):
        for m in re.finditer(':=', L[k]):
            pos = OFF[k] + m.start(); raw_n += 1; checked_lines.add(k)
            if CT[pos:pos + 2] == ':=':
                kept_n += 1
                if pos not in PARSED_RAW: fail_kept.append((p, k + 1, L[k].strip()))
            else:
                kd = kind_at(pos)
                blanked[kd] += 1; blank_list.append((p, k + 1, kd, L[k].strip()))
                if pos in CODE_B or kd in ('none', 'tex'): fail_blank.append((p, k + 1, kd, L[k].strip()))
RECALL_FLOOR = 1000
unres = sorted((p, x) for p in order for x in UNRESOLVED.get(p, ()))
ok = (not disagree and not fail_blank and not fail_kept and not UNPARSED and not unres
      and len(checked_lines) >= RECALL_FLOOR)

# ---------------------------------------------------------------- 7. input state and output
# The input state version 12's twin alignment fixed (version 13 has none): what says which input has
# been consumed and where reading resumes. [R] pdftex.web declarations.
INPUT_STATE = {
  'cur_input': 'the current input level: state, index, start, loc, limit, name (decl)',
  'input_stack': 'the saved input levels (decl)',
  'input_ptr': 'the input stack depth (decl)',
  'in_open': 'how many \\input files are open (decl)',
  'open_parens': 'how many "(" for open files the transcript shows, one per open file (decl)',
  'input_file': 'the open \\input files, with their read positions (decl; file state)',
  'line': 'the current line number of the current file (decl)',
  'line_stack': 'the line numbers of the files below it (decl)',
  'buffer': 'the lines read from the files (decl)',
  'first': 'the first unused buffer position (decl)',
  'last': 'the end of the line just read (decl)',
  'force_eof': 'end the current file at the end of this line, \\endinput (decl)',
  'eof_seen': 'e-TeX: an open file has reached its end, \\everyeof (decl)',
  'grp_stack': 'e-TeX: the group level at which each open file began (decl)',
  'if_stack': 'e-TeX: the conditional at which each open file began (decl)',
  'pseudo_files': 'e-TeX: the \\scantokens pseudo files (decl)',
  'read_file': 'the \\openin streams, with their read positions (decl; file state)',
  'read_open': 'the state of each \\openin stream (decl)',
}
# NOT input state (version 12's part 2): param_stack and param_ptr. Version 12's alignment fixed
# the FILE side of the input (the files open, their lines and read positions, the \read streams
# and e-TeX's pseudo files); the input stack's token-list levels were kept in SHAPE by AI0c.v's
# Keeps (in Coq), and their contents (a macro's body, its parameters) could differ where they
# came from G (an eqtb meaning the output routine's run assigns), so the parameters of the
# macro calls on the stack stayed in G. Version 13 has no alignment: the marks are evidence.
for g in list(INPUT_STATE):
    if g not in glob: warn('input state %s is not a declared global' % g); INPUT_STATE.pop(g)
    else: INPUT_STATE[g] = INPUT_STATE[g].replace('(decl', '(decl l.%d' % glob[g])

FILECLASS = {
  'input_file': 'input state: the \\input files', 'read_file': 'input state: the \\openin streams',
  'term_in': 'the terminal: interaction', 'term_out': 'O_L: the terminal', 'log_file': 'O_L: the transcript',
  'dvi_file': 'O_L: the DVI file', 'pdf_file': 'O_L: the PDF file', 'write_file': 'O_L: the \\openout streams',
  'tfm_file': 'a font file, opened and closed inside read_font_info', 'vf_file': 'a font file, opened and closed inside do_vf',
}
wsha = hashlib.sha256(open(W, 'rb').read()).hexdigest()
res = {'roots': ROOTS, 'stop': sorted(STOP), 'input_stop': sorted(INPUT), 'reached_input': reached_in,
       'closure': order, 'group': group,
       'globals': {g: {p: sorted(v) for p, v in d.items()} for g, d in G.items()},
       'how': {g: dict(GV[g]) for g in G},
       'eqtb': {e: {p: sorted(v) for p, v in d.items()} for e, d in EQ.items()},
       'io': {g: {p: sorted(v) for p, v in d.items()} for g, d in IO.items()},
       'io_how': {g: sorted(v) for g, v in IOHOW.items()}, 'file_class': {g: FILECLASS.get(g, 'unclassified') for g in IO},
       'alloc': {g: {p: sorted(v) for p, v in d.items()} for g, d in ALLOCW.items()},
       'mem_writes': dict(MEMW), 'modvar': {q: sorted(v) for q, v in MODVAR.items()}, 'alloc_by': {g: sorted(v) for g, v in ALLOCBY.items()}, 'shadowed': {g: sorted(v) for g, v in SHADOW.items()},
       'decl': {g: EXT_GLOBALS.get(g, glob[g]) for g in set(G) | set(IO) | set(ALLOCW)},
       'input_state': sorted(INPUT_STATE),
       'procs': {p: [line_of(procs[p][0]) + 1, line_of(procs[p][1] - 1) + 1] for p in order},
       'parent': parent, 'sha256': wsha}
json.dump(res, open(os.path.join(out, 'G.json'), 'w'), indent=1, sort_keys=True)
lo = [p for p in order if group[p] == 'layout']; io_ = [p for p in order if group[p] == 'input']
def gl(g): return 'L' if any(group[p] == 'layout' for p in G[g]) else 'I'
nL = sum(1 for g in G if gl(g) == 'L'); nI = len(G) - nL
inS = sorted(g for g in G if g in INPUT_STATE)
with open(os.path.join(out, 'G.txt'), 'w') as f:
    f.write('# G, generated by gscan.py (version 13) from pdftex.web (sha256 %s): the globals\n' % wsha)
    f.write('# that the decision spans\' routines (ROOTS) and every routine they call assign, outside allocation\n')
    f.write('# (STOP); [L] a global the layout closure assigns, [I] one only its input side assigns\n')
    f.write('# (what error\'s interaction branch reaches, which -interaction=nonstopmode never takes; with\n')
    f.write('# version 12\'s roots, also fin_align\'s and ship_out\'s). Bodies are macro-expanded (link(p):=, font_id_text(k):=,\n')
    f.write('# incr(x) are assignments), WEB control texts are blanked before braces are matched, and a\n')
    f.write('# recall check fails the scan if a ":=" in a scanned body is blanked without cause or left\n')
    f.write('# unparsed. "<A>" marks input state (listed at the end). VERSION 13: G is EVIDENCE, not a\n')
    f.write('# definition: twin is "two returns of one call of one decision under two legal decisions" (AI0c.v\n')
    f.write('# §3), with no alignment, no "differs in G" clause and no copies axis; this list says what the\n')
    f.write('# decision spans D1 and D3 may assign (D2 is code inside build_page), which Keeps (AI0c.v §10b) is\n')
    f.write('# checked against (NOTE.md §5). Version 12 read it as the twin\'s may-differ set, with <A> fixed\n')
    f.write('# by an alignment of the input state\'s file levels (review 12, R12C-3, R12W-2..6, R12T-2).\n')
    f.write('# Font expansion\'s instances (auto_expand_font, its font arrays, hash, str_pool, str_start, fmem_ptr,\n')
    f.write('# font_ptr, pdf_font_elink) and the eqtb sites below are listed as assigned, nothing more.\n')
    f.write('# roots: %s\n# stop: %s\n# input side: %s\n' % (' '.join(ROOTS), ' '.join(sorted(STOP)), ' '.join(sorted(INPUT))))
    f.write('# %d globals declared; %d assigned here: %d [L], %d [I]; %d of them input state <A>, so %d\n' % (
        len(glob), len(G), nL, nI, len(inS), len(G) - len(inS)))
    f.write('# outside it; %d eqtb assignment sites. Writes to mem (%d sites, through the field macros link,\n' % (len(EQ), sum(MEMW.values())))
    f.write('# width, ...) are node-list and token-list contents, not listed; nor are the\n')
    f.write('# globals that only the bodies of STOP\'s macros assign (%s).\n' % '; '.join(
        '%s by %s' % (g, ', '.join(sorted(ALLOCBY[g]))) for g in sorted(ALLOCW) if g not in G))
    f.write('# recall: %d body lines with ":=" checked (floor %d), %d ":=" in them: %d kept and parsed, %d blanked\n' % (
        len(checked_lines), RECALL_FLOOR, raw_n, kept_n, sum(blanked.values())))
    f.write('# (%s); %d assignments made inside macro bodies; lexers A and B agree on all %d ":=" of the file.\n' % (
        ', '.join('%s %d' % (k, v) for k, v in sorted(blanked.items())), sum(MACRO_ASG.values()), len(CODE_A | CODE_B)) if ok else
        '# RECALL CHECK FAILED\n')
    f.write('layout closure (%d routines): %s\n\n' % (len(lo), ' '.join(lo)))
    f.write('input side reached from it at %s (%d routines): %s\n\n' % (' '.join(reached_in), len(io_), ' '.join(io_)))
    for g in sorted(G, key=lambda g: (0 if gl(g) == 'L' else 1, g)):
        parts = []
        for p in sorted(G[g], key=lambda p: (group[p] != 'layout', p)):
            ls = sorted(G[g][p]); parts.append('%s l.%s' % (p, ','.join(map(str, ls[:6])) + (',...' if len(ls) > 6 else '')))
        f.write('[%s] %s%s (decl %s): %s\n' % (gl(g), g, ' <A>' if g in INPUT_STATE else '', EXT_GLOBALS.get(g, 'l.%d' % glob[g]), '; '.join(parts)))
    f.write('\neqtb assignment sites (location argument or eqtb left side):\n')
    for e in sorted(EQ):
        parts = ['%s l.%s' % (p, ','.join(map(str, sorted(EQ[e][p])))) for p in sorted(EQ[e])]
        f.write('%s: %s\n' % (e, '; '.join(parts)))
    f.write('\nfile state, changed through Pascal I/O or a file passed to a var parameter (a_open_in,\n'
            'a_close, input_ln, ...); not in G: an output file is O_L, an input file is input state <A>:\n')
    for g in sorted(IO):
        parts = ['%s l.%s' % (p, ','.join(map(str, sorted(IO[g][p])[:6]))) for p in sorted(IO[g])]
        f.write('%s%s (decl l.%d; %s; via %s): %s\n' % (g, ' <A>' if g in INPUT_STATE else '', glob[g],
                FILECLASS.get(g, 'unclassified'), ', '.join(sorted(IOHOW[g])), '; '.join(parts)))
    f.write('\ninput state <A> (version 12\'s alignment fixed it; since version 13 no twin clause reads it), in G and in file state:\n')
    for g in sorted(set(inS) | (set(IO) & set(INPUT_STATE))): f.write('%s: %s\n' % (g, INPUT_STATE[g]))
with open(os.path.join(out, 'G.names'), 'w') as f:
    for x in ('L', 'I'):
        names = sorted(g for g in G if gl(g) == x)
        f.write('[%s] %d: ' % (x, len(names)) + ', '.join('%s (%s)' % (g, EXT_GLOBALS.get(g, 'l.%d' % glob[g])) for g in names) + '\n')
with open(os.path.join(out, 'recall.txt'), 'w') as f:
    f.write('lines checked %d (floor %d); ":=" %d; kept %d; blanked %d; lexer disagreements %d; '
            'blanked-but-code %d; kept-but-unparsed %d; unparsed %d; unresolved module refs %d\n' % (
        len(checked_lines), RECALL_FLOOR, raw_n, kept_n, sum(blanked.values()), len(disagree), len(fail_blank),
        len(fail_kept), len(UNPARSED), len(unres)))
    f.write('\nblanked ":=" in scanned bodies (routine, line, why, text):\n')
    for x in sorted(set(blank_list), key=lambda x: (x[1], x[0])): f.write('%s l.%d [%s] %s\n' % x)
    for title, lst in (('lexer disagreements (offset, line)', [(d, line_of(d) + 1, L[line_of(d)].strip()) for d in disagree]),
                       ('blanked but code', fail_blank), ('kept but unparsed', fail_kept), ('unparsed', UNPARSED),
                       ('unresolved module references', unres)):
        f.write('\n%s: %d\n' % (title, len(lst)))
        for x in lst[:200]: f.write('  %s\n' % (x,))
    f.write('\nwarnings: %d\n' % len(LOG))
    for w in LOG: f.write('  %s\n' % w)
print(len(order), 'routines;', len(G), 'globals;', len(EQ), 'eqtb sites;', len(glob), 'globals declared;',
      len(inS), 'input state')
print('recall: %d lines checked (floor %d); %d ":=": %d kept and parsed, %d blanked %s; lexer disagreements %d; '
      'blanked-but-code %d; kept-but-unparsed %d; unparsed %d; unresolved module refs %d' % (
      len(checked_lines), RECALL_FLOOR, raw_n, kept_n, sum(blanked.values()), dict(blanked), len(disagree),
      len(fail_blank), len(fail_kept), len(UNPARSED), len(unres)))
print('RECALL PASS' if ok else 'RECALL FAIL')
sys.exit(0 if ok else 1)
