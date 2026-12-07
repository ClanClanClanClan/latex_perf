# PRECISION check of gscan.py's output, by a separate, line-local, regex method that shares no
# code with gscan.py: every (global, routine, line) and every eqtb site gscan.py reports must be
#  (a) on a line of that routine's body: its own lines, or a line of a module its body names,
#      transitively (modules found here by regex), and
#  (b) an assignment of that global on that line (or the 3 lines after it, for a left side
#      split over lines), after this script's own textual expansion of the @d macros: "g...:=",
#      a call passing g to a var parameter, or g as the file of a Pascal I/O call.
# and (version 13, part 3; review 12, R12T-2) the COMPLETENESS of its closure:
#  (c) with ROOTS, STOP and INPUT read from the committed manifest twin/G.roots (not from
#      gscan.py), this script's own call graph (procedure headers, bodies and module splicing
#      found here by regex, macros expanded by its own textual expansion) reaches exactly the
#      routines G.json's closure lists, layout closure and input side alike, each with the
#      line range gscan.py gives it.
# and (version 14; brief §3, review 13, R13T-2, R13P-2), given a fourth argument, writes there
#  (d) the ERROR SITES of that closure (twin/errs.txt): every routine of the layout closure and
#      of the input side that calls error, pdf_error, succumb, overflow, fatal_error, confusion
#      or char_warning in its body or in a module it splices (dead debug...gubed code left
#      out), each with the pdftex.web lines where each call is written. succumb is a macro, so
#      it is read before the macros are expanded, the six procedures after (so a call written
#      through another macro is found, at that macro's line). EVIDENCE of which decision spans
#      can raise an error, which under -halt-on-error halts the run inside the span (a DHalt
#      outcome of AI0c.v's dout), not a definition; the change files' sites, which this script
#      does not read, are twin/errs_ch.txt's, listed by hand.
#   python3 -I -S precision_check.py <pdftex.web> <G.json> <G.roots> [<errs.txt>]   (version 21, fix part: -I -S)
# Version 25, fix part (the design check of parts 1 and 2, B R25D-5 LOW): its one refusal that shows a line as python's repr (%r)
# says so, "(python's repr)": repr quotes the text and escapes characters, so it is not the line's bytes (the decoding-site
# list's row Y3).
import re, sys, json, hashlib
W, GJ, GR = sys.argv[1], sys.argv[2], sys.argv[3]
EO = sys.argv[4] if len(sys.argv) > 4 else None
L = open(W, encoding='latin-1').read().split('\n')
R = json.load(open(GJ))
def strip(s):
    s = re.sub(r'@[:^.t=<].*?@>', ' ', s)
    s = re.sub(r'@\{.*?@\}', ' ', s)
    s = re.sub(r'@[\'"][0-9A-Fa-f]*', ' 0 ', s)
    s = re.sub(r'"(?:[^"]|"")*"', ' 0 ', s)
    s = re.sub(r"'(?:[^']|'')*'", ' 0 ', s)
    s = s.replace('@&', '\x02')
    s = re.sub(r'@.', ' ', s)
    prev = None
    while prev != s:
        prev = s; s = re.sub(r'\{[^{}]*\}', ' ', s)
    s = re.sub(r'\{.*$', ' ', s)          # a comment running on to the next line
    s = re.sub(r'^[^{]*\}', ' ', s) if '}' in s and '{' not in s else s
    return s
# macros: "@d name(#)==body" with continuation lines up to the next line starting with "@" or blank
MAC = {}
i = 0
while i < len(L):
    m = re.match(r'^(?:@ )?@d\s+([A-Za-z_]\w*)\s*(\(#\))?\s*==(.*)$', L[i])
    if m:
        body = [m.group(3)]; k = i + 1
        while k < len(L) and L[k].strip() and not re.match(r'@([ *dDpPfF]|$|<.*@>=)', L[k]):
            body.append(L[k]); k += 1
        MAC.setdefault(m.group(1), (bool(m.group(2)), strip(' '.join(body))))
    i += 1
MAC.setdefault('orig_char_info_end', (True, '#].qqqq'))            # tex.ch l.2406
MAC.setdefault('orig_char_info', (True, 'font_info[char_base[#]+orig_char_info_end'))   # tex.ch l.2407
for k in ('stat', 'tats', 'init', 'tini'): MAC[k] = (False, ' ')
def balanced(s, i):
    """s[i] == '(' ; index after the matching ')'"""
    d = 0
    for j in range(i, len(s)):
        if s[j] == '(': d += 1
        elif s[j] == ')':
            d -= 1
            if d == 0: return j + 1
    return None
def expand(s, rounds=40):
    for _ in range(rounds):
        out = []; i = 0; changed = False
        for m in re.finditer(r'[A-Za-z_]\w*', s):
            pass
        pos = 0; res = ''
        it = re.finditer(r'(?<![\w.])[A-Za-z_]\w*', s)
        last = 0
        for m in it:
            if m.start() < last: continue
            nm = m.group(0)
            if nm in MAC:
                par, body = MAC[nm]
                if par:
                    j = m.end()
                    while j < len(s) and s[j] == ' ': j += 1
                    if j < len(s) and s[j] == '(':
                        e = balanced(s, j)
                        if e is None: continue
                        arg = s[j + 1:e - 1]
                        res += s[last:m.start()] + ' ' + body.replace('#', arg) + ' '; last = e; changed = True
                else:
                    res += s[last:m.start()] + ' ' + body + ' '; last = m.end(); changed = True
        res += s[last:]
        s = re.sub(r'\s*\x02\s*', '', res)
        if not changed: break
    return s
def assigns(text, g):
    for m in re.finditer(r'(?<![\w.])' + re.escape(g) + r'(?!\w)', text):
        j = m.end()
        while True:
            while j < len(text) and text[j] == ' ': j += 1
            if j < len(text) and text[j] == '[':
                d = 0
                while j < len(text):
                    if text[j] == '[': d += 1
                    elif text[j] == ']':
                        d -= 1
                        if d == 0: break
                    j += 1
                j += 1; continue
            mm = re.match(r'\s*\.\s*[A-Za-z_]\w*', text[j:])
            if mm and not text[j:].lstrip().startswith('..'): j += mm.end(); continue
            if j < len(text) and text[j] == '^': j += 1; continue
            break
        if text[j:j + 2] == ':=':
            # the left side must start the statement: not preceded by a selector of another variable
            before = text[:m.start()].rstrip()
            if not before.endswith('.') and not re.search(r'\[[^\]]*$', before): return True
    return False
VARP = {}
for k, l in enumerate(L):
    m = re.search(r'(?:procedure|function)\s+([A-Za-z_]\w*)\s*\(([^)]*)\)?', l)
    if m and 'var ' in (m.group(2) or '') + (L[k + 1] if k + 1 < len(L) else ''):
        txt = m.group(2) + ' ' + (L[k + 1] if ')' not in l[m.start():] else '')
        pos = []; n = 0
        for grp in txt.split(';'):
            if ':' not in grp: continue
            names = [x for x in re.findall(r'[A-Za-z_]\w*', grp.split(':')[0]) if x != 'var']
            for nm in names:
                if re.search(r'(^|\W)var\s', grp): pos.append(n)
                n += 1
        VARP[m.group(1)] = pos
IOP = ('write', 'write_ln', 'get', 'put', 'reset', 'rewrite', 'read', 'read_ln', 'break', 'break_in', 'close')
def split_args(s):
    d = 0; cur = ''; out = []
    for ch in s:
        if ch in '([': d += 1
        elif ch in ')]': d -= 1
        if ch == ',' and d == 0: out.append(cur); cur = ''
        else: cur += ch
    out.append(cur); return [a.strip() for a in out]
def calls(text, g):
    for m in re.finditer(r'(?<![\w.])([A-Za-z_]\w*)\s*\(', text):
        nm = m.group(1)
        if nm in VARP or nm in IOP:
            e = balanced(text, m.end() - 1)
            if e is None: continue
            args = split_args(text[m.end():e - 1])
            idx = VARP.get(nm, [0] if nm in IOP else [])
            if nm in ('read', 'read_ln'): idx = list(range(len(args)))
            for k in idx:
                if k < len(args) and re.match(re.escape(g) + r'\b', args[k]): return True
    return False
# module structure, by regex
secstart = [k for k, l in enumerate(L) if re.match(r'@( |\*|$)', l)] + [len(L)]
defs = {}
for a, b in zip(secstart, secstart[1:]):
    txt = '\n'.join(L[a:b])
    m = re.search(r'@<((?:(?!@>).)*)@>=', txt, re.S)
    p = re.search(r'(^|\s)@p', txt)
    if m and (not p or m.start() < p.start()):
        cl = a + txt[:m.start()].count('\n')
        defs.setdefault(' '.join(m.group(1).split()), []).append((cl, b))
full = sorted({' '.join(m.group(1).split()) for m in re.finditer(r'@<((?:(?!@>).)*)@>', '\n'.join(L), re.S)} - {n for n in defs if n.endswith('...')})
full = [n for n in full if not n.endswith('...')]
def res(n):
    n = ' '.join(n.split())
    if n.endswith('...'):
        c = [f for f in full if f.startswith(n[:-3])]
        c = c or [f for f in defs if f.startswith(n[:-3]) and f != n]
        return n if n in defs and not c else (c[0] if len(c) == 1 else n)
    return n
mods = {}
for n, r in defs.items(): mods.setdefault(res(n), []).extend(r)
def body_lines(a, b, seen):
    s = set(range(a, b))
    txt = '\n'.join(L[a:b])
    for m in re.finditer(r'@<((?:(?!@>).)*)@>(?!=)', txt, re.S):
        r = res(m.group(1))
        if r in seen or r not in mods: continue
        seen.add(r)
        for (x, y) in mods[r]: s |= body_lines(x + 1, y, seen) | {x}
    return s
BL = {}
for p, (a, b) in R['procs'].items():
    BL[p] = body_lines(a - 1, b, set())
# scoping: a listed global must not be a parameter or local of the routine (its header and
# declarations, up to the first "begin", with the modules named there)
def decl_text(p):
    a, b = R['procs'][p]
    out = []; k = a - 1
    while k < b:
        t = strip(L[k])
        m = re.search(r'(?<![\w.])begin(?![\w])', t)
        out.append(t[:m.start()] if m else t)
        for mm in re.finditer(r'@<((?:(?!@>).)*)@>', L[k]):
            r = res(mm.group(1))
            for (x, y) in mods.get(r, []): out += [strip(l) for l in L[x:y]]
        if m: break
        k += 1
    t = ' '.join(out)
    return t[t.find(p):] if p in t else t
DECL = {p: decl_text(p) for p in R['procs']}
def declared(g, p):
    return re.search(r'(?<![\w.])' + re.escape(g) + r'\s*(,|:(?!=))', DECL[p]) is not None
bad = []; n = 0; nlines = set(); ok = 0
def check(g, p, ln, kind):
    global n, ok
    n += 1; nlines.add(ln)
    if (ln - 1) not in BL.get(p, ()):
        bad.append((kind, g, p, ln, 'not in the body')); return
    if g == p or declared(g, p):
        bad.append((kind, g, p, ln, 'a parameter, local or result of the routine')); return
    for span in (1, 2, 3, 4):
        text = expand(strip(' '.join(L[ln - 1:ln - 1 + span])))
        if kind == 'io' and calls(text, g): ok += 1; return
        if kind != 'io' and (assigns(text, g) or calls(text, g)): ok += 1; return
    bad.append((kind, g, p, ln, L[ln - 1].strip()))
for g, d in R['globals'].items():
    for p, lns in d.items():
        for ln in lns: check(g, p, ln, 'global')
for g, d in R['io'].items():
    for p, lns in d.items():
        for ln in lns: check(g, p, ln, 'io')
EQF = ('eq_define', 'eq_word_define', 'geq_define', 'geq_word_define', 'sa_def', 'sa_w_def', 'gsa_def', 'gsa_w_def')
neq = 0; badeq = []
for site, d in R['eqtb'].items():
    for p, lns in d.items():
        for ln in lns:
            neq += 1
            if (ln - 1) not in BL.get(p, ()): badeq.append((site, p, ln, 'not in the body')); continue
            text = expand(strip(' '.join(L[ln - 1:ln + 2])))
            if site.startswith('eqtb ['):
                if assigns(text, 'eqtb'): continue
            elif re.search(r'(?<!\w)(%s)\s*\(' % '|'.join(EQF), text): continue
            badeq.append((site, p, ln, L[ln - 1].strip()))
print('precision: %d (global, routine, line) entries on %d lines: %d confirmed, %d not' % (n, len(nlines), ok, len(bad)))
for x in bad: print('  UNCONFIRMED', x)
print('precision: %d eqtb site entries: %d confirmed, %d not' % (neq, neq - len(badeq), len(badeq)))
for x in badeq: print('  UNCONFIRMED', x)
# ---------------------------------------------------------------- (c) completeness
man = {}
for l in open(GR).read().split('\n'):
    if not l: continue
    m = re.match(r'(roots|stop|input side): ([A-Za-z_][\w ]*)$', l)
    if not m or m.group(1) in man: sys.exit('G.roots: not three lines "roots: ...", "stop: ...", "input side: ...": %r (python\'s repr)' % l)
    man[m.group(1)] = m.group(2).split()
if sorted(man) != ['input side', 'roots', 'stop']: sys.exit('G.roots: lines missing')
ROOTS, STOP, INPUT = man['roots'], set(man['stop']), set(man['input side'])
# code pieces: each section's text from its "@p" or first "@<name@>=" to the section's end
pieces = []
for a, b in zip(secstart, secstart[1:]):
    for k in range(a, b):
        if re.search(r'(^|[^@])@p|@<(?:(?!@>).)*@>=', L[k]): pieces.append((k, b)); break
def code(k): return re.sub(r'(?<![\w.])debug(?![\w]).*?(?<![\w.])gubed(?![\w])', ' ', strip(L[k]))
hdr = {}      # routine -> (header line, end of its body), 0-based, [start, end)
for a, b in pieces:
    hs = []
    for k in range(a, b):
        t = code(k)
        for m in re.finditer(r'(?<![\w.])(?:procedure|function)\s+([A-Za-z_]\w*)', t):
            rest = ' '.join(code(j) for j in range(k, min(b, k + 4)))
            rest = rest[rest.find(m.group(1)) + len(m.group(1)):]
            d = 0; j = 0
            while j < len(rest):
                if rest[j] == '(': d += 1
                elif rest[j] == ')': d -= 1
                elif rest[j] == ';' and d == 0: break
                j += 1
            if re.match(r'\s*forward\b', rest[j + 1:]): continue
            hs.append((k, m.group(1)))
    for i, (k, nm) in enumerate(hs):
        e = hs[i + 1][0] if i + 1 < len(hs) else b
        if nm not in hdr or hdr[nm][1] - hdr[nm][0] < e - k: hdr[nm] = (k, e)
declmod = {r for r, rs in mods.items() if any(re.search(r'(?<![\w.])(?:procedure|function)\s+[A-Za-z_]', code(k)) for (x, y) in rs for k in range(x, y))}
def cbody(a, b, seen):
    # a body's code, every module it names spliced in IN PLACE, recursively (but declaration
    # modules and the global variables); "@{...@}" (a Pascal comment in TANGLE's output) and
    # "debug...gubed" (whose macros make one, pdftex.web l.436-437) are dead code, and may span
    # lines, as may a module's name
    raw = re.sub(r'@\{.*?@\}', ' ', '\n'.join(L[a:b]), flags=re.S)
    subs = []
    def ref(m):
        r = res(m.group(1)); subs.append('')
        if not (r in seen or r not in mods or r in declmod or r.startswith('Global variables')):
            subs[-1] = ' '.join(cbody(x + 1, y, seen | {r}) for (x, y) in mods[r])
        return ' \x01%d\x01 ' % (len(subs) - 1)
    raw = re.sub(r'@<((?:(?!@>).)*)@>(?!=)', ref, raw, flags=re.S)
    t = ' '.join(strip(l) for l in raw.split('\n'))
    return re.sub(r'\x01(\d+)\x01', lambda m: subs[int(m.group(1))], t)
CALLS = {}
MAC['debug'] = (False, ' \x03 '); MAC['gubed'] = (False, ' \x04 ')   # so a macro's debug..gubed (succumb's) is dead too
def callees(p):
    if p not in CALLS:
        a, b = hdr[p]
        t = re.sub(r'\x03.*?\x04', ' ', expand(cbody(a, b, frozenset())), flags=re.S)
        CALLS[p] = {t2 for t2 in re.findall(r'(?<![\w.])[A-Za-z_]\w*', t) if t2 in hdr}
    return CALLS[p]
def reach(roots, stop):
    seen = []; todo = [r for r in roots if r in hdr]
    while todo:
        p = todo.pop(0)
        if p in seen: continue
        seen.append(p)
        todo += sorted(c for c in callees(p) if c not in stop and c not in seen)
    return seen
lay = reach(ROOTS, STOP | INPUT)
rin = sorted({c for p in lay for c in callees(p) if c in INPUT})
inp = [p for p in reach(rin, STOP) if p not in lay]
gl = {p for p, g in R['group'].items() if g == 'layout'}; gi = {p for p, g in R['group'].items() if g == 'input'}
cbad = []
for r in ROOTS:
    if r not in hdr: cbad.append(('a root with no procedure header here', r))
if sorted(R['roots']) != sorted(ROOTS) or sorted(R['stop']) != sorted(STOP) or sorted(R['input_stop']) != sorted(INPUT):
    cbad.append(('G.json\'s roots, stop or input set is not G.roots\'', ''))
for p in sorted(set(lay) - gl): cbad.append(('reached here, not in G.json\'s layout closure', p))
for p in sorted(gl - set(lay)): cbad.append(('in G.json\'s layout closure, not reached here', p))
for p in sorted(set(inp) - gi): cbad.append(('reached here, not in G.json\'s input side', p))
for p in sorted(gi - set(inp)): cbad.append(('in G.json\'s input side, not reached here', p))
if sorted(rin) != sorted(R['reached_input']): cbad.append(('the INPUT routines reached differ', ' '.join(rin)))
for p in sorted(set(lay) | set(inp)):
    if p in R['procs'] and [hdr[p][0] + 1, hdr[p][1]] != R['procs'][p]:
        cbad.append(('line range', '%s here l.%d-%d, G.json l.%d-%d' % (p, hdr[p][0] + 1, hdr[p][1], R['procs'][p][0], R['procs'][p][1])))
print('completeness: from G.roots (%d roots, %d stop, %d input), %d procedure headers found here: %d layout routines '
      'and %d input-side routines reached, %d differences from G.json\'s closure' % (
      len(ROOTS), len(STOP), len(INPUT), len(hdr), len(lay), len(inp), len(cbad)))
for x in cbad[:40]: print('  INCOMPLETE', x)
# ---------------------------------------------------------------- (d) error sites (version 14)
ERRS = ('error', 'pdf_error', 'succumb', 'overflow', 'fatal_error', 'confusion', 'char_warning')
DEAD = re.compile(r'(?<![\w.])debug(?![\w]).*?(?<![\w.])gubed(?![\w])', re.S)
def clines(a, b, seen):
    # the lines of a body and of every module it names (a name may span lines), spliced as
    # cbody splices them
    out = list(range(a, b))
    for m in re.finditer(r'@<((?:(?!@>).)*)@>(?!=)', '\n'.join(L[a:b]), re.S):
        r = res(m.group(1))
        if r in seen or r not in mods or r in declmod or r.startswith('Global variables'): continue
        for (x, y) in mods[r]: out += clines(x + 1, y, seen | {r})
    return sorted(set(out))
def errs_of(p):
    a, b = hdr[p]
    raw = DEAD.sub(' ', re.sub(r'@\{.*?@\}', ' ', cbody(a, b, frozenset()), flags=re.S))
    got = {t for t in re.findall(r'(?<![\w.])[A-Za-z_]\w*', raw) if t in ERRS}
    got |= {t for t in callees(p) if t in ERRS}
    got.discard(p)   # a routine's own header names it
    sites = {t: [] for t in got}; dead = False
    for k in clines(a, b, frozenset()):
        t0 = strip(L[k]); live = ''; pos = 0
        for m in re.finditer(r'(?<![\w.])(debug|gubed)(?![\w])', t0):   # dead code across lines
            if not dead: live += t0[pos:m.start()]
            dead = m.group(1) == 'debug'; pos = m.end()
        if not dead: live += t0[pos:]
        here = set(re.findall(r'(?<![\w.])[A-Za-z_]\w*', live)) | set(re.findall(r'(?<![\w.])[A-Za-z_]\w*', expand(live)))
        for t in got:
            if t in here and k + 1 not in sites[t]: sites[t].append(k + 1)
    return {t: sorted(v) for t, v in sites.items()}
if EO:
    sha = hashlib.sha256(open(W, 'rb').read()).hexdigest()
    out = ['# errs, generated by precision_check.py (version 14) from pdftex.web (sha256 %s) and twin/G.roots: '
           'every routine of the decision spans\' closures (this script\'s own call graph) that calls %s, in its '
           'body or in a module it splices, with the lines where each call is written; EVIDENCE of which spans can '
           'raise an error, which under -halt-on-error halts the run inside the span (a DHalt outcome of AI0c.v\'s '
           'dout), not a definition; the change files\' sites are twin/errs_ch.txt\'s, by hand' % (sha, ', '.join(ERRS))]
    out += ['# roots: ' + ' '.join(ROOTS), '# stop: ' + ' '.join(man['stop']), '# input side: ' + ' '.join(man['input side'])]
    ne = []
    for grp, ps in (('layout', lay), ('input', inp)):
        rows = []
        for p in sorted(ps):
            e = errs_of(p)
            if e:
                rows.append('%s %s l.%d-%d: %s' % (grp, p, hdr[p][0] + 1, hdr[p][1], '; '.join(
                    '%s %s' % (t, ', '.join('l.%d' % x for x in e[t]) if e[t] else 'l.?') for t in ERRS if t in e)))
        out.append('# %s: %d routines, %d of them call one' % ('layout closure' if grp == 'layout' else 'input-side closure', len(ps), len(rows)))
        out += rows; ne.append(len(rows))
    open(EO, 'w').write('\n'.join(out) + '\n')
    print('errors: %d layout routines and %d input-side routines call %s' % (ne[0], ne[1], ', '.join(ERRS)))
sys.exit(0 if not bad and not badeq and n > 0 and not cbad and len(lay) > 0 else 1)
