# PRECISION check of gscan.py's output, by a separate, line-local, regex method that shares no
# code with gscan.py: every (global, routine, line) and every eqtb site gscan.py reports must be
#  (a) on a line of that routine's body: its own lines, or a line of a module its body names,
#      transitively (modules found here by regex), and
#  (b) an assignment of that global on that line (or the 3 lines after it, for a left side
#      split over lines), after this script's own textual expansion of the @d macros: "g...:=",
#      a call passing g to a var parameter, or g as the file of a Pascal I/O call.
#   python3 -I precision_check.py <pdftex.web> <G.json>
import re, sys, json
W, GJ = sys.argv[1], sys.argv[2]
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
sys.exit(0 if not bad and not badeq and n > 0 else 1)
