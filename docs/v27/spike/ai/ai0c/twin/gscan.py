# Version 11 (review 10, R10F-1/-2/-5/-6): G, the globals and eqtb entries that pdfTeX's
# layout decisions (D1-D4) and the routines downstream of them assign, read off pdftex.web.
#   python3 -I gscan.py <pdftex.web> <outdir>
# METHOD (so a reader can redo it):
#  1. pdftex.web is split into sections (a line starting "@ ", "@*", or a lone "@"); a
#     section's code starts at "@p" or at "@<name@>=", its macros are its "@d" lines.
#  2. A module's code is the concatenation of every section that defines it ("@<name@>=",
#     a name ending "..." resolved as the unique full name it prefixes).
#  3. A procedure's (or function's) body is its section's code from its header to the next
#     header there, with every module it names expanded, recursively. Braced comments and
#     strings are removed first.
#  4. ROOTS are the layout routines; the LAYOUT CLOSURE adds every procedure or function a
#     body in it names, recursively, but those in STOP (the allocator: twin's clause (i)) and
#     those in INPUT (the scanner and expander, which the layout closure reaches through
#     fin_align's display end and ship_out's \write, \special and late-literal expansion).
#     The INPUT routines it reaches start a second closure, the INPUT SIDE, reported apart:
#     [L] marks a global the layout closure assigns, [I] one only the input side does.
#     A module name is not code: its text is blanked before identifiers are read.
#  5. In each body: every assignment "x:=" and "incr(x)", "decr(x)" whose base x is a
#     global, and every use of an @d macro whose body (through the macros it uses) makes
#     such an assignment (do_all_six(set_height_zero), kern_break, ...); the base x is a
#     global (declared in a "@<Global variables@>" module) or an @d alias of one (prev_graf
#     is cur_list.pg_field, page_total is page_so_far[1], ...); every eqtb assignment
#     (eq_define, eq_word_define, geq_define, geq_word_define, define, word_define, and
#     "eqtb[...]...:="), with its location text; writes to mem (node-list contents, clause
#     (i)) are not listed.
#  6. Output: for each global, the routines that assign it and the pdftex.web lines.
import re, sys, os, json, collections
W, out = sys.argv[1], sys.argv[2]
os.makedirs(out, exist_ok=True)
L = open(W, encoding='latin-1').read().split('\n')
N = len(L)
# 1. sections
starts = [i for i, l in enumerate(L) if l.startswith('@ ') or l.startswith('@*') or l == '@']
starts.append(N)
secs = []
for a, b in zip(starts, starts[1:]):
    secs.append((a, b))
modre = re.compile(r'@<(.*?)@>')
defn = re.compile(r'@<(.*?)@>=')
pdef = re.compile(r'(^|\s)@p(?=\s|$|@)')
def norm(n): return ' '.join(n.split())
fullnames = set()
sec_info = []   # (start, end, code_start, modname or None, macros)
for a, b in secs:
    code = None; mod = None; macros = []
    for i in range(a, b):
        l = L[i]
        m = defn.search(l)
        if m and code is None:
            code = i; mod = norm(m.group(1)); break
        if pdef.search(l) and code is None:
            code = i; break
        if l.startswith('@d '):
            macros.append(i)
    # macros may continue after; collect every @d line up to the code start
    sec_info.append((a, b, code, mod, macros))
for m in re.finditer(r'@<(.*?)@>', '\n'.join(L), re.S):
    nm = norm(m.group(1))
    if not nm.endswith('...'): fullnames.add(nm)
def resolve(n):
    n = norm(n)
    if n.endswith('...'):
        p = n[:-3]
        c = [f for f in fullnames if f.startswith(p)]
        if len(c) == 1: return c[0]
        if n[:-3] in fullnames: return n[:-3]
        return None
    return n if n in fullnames else n
mods = collections.defaultdict(list)   # full name -> list of (line_start, line_end)
for a, b, code, mod, macros in sec_info:
    if code is not None and mod:
        r = resolve(mod)
        mods[r].append((code, b))
pcode = [(code, b) for a, b, code, mod, macros in sec_info if code is not None and mod is None]
# 2. strip comments and strings, keeping line numbers (replace by spaces)
def clean(text):
    out = []; d = 0; i = 0; s = False; bar = False
    while i < len(text):
        ch = text[i]
        if not s and text[i:i+2] in ('@"', "@'"):
            out.append('  '); i += 2; continue
        if d == 0 and ch == '"' :
            s = not s; out.append(' '); i += 1; continue
        if s:
            out.append(ch if ch == '\n' else ' '); i += 1; continue
        if ch == '{': d += 1; out.append(' '); i += 1; continue
        if ch == '}' and d: d -= 1; out.append(' '); i += 1; continue
        out.append(ch if (d == 0 or ch == '\n') else ' '); i += 1
    return ''.join(out)
CL = [''] * N
for a, b, code, mod, macros in sec_info:
    for i in macros:
        CL[i] = clean(L[i])
    if code is not None:
        seg = clean('\n'.join(L[code:b])).split('\n')
        CL[code:b] = seg
CL = re.sub(r'@<.*?@>', lambda m: re.sub(r'[^\n]', ' ', m.group(0)), '\n'.join(CL), flags=re.S).split('\n')
# macros (@d) aliases: name==expr
alias = {}
for a, b, code, mod, macros in sec_info:
    end = code if code is not None else b
    for i in range(a, end):
        m = re.match(r'^@d\s+([A-Za-z_][A-Za-z0-9_]*)\s*==\s*(.*)$', CL[i])
        if m: alias[m.group(1)] = m.group(2).strip()
# every @d macro's body (with or without parameters), for the assignments a macro makes
mbody = {}
for a, b, code, mod, macros in sec_info:
    for i in macros:
        m = re.match(r'^@d\s+([A-Za-z_][A-Za-z0-9_]*)(\(#\))?\s*==\s*(.*)$', CL[i])
        if m:
            body = m.group(3); k = i + 1
            while k < N and k < b and CL[k].strip() and not CL[k].startswith('@'):
                body += ' ' + CL[k]; k += 1
            mbody[m.group(1)] = (i, body)
# globals
glob = {}
for full, rngs in mods.items():
    if full and full.startswith('Global variables'):
        for (x, y) in rngs:
            txt = '\n'.join(CL[x + 1:y]) if False else '\n'.join(CL[x:y])
            txt = re.sub(r'^@<.*?@>\s*=', '', txt)
            txt = txt.replace('@!', '').replace('@/', ' ').replace('@;', ' ').replace('@t\\hskip10pt@>', ' ')
            for decl in txt.split(';'):
                if ':' not in decl: continue
                names = decl.split(':', 1)[0].split('=')[-1]
                for nm in names.split(','):
                    nm = nm.strip()
                    if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', nm):
                        ln = next((k for k in range(x, y) if re.search(r'(?<![a-z0-9_])' + nm + r'(?![a-z0-9_])', CL[k])), x)
                        glob.setdefault(nm, ln + 1)
# procedures
hdr = re.compile(r'(?<![A-Za-z0-9_])(procedure|function)\s+([A-Za-z_][A-Za-z0-9_]*)')
procs = {}   # name -> (line, end)
for rngs in list(mods.values()) + [[p] for p in pcode]:
    for (x, y) in rngs:
        hs = []
        for k in range(x, y):
            for m in hdr.finditer(CL[k]):
                if 'forward' in CL[k]: continue
                hs.append((k, m.group(2)))
        for j, (k, nm) in enumerate(hs):
            e = hs[j + 1][0] if j + 1 < len(hs) else y
            if nm not in procs or procs[nm][1] - procs[nm][0] < e - k:
                procs[nm] = (k, e)
# expansion of a body: list of line numbers (0-based), recursively through modules
modre_ml = re.compile(r'@<(.*?)@>', re.S)
def expand(x, y, seen):
    res = list(range(x, y))
    txt = '\n'.join(L[x:y])
    for m in modre_ml.finditer(txt):
            nm = m.group(1)
            if txt[m.end():m.end() + 1] == '=': continue
            r = resolve(nm)
            if r is None or r in seen or r.startswith('Declare') or r.startswith('Global') \
               or r.startswith('Local variables') or r.startswith('Other local'): continue
            if r not in mods: continue
            seen.add(r)
            for (a, b) in mods[r]:
                res += expand(a + 1, b, seen)
    return res
STOP = set('''get_node free_node get_avail flush_list flush_node_list free_avail fast_get_avail
  delete_glue_ref delete_token_ref add_glue_ref add_token_ref new_spec sort_avail
  check_mem search_mem confusion overflow succumb fatal_error'''.split())
ROOTS = '''line_break build_page fire_up vsplit vert_break prune_page_top freeze_page_specs
  hpack vpackage append_to_vlist mlist_to_hlist app_display fin_align init_span fin_col
  fin_row init_row init_col ship_out'''.split()
ident = re.compile(r'(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_]*)')
parent = {}
def closure(roots, stop):
    seen = set(); order = []; q = [(r, None) for r in roots]
    while q:
        p, par = q.pop(0)
        if p in seen or p not in procs: continue
        seen.add(p); order.append(p); parent[p] = par
        a, b = procs[p]
        for k in expand(a, b, set()):
            for m in ident.finditer(CL[k]):
                n = m.group(1)
                if n in procs and n not in seen and n not in stop: q.append((n, (p, k + 1)))
    return order
INPUT = set('''get_next get_token get_x_token x_token expand macro_call main_control
  prefixed_command do_assignments scan_toks back_input begin_token_list end_token_list'''.split())
order = closure(ROOTS, STOP | INPUT)
reached_in = sorted({q for p in order for k in expand(*procs[p], set())
                     for q in [m.group(1) for m in ident.finditer(CL[k])] if q in INPUT})
lay = set(order)
order_in = [p for p in closure(reached_in, STOP) if p not in lay]
group = {p: 'layout' for p in order}
group.update({p: 'input' for p in order_in})
order = order + order_in
asg = re.compile(r'(?<![A-Za-z0-9_.])([A-Za-z_][A-Za-z0-9_]*)((?:\s*\[[^\]:=]*\])?(?:\.[A-Za-z_][A-Za-z0-9_]*)*)\s*:=')
incd = re.compile(r'(?<![A-Za-z0-9_])(incr|decr)\(\s*([A-Za-z_][A-Za-z0-9_]*)')
eqd = re.compile(r'(?<![a-z0-9_])(eq_define|eq_word_define|geq_define|geq_word_define|define|word_define)\(([^,]*)')
eqt = re.compile(r'(?<![a-z0-9_])eqtb\[([^\]]*)\][a-z.]*\s*:=')
def base_of(n, depth=0):
    if n in glob: return n
    if n in alias and depth < 6:
        m = re.match(r'([A-Za-z_][A-Za-z0-9_]*)', alias[n])
        if m: return base_of(m.group(1), depth + 1)
    return None
# the globals each macro assigns, through the macros its body uses (a fixpoint)
masg = {}
for nm, (i, body) in mbody.items():
    st = set()
    for m in asg.finditer(body):
        bo = base_of(m.group(1))
        if bo: st.add(bo)
    for m in incd.finditer(body):
        bo = base_of(m.group(2))
        if bo: st.add(bo)
    masg[nm] = st
changed = True
while changed:
    changed = False
    for nm, (i, body) in mbody.items():
        for m in ident.finditer(body):
            u = m.group(1)
            if u in masg and u != nm and not masg[u] <= masg[nm]:
                masg[nm] |= masg[u]; changed = True
G = collections.defaultdict(lambda: collections.defaultdict(set))
EQ = collections.defaultdict(lambda: collections.defaultdict(set))
memw = collections.Counter()
lines_of = {}
for p in order:
    a, b = procs[p]
    ks = expand(a, b, set())
    lines_of[p] = ks
    locs = set()
    for k in ks:
        t = CL[k]
        for m in asg.finditer(t):
            n = m.group(1)
            if n == p: continue    # a function's result
            bo = base_of(n)
            if bo: G[bo][p].add(k + 1)
            elif n in alias or n == 'mem': memw[p] += 1
        for m in incd.finditer(t):
            bo = base_of(m.group(2))
            if bo: G[bo][p].add(k + 1)
        for m in ident.finditer(t):          # a macro whose body assigns a global
            u = m.group(1)
            if u in masg and masg[u] and u != p:
                for bo in masg[u]: G[bo][p].add(k + 1)
        for m in eqd.finditer(t):
            if re.search(r'(procedure|function)\s', t[:m.start()]): continue   # the definition
            EQ[' '.join(m.group(2).split())][p].add(k + 1)
        for m in eqt.finditer(t):
            EQ['eqtb[' + ' '.join(m.group(1).split()) + ']'][p].add(k + 1)
res = {'roots': ROOTS, 'stop': sorted(STOP), 'input_stop': sorted(INPUT), 'reached_input': reached_in,
       'closure': order, 'group': group,
       'globals': {g: {p: sorted(v) for p, v in d.items()} for g, d in G.items()},
       'eqtb': {e: {p: sorted(v) for p, v in d.items()} for e, d in EQ.items()},
       'decl': {g: glob[g] for g in G},
       'procs': {p: [procs[p][0] + 1, procs[p][1]] for p in order},
       'parent': parent}
json.dump(res, open(os.path.join(out, 'G.json'), 'w'), indent=1, sort_keys=True)
import hashlib
wsha = hashlib.sha256(open(W, 'rb').read()).hexdigest()
with open(os.path.join(out, 'G.txt'), 'w') as f:
    f.write('# G, generated by twin/gscan.py from pdftex.web (sha256 %s): the globals that the\n' % wsha)
    f.write('# layout routines (ROOTS) and every routine they call assign, outside allocation (STOP);\n')
    f.write('# [L] a global the layout closure assigns, [I] one only its input side assigns (the\n')
    f.write('# expansion and scanning that fin_align\'s display end and ship_out\'s \\write, \\special and\n')
    f.write('# late-literal expansion run). An over-approximation: a twin is a configuration of a\n')
    f.write('# pdfTeX_L run, so a global no decision can change is equal in it anyway [I].\n')
    f.write('# roots: %s\n# stop: %s\n# input side: %s\n' % (' '.join(ROOTS), ' '.join(sorted(STOP)), ' '.join(sorted(INPUT))))
    f.write('# %d globals declared; %d assigned here: %d [L], %d [I]; %d eqtb assignment sites. Writes to\n# mem (through the field macros link, width, ...) are node-list contents, clause (i), not listed.\n' % (
        len(glob), len(G), sum(1 for g in G if any(group[p] == 'layout' for p in G[g])),
        sum(1 for g in G if not any(group[p] == 'layout' for p in G[g])), len(EQ)))
    lo = [p for p in order if group[p] == 'layout']; io = [p for p in order if group[p] == 'input']
    f.write('layout closure (%d routines): %s\n\n' % (len(lo), ' '.join(lo)))
    f.write('input side reached from it at %s (%d routines): %s\n\n' % (' '.join(reached_in), len(io), ' '.join(io)))
    for g in sorted(G, key=lambda g: (min(0 if group[p] == 'layout' else 1 for p in G[g]), g)):
        parts = []
        gl = 'L' if any(group[p] == 'layout' for p in G[g]) else 'I'
        f.write('[%s] ' % gl)
        for p in sorted(G[g], key=lambda p: (group[p] != 'layout', p)):
            ls = sorted(G[g][p]); parts.append('%s l.%s' % (p, ','.join(map(str, ls[:6])) + (',...' if len(ls) > 6 else '')))
        f.write('%s (decl l.%d): %s\n' % (g, glob[g], '; '.join(parts)))
    f.write('\neqtb assignments:\n')
    for e in sorted(EQ):
        parts = ['%s l.%s' % (p, ','.join(map(str, sorted(EQ[e][p])))) for p in sorted(EQ[e])]
        f.write('%s: %s\n' % (e, '; '.join(parts)))
print(len(order), 'routines;', len(G), 'globals;', len(EQ), 'eqtb sites;', len(glob), 'globals declared')

with open(os.path.join(out, 'G.names'), 'w') as f:
    for gl in ('L', 'I'):
        names = sorted(g for g in G if (any(group[p] == 'layout' for p in G[g])) == (gl == 'L'))
        f.write('[%s] %d: ' % (gl, len(names)) + ', '.join('%s (l.%d)' % (g, glob[g]) for g in names) + '\n')
