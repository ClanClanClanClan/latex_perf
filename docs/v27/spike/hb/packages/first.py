# gdb -batch -x first.py: which functions that the Coq pdfTeX lacks does this run call before its first page is
# written (pdfshipoutbegin), how often, and in what order they first occur
import gdb, json, os
gdb.execute('set pagination off'); gdb.execute('set breakpoint pending off')
names = [l.strip() for l in open('/m/unmodelled.txt') if l.strip()]
have, no = [], []
for n in names:
    try:
        b = gdb.Breakpoint(n, internal=True); b.silent = True; (no if b.pending else have).append(n)
    except Exception:
        no.append(n)
order, counts, done = [], {}, [False]
nums = {b.number: b.location for b in gdb.breakpoints() or []}
class Stop(Exception): pass
def stop(ev):
    if isinstance(ev, gdb.BreakpointEvent):
        for b in ev.breakpoints:
            n = b.location
            if n not in counts: order.append(n)
            counts[n] = counts.get(n, 0) + 1
            if n == 'pdfshipoutbegin': done[0] = True
gdb.events.stop.connect(stop)
gdb.execute('run', to_string=True)
while not done[0]:
    try: gdb.execute('continue', to_string=True)
    except gdb.error: break
json.dump({"order": order, "counts": counts, "no_symbol": no, "first_page": done[0]}, open(os.environ['FOUT'], 'w'))
gdb.execute('kill') if gdb.selected_inferior().pid else None
