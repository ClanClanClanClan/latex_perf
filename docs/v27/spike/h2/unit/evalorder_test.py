#!/usr/bin/env python3
"""Tests of ../translate/evalorder.py on tiny made-up programs: each says whether the order in which C computes
two operands can matter there. "conflict" = it can, so the model must stop; "settled" = the rules
show that it cannot (or the model marks the variable it depends on as undefined).

usage: python3 -B evalorder_test.py [DIR]    DIR: test the evalorder.py of that folder instead
"""
import pathlib, sys
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else str(pathlib.Path(__file__).resolve().parents[1] / "translate"))
import evalorder as eo
from lower import T

I32 = T("scalar", ct="i32", lo=0, hi=9)
G0, G1, G5 = ("glob", 3), ("glob", 4), ("glob", 8)          # the program's variables g0, g1, g5
num = lambda n: ("int", "i32", n)
load = lambda x: ("load", "i32", x)
local = lambda k: ("loc", k)
to = lambda x, e: ("asg", x, "i32", e)
call = lambda p, n: ("call", p, [("val", "i32", num(n))])
add = lambda a, b: ("bin", "add", "i32", a, b)
seq = lambda *s: ("seq", list(s))
if_ = lambda c, a, b=("skip",): ("if", c, a, b)
leave = ("ext", "uexit", [("val", "i32", num(1))])           # ends the run


def proc(i, name, body, params=(("b", "val", 1),)):
    return dict(name=name, id=i, params=list(params), frame=3, layout=[], body=body, result=None, labels=[])


def q_writes_g0(body, then=None):
    """main: g5 := Q(0) + g0, where Q has this body"""
    return [proc(0, "main", to(G5, add(call(1, 0), load(G0))), ()), proc(1, "Q", body)]


def q_and_r(q, r, target=G5):
    """main: target := Q(0) + R(0)"""
    return [proc(0, "main", to(target, add(call(1, 0), call(2, 0))), ()), proc(1, "Q", q), proc(2, "R", r)]


SET7, SET8, B = to(G0, num(7)), to(G0, num(8)), load(local(0))
CASES = [
    ("Q writes what the other operand reads", "conflict", q_writes_g0(SET7)),
    ("Q would write it only if its argument were not 0", "settled", q_writes_g0(if_(B, SET7))),
    ("the same, but a goto jumps into the part skipped", "conflict",
     q_writes_g0(seq(("goto", 5), if_(B, seq(("label", 5), SET7))))),
    ("the same, with the goto after it", "conflict",
     q_writes_g0(seq(if_(B, seq(("label", 5), SET7, ("goto", 9))), ("goto", 5), ("label", 9)))),
    ("Q calls itself with another argument and then writes", "conflict",
     q_writes_g0(if_(B, SET7, ("pcall", 1, [("val", "i32", num(1))])))),
    ("Q jumps back to the write", "conflict",
     q_writes_g0(seq(("goto", 2), ("label", 1), SET7, ("return",), ("label", 2), ("goto", 1)))),
    ("Q changes its argument first", "conflict", q_writes_g0(seq(to(local(0), num(1)), if_(B, SET7)))),
    ("Q writes through a var parameter that may be the variable read", "conflict",
     [proc(0, "main", ("pcall", 2, [("ref", G0)]), ()),
      proc(2, "R", to(G5, add(("call", 1, [("ref", ("ref", 0))]), load(G0))), [("i", "ref", 1)]),
      proc(1, "Q", to(("ref", 0), num(7)), [("v", "ref", 1)])]),
    ("both write the same constant", "settled", q_and_r(SET7, if_(load(G1), SET7))),
    ("they write different constants, nobody reads them there", "settled", q_and_r(SET7, SET8)),
    ("they write the variable that is then assigned", "conflict", q_and_r(SET7, SET8, target=G0)),
    ("the second writes and ends the run", "conflict", q_and_r(SET7, seq(SET8, leave))),
    ("the first writes and ends the run", "conflict", q_and_r(seq(SET7, leave), SET7)),
]


def check(procs):
    L = type("L", (), {})()
    names = ["mltexenabledp", "zmem", "zeqtb"] + [f"g{i}" for i in range(8)]
    L.globals = {n: (i, I32) for i, n in enumerate(names)}
    k = len(names)
    # the externals' effects name real variables and procedures: give each an empty one
    for e in eo.EXT_EFFECTS.values():
        for n in (n for group in e[:4] for n in group if n != "*"):
            if n not in L.globals:
                L.globals[n] = (k, I32); k += 1
        for n in e[4]:
            if n not in {p["name"] for p in procs}:
                procs.append(proc(1000 + k, n, ("skip",), ())); k += 1
    L.procs = {p["name"]: p for p in procs}
    conflicts, _, _, settled = eo.check(L, procs)
    return "conflict" if conflicts else "settled" if settled else "nothing to settle"


eo.NORETURN_DECLARED = ()
good = 0
for name, want, procs in CASES:
    got = check(procs); good += got == want
    print(("ok   " if got == want else "BAD  ") + f"{name}: {got}" + ("" if got == want else f", expected {want}"))
print(f"evalorder tests: {good}/{len(CASES)}")
sys.exit(good != len(CASES))
