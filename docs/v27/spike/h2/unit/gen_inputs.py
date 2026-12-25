"""Writes two of the comparison's inputs (fixed seed): diff/inputs/bp-match-random.tex, random
patterns of CLib.v's class against random texts, and diff/inputs/bp-md5-lengths.tex, the MD5 of
strings of every length up to 200 (MD5 pads differently around multiples of 64).
usage: gen_inputs.py   (from anywhere)"""
import random
from pathlib import Path

R = random.Random(20261225)
IN = Path(__file__).resolve().parent.parent / "diff" / "inputs"
HEAD = "\\catcode`\\{=1 \\catcode`\\}=2 \\catcode`\\ =12\\scrollmode\n"


def chars(rs):
    return [chr(c) for a, b in rs for c in range(ord(a), ord(b) + 1)]


def atom(d):
    """(pattern, a function giving a random text it matches)"""
    k = R.randrange(10)
    if k < 5 or d == 0:
        c = R.choice("aabbc0 1-A,;")
        return c, lambda: c, False
    if k < 8:
        rs = [R.choice([("a", "c"), ("0", "9"), ("A", "B"), (".", "."), (",", ","), ("b", "b"), (" ", " ")])
              for _ in range(R.randrange(1, 4))]
        cs = chars(rs)
        return "[" + "".join(a if a == b else a + "-" + b for a, b in rs) + "]", lambda: R.choice(cs), False
    p, g, e = alt(d - 1)
    return "(" + p + ")", g, e


def seq(d):
    """a pattern, a function that draws a text for it, and whether it can match nothing"""
    parts, empty = [], True
    for _ in range(R.randrange(1, 5)):
        p, g, e = atom(d)
        # a star or a plus on something that can match nothing is outside the modelled class
        r = R.choice(["", "", "", "*", "+", "?"] if not e else ["", "?"])
        empty = empty and (e or r in ("*", "?"))
        lo, hi = {"": (1, 1), "*": (0, 3), "+": (1, 3), "?": (0, 1)}[r]
        parts.append((p + r, lambda g=g, lo=lo, hi=hi: "".join(g() for _ in range(R.randint(lo, hi)))))
    return "".join(p for p, _ in parts), lambda: "".join(g() for _, g in parts), empty


def alt(d):
    bs = [seq(d) for _ in range(R.choice([1, 1, 2, 3]))]
    return "|".join(b[0] for b in bs), lambda: R.choice(bs)[1](), any(b[2] for b in bs)


def pattern():
    if R.randrange(2):
        return alt(2)[:2]
    p, g, _ = seq(2)
    a, b = R.choice([("^", "$"), ("^", "$"), ("^", ""), ("", "$")])
    return a + p + b, g


def main():
    out, n = [HEAD], 0
    for _ in range(400):
        p, g = pattern()
        while len(p) > 22:       # on longer nested patterns glibc's matcher can run for hours
            p, g = pattern()
        ts = [g() for _ in range(4)] + ["".join(R.choice("abc01A .,-;") for _ in range(R.randrange(0, 7))) for _ in range(3)]
        t = g()
        i = R.randrange(len(t) + 1)
        ts.append(t[:i] + R.choice("abc0A.") + t[i + R.randrange(2):])         # nearly a match
        out.append("\\message{" + "".join("\\pdfmatch{%s}{%s}" % (p, t) for t in ts) + "}\n")
        n += len(ts)
    out.append("\\end\n")
    (IN / "bp-match-random.tex").write_text("".join(out))
    out = [HEAD]
    for k in range(201):
        out.append("\\message{\\pdfmdfivesum{%s}}\n" % "".join(R.choice("abcXYZ019 .,;:+-/()[]") for _ in range(k)))
    out.append("\\end\n")
    (IN / "bp-md5-lengths.tex").write_text("".join(out))
    print(n, "matches, 201 sums")


main()
