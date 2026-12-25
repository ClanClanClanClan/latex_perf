"""Random commands for ref.c and model.ml (fixed seed, so the same every time): the parts of the
new externals that no TeX input reaches, or reaches only with few values. usage: cases.py > FILE
"""
import random
import struct

R = random.Random(20261225)
MAXI = 2 ** 31 - 1


def trees():
    # strings over two letters and short, so that equal strings, equal lengths and common
    # prefixes are frequent; tree 0 gets increasing keys, 1 decreasing, the others random ones,
    # numbers, strings (a negative key is a string number) or both
    strings = [""]
    print("S ")
    for _ in range(3000):
        s = "".join(R.choice("ab\xff") for _ in range(R.randrange(0, 9)))
        strings.append(s)
        print("S " + s.encode("latin-1").hex())
    obj = 0
    for t in range(11):
        size = R.choice([1, 2, 3, 7, 40, 300, 2500]) if t > 1 else 2500
        for k in range(size):
            obj += 1
            num, name = R.randrange(0, 2 * size + 2), -R.randrange(1, len(strings))
            key = k if t == 0 else size - k if t == 1 else \
                num if t % 3 == 2 else name if t % 3 == 0 else R.choice([num, name])
            print(f"P {t} {key} {obj}")
            if k < 60 or k % 97 == 0:
                print(f"D {t}")
            for _ in range(2):
                b = R.choice([0, 1, 1])
                print(f"F {t} {R.randrange(1, len(strings)) if b else R.randrange(0, 2 * size + 2)} {b}")
        print(f"D {t}")


def number():
    k = R.randrange(5)
    if k == 0:
        return R.randrange(-MAXI, MAXI + 1)
    if k == 1:
        return R.randrange(-2 ** 20, 2 ** 20)
    if k == 2:
        return R.choice([0, 1, -1, 2, -2, 1000, -1000, 65536, MAXI, -MAXI, -MAXI - 1])
    if k == 3:
        return R.randrange(-1000, 1001)
    return R.choice([1, -1]) * 2 ** R.randrange(0, 31) + R.choice([-1, 0, 1]) * R.randrange(0, 2)


def arithmetic():
    for _ in range(200000):
        a, n, d = number(), number(), number()
        a, n = (max(-MAXI - 1, min(MAXI, v)) for v in (a, n))
        if d == 0:                              # infinite or not a number: C leaves it undefined
            d = 1
        print(f"X {a} {n} {max(-MAXI - 1, min(MAXI, d))}")
    for _ in range(200000):
        k = R.randrange(5)
        if k == 0:
            v = R.randrange(-2 ** 33, 2 ** 33) / 4               # halves and quarters
        elif k == 1:
            v = R.uniform(-3e9, 3e9)
        elif k == 2:
            v = R.randrange(-2000, 2000) / 2
        elif k == 3:
            v = R.choice([1, -1]) * 10 ** R.uniform(-320, 308)
        else:                                                    # neighbours of a half
            v = R.randrange(-MAXI, MAXI) + 0.5
            bits = struct.unpack("<q", struct.pack("<d", v))[0] + R.choice([-1, 0, 1])
            v = struct.unpack("<d", struct.pack("<q", bits))[0]
        print("Z %016x" % struct.unpack("<Q", struct.pack("<d", v))[0])
    for v in (0.0, -0.0, float("inf"), float("-inf"), 2147483647.0, 2147483647.5, 2147483646.5,
              -2147483647.0, -2147483647.5, -2147483646.5, 5e-324, 0.49999999999999994):
        print("Z %016x" % struct.unpack("<Q", struct.pack("<d", v))[0])


trees()
arithmetic()
