"""For 10 <= n <= NMAX with n = RES mod MOD: is n = (x+y+z)(1/x+1/y+1/z) with x, y, z positive integers?
Per n: 'P' + explicit triple (verified exactly), 'L' (some d<0 everywhere locally soluble, no point found
with |s|,|t| <= H), or 'X' (every d<0 locally insoluble at some bad prime: provably not positively represented).
Run: python represent_search.py NMAX H MOD RES   (MOD RES = 1 0 for every n)
"""
import sys
from fractions import Fraction
from math import gcd, isqrt

import local_test_theoremB as L
L.low_priority()

NMAX = int(sys.argv[1]); MOD, RES = int(sys.argv[3]), int(sys.argv[4])
H = int(sys.argv[2])
print("# n status d_ELS triple")
for n in range(10, NMAX + 1):
    if n % MOD != RES:
        continue
    if n == 10:
        print(n, "P", "-", (1, 2, 2), L.check_triple((1, 2, 2), 10))
        continue
    a, b = L.curve(n)
    rep = L.els_report(n)
    els = [d for d, (f, u) in rep.items() if not f and not u]
    und = [d for d, (f, u) in rep.items() if not f and u]
    if not els and not und:
        print(n, "X")
        continue
    found = None
    for d in els + und:
        c = b // d
        for t in range(1, H + 1):
            for s in range(1, H + 1):
                if gcd(s, t) != 1:
                    continue
                F = d * s**4 + a * s * s * t * t + c * t**4
                if F >= 0 and isqrt(F) ** 2 == F:
                    X = Fraction(d * s * s, t * t)
                    tr = L.triple_from_point(n, X)
                    if tr and L.check_triple(tr, n):
                        found = (d, tr)
                        break
            if found:
                break
        if found:
            break
    if found:
        print(n, "P", found[0], found[1], True)
    else:
        print(n, "L", els, "undecided:" + str(und) if und else "")
    sys.stdout.flush()
