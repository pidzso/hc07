"""MacLeod's second family R/r = 2 + 1/M, i.e. n = 4R/r + 1 = 9 + 4/M (Proposition 8.2).
Curve F_M: v^2 = u^3 + (6M^2+12M+4) u^2 + M^3 (9M+4) u  (= E_n scaled: X = 4u/M^2).
For 1 <= M <= MMAX: ELS negative d (generic local solver at the bad primes), and a point search
|s|,|t| <= H on the quartics; a found point is turned into a positive triple and checked exactly
against (x+y+z)(1/x+1/y+1/z) = 9 + 4/M.  Run: python second_family_search.py MMAX H"""
import sys
from fractions import Fraction
from math import gcd, isqrt

from sympy import factorint

import local_test_theoremB as L
L.low_priority()

MMAX, H = int(sys.argv[1]), int(sys.argv[2])


def negdivs(B):
    ps = sorted(factorint(B))
    out = []
    for mask in range(1 << len(ps)):
        d = 1
        for i, q in enumerate(ps):
            if mask >> i & 1:
                d *= q
        out.append(-d)
    return out


for M in range(1, MMAX + 1):
    A = 6 * M * M + 12 * M + 4
    B = M**3 * (9 * M + 4)
    n = Fraction(9 * M + 4, M)
    bad = sorted(set([2]) | set(factorint(B)) | set(factorint(2 * M + 1)))
    els = []
    for d in negdivs(B):
        if all(L.quartic_locally_soluble((d, 0, A, 0, B // d), p) is not False for p in bad):
            els.append(d)
    found = None
    for d in els:
        c = B // d
        for t in range(1, H + 1):
            for s in range(1, H + 1):
                if gcd(s, t) != 1:
                    continue
                F = d * s**4 + A * s * s * t * t + c * t**4
                if F >= 0 and isqrt(F) ** 2 == F:
                    X = Fraction(4 * d * s * s, t * t * M * M)
                    tr = L.triple_from_point(n, X)
                    if tr and L.check_triple(tr, n):
                        found = (d, tr)
                        break
            if found:
                break
        if found:
            break
    print(M, "ELS" if els else "none", els, "P" if found else "-", found if found else "")
    sys.stdout.flush()
