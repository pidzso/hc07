"""Triangles with R/r_e = 60, 108, 220 (Proposition 8.1) from the points (u, v) below on the curve of arXiv 2512.15237, eq. (9),
via the paper's Theorem 5 formulas; the triangle is checked exactly by formula (3) of that paper, which uses the sides only.
Control: the same check with the third side increased by 1 must reject.
Run: python excircle_points.py"""
from fractions import Fraction as Fr
from math import isqrt, gcd

def sqrtq(q):
    a, b = q.numerator, q.denominator
    ra, rb = isqrt(a), isqrt(b)
    assert ra * ra == a and rb * rb == b
    return Fr(ra, rb)

for N, u, v in [(60, Fr(5041), Fr(707160)), (108, Fr(64), Fr(13896)), (220, Fr(100), Fr(44110))]:
    for vv in (v, -v):
        x = -4 * N * (vv + 2 * N * u) / ((u - 1) * (u + 4 * N - 1))
        if not (0 < x < 1):
            continue
        Bq = x**4 + 4 * (2 * N - 1) * x**3 + 4 * (4 * N * N - 2 * N + 1) * x**2 - 32 * N * N * x + 16 * N * N
        rB = sqrtq(Bq)
        A1 = -x * x - 2 * (2 * N - 1) * x + 4 * N
        A2 = -x * x + 2 * (2 * N + 1) * x - 4 * N
        f, g, h = (A1 - rB) / (2 * x), x, (A2 + rB) / (2 * x)
        L = 1
        for w in (f, g, h):
            L = L * w.denominator // gcd(L, w.denominator)
        f, g, h = [int(w * L) for w in (f, g, h)]
        G = gcd(gcd(f, g), h); f, g, h = f // G, g // G, h // G
        ok = min(f, g, h) > 0 and f + g > h and g + h > f and h + f > g and Fr(2 * f * g * h, (f + g + h) * (f - g - h) * (g - h - f)) == N
        print(N, (f, g, h), "verified" if ok else "FAILED")
        h += 1
        print("control", (f, g, h), "accepted" if Fr(2 * f * g * h, (f + g + h) * (f - g - h) * (g - h - f)) == N else "rejected")
