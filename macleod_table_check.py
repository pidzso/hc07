"""Theorem A on the 16 triangles of MacLeod's Table 1 (arXiv math/0502475).
For each (N, f, g, h): x = g+h-f etc.; check R/r = N exactly via (x+y)(y+z)(z+x) = 4N xyz; find the
squarefree divisor D of 4N+1 with D*(xy+yz+zx) a perfect square (d = -D); check N = 2 mod 8, d = 5 mod 8.
Control: a perturbed row (h+1) must fail the R/r check.
Run: python macleod_table_check.py
"""
from math import isqrt

rows = [(2, 1, 1, 1), (26, 11, 39, 49), (74, 259, 475, 729), (218, 115, 5239, 5341), (250, 97, 10051, 10125),
        (314, 177487799, 55017780825, 55036428301), (386, 1449346321141, 2477091825117, 3921344505997),
        (394, 12017, 2356695, 2365193), (458, 395, 100989, 101251), (586, 3809, 18411, 22201),
        (602, 833, 14703, 15523), (634, 10553413, 1234267713, 1243789375), (674, 535, 170471, 170859),
        (746, 47867463, 6738962807, 6782043733), (778, 1224233861981, 91266858701995, 92430153628659),
        (866, 3025, 5629, 8649)]


def sqfree_divs(n):
    ps, q, m = [], 2, n
    while q * q <= m:
        if m % q == 0:
            ps.append(q)
            while m % q == 0:
                m //= q
        q += 1
    if m > 1:
        ps.append(m)
    ds = [1]
    for p in ps:
        ds += [x * p for x in ds]
    return ds


def check(N, f, g, h):
    x, y, z = g + h - f, h + f - g, f + g - h
    if min(x, y, z) <= 0:
        return "not a triangle"
    if (x + y) * (y + z) * (z + x) != 4 * N * x * y * z:
        return "R/r != N"
    s2 = x * y + y * z + z * x
    Ds = [D for D in sqfree_divs(4 * N + 1) if isqrt(D * s2) ** 2 == D * s2]
    if len(Ds) != 1:
        return "no D | 4N+1 with D*s2 square: %s" % Ds
    d = -Ds[0]
    ok = N % 8 == 2 and d % 8 == 5
    return "d=%d N%%8=%d d%%8=%d %s" % (d, N % 8, d % 8, "ok" if ok else "BAD")


bad = 0
for r in rows:
    res = check(*r)
    print(r[0], res)
    bad += not res.endswith("ok")
ctrl = check(26, 11, 39, 48)
print("control (26, 11, 39, 48):", ctrl)
print("RESULT", "PASS" if bad == 0 and ctrl == "R/r != N" else "FAIL")
