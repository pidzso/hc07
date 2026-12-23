"""The ratio R / r_e for an excircle (Proposition 8.1; Halbeisen, Hungerbuhler, Shamsi Zargar, arXiv 2512.15237): R / r_e = N.
With x = g+h-f, y = h+f-g, z = f+g-h > 0 (r_e the exradius opposite side h):
  R/r_e = 2fgh / ((f+g+h)(f-g-h)(g-h-f)) = (x+y)(y+z)(z+x) / (4 x y (x+y+z)).
Part 1: exact check of the paper's Table 1 triangles (sides f, g, h) by formula (3).
Part 2: brute force over 1 <= x <= y <= B, 1 <= z <= B (formula symmetric in x, y), integer N recorded
with an example, every example re-checked exactly; residue classes of the N found.
Run: python excircle_table.py B"""
import sys
from collections import Counter
from fractions import Fraction
from math import gcd

import numpy as np

B = int(sys.argv[1])
table = [(3, 25, 27, 8), (5, 121, 147, 40), (8, 49, 50, 6), (10, 121, 128, 15), (11, 471969, 591976, 142885),
         (13, 24037, 35000, 11913), (15, 243, 245, 16), (17, 4107, 4205, 272), (23, 363, 368, 17), (24, 242, 243, 10),
         (26, 1568, 1587, 65), (27, 24900840, 26234439, 1866059), (29, 256, 261, 11), (31, 130355, 126736, 6171),
         (32, 84568, 73947, 11830), (33, 1323, 1352, 55), (34, 529, 640, 119), (35, 847, 845, 24), (36, 5043, 5415, 448),
         (37, 31423, 31205, 888), (38, 150544, 164331, 15895), (39, 116467264, 143721781, 28780245),
         (41, 158251147734128961, 179454792712801424, 23209487182638905), (42, 841, 864, 35),
         (43, 2989137, 2805275, 219128), (46, 18910493440839, 18598307793911, 571951808000), (48, 675, 676, 14),
         (50, 2401, 2535, 160)]
ok = 0
for N, f, g, h in table:
    tri = f + g > h and g + h > f and h + f > g
    q = Fraction(2 * f * g * h, (f + g + h) * (f - g - h) * (g - h - f))
    good = tri and q == N
    ok += good
    if not good:
        print("TABLE MISMATCH", N, f, g, h, q)
print("table rows checked:", len(table), "exact matches:", ok)
# wrong-N control: the check must reject
f, g, h = 25, 27, 8
print("control (25,27,8) gives N=4? ", Fraction(2 * f * g * h, (f + g + h) * (f - g - h) * (g - h - f)) == 4)

found = {}
zs = np.arange(1, B + 1, dtype=np.int64)
for x in range(1, B + 1):
    for y in range(x, B + 1):
        num = (x + y) * (y + zs) * (zs + x)
        den = 4 * x * y * (x + y + zs)
        hit = np.nonzero(num % den == 0)[0]
        for i in hit:
            z = int(zs[i])
            if gcd(gcd(x, y), z) != 1:
                continue
            N = ((x + y) * (y + z) * (z + x)) // (4 * x * y * (x + y + z))
            if N not in found:
                found[N] = (x, y, z)
Ns = sorted(found)
for N in Ns:
    x, y, z = found[N]
    assert Fraction((x + y) * (y + z) * (z + x), 4 * x * y * (x + y + z)) == N
    f, g, h = Fraction(y + z, 2), Fraction(z + x, 2), Fraction(x + y, 2)
    assert Fraction(2 * f * g * h, (f + g + h) * (f - g - h) * (g - h - f)) == N
print("N found by brute force (B=%d):" % B, Ns)
print("examples:", {N: found[N] for N in Ns[:60]})
allN = sorted(set(r[0] for r in table))
print("values N of the table:", allN)
for q in (8, 16, 3, 5):
    c = Counter(N % q for N in allN)
    print("mod", q, "classes attained:", sorted(c), "missing:", [r for r in range(q) if r not in c])
