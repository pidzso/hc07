"""Builds Tables 1, 2 and 3 of the paper from the data files; every entry is verified from its defining equation.
Table 1: for each class of n mod 64 the triple with the smallest largest entry among data/triples_1600.txt,
data/triples_39_mod_64.txt, MacLeod's Table 1 and data/enumeration_3000.txt.  Table 2: the triangles of
data/triangles_8000_5000.txt with D (the squarefree D dividing 4N+1 for which D(xy+yz+zx) is a square), D mod 8 and
v_2(N-2).  Table 3: for each class of M mod 16 the triple with the smallest largest entry in data/family_M_300.txt.
Writes data/table1.txt and data/table3.txt.  Run: python paper_tables.py"""
import re
from fractions import Fraction as F
from math import gcd, isqrt

MAC = [(2, 1, 1, 1), (26, 11, 39, 49), (74, 259, 475, 729), (218, 115, 5239, 5341), (250, 97, 10051, 10125),
       (314, 177487799, 55017780825, 55036428301), (386, 1449346321141, 2477091825117, 3921344505997),
       (394, 12017, 2356695, 2365193), (458, 395, 100989, 101251), (586, 3809, 18411, 22201), (602, 833, 14703, 15523),
       (634, 10553413, 1234267713, 1243789375), (674, 535, 170471, 170859), (746, 47867463, 6738962807, 6782043733),
       (778, 1224233861981, 91266858701995, 92430153628659), (866, 3025, 5629, 8649)]


def is_represented(n, t):
    x, y, z = t
    return min(t) > 0 and (x + y + z) * (x * y + y * z + z * x) == n * x * y * z


def v2(m):
    k = 0
    while m % 2 == 0:
        m //= 2
        k += 1
    return k


# Table 1
trip = {}
for name in ('data/triples_1600.txt', 'data/triples_39_mod_64.txt'):
    for l in open(name):
        m = re.match(r'(\d+) P \S+ \((\d+), (\d+), (\d+)\)', l)
        if m:
            n, *t = map(int, m.groups())
            trip[n] = tuple(t)
for N, f, g, h in MAC:
    x, y, z = g + h - f, h + f - g, f + g - h
    G = gcd(gcd(x, y), z)
    trip.setdefault(4 * N + 1, (x // G, y // G, z // G))
for l in open('data/enumeration_3000.txt'):
    w = l.split()
    if w[0] == 'n':
        n, t = int(w[1]), tuple(map(int, w[5:]))
        if n not in trip or max(t) < max(trip[n]):
            trip[n] = t
best = {}
for n, t in trip.items():
    assert is_represented(n, t), (n, t)
    r = n % 64
    if r not in best or max(t) < max(best[r][1]):
        best[r] = (n, tuple(sorted(t)))
print('Table 1: classes mod 64:', len(best))
with open('data/table1.txt', 'w', newline='\n') as out:
    for r in sorted(best):
        print('  class %d: n = %d, (x, y, z) = %s, verified' % (r, *best[r]))
        out.write('%d %s\n' % best[r])

# Table 2
print('Table 2: N, a, b, c, D, D mod 8, v2(N-2)')
values = set()
rows = bad = 0
for l in open('data/triangles_8000_5000.txt'):
    N, a, b, c = map(int, l.split())
    x, y, z = b + c - a, c + a - b, a + b - c
    assert min(x, y, z) > 0 and (x + y) * (y + z) * (z + x) == 4 * N * x * y * z
    n = 4 * N + 1
    q = x * y + y * z + z * x
    ds = [d for d in range(1, n + 1) if n % d == 0 and isqrt(d * q) ** 2 == d * q
          and all(d % (p * p) for p in range(2, isqrt(d) + 1))]
    assert len(ds) == 1
    D = ds[0]
    k = v2(N - 2)
    values.add(k)
    rows += 1
    bad += not (N % 8 == 2 and D % 8 == 3 and k % 2 == 1)
    print('  %d %d %d %d D=%d D mod 8=%d v2(N-2)=%d' % (N, a, b, c, D, D % 8, k))
print('Table 2: triangles', rows, 'values of v2(N-2):', sorted(values), 'against Theorem A or B:', bad)

# Table 3
fam = {}
for l in open('data/family_M_300.txt'):
    m = re.match(r'(\d+) .*P \(-?\d+, \((\d+), (\d+), (\d+)\)\)', l)
    if m:
        M, x, y, z = map(int, m.groups())
        assert F((x + y) * (y + z) * (z + x), 4 * x * y * z) == 2 + F(1, M)
        fam[M] = (x, y, z)
best = {}
for M, t in fam.items():
    r = M % 16
    if r not in best or max(t) < max(best[r][1]):
        best[r] = (M, t)
print('Table 3: values of M with a triple:', len(fam), 'classes mod 16:', len(best))
with open('data/table3.txt', 'w', newline='\n') as out:
    for r in sorted(best):
        print('  class %d: M = %d, (x, y, z) = %s, verified' % (r, *best[r]))
        out.write('%d %s\n' % best[r])
print('classes of these M mod 3:', sorted({v[0] % 3 for v in best.values()}), 'mod 5:', sorted({v[0] % 5 for v in best.values()}))
x, y, z = trip[105]
print('control: the triple of n = 105 is accepted for n = 106:', is_represented(106, (x, y, z)))
