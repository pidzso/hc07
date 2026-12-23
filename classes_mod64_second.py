# Second program for Proposition 4.2: verifies the triples as data and lists the allowed classes that they attain.
# Run: python classes_mod64_second.py                          (the data files and MacLeod's Table 1)
#      python classes_mod64_second.py data/table1.txt          (the triples of Table 1 of the paper only)
#      python classes_mod64_second.py data/table1.txt perturb  (control: z replaced by z + 1 in every triple)
import re
import sys
from fractions import Fraction as Fr

trip = set()
for fn in sys.argv[1:2] or ["data/triples_1600.txt", "data/triples_39_mod_64.txt"]:
    for l in open(fn):
        for m in re.finditer(r"\((\d+), (\d+), (\d+)\)", l):
            trip.add(tuple(sorted(int(g) for g in m.groups())))
# MacLeod 2005 Table 1 (sides f,g,h) -> x,y,z
mac = [(1, 1, 1), (11, 39, 49), (259, 475, 729), (115, 5239, 5341), (97, 10051, 10125),
       (177487799, 55017780825, 55036428301), (1449346321141, 2477091825117, 3921344505997),
       (12017, 2356695, 2365193), (395, 100989, 101251), (3809, 18411, 22201), (833, 14703, 15523),
       (10553413, 1234267713, 1243789375), (535, 170471, 170859), (47867463, 6738962807, 6782043733),
       (1224233861981, 91266858701995, 92430153628659), (3025, 5629, 8649)]
if sys.argv[2:] == ["perturb"]:
    trip = {(x, y, z + 1) for x, y, z in trip}
for f, g, h in mac if len(sys.argv) == 1 else []:
    trip.add(tuple(sorted((g + h - f, h + f - g, f + g - h))))


def nval(t):
    x, y, z = t
    return Fr((x + y + z) * (x * y + y * z + z * x), x * y * z)


ns = {}
bad = []
for t in trip:
    if min(t) <= 0:
        bad.append(t); continue
    v = nval(t)
    if v.denominator != 1:
        bad.append(t); continue
    ns.setdefault(int(v), t)
print("triples", len(trip), "non-representations", len(bad), bad, "distinct n", len(ns))
print("control: (1,2,4) value", nval((1, 2, 4)))


def v2(x):
    k = 0
    while x % 2 == 0:
        x //= 2; k += 1
    return k


def allowed(c, M):
    """class c mod M (M = 2^k, k>=5) allowed by Tho's theorem and Theorem B: n = 2,3 mod 4, or n = 9 mod 32 with v2(n-9) odd possible"""
    if c % 4 in (2, 3):
        return True
    if c % 4 == 0:
        return False
    if c % 32 != 9:
        return False
    r = (c - 9) % M
    if r == 0:
        return True  # v2(n-9) >= log2 M, can be odd
    return v2(r) % 2 == 1


for M in (32, 64):
    al = [c for c in range(M) if allowed(c, M)]
    att = set(n % M for n in ns)
    print("mod", M, "allowed", len(al), "attained-allowed", len([c for c in al if c in att]),
          "missing", [c for c in al if c not in att], "attained but excluded", sorted(c for c in att if c not in al))
print("n=1 mod 4 values and v2(n-9):", sorted((n, v2(n - 9) if n != 9 else None) for n in ns if n % 4 == 1))
print("n = 0 mod 4 among triples:", [n for n in ns if n % 4 == 0])
