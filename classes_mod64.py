"""Residue classes of n = (x+y+z)(1/x+1/y+1/z), positive integers x, y, z, that are attained (Proposition 4.1).
Sources of explicit triples: data/triples_1600.txt and data/triples_39_mod_64.txt (written by represent_search.py),
MacLeod's Table 1 (arXiv math/0502475,
triangle sides f, g, h; converted to x = g+h-f, y = h+f-g, z = f+g-h), n = 9 from (1,1,1).
Every triple is re-checked exactly here.  Then: for each modulus 2^k (k = 5, 6) every class allowed by
Tho's theorem and Theorem B (n != 0 mod 4; n = 1 mod 4 only if n = 9 or v2(n-9) odd >= 5) is listed with an example
or as 'no example'.
Run: python classes_mod64.py"""
from math import gcd

trip = {9: (1, 1, 1)}
for l in [l for fn in ["data/triples_1600.txt", "data/triples_39_mod_64.txt"] for l in open(fn)]:
    w = l.split(None, 3)
    if len(w) > 2 and w[1] == "P":
        t = eval(w[3].rsplit(" ", 1)[0]) if w[2] != "-" else (1, 2, 2)
        trip[int(w[0])] = tuple(t)
mac = [(2, 1, 1, 1), (26, 11, 39, 49), (74, 259, 475, 729), (218, 115, 5239, 5341), (250, 97, 10051, 10125),
       (314, 177487799, 55017780825, 55036428301), (386, 1449346321141, 2477091825117, 3921344505997),
       (394, 12017, 2356695, 2365193), (458, 395, 100989, 101251), (586, 3809, 18411, 22201), (602, 833, 14703, 15523),
       (634, 10553413, 1234267713, 1243789375), (674, 535, 170471, 170859), (746, 47867463, 6738962807, 6782043733),
       (778, 1224233861981, 91266858701995, 92430153628659), (866, 3025, 5629, 8649)]
for N, f, g, h in mac:
    x, y, z = g + h - f, h + f - g, f + g - h
    G = gcd(gcd(x, y), z)
    t = (x // G, y // G, z // G)
    trip.setdefault(4 * N + 1, t)


def chk(t, n):
    x, y, z = t
    return min(t) > 0 and (x + y + z) * (x * y + y * z + z * x) == n * x * y * z


bad = [n for n, t in trip.items() if not chk(t, n)]
print("triples:", len(trip), "failing exact check:", bad)
print("control: (1,2,3) is not a representation of 12:", not chk((1, 2, 3), 12))


def v2(a):
    c = 0
    while a % 2 == 0:
        a //= 2
        c += 1
    return c


def allowed_class(r, M):
    """is the class r mod M (M = 2^k) compatible with the theorems?"""
    if r % 4 == 0:
        return False
    if r % 4 in (2, 3):
        return True
    # n = 1 mod 4: need n = 9 or v2(n-9) odd >= 5.  The class r mod 2^k determines v2(n-9) if < k.
    w = (r - 9) % M
    if w == 0:
        return True  # v2(n-9) >= k: compatible (could be odd and large)
    v = v2(w)
    return v % 2 == 1 and v >= 5


for k in (5, 6):
    M = 2**k
    miss = []
    cov = {}
    for n in sorted(trip):
        cov.setdefault(n % M, n)
    for r in range(M):
        if allowed_class(r, M) and r not in cov:
            miss.append(r)
    viol = [n for n in trip if not allowed_class(n % M, M)]
    print("mod %d: allowed classes %d, attained %d, allowed but no example: %s, examples in excluded classes: %s"
          % (M, sum(allowed_class(r, M) for r in range(M)), sum(1 for r in cov if allowed_class(r, M)), miss, viol))
print("n = 1 mod 4 examples, with v2(n-9):", sorted((n, v2(n - 9) if n != 9 else None, trip[n]) for n in trip if n % 4 == 1))
