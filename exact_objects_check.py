# Exact checks of explicit objects: MacLeod's Table 1 (Theorems A and B), the excircle table and triangles (Proposition 8.1)
# and Table 3 of the paper (Proposition 8.2, data/table3.txt). Run: python exact_objects_check.py
from fractions import Fraction as Fr


def Rr_in(f, g, h):
    return Fr(2 * f * g * h, (f + g - h) * (f + h - g) * (g + h - f))


def Rr_ex(f, g, h):
    """R / r_h, excircle touching h from outside (arXiv 2512.15237 eq. (3))"""
    return Fr(2 * f * g * h, (f + g + h) * (g + h - f) * (h + f - g))


def is_tri(f, g, h):
    return f > 0 and g > 0 and h > 0 and f + g > h and g + h > f and h + f > g


def v2(x):
    k = 0
    while x % 2 == 0:
        x //= 2; k += 1
    return k


print("== MacLeod 2005 Table 1 (incircle), as triples x,y,z and n")
mac = [(2, 1, 1, 1), (26, 11, 39, 49), (74, 259, 475, 729), (218, 115, 5239, 5341), (250, 97, 10051, 10125),
       (314, 177487799, 55017780825, 55036428301), (386, 1449346321141, 2477091825117, 3921344505997),
       (394, 12017, 2356695, 2365193), (458, 395, 100989, 101251), (586, 3809, 18411, 22201),
       (602, 833, 14703, 15523), (634, 10553413, 1234267713, 1243789375), (674, 535, 170471, 170859),
       (746, 47867463, 6738962807, 6782043733), (778, 1224233861981, 91266858701995, 92430153628659),
       (866, 3025, 5629, 8649)]
for N, f, g, h in mac:
    r = Rr_in(f, g, h)
    x, y, z = g + h - f, h + f - g, f + g - h
    nn = Fr((x + y + z) * (x * y + y * z + z * x), x * y * z)
    print(N, "tri", is_tri(f, g, h), "R/r", r, "ok", r == N, "n", nn, "n=4N+1", nn == 4 * N + 1,
          "N mod 8", N % 8, "v2(N-2)", v2(N - 2) if N != 2 else None, "v2(n-9)", v2(4 * N - 8) if N != 2 else None)
print("control: perturbed side (11,39,48) gives", Rr_in(11, 39, 48))

print("== arXiv 2512.15237 Table 1 (excircle) rows")
tab = [(3, 25, 27, 8), (5, 121, 147, 40), (8, 49, 50, 6), (10, 121, 128, 15), (11, 471969, 591976, 142885),
       (13, 24037, 35000, 11913), (15, 243, 245, 16), (17, 4107, 4205, 272), (23, 363, 368, 17), (24, 242, 243, 10),
       (26, 1568, 1587, 65), (27, 24900840, 26234439, 1866059), (29, 256, 261, 11), (31, 130355, 126736, 6171),
       (32, 84568, 73947, 11830), (33, 1323, 1352, 55), (34, 529, 640, 119), (35, 847, 845, 24), (36, 5043, 5415, 448),
       (37, 31423, 31205, 888), (38, 150544, 164331, 15895), (39, 116467264, 143721781, 28780245),
       (41, 158251147734128961, 179454792712801424, 23209487182638905), (42, 841, 864, 35),
       (43, 2989137, 2805275, 219128), (46, 18910493440839, 18598307793911, 571951808000), (48, 675, 676, 14),
       (50, 2401, 2535, 160)]
okc = 0
for N, f, g, h in tab:
    ok = is_tri(f, g, h) and Rr_ex(f, g, h) == N
    okc += ok
    if not ok:
        print("ROW FAILS", N, f, g, h, Rr_ex(f, g, h))
print("rows", len(tab), "exact ok", okc, "classes mod 16 present:", sorted(set(N % 16 for N, *_ in tab)))

print("== the three excircle triangles, class 12 mod 16")
for N, f, g, h in [(60, 5445, 5041, 448), (108, 3025, 3072, 63), (220, 7921, 8000, 99)]:
    rs = [Rr_ex(f, g, h), Rr_ex(g, h, f), Rr_ex(h, f, g)]
    print(N, "tri", is_tri(f, g, h), "R/r_h", rs[0], "match", rs[0] == N, "all three excircles", rs, "N mod 16", N % 16)
print("control: (5445,5041,449) gives", Rr_ex(5445, 5041, 449))
values = [N for N, *_ in tab] + [60, 108, 220]
for q in (16, 3, 5):
    print("table and the three triangles: classes missing mod", q, [c for c in range(q) if c not in {N % q for N in values}])

print("== Table 3 of the paper: R/r = 2 + 1/M")
rows = [tuple(map(int, l.replace("(", " ").replace(")", " ").replace(",", " ").split())) for l in open("data/table3.txt")]
ok3 = [Fr((x + y) * (y + z) * (z + x), 4 * x * y * z) == 2 + Fr(1, M) and min(x, y, z) > 0 for M, x, y, z in rows]
print("rows", len(rows), "exact ok", sum(ok3))
for q in (16, 3, 5):
    print("classes of M missing mod", q, [c for c in range(q) if c not in {r[0] % q for r in rows}])
M, x, y, z = rows[0]
print("control: first row with z + 1 accepted:", Fr((x + y) * (y + z + 1) * (z + 1 + x), 4 * x * y * (z + 1)) == 2 + Fr(1, M))
