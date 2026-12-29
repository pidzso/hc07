"""Checks Lemmas 3.1, 3.3 and 3.5 and Theorem 3.7 for N != 2 mod 8, in the form of the case analysis of the formal
proof (described in lean/README.md), in exact arithmetic.

Run: python theorem36_check.py [NMAX] [mutate]   (default NMAX = 3000)
The exit code is 0 only if every check passes.

Checks:
 C-L2   Lemma 2.2 as an identity of rational functions (sympy, exact).
 C-TRI  Lemmas 2.1 to 2.3 on every integer triangle found by a small search plus two known larger ones:
        R/r computed from sides with Fractions, u, d, s, t, W built and F_d(s,t) = W^2 checked exactly;
        also N = 2 mod 8 and d = 5 mod 8 (Theorem A).
 C-TAB  Lemmas 3.1 and 3.3 (2-adic), the finite table: for every N mod 256 and every odd d mod 256 in the
        classes of Lemma 3.1 (d = 3 mod 4, any N) and Lemma 3.3 together with N = 6 mod 8 of Proposition 3.4 (N = 0, 4, 6 mod 8, d = 5 mod 8), no x in Z/256
        with g(x) = d x^4 + A x^2 + e a square mod 256, and no
        x in 2Z/256 with h(x) = e x^4 + A x^2 + d a square mod 256 (e = B d^-1 mod 256).
        Must-fail controls: classes outside both lemmas (d = 1 mod 8; N = 2 mod 8 with d = 5 mod 8) do show solutions.
 C-J    the Jacobi symbol (d/N') equals the formula of lean/README.md (Lean: jacobi_formula),
        all N <= NMAX, all d.
 C-P    Lemma 3.5: p odd, p | N, (d/p) = -1 -> the exact p-adic tester (local_test_theorem36.py) says insoluble.
        Control: some (N,d,p) with p | N, (d/p) = +1 are soluble (the tester can say yes).
 C-MAIN Theorem 3.7: for 1 <= N <= NMAX, N != 2 mod 8, every negative squarefree d | 4N+1 is killed at
        the place the case analysis names (Lean: theorem_A), confirmed by the tester. Control: for N = 2 mod 8 the same rule
        leaves survivors, and these include 26 and 74 (MacLeod's triangles).
mutate: Lemma 3.3 and the case analysis are also claimed for N = 2 mod 8, which is wrong; the run must end with RESULT FAIL.
At most 10 FAIL lines are printed; the last line has the number of failures.
"""
import sys
from fractions import Fraction
from math import gcd, isqrt

from sympy import factorint, jacobi_symbol
import sympy as sp

import local_test_theorem36 as pad

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
MUTATE = sys.argv[2:] == ["mutate"]
EXCL = -1 if MUTATE else 2
fails = []


def log(s):
    print(s, flush=True)


def check(cond, msg):
    if not cond:
        fails.append(msg)
        if len(fails) <= 10:
            log("FAIL " + msg)


def AB(N):
    return 2 * (2 * N * N - 2 * N - 1), 4 * N + 1


def sqfree_part(n):
    """signed squarefree part of a nonzero integer"""
    sgn = -1 if n < 0 else 1
    r = 1
    for p, e in factorint(abs(n)).items():
        if e % 2:
            r *= p
    return sgn * r


# ---------------- C-L2
x, y, z = sp.symbols("x y z", positive=True)
n = (x + y + z) * (x * y + y * z + z * x) / (x * y * z)
N_ = (n - 1) / 4
A_ = 2 * (2 * N_**2 - 2 * N_ - 1)
B_ = 4 * N_ + 1
u_ = -(x * y + y * z + z * x) / y**2
v_ = 2 * N_ * (x - z) / (x + z) * u_
check(sp.simplify(v_**2 - (u_**3 + A_ * u_**2 + B_ * u_)) == 0, "C-L2 identity")
check(sp.simplify(A_**2 - 4 * B_ - 16 * N_**3 * (N_ - 2)) == 0, "C-L2 discriminant identity")
log("C-L2 done")

# ---------------- C-TRI
def tri_check(a, b, c):
    X, Y, Z = b + c - a, c + a - b, a + b - c
    assert X > 0 and Y > 0 and Z > 0
    if (2 * a * b * c) % (X * Y * Z):
        return None
    s2 = Fraction(a + b + c, 2)
    K2 = s2 * (s2 - a) * (s2 - b) * (s2 - c)
    # R/r = abc s / (4 K^2)
    ratio = Fraction(a * b * c) * s2 / (4 * K2)
    if ratio.denominator != 1:
        return None
    N = ratio.numerator
    A, B = AB(N)
    check((X + Y + Z) * (X * Y + Y * Z + Z * X) == (4 * N + 1) * X * Y * Z, f"Lemma 2.1 {a,b,c}")
    u = Fraction(-(X * Y + Y * Z + Z * X), Y * Y)
    vv = u**3 + A * u**2 + B * u
    m = Fraction(2 * N * (X - Z), X + Z)
    check(vv == (m * u) ** 2, f"Lemma 2.2 {a,b,c}")
    # Lemma 2.3: u = mm/e^2 in lowest terms, d = sqfree part of mm
    num, den = u.numerator, u.denominator
    e = isqrt(den)
    check(e * e == den, f"Lemma 2.3 denominator square {a,b,c}")
    d = sqfree_part(num)
    s = isqrt(num // d)
    check(d * s * s == num and d < 0 and B % d == 0, f"Lemma 2.3 d {a,b,c} d={d}")
    F = d * s**4 + A * s * s * e * e + (B // d) * e**4
    W = isqrt(F) if F >= 0 else -1
    check(F >= 0 and W * W == F and gcd(s, e) == 1, f"Lemma 2.3 quartic {a,b,c}")
    check(N % 8 == 2 and d % 8 == 5, f"triangle with N={N} not 2 mod 8, or d={d} not 5 mod 8 {a,b,c}")
    return N, d


found = []
LIM = 260
for c in range(1, LIM):
    for b in range(1, c + 1):
        for a in range(max(1, c - b + 1), b + 1):
            r = tri_check(a, b, c)
            if r:
                found.append(((a, b, c), r))
for tri in [(11, 39, 49), (27, 1805, 1813)]:
    r = tri_check(*tri)
    check(r is not None, f"known triangle {tri}")
    found.append((tri, r))
prim = sorted({(t, r) for t, r in found if gcd(gcd(*t), 1) == 1 and gcd(gcd(t[0], t[1]), t[2]) == 1})
log(f"C-TRI: {len(found)} triangles with integer R/r (sides < {LIM} plus 2 known); primitive: "
    + "; ".join(f"{t} N={r[0]} d={r[1]}" for t, r in prim))

# ---------------- C-TAB
M = 256
sqM = set((w * w) % M for w in range(M))


def table_class_has_solution(Nr, dr):
    A = (2 * (2 * Nr * Nr - 2 * Nr - 1)) % M
    B = (4 * Nr + 1) % M
    e = (B * pow(dr, -1, M)) % M
    for xx in range(M):
        if (dr * xx**4 + A * xx * xx + e) % M in sqM:
            return True
    for xx in range(0, M, 2):
        if (e * xx**4 + A * xx * xx + dr) % M in sqM:
            return True
    return False


cnt_T1 = cnt_T2 = 0
before = len(fails)
for Nr in range(M):
    for dr in range(1, M, 2):
        inT1 = dr % 4 == 3                                    # Lemma 3.1: every N
        inT2 = Nr % 2 == 0 and Nr % 8 != EXCL and dr % 8 == 5   # Lemma 3.3, and N = 6 mod 8 (Proposition 3.4)
        if inT1 or inT2:
            check(not table_class_has_solution(Nr, dr), f"C-TAB class N={Nr} d={dr} has a solution mod {M}")
            cnt_T1 += inT1
            cnt_T2 += inT2
cnt_bad = len(fails) - before
# controls: these must have solutions
ctrl = [(Nr, 1) for Nr in range(0, M, 2)] + [(Nr, 5) for Nr in range(2, M, 8)] + [(2, 13)]
nctrl = sum(table_class_has_solution(Nr, dr) for Nr, dr in ctrl)
check(nctrl == len(ctrl), "C-TAB controls: a class outside both lemmas shows no solution")
log(f"C-TAB: Lemma 3.1 classes {cnt_T1}, Lemma 3.3 and N = 6 mod 8 classes {cnt_T2}; of these with a solution mod {M}: {cnt_bad}; controls with solution {nctrl}/{len(ctrl)}")

# ---------------- C-J, C-P, C-MAIN
def neg_divs(B):
    return pad.squarefree_neg_divisors(B)


def odd_part(N):
    a = 0
    while N % 2 == 0:
        N //= 2
        a += 1
    return a, N


nJ = nP = nMain = 0
ctrlP_soluble = 0
survivors_2mod8 = []
for N in range(1, NMAX + 1):
    A, B = AB(N)
    a, Np = odd_part(N)
    pN = [p for p in factorint(Np)]
    escaped_any = False
    for d in neg_divs(B):
        D = -d
        # the Jacobi symbol formula (Lean: jacobi_formula)
        J = jacobi_symbol(d % Np, Np) if Np > 1 else 1
        if D % 4 == 1:
            form = jacobi_symbol(Np - 1, Np) * (jacobi_symbol(2, D) ** a) if Np > 1 else (jacobi_symbol(2, D) ** a)
        else:
            form = -(jacobi_symbol(2, D) ** a)
        check(J == form, f"C-J N={N} d={d}: J={J} formula={form}")
        nJ += 1
        # Lemma 3.5 on every odd p | N with (d/p) = -1 (only for N up to 1500 to bound time)
        killers = [p for p in pN if jacobi_symbol(d % p, p) == -1]
        if N <= 1500:
            for p in killers:
                check(pad.quartic_soluble(d, A, B // d, p) is False, f"C-P N={N} d={d} p={p}")
                nP += 1
            for p in pN:
                if jacobi_symbol(d % p, p) == 1 and ctrlP_soluble < 200:
                    if pad.quartic_soluble(d, A, B // d, p) is True:
                        ctrlP_soluble += 1
        # Theorem 3.7: the place named by the case analysis
        inT = (d % 4 == 3) or (N % 2 == 0 and N % 8 != EXCL and d % 8 == 5)
        if inT:
            killp = 2
        elif J == -1:
            killp = killers[0]
        else:
            killp = None
        if N % 8 != EXCL:
            check(killp is not None, f"C-MAIN N={N} d={d}: proof names no prime")
            if killp is not None:
                check(pad.quartic_soluble(d, A, B // d, killp) is False, f"C-MAIN N={N} d={d} p={killp} tester disagrees")
                nMain += 1
        else:
            if killp is None:
                escaped_any = True
    if N % 8 == 2 and escaped_any:
        survivors_2mod8.append(N)

check(ctrlP_soluble > 0, "C-P control: no soluble case with (d/p)=+1 found")
check(26 in survivors_2mod8 and 74 in survivors_2mod8, "C-MAIN control: 26 or 74 not among N=2 mod 8 escapes")
log(f"C-J: {nJ} pairs (N,d) checked, N <= {NMAX}")
log(f"C-P: {nP} triples (N,d,p) with (d/p) = -1 (N <= 1500), not insoluble: {sum(m.startswith("C-P N") for m in fails)}; control soluble cases with (d/p)=+1: {ctrlP_soluble}")
log(f"C-MAIN: {nMain} pairs (N,d) with N % 8 != {EXCL} tested at the named prime, N <= {NMAX}; failures: {sum(m.startswith("C-MAIN N") for m in fails)}")
log(f"C-MAIN control: N = 2 mod 8 with some d escaping the 2 + p|N rule: {len(survivors_2mod8)}, first: {survivors_2mod8[:25]}")
log("RESULT " + ("PASS" if not fails else f"FAIL ({len(fails)})"))
sys.exit(0 if not fails else 1)
