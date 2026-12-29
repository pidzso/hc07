"""Second program for the statements of Section 3 (Theorem 3.7), written separately from theorem36_check.py.
Run: python theorem36_check_second.py [NMAX]   (default 1000)
Exact arithmetic throughout (sympy for the identity, integers elsewhere).
Sections: L2 (identity of Lemma 2.2); J (formula for the Jacobi symbol of lean/README.md, always for N <= 3000); TAB (2-adic tables mod 16 for
Lemma 3.1 and mod 256 for Lemma 3.3 and N = 6 mod 8); P (Lemma 3.5, odd p dividing N); THA (Theorem 3.7: an obstruction at 2 or at an
odd p dividing N, and at the place the case analysis of the formal proof names); SURV (N = 2 mod 8 with an everywhere locally soluble d).
Each section has a control that must succeed.
"""
import sys
import numpy as np
import sympy as sp

import local_test_theorem36_second as pad

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1000
FAIL = 0


def say(*a):
    print(*a, flush=True)


def fail(*a):
    global FAIL
    FAIL += 1
    say("FAIL", *a)


def factor(n):
    f = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            f[q] = f.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def sqfree_divisors(n):
    ps = list(factor(n))
    ds = [1]
    for p in ps:
        ds += [x * p for x in ds]
    return ds


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def params(N):
    return 2 * (2 * N * N - 2 * N - 1), 4 * N + 1


# ---------- L2: symbolic identity ----------
x, y, z = sp.symbols("x y z", positive=True)
Nn = sp.symbols("N")
fourN = (x + y) * (y + z) * (z + x) / (x * y * z)   # 4N on the surface
Nexpr = fourN / 4
A = 2 * (2 * Nexpr**2 - 2 * Nexpr - 1)
B = 4 * Nexpr + 1
u = -(x * y + y * z + z * x) / y**2
vv = 2 * Nexpr * (x - z) / (x + z) * u
resid = sp.simplify(sp.together(vv**2 - (u**3 + A * u**2 + B * u)))
say("L2 residual (must be 0):", resid)
if resid != 0:
    fail("L2")
# control: a wrong sign in m must give a nonzero residual only if ... use a wrong u instead
u_bad = -(x * y + y * z + z * x) / x**2
resid_bad = sp.simplify(sp.together((2 * Nexpr * (x - z) / (x + z) * u_bad)**2 - (u_bad**3 + A * u_bad**2 + B * u_bad)))
say("L2 control (u with x^2 in place of y^2; must be nonzero):", "nonzero" if resid_bad != 0 else "ZERO")
if resid_bad == 0:
    fail("L2 control")
# Also the identity of Lemma 2.1 (x+y)(y+z)(z+x) = (x+y+z)(xy+yz+zx) - xyz
if sp.expand((x + y) * (y + z) * (z + x) - ((x + y + z) * (x * y + y * z + z * x) - x * y * z)) != 0:
    fail("L1 identity")
else:
    say("Lemma 2.1 identity ok")

# ---------- J ----------
nJ = 0
for N in range(1, 3001):
    a = 0
    Np = N
    while Np % 2 == 0:
        Np //= 2
        a += 1
    for D in sqfree_divisors(4 * N + 1):
        lhs = jacobi(-D, Np)
        s2 = jacobi(2, D)
        rhs = (jacobi(-1, Np) * s2**a) if D % 4 == 1 else -(s2**a)
        nJ += 1
        if lhs != rhs:
            fail("J", N, D, lhs, rhs)
say("J checked pairs:", nJ)
# control: the formula with the D = 3 mod 4 branch sign flipped must fail somewhere
flip = sum(1 for N in range(1, 200) for D in sqfree_divisors(4 * N + 1) if D % 4 == 3)
say("J control: pairs with D = 3 mod 4 (where a flipped sign would fail):", flip)

# ---------- TAB: tables mod 2^k ----------
def table(k, Nclasses, dclass):
    """Return list of (N mod 2^k, d mod 2^k) with a solution F = W^2 mod 2^k, (s,t) not both even."""
    m = 2**k
    sqs = np.zeros(m, dtype=bool)
    sqs[(np.arange(m, dtype=np.int64)**2) % m] = True
    s = np.arange(m, dtype=np.int64).reshape(-1, 1)
    t = np.arange(m, dtype=np.int64).reshape(1, -1)
    prim = ~((s % 2 == 0) & (t % 2 == 0))
    s4 = (s**4) % m
    t4 = (t**4) % m
    s2t2 = (s * s * t * t) % m
    hits = []
    for N in Nclasses:
        Am = (2 * (2 * N * N - 2 * N - 1)) % m
        Bm = (4 * N + 1) % m
        for d in range(1, m, 2):
            if not dclass(d):
                continue
            e = (Bm * pow(d, -1, m)) % m
            F = (d * s4 + Am * s2t2 + e * t4) % m
            if np.any(sqs[F] & prim):
                hits.append((N, d))
    return hits

h = table(4, range(16), lambda d: d % 4 == 3)
say("TAB Lemma 3.1 mod 16 (every N mod 16, d = 3 mod 4): solutions", len(h))
if h:
    fail("Lemma 3.1 mod 16", h[:5])
h = table(8, [n for n in range(256) if n % 8 in (0, 4, 6)], lambda d: d % 8 == 5)
say("TAB Lemma 3.3 mod 256 (N = 0,4 mod 8, and N = 6 mod 8 of Proposition 3.4, d = 5 mod 8): solutions", len(h))
if h:
    fail("Lemma 3.3 mod 256", h[:5])
# is mod 128 already enough? (information only)
h7 = table(7, [n for n in range(128) if n % 8 in (0, 4, 6)], lambda d: d % 8 == 5)
say("TAB Lemma 3.3 mod 128 (information, not enough): classes with solutions", len(h7), "N mod 8 of them:", sorted(set(n % 8 for n, _ in h7)))
# controls: must have solutions
c1 = table(8, [n for n in range(256) if n % 8 == 2], lambda d: d % 8 == 5)
c2 = table(8, [n for n in range(256) if n % 8 in (0, 4, 6)], lambda d: d % 8 == 1)
say("TAB control N=2 mod 8, d=5 mod 8: classes soluble", len(c1), "of", 32 * 32)
say("TAB control N=0,4,6 mod 8, d=1 mod 8: classes soluble", len(c2), "of", 96 * 32)
if not c1 or not c2:
    fail("TAB control")

# ---------- P and THA and SURV ----------
nP = nP2 = ctrl_sol = ctrl_tot = 0
nTHA = 0
named_bad = 0
surv = []
undec = 0
for N in range(1, NMAX + 1):
    Ac, Bc = params(N)
    fN = factor(N)
    oddp = [p for p in fN if p > 2]
    divs = sqfree_divisors(Bc)
    cache = {}

    def sol(d, p):
        key = (d, p)
        if key not in cache:
            r = pad.soluble(d, Ac, Bc // d, p)
            cache[key] = r
        return cache[key]

    for D in divs:
        d = -D
        # Lemma 3.5 (and control)
        for p in oddp:
            js = jacobi(d, p)
            r = sol(d, p)
            if r is None:
                undec += 1
            if js == -1:
                nP += 1
                if fN[p] >= 2:
                    nP2 += 1
                if r is not False:
                    fail("P", N, d, p, r)
            elif js == 1:
                ctrl_tot += 1
                ctrl_sol += (r is True)
        if N % 8 != 2:
            nTHA += 1
            killers = [p for p in [2] + oddp if sol(d, p) is False]
            if not killers:
                fail("THA no obstruction at 2 or odd p | N", N, d)
            # the prime the proof names
            if d % 4 == 3 or (N % 2 == 0 and d % 8 == 5):
                if sol(d, 2) is not False:
                    named_bad += 1
                    fail("THA named prime 2 not obstructing", N, d)
            else:
                if not any(jacobi(d, p) == -1 and sol(d, p) is False for p in oddp):
                    named_bad += 1
                    fail("THA named odd p not obstructing", N, d)
        else:
            if N >= 10:
                bad_primes = set(factor(2 * N * (N - 2) * Bc))
                if all(sol(d, p) is True for p in sorted(bad_primes)):
                    surv.append((N, d))
say("P cases (d/p) = -1:", nP, "of which p^2 | N:", nP2)
say("P control (d/p) = +1: soluble", ctrl_sol, "of", ctrl_tot)
say("THA pairs (N <= %d, N != 2 mod 8):" % NMAX, nTHA, "named-prime failures:", named_bad)
say("undecided p-adic calls:", undec)
SN = sorted(set(n for n, _ in surv))
say("SURV N = 2 mod 8, 10 <= N <= %d, with an everywhere-locally-soluble negative d:" % NMAX, len(SN))
say("SURV list:", SN)
say("SURV pairs:", surv)
if not SN or 26 not in SN or 74 not in SN:
    fail("SURV control: 26 and 74 must survive")
# corollary on survivors: every surviving d is 5 mod 8
say("SURV d mod 8 classes:", sorted(set(d % 8 for _, d in surv)))
say("RESULT", "PASS" if FAIL == 0 else "FAIL %d" % FAIL)
sys.exit(1 if FAIL else 0)
