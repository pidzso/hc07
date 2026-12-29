# Second program for the case analysis behind Theorem B, with its own local test; written separately from theoremB_check.py.
# Run: python theoremB_check_second.py NMAX NMAX0 [mutate]
#   Part A: n = 4N+1, 3 <= N <= NMAX: quartic G_d = d s^4 + 2A' s^2 t^2 + (n/d) t^4, d = -delta, delta | n squarefree.
#   Part B: n = 0 mod 4, 12 <= n <= NMAX0: F_d = d s^4 + a s^2 t^2 + (16n/d) t^4, d < 0 squarefree, d | 16n.
#   Part C: n = 2,3 mod 4, 10 <= n <= 400 on E_n (control: survivors must exist).
# mutate: the wrong rule that delta = 7 mod 8 is killed at 2; the branch check of part A must then report failures.
# Everything is integer arithmetic.
import sys
from math import comb
from sympy import factorint, primefactors


def vp(x, p):
    if x == 0:
        return 10**9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def is_square_Qp(x, p):
    """x nonzero integer: square in Q_p?"""
    v = vp(x, p)
    if v % 2:
        return False
    u = x // p**v
    if p == 2:
        return u % 8 == 1
    return pow(u % p, (p - 1) // 2, p) == 1


def shift(coeffs, a, pk):
    """coefficients of g(a + pk*z) in z; coeffs[j] of z^j"""
    deg = len(coeffs) - 1
    out = []
    for i in range(deg + 1):
        c = 0
        for j in range(i, deg + 1):
            c += coeffs[j] * comb(j, i) * a**(j - i)
        out.append(c * pk**i)
    return out


def class_has_square(coeffs, p, a, k, depth=0, maxdepth=60):
    """exists z in a + p^k Z_p with g(z) a square in Q_p (0 counts)? returns True/False/None(undecided)"""
    c = shift(coeffs, a, p**k)
    if c[0] == 0:
        return True
    v0 = vp(c[0], p)
    B = min(vp(ci, p) for ci in c[1:]) if any(c[1:]) else 10**9
    need = 3 if p == 2 else 1
    if B - v0 >= need:
        return is_square_Qp(c[0], p)
    if depth >= maxdepth:
        return None
    und = False
    for j in range(p):
        r = class_has_square(coeffs, p, a + j * p**k, k + 1, depth + 1, maxdepth)
        if r:
            return True
        if r is None:
            und = True
    return None if und else False


def quartic_locsol(A4, A2, A0, p):
    """W^2 = A4 s^4 + A2 s^2 t^2 + A0 t^4, primitive (s,t) in Z_p^2"""
    f1 = [A0, 0, A2, 0, A4]          # F(s,1), s in Z_p
    r1 = class_has_square(f1, p, 0, 0)
    if r1:
        return True
    f2 = [A4, 0, A2, 0, A0]          # F(1,t), t in pZ_p
    r2 = class_has_square(f2, p, 0, 1)
    if r2:
        return True
    if r1 is None or r2 is None:
        return None
    return False


def sqfree_divisors(n):
    ps = primefactors(n)
    res = [1]
    for q in ps:
        res += [r * q for r in res]
    return res


badA = {}
branchB = []


def partA(NMAX):
    surv = {}
    und = []
    kills_at2 = {}
    for N in range(3, NMAX + 1):
        n = 4 * N + 1
        Ap = 2 * N * N - 2 * N - 1
        primes = sorted(set([2] + primefactors(n) + primefactors(N) + (primefactors(N - 2) if N > 2 else [])))
        for delta in sqfree_divisors(n):
            d = -delta
            A4, A2, A0 = d, 2 * Ap, n // d
            ok = True
            bad = []
            for p in primes:
                r = quartic_locsol(A4, A2, A0, p)
                if r is None:
                    und.append((N, d, p))
                if r is False:
                    ok = False
                    bad.append(p)
            kills_at2[(N, delta)] = (2 in bad)
            badA[(N, delta)] = bad
            if ok:
                surv.setdefault(N, []).append(d)
    return surv, und, kills_at2


def predicted_2adic_kill(N, delta):
    """the cases that the proof decides at 2"""
    if N % 2 == 1:
        return delta % 4 == 1
    alpha = vp(N, 2)
    if delta % 4 == 1:
        return True
    if delta % 8 == 3:
        if alpha >= 2:
            return True
        beta = vp(N - 2, 2)
        return beta % 2 == 0
    if sys.argv[3:] == ["mutate"]:
        return True  # planted wrong rule: delta = 7 mod 8 claimed killed at 2
    return False  # delta = 7 mod 8: soluble at 2


def partB(NMAX0):
    surv = {}
    und = []
    for n in range(12, NMAX0 + 1, 4):
        a = n * n - 6 * n - 3
        primes = sorted(set([2] + primefactors(n) + primefactors(n - 1) + primefactors(n - 9)))
        for delta in sqfree_divisors(n):
            for e in (0, 1):
                d = -(2**e) * delta
                if delta % 2 == 0 and e == 1:
                    continue
                if (16 * n) % d:
                    continue
                A4, A2, A0 = d, a, (16 * n) // d
                ok = True
                badB = []
                for p in primes:
                    r = quartic_locsol(A4, A2, A0, p)
                    if r is None:
                        und.append((n, d, p))
                    if r is False:
                        ok = False
                        badB.append(p)
                branchB.append((n, d, tuple(badB)))
                if ok:
                    surv.setdefault(n, []).append(d)
    return surv, und


def partC(nmax):
    surv = set()
    for n in range(10, nmax + 1):
        if n % 4 not in (2, 3):
            continue
        a = n * n - 6 * n - 3
        primes = sorted(set([2] + primefactors(n) + primefactors(n - 1) + primefactors(n - 9)))
        for delta in sqfree_divisors(n):
            for e in (0, 1):
                d = -(2**e) * delta
                if delta % 2 == 0 and e == 1:
                    continue
                A4, A2, A0 = d, a, (16 * n) // d
                if all(quartic_locsol(A4, A2, A0, p) is not False for p in primes):
                    surv.add(n)
    return surv


def controls():
    res = []
    # -s^4 - t^4: insoluble at 2, soluble at 3 (value -2 = 1 mod 3 square), insoluble at 5? -1-1=-2=3 mod 5 nonres,
    res.append(("-(s^4+t^4) at 2 is False", quartic_locsol(-1, 0, -1, 2) is False))
    res.append(("-(s^4+t^4) at 3 is True", quartic_locsol(-1, 0, -1, 3) is True))
    res.append(("s^4+t^4 at 2 is True", quartic_locsol(1, 0, 1, 2) is True))
    res.append(("2s^4+2t^4 at 2 is True", quartic_locsol(2, 0, 2, 2) is True))  # s=t=1: 4 square -> True
    # 5-adic: 2 s^4 + 2 t^4? values 2(s^4+t^4); s^4,t^4 in {0,1} mod 5 -> 2,4 mod 5 units or 0; 4 is square -> True
    res.append(("2s^4+2t^4 at 5 is True", quartic_locsol(2, 0, 2, 5) is True))
    # 2 s^4 + 5 t^4 at 5: t unit, s unit: 2 s^4 + 5 t^4 = 2 mod 5 nonres; s=5s': 5(t^4 + 250 s'^4) val 1 -> False
    res.append(("2s^4+5t^4 at 5 is False", quartic_locsol(2, 0, 5, 5) is False))
    # x^2-type with root: s^4 - 16 t^4 has root -> True everywhere
    res.append(("s^4-16t^4 at 2 True (root)", quartic_locsol(1, 0, -16, 2) is True))
    return res


def jacobi(a, n):
    from sympy import jacobi_symbol
    return jacobi_symbol(a % n, n)


def legendre(a, p):
    return jacobi(a, p)


def checkA():
    """per (N, delta): the quartic is insoluble at the place the proof names."""
    fails = []
    stats = {"2": 0, "odd p": 0, "survive2": 0}
    for (N, delta), bad in badA.items():
        alpha = vp(N, 2); N1 = N >> alpha
        if predicted_2adic_kill(N, delta):
            stats["2"] += 1
            if 2 not in bad:
                fails.append(("2-kill not seen", N, delta, bad))
            continue
        if alpha == 1 and delta % 8 == 3:
            stats["survive2"] += 1
            if 2 in bad:
                fails.append(("beta odd branch killed at 2", N, delta, bad))
            continue
        # remaining: Lemma 3.5 at a prime of N1 with (-delta/p) = -1
        ps = [p for p in primefactors(N1) if legendre(-delta, p) == -1]
        stats["odd p"] += 1
        if not ps or not any(p in bad for p in ps):
            fails.append(("odd prime kill not seen", N, delta, bad, ps))
    return stats, "failures", len(fails), fails[:10]


def checkB():
    fails = []
    for (n, d, bad) in branchB:
        e = 1 if d % 2 == 0 else 0
        if e == 1 and n % 8 == 4:
            if 2 not in bad:
                fails.append(("2", n, d, bad))
        else:
            ps = [p for p in primefactors(n - 1) if legendre(d, p) == -1]
            if not ps or not any(p in bad for p in ps):
                fails.append(("R", n, d, bad, ps))
    return len(branchB), "failures", len(fails), fails[:10]


if __name__ == "__main__":
    NMAX = int(sys.argv[1]); NMAX0 = int(sys.argv[2])
    for k, v in controls():
        print("CONTROL", k, v)
    surv, und, k2 = partA(NMAX)
    print("A: N range 3..%d, undecided:" % NMAX, len(und), und[:5])
    print("A: survivors count", len(surv))
    bad = []
    for N, ds in sorted(surv.items()):
        beta = vp(N - 2, 2)
        good = (N % 8 == 2 and beta % 2 == 1 and all((-d) % 8 == 3 for d in ds))
        if not good:
            bad.append((N, ds))
        print("A: N=%d n=%d v2(N-2)=%d ds=%s" % (N, 4 * N + 1, beta, ds))
    print("A: survivors violating Theorems A and B (N=2 mod 8, v2(N-2) odd, -d=3 mod 8):", bad)
    print("A: pairs (N, delta):", len(k2))
    nlist = sorted(surv)
    print("A: count with 4N+1 <= 20001:", len([N for N in nlist if 4 * N + 1 <= 20001]))
    print("A: v2(N-2) values:", sorted(set(vp(N - 2, 2) for N in nlist)))
    survB, undB = partB(NMAX0)
    print("B: n=0 mod 4, 12..%d: survivors" % NMAX0, survB, "undecided", len(undB))
    print("B: insoluble at the place the proof names (pairs, failures):", checkB())
    print("A: insoluble at the place the proof names (pairs by place, failures):", checkA())
    sc = partC(400)
    print("C: control n=2,3 mod 4 up to 400 with an ELS negative d:", len(sc), sorted(sc)[:20])
