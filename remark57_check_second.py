# Second program for Remark 5.7, written separately from remark57_check.py: for
# N = 2 mod 8, N >= 10, delta = 3 mod 8 squarefree positive divisor of n = 4N+1,
# v_2(N-2) even, (L-3) holds  ==>  (L-N2) fails.
# Run: python remark57_check_second.py [NMAX]
import sys
from sympy import factorint, jacobi_symbol

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60000


def v(p, x):
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k


def sqfree_divisors(fac):
    ps = list(fac)
    out = [1]
    for p in ps:
        out += [d * p for d in out]
    return out


def L3(N, n, delta):
    if n % 3:
        return True
    eps = n // delta
    e = v(3, n)
    b = v(3, N - 2)
    M = (N - 2) // 3 ** b
    dlt0 = delta // 3 ** v(3, delta)
    eps0 = eps // 3 ** v(3, eps)
    if delta % 3:
        return delta % 3 == 2 or (e >= 2 and eps0 % 3 == 2)
    if e == 1:
        return eps % 3 == 2
    if e >= 3:
        return dlt0 % 3 == 2 or eps0 % 3 == 2
    return b >= 3 and dlt0 % 3 == 1 and M % 3 == 2


def LN2(N, delta, facNm2):
    for p, k in facNm2.items():
        if p >= 5 and jacobi_symbol(-delta, p) == -1:
            if not (p % 3 == 2 and k % 2 == 0):
                return False
    return True


def run(NMAX, beta_parity, use_L3):
    cases = exc = 0
    first = None
    for N in range(10, NMAX + 1, 8):
        beta = v(2, N - 2)
        if beta % 2 != beta_parity:
            continue
        n = 4 * N + 1
        facn = factorint(n)
        facNm2 = factorint(N - 2)
        for d in sqfree_divisors(facn):
            if d % 8 != 3:
                continue
            if use_L3 and not L3(N, n, d):
                continue
            cases += 1
            if LN2(N, d, facNm2):
                exc += 1
                if first is None:
                    first = (N, d)
    return cases, exc, first


lines = []
c, x, f = run(NMAX, 0, True)
lines.append(f"Remark 5.7: N=2 mod 8, 10<=N<={NMAX}, beta even, delta=3 mod 8, (L-3) true: cases={c}, (L-N2) holds in {x} (first {f})")
c, x, f = run(NMAX, 0, False)
lines.append(f"control A (drop (L-3)): cases={c}, (L-N2) holds in {x} (first {f}) -- must be >0 to show (L-3) is needed and the test can fail")
c, x, f = run(NMAX, 1, True)
lines.append(f"control B (beta odd): cases={c}, (L-N2) holds in {x} (first {f}) -- must be >0")
print("\n".join(lines))

# sub-case tally of the main set, and the intermediate claim (-delta/m) = -1
from collections import Counter
tally = Counter()
bad = 0
for N in range(10, NMAX + 1, 8):
    beta = v(2, N - 2)
    if beta % 2:
        continue
    n = 4 * N + 1
    for d in sqfree_divisors(factorint(n)):
        if d % 8 != 3 or not L3(N, n, d):
            continue
        b = v(3, N - 2)
        m = (N - 2) // (2 ** beta * 3 ** b)
        if jacobi_symbol(-d, m) != -1:
            bad += 1
        if d % 3:
            key = ("3!|delta", "delta%3=" + str(d % 3), "b=" + str(min(b, 3)))
        else:
            key = ("3|delta", "e=" + str(min(v(3, n), 3)), "b=" + str(min(b, 3)))
        tally[key] += 1
extra = [f"intermediate (-delta/m) = -1 fails in {bad} main cases"] + [f"  {k}: {c}" for k, c in sorted(tally.items())]
print("\n".join(extra))
