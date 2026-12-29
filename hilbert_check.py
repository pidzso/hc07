"""Checks Lemmas 2.4, 2.5 and 3.6, Theorem 3.7 and Proposition 3.4 in exact arithmetic.

Usage: python hilbert_check.py NMAX [mutate]

Sections of the output:
 L24   Lemma 2.4: the two identities of its proof as rational functions (sympy), and for the
       triangles of data/triangles_8000_5000.txt: the point of Lemma 2.2, then x, y, z of Lemma 2.4
       are positive, lie on the cubic, and give back the point.
 HS    the Hilbert symbols used below satisfy the product formula for (d, N) and (d, K).
 L25   Lemma 2.5: for 3 <= N <= NMAX, every squarefree d | n of either sign, and every prime p
       in {2} and the primes of d N (N-2): a point over Q_p implies (d, N(N-2))_p = 1.
 L36   Lemma 3.6: d < 0 and (d/p) = 1 for every odd p | N imply (d, N)_2 = (-1)^((D-1)/2).
 T37   Theorem 3.7: d < 0 with points over Q_2 and over Q_p for every odd p | N satisfies
       N = 2 (mod 8), d = 5 (mod 8), and v_2(N-2) odd for N >= 3.
 P34   Proposition 3.4: for 2 <= N <= NMAX and every squarefree d | n of either sign, a point
       over Q_2 exists exactly in the cases of the proposition.
Local solubility is decided by subdividing p-adic discs of the free variable of the primitive
pairs (s, 1) and (1, p t'); a disc is decided when the valuation and the square class of the
value are constant on it.

mutate: P34 is checked with "(d, K)_2 = 1" in place of the condition on N, for every N; this is
wrong for 8 | N, and the run must end with RESULT FAIL.
"""
import sys
from fractions import Fraction as Fr
from sympy import primefactors, symbols, together, simplify


def val(p, x):
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def leg(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def hilbert(a, b, p):
    """(a, b)_p for nonzero integers a, b; p = 0 stands for the real place."""
    if p == 0:
        return -1 if (a < 0 and b < 0) else 1
    i, j = val(p, a), val(p, b)
    a0, b0 = a // p**i, b // p**j
    if p == 2:
        eps = lambda m: ((m % 8 - 1) // 2) % 2
        om = lambda m: (((m % 8) ** 2 - 1) // 8) % 2
        e = eps(a0) * eps(b0) + i * om(b0) + j * om(a0)
        return -1 if e % 2 else 1
    sign = -1 if (i * j * (p - 1) // 2) % 2 else 1
    return sign * leg(a0, p) ** j * leg(b0, p) ** i


def square_class(x, p):
    m = val(p, x)
    u = x // p**m
    return m % 2 == 0 and ((u % 8 == 1) if p == 2 else leg(u, p) == 1)


def disc_soluble(f, p, a, k, depth):
    """Does f take a nonzero square value or the value 0 on a + p^k Z_p?"""
    x = f(a)
    if x == 0:
        return True
    e = 3 if p == 2 else 1
    if val(p, x) + e <= k:
        return square_class(x, p)
    if depth == 0:
        raise RuntimeError('undecided disc')
    return any(disc_soluble(f, p, a + j * p**k, k + 1, depth - 1) for j in range(p))


def soluble(N, d, p):
    n = 4 * N + 1
    A = 2 * (2 * N * N - 2 * N - 1)
    e = n // d
    F = lambda s, t: d * s**4 + A * s * s * t * t + e * t**4
    return disc_soluble(lambda s: F(s, 1), p, 0, 0, 60) or disc_soluble(lambda t: F(1, t), p, 0, 1, 60)


def squarefree_divisors(n):
    ps = primefactors(n)
    out = []
    for mask in range(1 << len(ps)):
        D = 1
        for i, q in enumerate(ps):
            if mask >> i & 1:
                D *= q
        out += [D, -D]
    return out


def prop41(N, d):
    if d % 8 == 1:
        return True
    if d % 8 != 5:
        return False
    return N % 2 == 1 or N == 2 or (N % 8 == 2 and val(2, N - 2) % 2 == 1)


def lemma24_symbolic():
    N, U = symbols('N U', positive=True)
    n = 4 * N + 1
    A = 2 * (2 * N**2 - 2 * N - 1)
    w2 = (A - U - n / U) / (4 * N**2)
    y = 2 * (1 + n / U) / (n - 1)
    e2 = 2 * y + 1 - w2          # xy + yz + zx with x + z = 2, xz = 1 - w^2
    xyz = y * (1 - w2)
    r1 = simplify(together(e2 - U * y**2))
    r2 = simplify(together((2 + y) * e2 - n * xyz))
    return r1, r2


def lemma24_point(N, a, b, c, broken=False):
    n = 4 * N + 1
    x, y, z = Fr(b + c - a), Fr(c + a - b), Fr(a + b - c)
    u = -(x * y + y * z + z * x) / y**2
    v = 2 * N * (x - z) / (x + z) * u
    A = 2 * (2 * N * N - 2 * N - 1)
    assert v * v == u**3 + A * u * u + n * u
    U = -u
    w = v / (2 * N * u)
    X, Y, Z = 1 + w, 2 * (1 + n / U) / (n - 1), 1 - w
    if broken:
        Y = 2 * (1 + n / U) / (n + 1)
    ok = X > 0 and Y > 0 and Z > 0 and (X + Y + Z) * (X * Y + Y * Z + Z * X) == n * X * Y * Z
    u2 = -(X * Y + Y * Z + Z * X) / Y**2
    v2 = 2 * N * (X - Z) / (X + Z) * u2
    return ok and u2 == u and v2 == v


def main():
    nmax = int(sys.argv[1])
    mutate = len(sys.argv) > 2 and sys.argv[2] == 'mutate'
    fails = []
    r1, r2 = lemma24_symbolic()
    print('L24 identities of the proof, remainders:', r1, r2)
    if r1 != 0 or r2 != 0:
        fails.append(('L24 identity',))
    tri = [tuple(map(int, line.split()[:4])) for line in open('data/triangles_8000_5000.txt') if line.strip()]
    good = sum(lemma24_point(*t) for t in tri)
    print('L24 triangles of data/triangles_8000_5000.txt:', len(tri), 'point given back:', good)
    if good != len(tri):
        fails.append(('L24 points',))
    print('L24 control, n+1 in place of n-1 in y, accepted:', lemma24_point(*tri[0], broken=True))
    cnt = dict(HS=0, L25=0, L36=0, T37=0, T37_hyp=0, P34=0)
    for N in range(2, nmax + 1):
        n = 4 * N + 1
        K = 4 * N**3 * (N - 2)
        Nodd = [p for p in primefactors(N) if p > 2]
        for d in squarefree_divisors(n):
            places = sorted(set([2] + primefactors(N) + primefactors(abs(d)) + (primefactors(N - 2) if N > 2 else [])))
            sol = {p: soluble(N, d, p) for p in places}
            for b in ([N, K] if N > 2 else [N]):
                prod = hilbert(d, b, 0)
                for p in set([2] + primefactors(abs(d)) + primefactors(abs(b))):
                    prod *= hilbert(d, b, p)
                cnt['HS'] += 1
                if prod != 1:
                    fails.append(('HS', N, d, b))
            if N >= 3:
                for p in places:
                    if sol[p]:
                        cnt['L25'] += 1
                        if hilbert(d, N * (N - 2), p) != 1:
                            fails.append(('L25', N, d, p))
            # Proposition 3.4
            claim = prop41(N, d)
            if mutate and d % 8 == 5 and N > 2 and N % 2 == 0:
                claim = hilbert(d, K, 2) == 1
            cnt['P34'] += 1
            if sol[2] != claim:
                fails.append(('P34', N, d))
            if d > 0:
                continue
            D = -d
            if all(leg(d, p) == 1 for p in Nodd):
                cnt['L36'] += 1
                if hilbert(d, N, 2) != (-1) ** ((D - 1) // 2):
                    fails.append(('L36', N, d))
            cnt['T37'] += 1
            if sol[2] and all(sol[p] for p in Nodd):
                cnt['T37_hyp'] += 1
                if not (N % 8 == 2 and d % 8 == 5 and (N == 2 or val(2, N - 2) % 2 == 1)):
                    fails.append(('T37', N, d))
    print('HS product formula instances:', cnt['HS'])
    print('L25 local points tested:', cnt['L25'])
    print('L36 classes with (d/p) = 1 for all odd p | N:', cnt['L36'])
    print('T37 negative classes:', cnt['T37'], 'with points over Q_2 and Q_p, p | N odd:', cnt['T37_hyp'])
    print('P34 classes of either sign, N <=', nmax, ':', cnt['P34'])
    print('failures:', len(fails), fails[:8])
    print('RESULT', 'PASS' if not fails else 'FAIL (%d)' % len(fails))
    sys.exit(0)


main()
