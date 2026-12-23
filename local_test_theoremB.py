"""Shared routines: exact local test, descent classes, points and triples.  Exact integer arithmetic only.

Curve: for n = m + 1,
  (x+y+z)(1/x+1/y+1/z) = n  <=>  (x+y)(y+z)(z+x) = m xyz,
  E_n : Y^2 = X^3 + a X^2 + b X,  a = n^2 - 6n - 3,  b = 16 n,
  map (x:y:z) -> X = 4 - 4 m z / (x + y).   Positive triples <-> points with X < 0 (the egg).
2-descent: X = d s^2 / t^2, d squarefree, d | b, W^2 = F_d(s,t) = d s^4 + a s^2 t^2 + (b/d) t^4.
"""
import ctypes
import sys
from fractions import Fraction
from math import gcd, isqrt

from sympy import factorint


def low_priority():
    if sys.platform == "win32":
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), 0x00004000)  # BELOW_NORMAL


def val(x, p):
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def is_padic_square(x, p):
    """x nonzero integer: is x a square in Q_p?"""
    v = val(x, p)
    if v % 2:
        return False
    u = x // p**v
    if p == 2:
        return u % 8 == 1
    return pow(u % p, (p - 1) // 2, p) == 1


def is_square(x):
    return x >= 0 and isqrt(x) ** 2 == x


def taylor(c, a):
    """c: coefficients low->high of f; return coefficients of f(a + X) low->high."""
    c = list(c)
    n = len(c)
    out = []
    # repeated synthetic division
    for i in range(n):
        r = 0
        q = []
        for co in reversed(c):
            r = r * a + co
            q.append(r)
        out.append(q[-1])
        q = q[:-1]
        c = list(reversed(q))
        if not c:
            break
    while len(out) < n:
        out.append(0)
    return out


def class_decide(f, a, k, p):
    """Values f(a + p^k X), X in Z_p.  Return 1 if some value is a p-adic square
    (or zero) certified, -1 if no value is a nonzero square and no zero, 0 if undecided."""
    g = taylor(f, a)
    g = [g[i] * p ** (k * i) for i in range(len(g))]
    g0 = g[0]
    if g0 == 0:
        return 1
    if is_padic_square(g0, p):
        return 1
    v0 = val(g0, p)
    rest = [val(x, p) for x in g[1:] if x != 0]
    r = min(rest) if rest else 10**9
    if r <= v0:
        return 0
    # every value = g0 + (terms of valuation >= r): valuation v0, unit part = u0 mod p^(r-v0)
    if v0 % 2:
        return -1
    prec = r - v0
    if p != 2:
        return -1  # unit part is u0 mod p, a nonsquare (square case returned above)
    if prec >= 3:
        return -1
    u0 = (g0 // 2**v0) % (2**prec)
    if prec == 1:
        return 0
    # prec == 2: unit mod 4 known
    if u0 % 4 == 3:
        return -1
    return 0


def zp_soluble_poly(f, p, a0, k0, maxdepth=50):
    """Is Y^2 = f(x) soluble with x in a0 + p^k0 Z_p?  Returns True/False/None."""
    stack = [(a0, k0)]
    undecided = False
    while stack:
        a, k = stack.pop()
        st = class_decide(f, a, k, p)
        if st == 1:
            return True
        if st == -1:
            continue
        if k >= maxdepth:
            undecided = True
            continue
        for c in range(p):
            stack.append((a + c * p**k, k + 1))
    return None if undecided else False


def quartic_locally_soluble(coeffs, p, maxdepth=50):
    """coeffs = (c4, c3, c2, c1, c0) of F(s,t) = c4 s^4 + ... + c0 t^4.
    Is W^2 = F(s,t) soluble with (s,t) primitive in Z_p^2?"""
    c4, c3, c2, c1, c0 = coeffs
    f_s = [c0, c1, c2, c3, c4]  # F(s,1) low->high
    r = zp_soluble_poly(f_s, p, 0, 0, maxdepth)
    if r:
        return True
    f_t = [c4, c3, c2, c1, c0]  # F(1,t) low->high, t in pZ_p
    r2 = zp_soluble_poly(f_t, p, 0, 1, maxdepth)
    if r2:
        return True
    if r is None or r2 is None:
        return None
    return False


def curve(n):
    return n * n - 6 * n - 3, 16 * n


def squarefree_divisors_neg(n):
    """negative squarefree d with d | 16 n."""
    primes = set(factorint(16 * n).keys())
    primes = sorted(primes)
    out = []
    for mask in range(1 << len(primes)):
        d = 1
        for i, q in enumerate(primes):
            if mask >> i & 1:
                d *= q
        out.append(-d)
    return out


def bad_primes(n):
    s = set([2])
    for x in (n, n - 1, n - 9):
        if x != 0:
            s |= set(factorint(abs(x)).keys())
    return sorted(s)


def els_report(n, maxdepth=50):
    """For each d < 0: list of bad primes where F_d is locally insoluble (None entries = undecided)."""
    a, b = curve(n)
    res = {}
    for d in squarefree_divisors_neg(n):
        fails = []
        und = []
        for p in bad_primes(n):
            r = quartic_locally_soluble((d, 0, a, 0, b // d), p, maxdepth)
            if r is False:
                fails.append(p)
            elif r is None:
                und.append(p)
        res[d] = (fails, und)
    return res


def triple_from_point(n, X):
    """X: Fraction, x-coordinate of a point on E_n with X < 0.  Return positive integer triple or None."""
    m = n - 1
    # X = 4 - 4m/s  =>  s = 4m/(4 - X), with z = 1, x + y = s, xy = q
    s = Fraction(4 * m) / (4 - X)
    q = s * (s + 1) / (m - s)
    disc = s * s - 4 * q
    if disc < 0:
        return None
    num, den = disc.numerator, disc.denominator
    if not (is_square(num) and is_square(den)):
        return None
    r = Fraction(isqrt(num), isqrt(den))
    x = (s + r) / 2
    y = (s - r) / 2
    z = Fraction(1)
    L = 1
    for w in (x, y, z):
        L = L * w.denominator // gcd(L, w.denominator)
    tr = [int(w * L) for w in (x, y, z)]
    g = gcd(gcd(tr[0], tr[1]), tr[2])
    tr = sorted(w // g for w in tr)
    return tuple(tr)


def check_triple(t, n):
    x, y, z = t
    if min(t) <= 0:
        return False
    return (x + y + z) * (x * y + y * z + z * x) == n * x * y * z
