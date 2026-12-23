"""Exact p-adic solubility test for W^2 = d s^4 + A s^2 t^2 + e t^4 (module of theorem36_check_second.py).

A Q_p point exists iff (after scaling to a primitive point) either t is a unit (t = 1, s in Z_p)
or t in pZ_p and s = 1.  So: is f(s) = d s^4 + A s^2 + e a square in Q_p for some s in Z_p,
or g(t) = d + A t^2 + e t^4 a square for some t in pZ_p.  W = 0 counts (f(s) = 0).
Residue-class recursion: on a + p^k Z_p write h(z) = f(a + p^k z) = sum c_i z^i; if
v(c_0) + r <= v(c_i) for all i >= 1 (r = 1 for odd p, r = 3 for p = 2), then f(x)/c_0 is a
1-unit (resp. = 1 mod 8) on the whole class, a square, so the class is decided by the class of c_0.
Otherwise split into p subclasses.  Roots of f are simple when d e c != 0 (c = 4N^3(N-2)), so the
recursion terminates; a depth cap returns None (undecided), never a verdict.
Exact integer arithmetic only.
"""

def v(n, p):
    if n == 0:
        return 10**9
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def is_square_qp(c, p):
    """c nonzero integer: is c a square in Q_p?"""
    k = v(c, p)
    if k % 2:
        return False
    u = c // p**k
    if p == 2:
        return u % 8 == 1
    return pow(u % p, (p - 1) // 2, p) == 1


def shift(coeffs, a, m):
    """coefficients of f(a + m z) given f = sum coeffs[i] x^i (integers)."""
    n = len(coeffs)
    # Taylor shift by a, then scale by m
    c = list(coeffs)
    for i in range(n):
        for j in range(n - 2, i - 1, -1):
            c[j] += a * c[j + 1]
    return [c[i] * m**i for i in range(n)]


def class_has_square(coeffs, p, a, k, depth=0, cap=60):
    h = shift(coeffs, a, p**k)
    r = 3 if p == 2 else 1
    if h[0] == 0:
        return True  # f(a) = 0: point with W = 0
    v0 = v(h[0], p)
    if all(v(ci, p) >= v0 + r for ci in h[1:]):
        return is_square_qp(h[0], p)
    if depth >= cap:
        return None
    undecided = False
    for j in range(p):
        res = class_has_square(coeffs, p, a + j * p**k, k + 1, depth + 1, cap)
        if res is True:
            return True
        if res is None:
            undecided = True
    return None if undecided else False


def soluble(d, A, e, p):
    """True / False / None (undecided at depth cap)."""
    f = [e, 0, A, 0, d]          # f(s) = e + A s^2 + d s^4, s in Z_p
    g = [d, 0, A, 0, e]          # g(t) = d + A t^2 + e t^4, t in pZ_p
    r1 = class_has_square(f, p, 0, 0)
    if r1 is True:
        return True
    r2 = class_has_square(g, p, 0, 1)
    if r2 is True:
        return True
    if r1 is None or r2 is None:
        return None
    return False
