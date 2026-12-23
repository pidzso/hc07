"""Exact p-adic solubility of W^2 = d s^4 + A s^2 t^2 + e t^4 (module of theorem36_check.py).

Decision procedure: (s:t) in P^1(Q_p) primitive; either t unit (x = s/t in Z_p,
g(x) = d x^4 + A x^2 + e) or t in pZ_p, s unit (x = t/s in pZ_p, h(x) = e x^4 + A x^2 + d).
A residue disc x0 + p^k Z_p of an integral polynomial g has g(x) = g(x0) mod p^k;
if v = v(g(x0)) and k - v >= 1 (p odd) or >= 3 (p = 2), every value in the disc has the
square class of g(x0): the disc is decided.  Otherwise the disc is split.  A value 0 is a point.
Returns True (point exists), False (no point), None (undecided at the depth cap).
"""

def val(n, p):
    if n == 0:
        return None
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def is_sq_unit(u, p):
    if p == 2:
        return u % 8 == 1
    return pow(u % p, (p - 1) // 2, p) == 1


def disc_status(g, x0, k, p):
    fx = g(x0)
    if fx == 0:
        return 1
    v = val(fx, p)
    need = 3 if p == 2 else 1
    if k - v < need:
        return 0
    if v % 2:
        return -1
    return 1 if is_sq_unit(fx // p**v, p) else -1


def soluble_disc(g, p, x0, k, maxk):
    """Is g(x) a square in Q_p for some x in x0 + p^k Z_p ?"""
    st = disc_status(g, x0, k, p)
    if st == 1:
        return True
    if st == -1:
        return False
    if k >= maxk:
        return None
    und = False
    for r in range(p):
        res = soluble_disc(g, p, x0 + r * p**k, k + 1, maxk)
        if res is True:
            return True
        if res is None:
            und = True
    return None if und else False


def quartic_soluble(d, A, e, p, maxk=40):
    g = lambda x: d * x**4 + A * x**2 + e
    h = lambda x: e * x**4 + A * x**2 + d
    r1 = soluble_disc(g, p, 0, 0, maxk)
    if r1 is True:
        return True
    r2 = soluble_disc(h, p, 0, 1, maxk)
    if r2 is True:
        return True
    if r1 is None or r2 is None:
        return None
    return False


def coeffs(N):
    return 2 * (2 * N * N - 2 * N - 1), 4 * N + 1


def squarefree_neg_divisors(B):
    from sympy import factorint
    ps = list(factorint(B).keys())
    out = []
    for mask in range(1 << len(ps)):
        D = 1
        for i, q in enumerate(ps):
            if mask >> i & 1:
                D *= q
        out.append(-D)
    return sorted(out, reverse=True)
