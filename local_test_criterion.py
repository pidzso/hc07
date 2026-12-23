"""Exact p-adic solubility test for the descent quartics (module).

Quartic: G(s,t) = d s^4 + A s^2 t^2 + (B/d) t^4, A = 2(2N^2-2N-1), B = 4N+1, d = -delta.
A Q_p point = primitive (s,t) in Z_p^2 with G(s,t) a square in Q_p (0 allowed).
Discs covered: (s, 1) with s in Z_p, and (1, p t') with t' in Z_p.
All arithmetic exact (Python integers).
"""
import sys
import ctypes

def low_priority():
    try:
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)  # BELOW_NORMAL
    except Exception:
        pass

def vp(x, p):
    if x == 0:
        return 10 ** 9
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1

def is_square_unit_class(u, p):
    """u a p-adic unit (integer not divisible by p): is it a square in Z_p?"""
    if p == 2:
        return u % 8 == 1
    return legendre(u, p) == 1

def shift(coeffs, r, p):
    """coefficients of f(r + p*y) from coefficients of f(y) (low degree first)."""
    n = len(coeffs)
    # f(r + p y) = sum_i c_i (r + p y)^i
    out = [0] * n
    from math import comb
    for i, c in enumerate(coeffs):
        if c == 0:
            continue
        for j in range(i + 1):
            out[j] += c * comb(i, j) * r ** (i - j) * p ** j
    return out

def disc_has_square(coeffs, p, depth=0, maxdepth=60):
    """Is there y in Z_p with f(y) = sum coeffs[i] y^i a square in Q_p (or 0)? Returns True/False/None."""
    a0 = coeffs[0]
    if a0 == 0:
        return True
    v0 = vp(a0, p)
    m = min((vp(c, p) for c in coeffs[1:] if c != 0), default=10 ** 9)
    need = 3 if p == 2 else 1
    if m - v0 >= need:
        # f(y) = a0 * (1 + p^(m-v0) * z), z in Z_p: square class constant on the disc
        u = a0 // p ** v0
        return (v0 % 2 == 0) and is_square_unit_class(u, p)
    if depth >= maxdepth:
        return None
    undecided = False
    for r in range(p):
        res = disc_has_square(shift(coeffs, r, p), p, depth + 1, maxdepth)
        if res is True:
            return True
        if res is None:
            undecided = True
    return None if undecided else False

def quartic_soluble(c4, c2, c0, p):
    """W^2 = c4 s^4 + c2 s^2 t^2 + c0 t^4 soluble in Q_p (primitive (s,t))?"""
    f1 = [c0, 0, c2, 0, c4]                     # G(s,1), variable s
    f2 = [c4, 0, c2 * p * p, 0, c0 * p ** 4]    # G(1, p t'), variable t'
    r1 = disc_has_square(f1, p)
    if r1 is True:
        return True
    r2 = disc_has_square(f2, p)
    if r2 is True:
        return True
    if r1 is None or r2 is None:
        return None
    return False

def primes_of(n):
    n = abs(n)
    ps = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            ps.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        ps.append(n)
    return ps

def factor(n):
    n = abs(n)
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
    ds = [1]
    for p in primes_of(n):
        ds += [x * p for x in ds]
    return sorted(ds)

def coeffs(N, delta):
    A = 2 * (2 * N * N - 2 * N - 1)
    B = 4 * N + 1
    assert B % delta == 0
    return -delta, A, -(B // delta)

def real_soluble(c4, c2, c0):
    # exists real (s,t) != 0 with G >= 0: G(1,0)=c4, G(0,1)=c0; else quadratic in r=s^2/t^2 >= 0
    if c4 >= 0 or c0 >= 0:
        return True
    # c4, c0 < 0: need max over r>=0 of c4 r^2 + c2 r + c0 >= 0: need c2 > 0 and c2^2 - 4 c4 c0 >= 0
    return c2 > 0 and c2 * c2 - 4 * c4 * c0 >= 0

def els(N, delta, extra_primes=(3, 5, 7, 11, 13), detail=False):
    """Generic test: real place, 2, every prime of B*N*(N-2), plus some small primes. Returns (ok, failing prime or None)."""
    c4, c2, c0 = coeffs(N, delta)
    if not real_soluble(c4, c2, c0):
        return (False, 'inf')
    ps = set([2]) | set(primes_of(4 * N + 1)) | set(primes_of(N)) | set(primes_of(N - 2) if N != 2 else []) | set(extra_primes)
    for p in sorted(ps):
        r = quartic_soluble(c4, c2, c0, p)
        if r is None:
            return (None, p)
        if r is False:
            return (False, p)
    return (True, None)
