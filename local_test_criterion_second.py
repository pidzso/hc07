# Exact p-adic solubility test for W^2 = q(s,t) (binary form, integer coefficients); module.
# Written separately from local_test_criterion.py.
def val(x, p):
    if x == 0:
        return 10**9
    k = 0
    while x % p == 0:
        x //= p
        k += 1
    return k

def is_sq_int(x, p):
    """x nonzero integer: is x a square in Q_p?"""
    k = val(x, p)
    if k % 2:
        return False
    u = x // p**k
    if p == 2:
        return u % 8 == 1
    return pow(u % p, (p - 1) // 2, p) == 1

def shift(c, a, m):
    """coefficients (low->high) of g(a + m*y)"""
    d = len(c) - 1
    # Horner-style Taylor shift by a, then scale by m^i
    b = list(c)
    for i in range(d):
        for j in range(d - 1, i - 1, -1):
            b[j] += a * b[j + 1]
    return [b[i] * m**i for i in range(d + 1)]

def ev(c, x, mod=None):
    r = 0
    for co in reversed(c):
        r = r * x + co
        if mod:
            r %= mod
    return r

def has_sq(c, p, depth=0):
    """exists y in Z_p with g(y) a square in Q_p (0 allowed)? c low->high, integer."""
    if depth > 200:
        raise RuntimeError('depth')
    if all(x == 0 for x in c):
        return True
    mv = min(val(x, p) for x in c if x != 0)
    if mv >= 2:
        k = mv // 2
        c = [x // p**(2 * k) for x in c]
    h0 = c[0]
    if h0 == 0:
        return True
    v0 = val(h0, p)
    rest = [val(x, p) for x in c[1:] if x != 0]
    m1 = min(rest) if rest else 10**9
    e = 3 if p == 2 else 1
    if m1 >= v0 + e:
        return is_sq_int(h0, p)
    if c[1] != 0 and v0 > 2 * val(c[1], p):
        return True  # Hensel: a root in Z_p
    mv = min(val(x, p) for x in c if x != 0)
    if p > 2 and mv == 0:
        # quick: any residue with g(r) a nonzero square mod p wins; recurse only on roots mod p
        roots = []
        for r in range(p):
            g = ev(c, r, p)
            if g == 0:
                roots.append(r)
            elif pow(g, (p - 1) // 2, p) == 1:
                return True
        return any(has_sq(shift(c, r, p), p, depth + 1) for r in roots)
    if p > 2 and mv == 1:
        # g = p*h: need h(r) = 0 mod p, else valuation 1
        roots = [r for r in range(p) if ev(c, r, p * p) % (p * p) == 0]
        return any(has_sq(shift(c, r, p), p, depth + 1) for r in roots)
    return any(has_sq(shift(c, r, p), p, depth + 1) for r in range(p))

def quartic_local(q, p):
    """q = [c4, c3, c2, c1, c0] for c4 s^4 + c3 s^3 t + ... + c0 t^4.
    Q_p point with (s,t) primitive: t unit (t=1, s in Z_p) or s=1, t in pZ_p."""
    c4, c3, c2, c1, c0 = q
    g1 = [c0, c1, c2, c3, c4]          # q(x,1)
    if has_sq(g1, p):
        return True
    g2 = [c4, c3 * p, c2 * p**2, c1 * p**3, c0 * p**4]  # q(1, p y)
    return has_sq(g2, p)

def quartic_real_even(a, b, c):
    """a s^4 + b s^2 t^2 + c t^4 >= 0 for some real (s,t) != 0 ?"""
    if a >= 0 or c >= 0:
        return True
    # a,c<0: max over r>=0 of a r^2 + b r + c; vertex r=-b/(2a)>0 iff b>0, value c - b^2/(4a) >= 0 iff b^2 - 4ac >= 0
    return b > 0 and b * b - 4 * a * c >= 0

def factor(n):
    n = abs(n)
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def sqfree_divisors(n):
    ps = list(factor(n).keys())
    out = [1]
    for p in ps:
        out += [x * p for x in out]
    return sorted(out)
