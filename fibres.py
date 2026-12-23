"""Exact checks behind Theorem D(b) (sympy). Discriminant of E_N in N, fibre types (node = multiplicative: c4 != 0 where Delta = 0),
the fibre at infinity, and the Euler-number / Shioda-Tate counts for N = c k^2 + b, b in {2, 0, -1/4}, and b generic.
Control: the same count for the base change ramified at a smooth fibre must give rank bound 1, not 0.
"""
import sympy as sp
N, T, u = sp.symbols('N T u')
A = 2 * (2 * N**2 - 2 * N - 1); B = 4 * N + 1
Delta = sp.factor(16 * B**2 * (A**2 - 4 * B))
c4 = 16 * (A**2 - 3 * B)
print('Delta =', Delta)
fib = {}
for root, mult in sp.roots(sp.Poly(Delta, N)).items():
    print('N =', root, 'ord Delta =', mult, 'c4 =', c4.subs(N, root))
    fib[root] = mult
# infinity: N = 1/T, a2 -> a2 T^2, a4 -> a4 T^4
a2 = sp.expand(A.subs(N, 1 / T) * T**2); a4 = sp.expand(B.subs(N, 1 / T) * T**4)
Dinf = sp.factor(16 * a4**2 * (a2**2 - 4 * a4)); c4inf = sp.expand(16 * (a2**2 - 3 * a4))
ordinf = min(m[0] for m in sp.Poly(sp.expand(Dinf), T).monoms())
print('infinity: a2 =', a2, 'a4 =', a4, 'ord_T Delta =', ordinf, 'c4(0) =', c4inf.subs(T, 0))
fib['inf'] = ordinf
tot = sum(fib.values()); print('Euler number of E_N surface:', tot, 'rank over Qbar(N):', 10 - 2 - sum(m - 1 for m in fib.values()))
def base_change(b):
    e = 0; triv = 0
    for pt, m in fib.items():
        if pt == 'inf' or pt == b:
            e += 2 * m; triv += 2 * m - 1
        else:
            e += 2 * m; triv += 2 * (m - 1)
    if b not in fib:  # ramified at a smooth fibre: stays smooth
        pass
    return e, 20 - 2 - triv
for b in [2, 0, sp.Rational(-1, 4), 5]:
    e, r = base_change(b)
    print('N = c k^2 + %s: Euler number %d, rank bound %d' % (b, e, r))
