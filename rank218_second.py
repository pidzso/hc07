# Second program for Proposition 7.2: the solution (252, 1, 744) on the curve 2-isogenous to E_218. Exact arithmetic.
# Run: python rank218_second.py
from fractions import Fraction as F
from math import isqrt
from sympy import factorint

N = 218
n = 4 * N + 1
A = 2 * N * N - 2 * N - 1
a, b = 2 * A, n                       # E: v^2 = u^3 + a u^2 + b u
a1, b1 = -2 * a, a * a - 4 * b        # E': v^2 = u^3 + a1 u^2 + b1 u (standard 2-isogenous curve)
out = []
out.append(f"N={N} n={n} A'={A} a'={a1} b'={b1}; b' == 16N^3(N-2): {b1 == 16 * N**3 * (N - 2)}")


def quartic(d, s, t):
    return d * s**4 + a1 * s * s * t * t + (b1 // d) * t**4


def sqfree(x):
    sgn = -1 if x < 0 else 1
    r = 1
    for p, k in factorint(abs(x)).items():
        if k % 2:
            r *= p
    return sgn * r


def on_Ep(P):
    u, v = P
    return v * v == u**3 + a1 * u * u + b1 * u


def add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and y1 == -y2:
        return None
    lam = (3 * x1 * x1 + 2 * a1 * x1 + b1) / (2 * y1) if P == Q else (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a1 - x1 - x2
    return (x3, -(y1 + lam * (x3 - x1)))


for (s, t, W) in [(252, 1, 744)]:
    q = quartic(3, s, t)
    w = isqrt(q) if q >= 0 else -1
    ok = q >= 0 and w * w == q
    out.append(f"d'=3, (s,t)=({s},{t}): 3s^4 + a's^2t^2 + (b'/3)t^4 = {q}, square: {ok}, W={w}" + (f", W = 744: {w == W}" if W else ""))
    if ok:
        P = (F(3 * s * s, t * t), F(3 * s * w, t**3))
        out.append(f"  point on E': {P[0]}, {P[1]}; on curve: {on_Ep(P)}; alpha'(P) = sqfree(u) = {sqfree(P[0].numerator * P[0].denominator)}")
        # finite order test: Mazur bound 12; P has infinite order if kP != O for k <= 12 (and non-integral multiple also shows it)
        Q, fin = None, None
        for k in range(1, 13):
            Q = add(Q, P)
            if Q is None:
                fin = k
                break
        out.append(f"  order of P: {'finite ' + str(fin) if fin else 'infinite (kP != O for k <= 12, Mazur)'}")
# control: a wrong point must fail the curve test and a torsion point must be detected as finite
out.append(f"control: (252,1) with d'=327 square: {isqrt(max(quartic(327,252,1),0))**2 == quartic(327,252,1)}")
T = (F(0), F(0))
QQ = add(T, T)
out.append(f"control: (0,0) doubles to O: {QQ is None}")
out.append(f"alpha'((0,0)) = sqfree(b') = {sqfree(b1)}")
print("\n".join(out))
