"""Converts a solution (s, t, W) of W^2 = d s^4 + A s^2 t^2 + (B/d) t^4 on E_N into a triangle (module).
Point: u = d s^2/t^2, v = W d s / t^3 (descent lemma). With y = 1: S = x+z = -4Nu/(4N+1-u), P = xz = -u(1-u)/(4N+1-u),
x - z = S v/(2 N u). Sides a = (y+z)/2, b = (z+x)/2, c = (x+y)/2, scaled to coprime integers.
Usage as a module: triangle(N, d, s, t, W) -> (a, b, c) sorted, or None if the point does not give positive x, y, z.
"""
from fractions import Fraction as F
from math import gcd

def triangle(N, d, s, t, W):
    A = 2 * (2 * N * N - 2 * N - 1); B = 4 * N + 1
    u = F(d * s * s, t * t)
    v = F(W * d * s, t ** 3)
    assert v * v == u ** 3 + A * u * u + B * u, 'not a point'
    if u >= 0:
        return None
    S = -4 * N * u / (4 * N + 1 - u)
    P = -u * (1 - u) / (4 * N + 1 - u)
    diff = S * v / (2 * N * u)
    x = (S + diff) / 2; z = (S - diff) / 2; y = F(1)
    if x * z != P or min(x, y, z) <= 0:
        return None
    a, b, c = (y + z) / 2, (z + x) / 2, (x + y) / 2
    L = 1
    for q in (a, b, c):
        L = L * q.denominator // gcd(L, q.denominator)
    a, b, c = int(a * L), int(b * L), int(c * L)
    g = gcd(gcd(a, b), c)
    return tuple(sorted((a // g, b // g, c // g)))
