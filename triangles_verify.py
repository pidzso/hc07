"""Verifies triangles. Reads lines 'N a b c' from a file; checks that a, b, c are positive integers,
satisfy the strict triangle inequalities, and that R/r = 2abc/((b+c-a)(c+a-b)(a+b-c)) equals N exactly.
Uses nothing but the triangle. Control: a perturbed line (c+1) must be rejected.
With a second argument perturb, c is replaced by c + 1 in every line and the run must end with RESULT FAIL.
Usage: python triangles_verify.py FILE [perturb]
"""
import sys
from fractions import Fraction

def ok(N, a, b, c):
    if min(a, b, c) <= 0 or a + b <= c or b + c <= a or c + a <= b:
        return False
    return Fraction(2 * a * b * c, (b + c - a) * (c + a - b) * (a + b - c)) == N

bad = good = 0
for line in open(sys.argv[1]):
    f = line.split()
    if len(f) != 4:
        continue
    N, a, b, c = map(int, f)
    if sys.argv[2:] == ['perturb']:
        c += 1
    r = ok(N, a, b, c)
    good += r; bad += (not r)
    print(N, a, b, c, 'OK' if r else 'FAIL')
    if r:
        assert not ok(N, a, b, c + 1), 'control not rejected'
print('verified', good, 'failed', bad)
print('RESULT', 'PASS' if bad == 0 and good > 0 else 'FAIL')
