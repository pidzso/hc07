"""Checks the case analysis behind Theorem B (Theorem 3.7 and Proposition 3.4), and the classes with 4 | n of Tho's theorem,
against the local test of local_test_theoremB.py, for every n in [N0, N1] with n = 0 or 1 mod 4 and every negative
squarefree d.  For each d the case names a place, and the test must find the quartic insoluble there.

n = 0 mod 4 (model E: X = d s^2/t^2, F_d = d s^4 + a s^2 t^2 + (16n/d) t^4):
  d odd, or n = 0 mod 8      -> killed at a prime p | n-1 with (d/p) = -1
  d even and n = 4 mod 8     -> killed at 2
n = 4N+1 (model E': u = X/4 = d s^2/t^2, d = -delta | n, G = -delta s^4 + 2A' s^2 t^2 - (n/delta) t^4):
  N odd, delta = 3 mod 4                       -> prime p | N, (-delta/p) = -1
  N odd, delta = 1 mod 4                       -> 2
  N even, delta = 1 mod 4                      -> 2
  N even, delta = 7 mod 8                      -> prime p | oddpart(N), (-delta/p) = -1
  N even, delta = 3 mod 8, v2(N) >= 2          -> 2
  N even, delta = 3 mod 8, v2(N) = 1, v2(N-2) even -> 2
  otherwise (v2(N) = 1, v2(N-2) odd, delta = 3 mod 8): no claim.
Also: E and E' give the same ELS verdict for odd d (same curve), and even d is never ELS on E for odd n.
Every claimed kill is checked: the prime exists and the generic solver says insoluble there.
Finally the set of n = 1 mod 4 with an ELS d must lie in {N = 2 mod 8, v2(N-2) odd}.
Run: python theoremB_check.py N0 N1 [mutate]   (mutate: plants a wrong rule; the run must end with RESULT FAIL)
"""
import sys

from sympy import factorint, jacobi_symbol

import local_test_theoremB as L
L.low_priority()

N0, N1 = int(sys.argv[1]), int(sys.argv[2])
MUT = len(sys.argv) > 3

bad = 0
checked = 0


def v2(x):
    c = 0
    while x % 2 == 0:
        x //= 2
        c += 1
    return c, x


def kill_prime(dd, Q):
    """a prime p | Q (odd part) with (dd/p) = -1, or None"""
    for p in factorint(Q):
        if p != 2 and dd % p != 0 and jacobi_symbol(dd % p, p) == -1:
            return p
    return None


def fail(msg):
    global bad
    bad += 1
    print("FAIL", msg)


for n in range(max(N0, 12), N1 + 1):
    if n % 4 == 0:
        a, b = L.curve(n)
        for d in L.squarefree_divisors_neg(n):
            coeffs = (d, 0, a, 0, b // d)
            if d % 2 != 0 or n % 8 == 0:
                p = kill_prime(d, v2(n - 1)[1])
                if p is None:
                    fail("n=%d d=%d no p | n-1 with (d/p)=-1" % (n, d))
                    continue
            else:
                p = 2
            if L.quartic_locally_soluble(coeffs, p) is not False:
                fail("n=%d d=%d claimed insoluble at %d" % (n, d, p))
            checked += 1
    elif n % 4 == 1:
        N = (n - 1) // 4
        a, b = L.curve(n)
        a4 = a // 4
        al, N1odd = v2(N)
        els_any = False
        for d in L.squarefree_divisors_neg(n):
            coeffsE = (d, 0, a, 0, b // d)
            if d % 2 == 0:
                if all(L.quartic_locally_soluble(coeffsE, p) is not False for p in L.bad_primes(n)):
                    fail("n=%d even d=%d ELS on E" % (n, d))
                continue
            delta = -d
            coeffs = (d, 0, a4, 0, n // d)
            # same curve, same verdict
            for p in L.bad_primes(n):
                if L.quartic_locally_soluble(coeffs, p) != L.quartic_locally_soluble(coeffsE, p):
                    fail("n=%d d=%d models disagree at %d" % (n, d, p))
            ver = all(L.quartic_locally_soluble(coeffs, p) is True for p in L.bad_primes(n))
            els_any |= ver
            claim = None
            if al == 0:
                if delta % 4 == 3:
                    claim = "N"
                else:
                    claim = 2
            else:
                if delta % 4 == 1:
                    claim = 2
                elif delta % 8 == 7:
                    claim = "N"
                elif al >= 2:
                    claim = 2
                elif v2(N - 2)[0] % 2 == 0:
                    claim = 2
            if MUT and al == 0 and delta % 4 == 1 and N % 4 == 1:
                claim = "N"  # planted wrong rule
            if claim is None:
                continue
            if claim == "N":
                p = kill_prime(d, N1odd)
                if p is None:
                    fail("n=%d d=%d no p | oddpart(N) with (d/p)=-1" % (n, d))
                    continue
            else:
                p = 2
            if L.quartic_locally_soluble(coeffs, p) is not False:
                fail("n=%d d=%d claimed insoluble at %d" % (n, d, p))
            checked += 1
        if els_any:
            Nb = v2(N - 2)[0] if N != 2 else 1
            ok = N % 8 == 2 and Nb % 2 == 1
            print("ELS n=%d N=%d v2(N-2)=%d %s" % (n, N, Nb, "ok" if ok else "VIOLATION"))
            if not ok:
                fail("n=%d ELS outside the predicted set" % n)
print("checked kills:", checked, "failures:", bad)
print("RESULT", "PASS" if bad == 0 else "FAIL")
