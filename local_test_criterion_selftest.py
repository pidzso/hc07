"""Self-test of the local test in local_test_criterion.py against an exhaustive search over integer boxes (3 <= N < 160).
Brute force: integer (s,t) in [0,L)^2, not both divisible by p, G(s,t) an exact p-adic square (v even, unit part a square).
A tester 'False' must have zero brute hits; a tester 'True' must be confirmed by a hit (box large enough).
Also a planted bug (2-adic unit test mod 4 instead of mod 8) must be caught.
Run: python local_test_criterion_selftest.py
"""
import local_test_criterion as lib
lib.low_priority()

def padic_square_int(x, p):
    if x == 0:
        return True
    v = lib.vp(x, p)
    if v % 2:
        return False
    return lib.is_square_unit_class(x // p ** v, p)

def brute(c4, c2, c0, p, L):
    for s in range(L):
        for t in range(L):
            if s % p == 0 and t % p == 0:
                continue
            if padic_square_int(c4 * s ** 4 + c2 * s * s * t * t + c0 * t ** 4, p):
                return True
    return False

def run(tester_unit):
    lib_is = lib.is_square_unit_class
    lib.is_square_unit_class = tester_unit
    bad = 0; n = 0; stats = {True: 0, False: 0}
    try:
        for N in range(3, 160):
            for delta in lib.sqfree_divisors(4 * N + 1):
                c4, c2, c0 = lib.coeffs(N, delta)
                for p in sorted(set([2, 3, 5, 7]) | set(lib.primes_of(N)) | set(lib.primes_of(N - 2)) | set(lib.primes_of(4 * N + 1))):
                    if p > 40:
                        continue
                    r = lib.quartic_soluble(c4, c2, c0, p)
                    L = {2: 256, 3: 81, 5: 125}.get(p, p * p if p < 12 else p)
                    lib.is_square_unit_class = lib_is
                    b = brute(c4, c2, c0, p, L)
                    lib.is_square_unit_class = tester_unit
                    n += 1
                    if r is None:
                        bad += 1; print('UNDECIDED', N, delta, p)
                    elif r is False and b:
                        bad += 1; print('FALSE-but-brute-hit', N, delta, p)
                    elif r is True and not b:
                        bad += 1; print('TRUE-but-no-brute-hit', N, delta, p, 'L=', L)
                    else:
                        stats[r] += 1
    finally:
        lib.is_square_unit_class = lib_is
    return n, bad, stats

n, bad, stats = run(lib.is_square_unit_class)
print('real tester: cases', n, 'mismatches', bad, 'verdicts', stats)
def buggy(u, p):
    return u % 4 == 1 if p == 2 else lib.legendre(u, p) == 1
n2, bad2, _ = run(buggy)
print('planted bug: cases', n2, 'mismatches', bad2)
print('RESULT', 'PASS' if bad == 0 and bad2 > 0 else 'FAIL')
