"""Theorem D(a). For m = 1..MMAX: N = 24 m^2 + 2, delta = 3 must be everywhere locally soluble by the test of local_test_criterion.py (every prime
of 2*3*nN(N-2) plus small primes); control: delta = 1 (class 1 mod 8) must fail, and N = 24 m^2 + 74 (2-adic conditions kept,
N-2 = 24(m^2+3)) must fail for some m with delta = 3 whenever 3 | n.
Run: python family_check.py MMAX
"""
import sys
import local_test_criterion as lib
lib.low_priority()
MMAX = int(sys.argv[1])
bad = 0; ctrl_fail = 0; ctrl2_fail = 0; ctrl2_n = 0
for m in range(1, MMAX + 1):
    N = 24 * m * m + 2
    r, p = lib.els(N, 3)
    if r is not True:
        bad += 1; print('FAMILY FAILS m=%d N=%d at %s' % (m, N, p))
    r1, _ = lib.els(N, 1)
    ctrl_fail += (r1 is False)
    N2 = 24 * m * m + 74
    if (4 * N2 + 1) % 3 == 0:
        ctrl2_n += 1
        r2, _ = lib.els(N2, 3)
        ctrl2_fail += (r2 is False)
print('family m=1..%d: failures %d; control delta=1 failed %d of %d; control N=24m^2+74 failed %d of %d' % (MMAX, bad, ctrl_fail, MMAX, ctrl2_fail, ctrl2_n))
print('RESULT', 'PASS' if bad == 0 and ctrl_fail == MMAX and ctrl2_fail > 0 else 'FAIL')
