# Second program for Theorem D(a). N = 24 m^2 + 2, delta = 3: local solubility at every bad prime and over R.
# Control: delta = 1 (must fail at 2) and N = 24 m^2 + 10 with delta = 3 (must fail often).
# Usage: python family_check_second.py MMAX
import sys
import local_test_criterion_second as pad
MMAX = int(sys.argv[1])

def els(N, d):
    n = 4*N + 1; A1 = 2*N*N - 2*N - 1
    if n % d: return False
    q = [-d, 0, 2*A1, 0, -(n // d)]
    if not pad.quartic_real_even(-d, 2*A1, -(n // d)): return False
    bad = set(pad.factor(n)) | set(pad.factor(N)) | set(pad.factor(N - 2)) | {2, 3}
    for p in sorted(bad):
        if not pad.quartic_local(q, p):
            return False
    return True

fails = []; ctrl1 = ctrl2 = 0
for m in range(1, MMAX + 1):
    N = 24*m*m + 2
    if not els(N, 3): fails.append(m)
    if els(N, 1): ctrl1 += 1
    if not els(24*m*m + 10, 3): ctrl2 += 1
print(f'MMAX={MMAX} family fails={len(fails)} {fails[:20]}  control delta=1 soluble count={ctrl1} (expect 0)  control N=24m^2+10 insoluble count={ctrl2} (expect >0)')
