# Self-test of local_test_criterion_second.py against an exhaustive search over integer boxes (3 <= N <= 40, and random quartics).
# Usage: python local_test_criterion_second_selftest.py [MUT]   (MUT=1 plants a bug: 2-adic unit square test mod 4)
import sys, random
import local_test_criterion_second as pad
MUT = len(sys.argv) > 1 and sys.argv[1] == '1'
if MUT:
    orig = pad.is_sq_int
    def bad(x, p):
        k = pad.val(x, p)
        if p == 2 and k % 2 == 0:
            return (x // 2**k) % 4 == 1
        return orig(x, p)
    pad.is_sq_int = bad

BOX = {2: 128, 3: 243, 5: 125, 7: 343, 11: 121, 13: 169}

def bsq(x, p):
    k = 0
    while x % p == 0:
        x //= p; k += 1
    if k % 2: return False
    if p == 2: return x % 8 == 1
    return any((y*y - x) % p == 0 for y in range(1, p))

def brute(q, p):
    B = BOX[p]
    c4, c3, c2, c1, c0 = q
    for s in range(B):
        for t in range(B):
            if s % p == 0 and t % p == 0:
                continue
            G = c4*s**4 + c3*s**3*t + c2*s*s*t*t + c1*s*t**3 + c0*t**4
            if G == 0 or bsq(G, p):
                return True
    return False

cases = mism = undec = 0
rows = []
for N in range(3, 41):
    n = 4*N + 1; A1 = 2*N*N - 2*N - 1
    for d in pad.sqfree_divisors(n):
        q = [-d, 0, 2*A1, 0, -(n // d)]
        for p in (2, 3, 5, 7):
            t = pad.quartic_local(q, p)
            b = brute(q, p)
            cases += 1
            if t != b:
                mism += 1
                rows.append(f'MISMATCH N={N} delta={d} p={p} tester={t} brute={b}')
random.seed(7)
for i in range(300):
    q = [random.randint(-60, 60) for _ in range(5)]
    if q[0] == 0:
        q[0] = 1
    # require nonzero discriminant-ish: skip squares of quadratics crudely by brute if needed
    for p in (2, 3, 5):
        try:
            t = pad.quartic_local(q, p)
        except RuntimeError:
            undec += 1; continue
        b = brute(q, p)
        cases += 1
        if t != b:
            mism += 1
            rows.append(f'MISMATCH q={q} p={p} tester={t} brute={b}')
print('\n'.join(rows[:40]))
print(f'cases={cases} mismatches={mism} depth-aborts={undec} MUT={MUT}')
