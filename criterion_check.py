"""The criterion of Theorem C against the local test of local_test_criterion.py, prime by prime and globally.

Part 1 (per prime): for every N in [3, NMAX], every positive squarefree delta | 4N+1 and every prime p in
  {3} u primes(N) u primes(N-2) u primes(4N+1) u {5,7,11,13}, and p = 2 when N = 2 mod 8,
  the predicted local verdict local_crit(N, delta, p) must equal the tester's verdict.
Part 2 (global): for every N in [3, NMAX] and delta: crit(N, delta) == generic els(N, delta).
Mutations (each must produce mismatches): MUT=1 drops 'v_p(N-2) even' in (L-N2); MUT=2 drops 'v_2(N-2) odd' at 2;
  MUT=3 drops the M = 2 mod 3 condition at 3; MUT=4 drops condition (L-n).
Run: python criterion_check.py NMAX [MUT]
"""
import sys
import local_test_criterion as lib
lib.low_priority()
leg, vp = lib.legendre, lib.vp
MUT = int(sys.argv[2]) if len(sys.argv) > 2 else 0

def three_free(x):
    while x % 3 == 0:
        x //= 3
    return x

def local_crit(N, delta, p):
    n = 4 * N + 1; eps = n // delta
    if p == 2:
        assert N % 8 == 2
        beta = vp(N - 2, 2)
        if delta % 8 == 7:
            return True
        if delta % 8 == 3:
            return beta % 2 == 1 or MUT == 2
        return False
    if N % p == 0:                                   # (L-N), includes p = 3 | N
        return leg(-delta, p) == 1
    if p == 3:
        if n % 3 != 0:                               # N = 1 mod 3: good prime
            return True
        e = vp(n, 3); b = vp(N - 2, 3); M = (N - 2) // 3 ** b
        df, ef = three_free(delta) % 3, three_free(eps) % 3
        if delta % 3 != 0:
            return delta % 3 == 2 or (e >= 2 and ef == 2)
        if e == 1:
            return eps % 3 == 2
        if e >= 3:
            return df == 2 or ef == 2
        return b >= 3 and df == 1 and (M % 3 == 2 or MUT == 3)    # e == 2
    if (N - 2) % p == 0:                             # (L-N2), p >= 5
        return leg(-delta, p) == 1 or (p % 3 == 2 and (vp(N - 2, p) % 2 == 0 or MUT == 1))
    if n % p == 0:                                   # (L-n), p >= 5
        if delta % p == 0 and eps % p == 0:
            return p % 3 == 1 or vp(n, p) % 2 == 1 or MUT == 4
        return True
    return True                                      # good prime

def crit(N, delta):
    if N % 8 != 2:
        return False
    ps = set([2, 3]) | set(lib.primes_of(N)) | set(lib.primes_of(N - 2)) | set(lib.primes_of(4 * N + 1))
    return all(local_crit(N, delta, p) for p in ps)

NMAX = int(sys.argv[1])
mism1 = mism2 = n1 = n2 = 0
byprime = {}
els_N = []
for N in range(3, NMAX + 1):
    n = 4 * N + 1
    anyels = False
    for delta in lib.sqfree_divisors(n):
        c4, c2, c0 = lib.coeffs(N, delta)
        ps = set([3, 5, 7, 11, 13]) | set(lib.primes_of(N)) | set(lib.primes_of(N - 2)) | set(lib.primes_of(n))
        ps.discard(2)
        if N % 8 == 2:
            ps.add(2)
        for p in sorted(ps):
            t = lib.quartic_soluble(c4, c2, c0, p)
            c = local_crit(N, delta, p)
            n1 += 1
            kind = '2' if p == 2 else ('N' if N % p == 0 else ('3' if p == 3 else ('N-2' if (N - 2) % p == 0 else ('n' if n % p == 0 else 'good'))))
            byprime.setdefault(kind, [0, 0])
            byprime[kind][0 if t else 1] += 1
            if t is None or t != c:
                mism1 += 1
                if mism1 <= 10:
                    print('MISMATCH-local N=%d delta=%d p=%d tester=%s crit=%s' % (N, delta, p, t, c))
        g, _ = lib.els(N, delta)
        cc = crit(N, delta)
        n2 += 1
        if g is None or g != cc:
            mism2 += 1
            if mism2 <= 10:
                print('MISMATCH-global N=%d delta=%d els=%s crit=%s' % (N, delta, g, cc))
        anyels = anyels or bool(g)
    if anyels:
        els_N.append(N)
print('local checks', n1, 'mismatches', mism1, 'verdicts by prime kind (sol, insol):', byprime)
print('global checks', n2, 'mismatches', mism2)
print('N with an ELS delta (generic tester):', len(els_N), els_N if len(els_N) < 200 else els_N[:200])
print('RESULT', 'PASS' if mism1 == 0 and mism2 == 0 else 'FAIL (%d local, %d global)' % (mism1, mism2))
sys.exit(0 if mism1 == 0 and mism2 == 0 else 1)
