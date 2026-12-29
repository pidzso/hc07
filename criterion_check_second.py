# Second program for Theorem C and Proposition 5.7: the criterion against the local test of local_test_criterion_second.py.
# Written separately from criterion_check.py.
# Usage: python criterion_check_second.py NMAX [MUT]
#  MUT=a: drop "v_2(N-2) odd" at 2; MUT=b: drop "v_p even" in (L-N2); MUT=c: drop "M=2" in (L-3) e=2;
#  MUT=d: drop (L-n); MUT=e: in (L-3) case 3|delta,e>=3 use only eps0=2 (eps0: eps without its factors 3)
import sys
import local_test_criterion_second as pad
NMAX = int(sys.argv[1]); MUT = sys.argv[2] if len(sys.argv) > 2 else ''
val = pad.val

def leg(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def free3(x):
    while x % 3 == 0: x //= 3
    return x

def local_pred(N, d, p):
    """Lemma-level prediction at prime p (None = no prediction: p=2 with N != 2 mod 8)."""
    n = 4*N + 1; eps = n // d
    if p == 2:
        if N % 8 != 2: return None
        if d % 8 == 7: return True
        if d % 8 == 3: return MUT == 'a' or val(N - 2, 2) % 2 == 1
        return False
    if N % p == 0:
        return leg(-d, p) == 1
    if p >= 5 and (N - 2) % p == 0:
        return leg(-d, p) == 1 or (p % 3 == 2 and (MUT == 'b' or val(N - 2, p) % 2 == 0))
    if p >= 5 and n % p == 0:
        if MUT == 'd': return True
        return not (d % p == 0 and eps % p == 0 and p % 3 == 2 and val(n, p) % 2 == 0)
    if p == 3 and n % 3 == 0:
        e = val(n, 3); b = val(N - 2, 3); M = (N - 2) // 3**b
        if d % 3 != 0:
            return d % 3 == 2 or (e >= 2 and free3(eps) % 3 == 2)
        if e == 1:
            return eps % 3 == 2
        if e >= 3:
            if MUT == 'e': return free3(eps) % 3 == 2
            return free3(d) % 3 == 2 or free3(eps) % 3 == 2
        return b >= 3 and free3(d) % 3 == 1 and (MUT == 'c' or M % 3 == 2)
    return True

def theorem_L(N, d):
    """Global criterion, conditions (L-2)..(L-3) as stated."""
    n = 4*N + 1; eps = n // d
    if not (N % 8 == 2 and (MUT == 'a' or val(N - 2, 2) % 2 == 1) and d % 8 == 3): return False
    for p in pad.factor(N):
        if p > 2 and leg(-d, p) != 1: return False
    for p in pad.factor(N - 2):
        if p >= 5 and leg(-d, p) == -1 and not (p % 3 == 2 and (MUT == 'b' or val(N - 2, p) % 2 == 0)): return False
    if MUT != 'd':
        for p in pad.factor(n):
            if p >= 5 and d % p == 0 and eps % p == 0 and not (p % 3 == 1 or val(n, p) % 2 == 1): return False
    if n % 3 == 0:
        if not local_pred(N, d, 3): return False
    return True

loc = locmis = glob = globmis = good = goodmis = 0
els_N = []
rows = []
for N in range(3, NMAX + 1):
    n = 4*N + 1; A1 = 2*N*N - 2*N - 1
    bad = set(pad.factor(n)) | set(pad.factor(N)) | set(pad.factor(N - 2)) | {2, 3} if N > 2 else set()
    anyels = False
    for d in pad.sqfree_divisors(n):
        q = [-d, 0, 2*A1, 0, -(n // d)]
        real = pad.quartic_real_even(-d, 2*A1, -(n // d))
        tel = real
        for p in sorted(bad):
            t = pad.quartic_local(q, p)
            pr = local_pred(N, d, p)
            if pr is not None:
                loc += 1
                if pr != t:
                    locmis += 1
                    if len(rows) < 30: rows.append(f'LOCAL N={N} d={d} p={p} tester={t} pred={pr}')
            tel = tel and t
        if N <= 2000:  # good-prime sample: every prime < 50 outside the bad set
            for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
                if p not in bad:
                    good += 1
                    if not pad.quartic_local(q, p):
                        goodmis += 1; rows.append(f'GOOD N={N} d={d} p={p} insoluble')
        glob += 1
        L = theorem_L(N, d)
        if L != tel:
            globmis += 1
            if len(rows) < 60: rows.append(f'GLOBAL N={N} d={d} tester={tel} L={L}')
        anyels = anyels or tel
    if anyels: els_N.append(N)
print('\n'.join(rows))
print(f'NMAX={NMAX} MUT={MUT!r} local={loc} local_mismatch={locmis} global_pairs={glob} global_mismatch={globmis} goodprime_checks={good} goodprime_fail={goodmis}')
print('ELS N count', len(els_N), 'up to 1000:', len([x for x in els_N if x <= 1000]), 'up to 5000:', len([x for x in els_N if x <= 5000]))
print('ELS N:', ' '.join(map(str, els_N)))
