# Second program for the Selmer groups of Proposition 7.3, written separately from selmer.py.
# E_N: v^2 = u^3 + A u^2 + B u and E'_N: v^2 = u^3 - 2A u^2 + (A^2-4B) u.
# Usage: python selmer_second.py N [N ...]   (control: python selmer_second.py only P N ...: only the prime P is used)
import sys
import local_test_criterion_second as pad

def sel(a, b):
    primes = sorted(set(pad.factor(b)) | set(pad.factor(a*a - 4*b)) | {2})  # all primes of 2*disc
    if sys.argv[1] == 'only':
        primes = [int(sys.argv[2])]
    out = []
    for d0 in pad.sqfree_divisors(b):
        for d in (d0, -d0):
            q = [d, 0, a, 0, b // d]
            if not pad.quartic_real_even(d, a, b // d):
                continue
            if all(pad.quartic_local(q, p) for p in primes):
                out.append(d)
    return out

def sqfree(x):
    s = 1 if x > 0 else -1
    for p, e in pad.factor(x).items():
        if e % 2: s *= p
    return s

for N in map(int, sys.argv[3 if sys.argv[1] == 'only' else 1:]):
    A = 2*(2*N*N - 2*N - 1); B = 4*N + 1
    S = sel(A, B); S2 = sel(-2*A, A*A - 4*B)
    import math
    r = int(math.log2(len(S))) + int(math.log2(len(S2))) - 2
    print(f'N={N} Sel(E side)={S} Sel(E\' side)={S2} torsion images: B->{sqfree(B)}, A^2-4B->{sqfree(A*A-4*B)} rank<= {r}')
