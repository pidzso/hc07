"""Proposition 7.3: 2-isogeny Selmer groups of E_N: v^2 = u^3 + A u^2 + B u (A = 2(2N^2-2N-1), B = 4N+1) and of its isogenous
E'_N: V^2 = U^3 - 2A U^2 + (A^2-4B) U, by local solubility of the homogeneous spaces (exact test in local_test_criterion.py).
Sel  = { squarefree d | B (both signs) : d s^4 + A s^2 t^2 + (B/d) t^4 ELS }
Sel' = { squarefree d | A^2-4B (both signs) : d s^4 - 2A s^2 t^2 + ((A^2-4B)/d) t^4 ELS }
Bound: rank E(Q) <= log2(|Sel| |Sel'|) - 2.
Run: python selmer.py N1 N2 ...   or, as a control, python selmer.py only P N1 N2 ...: only the prime P is used and the groups for N = 426 must grow
"""
import sys, math
import local_test_criterion as lib
args = sys.argv[1:]
ONLY = 0
if args[0] == 'only':
    ONLY = int(args[1])
    args = args[2:]
lib.low_priority()

def sqfree_part_sign_divisors(m):
    ds = lib.sqfree_divisors(abs(m))
    return ds + [-d for d in ds]

def els_general(c4, c2, c0, primes):
    if not lib.real_soluble(c4, c2, c0):
        return False
    for p in primes:
        r = lib.quartic_soluble(c4, c2, c0, p)
        if r is None:
            raise RuntimeError('undecided')
        if not r:
            return False
    return True

def selmer(N):
    A = 2 * (2 * N * N - 2 * N - 1); B = 4 * N + 1; Bp = A * A - 4 * B
    primes = sorted(set([2]) | set(lib.primes_of(B)) | set(lib.primes_of(Bp)))
    primes = [p for p in primes if ONLY in (0, p)]
    S = [d for d in sqfree_part_sign_divisors(B) if els_general(d, A, B // d, primes)]
    Sp = []
    for d in sqfree_part_sign_divisors(Bp):
        if Bp % d:
            continue
        if els_general(d, -2 * A, Bp // d, primes):
            Sp.append(d)
    return S, Sp

for a in args:
    N = int(a)
    S, Sp = selmer(N)
    bound = int(round(math.log2(len(S) * len(Sp)))) - 2
    print('N=%d |Sel|=%d %s |Sel\'|=%d %s rank<=%d' % (N, len(S), S, len(Sp), Sp, bound))
