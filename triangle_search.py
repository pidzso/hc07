"""The search of Proposition 7.1. For every N in [3, NMAX] with an everywhere locally soluble class (local_test_criterion.py), search the descent quartic of these classes
(every such delta) with the Go program quartic_search up to s, t <= L; convert the first solution to a triangle (point_to_triangle.py).
Writes data/triangles_<NMAX>_<L>.txt (lines 'N a b c', for triangles_verify.py) and prints a per-N summary.
Run: python triangle_search.py NMAX L   (build quartic_search first)
"""
import os, sys, subprocess
import local_test_criterion as lib
import point_to_triangle as tri
SEARCH = os.path.join('quartic_search', 'quartic_search' + ('.exe' if os.name == 'nt' else ''))
lib.low_priority()
NMAX, L = int(sys.argv[1]), int(sys.argv[2])
out = open('data/triangles_%d_%d.txt' % (NMAX, L), 'w')
found_N, missing_N = [], []
for N in range(3, NMAX + 1):
    n = 4 * N + 1
    classes = [dl for dl in lib.sqfree_divisors(n) if lib.els(N, dl)[0] is True]
    if not classes:
        continue
    A = 2 * (2 * N * N - 2 * N - 1)
    got = None
    for dl in classes:
        r = subprocess.run([SEARCH, str(-dl), str(A), str(-(n // dl)), str(L)], capture_output=True, text=True)
        for line in r.stdout.splitlines():
            if line.startswith('SOL'):
                kv = dict(x.split('=') for x in line.split()[1:])
                T = tri.triangle(N, -dl, int(kv['s']), int(kv['t']), int(kv['W']))
                if T and got is None:
                    got = (dl, T)
    if got:
        found_N.append(N); out.write('%d %d %d %d\n' % (N, *got[1]))
        print('N=%d classes=%s triangle delta=%d %s' % (N, classes, got[0], got[1]))
    else:
        missing_N.append(N); print('N=%d classes=%s none with s,t<=%d' % (N, classes, L))
out.close()
print('ELS N:', len(found_N) + len(missing_N), 'with triangle found:', len(found_N), 'without:', len(missing_N))
print('without:', missing_N)
