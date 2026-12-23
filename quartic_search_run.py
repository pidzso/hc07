"""The point search of Proposition 7.3: runs the Go program quartic_search on the six quartics of the extra classes
for N = 98, 162, 426 (curve E: class d of E_N; curve E': class d' of the 2-isogenous curve) for 1 <= s, t <= L.
Run: python quartic_search_run.py L   (build quartic_search first)"""
import os
import subprocess
import sys

L = int(sys.argv[1])
SEARCH = os.path.join('quartic_search', 'quartic_search' + ('.exe' if os.name == 'nt' else ''))
print()
for N, d, curve in [(98, -3, 'E'), (98, 7, "E'"), (162, -11, 'E'), (162, 3, "E'"), (426, -11, 'E'), (426, 71, "E'")]:
    A = 2 * (2 * N * N - 2 * N - 1)
    B = 4 * N + 1
    if curve == 'E':
        c4, c2, c0 = d, A, B // d
    else:
        c4, c2, c0 = d, -2 * A, (A * A - 4 * B) // d
    print('N=%d curve=%s d=%d' % (N, curve, d))
    r = subprocess.run([SEARCH, str(c4), str(c2), str(c0), str(L)], capture_output=True, text=True, check=True)
    print(r.stdout, end='', flush=True)
print('ALL DONE')
