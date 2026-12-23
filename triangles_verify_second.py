# Second program that verifies triangles "N a b c" exactly (reads only the data file).
# Usage: python triangles_verify_second.py FILE [MUT]   MUT=1 perturbs c -> c+1 (control: must fail)
import sys
from fractions import Fraction as F
MUT = len(sys.argv) > 2
ok = bad = 0; Ns = []; rows = []
for line in open(sys.argv[1]):
    p = line.split()
    if len(p) != 4: continue
    N, a, b, c = map(int, p)
    if MUT: c += 1
    good = a > 0 and b > 0 and c > 0 and a + b > c and b + c > a and a + c > b
    x, y, z = b + c - a, a + c - b, a + b - c
    # R/r = abc / (4 (s-a)(s-b)(s-c)) = 2abc / (xyz)
    good = good and 2 * a * b * c == N * x * y * z
    if good: ok += 1; Ns.append(N)
    else: bad += 1; rows.append(f'FAIL {line.strip()}')
print('\n'.join(rows[:10]))
print(f'triangles OK={ok} FAIL={bad} distinct N={len(set(Ns))} N>999: {len([n for n in set(Ns) if n > 999])}')
print('N list:', ' '.join(map(str, sorted(set(Ns)))))
