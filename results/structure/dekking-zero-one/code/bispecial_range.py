# The arithmetic of Proposition 10.3 (exact, rational numbers; Python standard library).
# Input: the output of bispecial_tree N (N >= 14): exact extremes on T_k and on strips for k <= N.
# Imported numbers: F_j, j <= 30 (tile-theorem) and the constants of Theorems A and C (density-bound).
import sys
from fractions import Fraction as Q

F = [1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 6, 8, 8, 9, 10, 14, 16, 19, 24, 32, 36, 47, 57, 73, 89, 110, 140, 178, 220, 282, 379]
rows = [list(map(int, l.split())) for l in sys.stdin if len(l.split()) == 5 and l[0].isdigit()]
N = len(rows) - 1
assert [r[0] for r in rows] == list(range(N + 1)) and 14 <= N <= 30
lo = [r[1] + 4 for r in rows]                       # S = length + 4
hi = [r[2] + 4 for r in rows]
G = [r[4] for r in rows]                            # strips of s steps, exact for s <= N
for s in range(N + 1, 31):
    G.append(G[-1] + F[s - 1])                      # (10.27)
for t in range(N, 31):                              # (10.28), rounded outwards to integers
    d = rows[t][3] if t == N else 2 * G[t]
    hi.append((3 * hi[t] + d) // 2)
    lo.append(-((d - 3 * lo[t]) // 2))
assert all(hi[k] < lo[k + 1] for k in range(31))
print("N =", N, " bounds for S at height 31:", lo[31], hi[31])
print("order of consecutive generations for k = 0..30: yes")

def last(e, X, Y, shift):
    """largest k with (q+/q-)^(k-shift) <= q- Y/X, q+- = 3/2 +- e/2; exact"""
    qp, qm = Q(3, 2) + e / 2, Q(3, 2) - e / 2
    g, r = qp / qm, qm * Y / X
    n, d = g.numerator, g.denominator
    ok = lambda m: n ** m * r.denominator <= r.numerator * d ** m
    a, b = 0, 1
    assert ok(0)
    while ok(b):
        b *= 2
    while b - a > 1:
        m = (a + b) // 2
        a, b = (m, b) if ok(m) else (a, m)
    return shift + a

# Theorem A of density-bound: 15 rows, 50 ppm
P = 2 * sum(G[14:29])
b = Q(1, 20000)
up, down = Q(3588876400, 10 ** 6) + P, Q(3391681950, 10 ** 6) + P
X = sum(hi[17:32]) + up / (1 + b)
Y = sum(lo[17:32]) - down / (1 - b)
print("strips in 15 rows: P =", P, "  sums:", sum(lo[17:32]), sum(hi[17:32]))
print("15 rows, 50 ppm: order for all k <=", last(b, X, Y, 17))
# Theorem C of density-bound: every smooth word, 100 ppm
e = Q(1, 10000)
c = 2769 - 4 * e
print("one row, 100 ppm: order for all k <=", last(e, hi[31] + c / (1 + e), lo[31] - c / (1 - e), 31))
