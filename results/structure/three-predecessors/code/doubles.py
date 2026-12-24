"""Finite checks for the proof of Theorem D3.  A few seconds.  No proof depends on them.
(12c)  exact count of 1122 and 2211 in K_1..K_{P(P(r))}, by literal search, for all r in range;
(12b)  counts inside an interval against differences of prefix counts, on prefixes and intervals of K;
(12d)  the identity for P(P(r)) - x P(r), in rational numbers, for several d;  and the value d = 1/18."""
from fractions import Fraction as Q
from random import Random
N = 2000000
K = [0, 1, 2, 2]; i = 3
while len(K) <= N: K += [1 + (i + 1) % 2] * K[i]; i += 1
K = K[:N + 1]; s = ''.join(map(str, K[1:])); P = [0]
for a in K[1:]: P.append(P[-1] + a)

def prefix_counts(w):                               # c[n] = number of places of w inside K_1..K_n
    c = [0] * (N + 1); p = s.find(w)
    while p >= 0: c[p + len(w)] = 1; p = s.find(w, p + 1)
    for n in range(1, N + 1): c[n] += c[n - 1]
    return c

A, B = prefix_counts('1122'), prefix_counts('2211')
r = bad = 0
while P[P[r + 1]] <= N:
    r += 1; m = P[P[r]]
    bad += A[m] + B[m] != m - P[r] - r // 2
print(f'(12c): r = 1..{r}, prefixes up to {P[P[r]]} letters, {bad} failures')

rnd = Random(1); bad = 0
words = ['2', '22', '1122', '2211', '12212', '1121221', '22112122121']
for w in words:
    c, k = prefix_counts(w), len(w)
    for _ in range(3000):
        l = rnd.randrange(1, 400); m = rnd.randrange(0, N - l)
        t = s[m:m + l][::-1]; x = sum(t.startswith(w[::-1], j) for j in range(l))
        bad += x != (c[m + l] - c[m + k - 1] if l >= k else 0) or not 0 <= c[m + l] - c[m] - x <= k - 1
print(f'(12b), counts in intervals: {3000 * len(words)} intervals, {bad} failures')

bad = 0
for x in (Q(7, 5), Q(3, 2), Q(8, 5), Q(5, 3)):      # d from x, then (12d) with the exact rho
    d = Q(1, 2) - 1 / (2 * x) - 1 / (4 * x * x)
    bad += (1 - 2 * d) * x * x != x + Q(1, 2) or not 0 <= d <= Q(1, 4) or not x / (2 * x + 1) < Q(1, 2)
    bad += (d == Q(1, 18)) != (x == Q(3, 2))
    for r1 in range(1, r, 9973):
        p, pp = P[r1], P[P[r1]]
        rho = (1 - 2 * d) * pp - p - Q(r1, 2)
        bad += rho != A[pp] + B[pp] - 2 * d * pp + r1 // 2 - Q(r1, 2)
        bad += pp - x * p != -x / (2 * x + 1) * (p - x * r1) + rho / (1 - 2 * d)
print('(12d) and the relation between d and x:', bad, 'failures')
