"""Exact and literal checks for the block-discrepancy note (standard library only).

1. the rational dual certificate of Section 4 (feasibility for all indices, value < 87.92 ppm);
2. the elementary numeric facts used in Sections 3-4 (sum of (2/(3-4b))^j < 3, q^14 > c);
3. the complement identity behind the penultimate flip, on all words of length <= 13;
4. the two-orientation facts on 4000 literal towers over factors of K (rows equal K; flipped penultimate row is the
   complement; the new last length is L_0 - D_1; the last discrepancy moves by at most 3 in absolute value).
"""
from fractions import Fraction as F
from itertools import product
import random

b = F(1, 20000); c = 3 * b
r = 2 / (3 - b); q = 2 / (3 + b)
assert sum((2 / (3 - 4 * b)) ** j for j in range(15)) < 3
assert q ** 14 > c

# ---- 1. dual certificate (denominator 40) ----
A = [40, 7, 26, 14, 16, 20, 8, 24, 16, 14, 20, 12]
Z = [7, 0, 10, 4, 12, 8, 0, 10, 6, 8, 12, 0]
a = lambda j: F(0) if j < 0 else F(A[j] if j < len(A) else 20, 40)
z = lambda j: F(Z[j], 40) if 0 <= j < len(Z) else F(0)
for j in range(200):       # for j >= 14 the coefficients are constant, so 200 indices cover all cases
    assert a(j) >= z(j) + z(j - 1)            # coefficient of u_j
    assert a(j) + a(j - 1) + z(j - 2) >= 1    # coefficient of v_j
dual = b * (sum(a(j) * r ** j for j in range(12)) + r ** 12 / (2 * (1 - r))) \
     + c * sum(z(j) * r ** (j + 15) for j in range(12))
assert dual < F(8792, 10 ** 8)
print('dual certificate value (ppm): %.9f' % float(dual * 10 ** 6))

# ---- 3. complement identity ----
def expand(w, first):
    return [first if i % 2 == 0 else 3 - first for i, x in enumerate(w) for _ in range(x)]
disc = lambda w: 2 * sum(w) - 3 * len(w)
cases = 0
for n in range(1, 14):
    for w in product((1, 2), repeat=n):
        wc = tuple(3 - x for x in w)
        p, pc = expand(w, 1), expand(wc, 1)
        assert disc(w) == -disc(wc)
        assert len(p) + len(pc) == 3 * len(w)
        assert disc(p) + disc(pc) == -3 * (n % 2)
        assert abs(abs(disc(p)) - abs(disc(pc))) <= 3
        assert disc(expand(wc, 2)) == -disc(pc)
        cases += 1
print('complement identity checked on', cases, 'words')

# ---- 4. literal towers over factors of K ----
def kol(n):
    w = [1, 2, 2]; i = 2
    while len(w) < n:
        w.extend([1 + (i & 1)] * w[i]); i += 1
    return w
K = kol(400000); P = [0]
for x in K: P.append(P[-1] + x)
rng = random.Random(104); worst = 0; towers = 0
for _ in range(4000):
    depth = rng.randint(2, 9); lo = rng.randint(0, 60); hi = lo + rng.randint(1, 25)
    rows = [K[lo:hi]]; ph = []
    for t in range(depth):
        ph.append(1 + (lo % 2))               # run lo+1 of K has letter 1 if lo is even, else 2
        nxt = expand(rows[-1], ph[-1]); lo, hi = P[lo], P[hi]
        assert nxt == K[lo:hi]                # the tower over a factor of K with K's phases reproduces K
        rows.append(nxt)
    D0, D1 = disc(rows[-1]), disc(rows[-2]); L0, L1 = len(rows[-1]), len(rows[-2])
    assert 2 * L0 == 3 * L1 + D1
    pen = expand(rows[-3], 3 - ph[-2])        # flip the phase of the penultimate expansion
    assert pen == [3 - x for x in rows[-2]] and disc(pen) == -D1 and len(pen) == L1
    for last in (1, 2):
        new = expand(pen, last)
        assert len(new) == L0 - D1 and abs(len(new) - L0) <= abs(D1)
        assert abs(abs(disc(new)) - abs(D0)) <= 3
    assert disc(expand(pen, 1)) == -disc(expand(pen, 2))
    worst = max(worst, abs(abs(disc(expand(pen, 1))) - abs(D0))); towers += 1
print('towers checked', towers, 'max change of |D_0| =', worst)
print('ALL OK')
