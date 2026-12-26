"""Exact check of the bound a_t < 0.67285 for every t >= 2.  Usage: python3 pairs.py certificate.txt
Integers and fractions only; decimals are printed for the reader.  Python 3, standard library.

Setting.  K = 1221121221... equals its own run lengths, P(x) is the sum of its first x letters, cuts are 0 <= x < N.  The
column of a cut to t digits is the list of the parities of x, P(x), P(P(x)), ... (t of them).  In each column let l cuts be
followed by the letter 1 and r cuts by the letter 2, and put
    E_t(N) = sum (l+r)^2,   Q_t(N) = sum (r-l)^2,   S_t(N) = sum r^2,
    e_t = limsup E_t(N)/N^2,   z_t = limsup Q_t(N)/N^2,   a_t = z_t/e_t.

Step A (by hand).  Q_t(P(n)) <= E_{t+1}(n) + S_{t+1}(n) + O(n).
  Among pairs of cuts with equal columns, (E+Q)/2 have equal next letters.  Crossing a letter permutes the columns, so up to
  O(n) as many have equal previous letters.  So at least Q - O(n) pairs agree on both sides.  If the two common letters
  differ, both cuts begin runs of one letter, and the runs come from a pair of cuts below n with one more equal digit.  If the
  two letters are equal, both cuts lie inside runs of length 2, so these parents are also both followed by 2.

Step B (the certificate, checked here).  Let n_0, ..., n_7 be prefix lengths with n_j = P(n_{j+1}) + O(1), and let E_j, S_j be
  the counts for the prefix n_j with t+1+j digits.  With X = (29999/20000)^2 and the nonnegative numbers B_j of the file,
    S_0 <= sum_j B_j X^j E_j + O(n_0).                                                                        (*)

Step C (by hand, last lines here).  Given N let n_0 be the largest number with P(n_0) <= N, and so on.  If
  liminf P(N)/N >= s, then limsup n_j/N <= s^(-j-1).  Also e_{t+1+j} <= e_t, since columns only split.  So
    z_t <= e_t * (1 + sum_j B_j (X/s^2)^j) / s^2.
  The bound s = 1.49995 = 29999/20000 is itself computer-assisted (see the note on the frequency of 2s, Theorem C).

How (*) is proved.  A place is (mark, w): w = abcd are the two letters before and the two after a cut, without a triple, and
the mark is the first 3 digits (level 0) or 4 digits (levels 1 to 7) of its column.  For one full column v let u_v be the
vector that counts the ten words w at v.  Put
    G_j(m) = X^j * sum over the columns v with mark m of u_v u_v^T.
(1) Every entry of G_j(m) is >= 0, and <M, G_j(m)> >= 0 for every positive semidefinite matrix M.
(2) If two words have the same third letter c, the pair of cuts can be moved over c.  Equal columns stay equal, in both
    directions.  So two sums of entries of G_j are equal up to O(n_0).
(3) A pair of cuts at level j+1 with equal columns gives pairs of cuts at level j, at the beginning of a run or inside a run
    of length 2.  Each pair at level j that agrees in its column and in the two letters at the cut arises exactly once.
    So X times a sum of entries of G_j equals a sum of entries of G_{j+1}, up to O(n_0).
(right side minus left side of (*)) + (multiples of the equations (2) and (3)) = sum <M, G> + sum c*G with M positive definite
and all c >= 0.  This program verifies that identity, the M and the c.  Precision t+1+j >= mark length needs t >= 2."""
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

num = [int(x) for x in open(sys.argv[1]).read().split()]
pos = 0
def take(n):                                     # the next n integers of the file
    global pos
    pos += n
    assert pos <= len(num)
    return num[pos - n:pos]

# File: common denominator, longest mark, last level; the B_j; multipliers of the equations (2), then (3); upper triangles of M.
SCALE, DMAX, LAST = take(3)
CAP = take(LAST + 1)
assert (SCALE, DMAX, LAST) == (10 ** 9, 4, 7) and min(CAP) >= 0
width = [min(3 + j, DMAX) for j in range(LAST + 1)]
def marks(d):                                    # numbered with the first digit least significant
    return [tuple((m >> i) & 1 for i in range(d)) for m in range(2 ** d)]
def words(n):
    return [w for w in product((1, 2), repeat=n) if all(len(set(w[i:i + 3])) > 1 for i in range(n - 2))]
W4, W3 = words(4), words(3)
idx = {w: i for i, w in enumerate(W4)}
print('levels', LAST + 1, ' marks per level', [2 ** d for d in width], ' words', len(W4))
print('B_j times 10^9:', *CAP)

def cross(col, a):                               # column after one letter a: first digit flips, the tail crosses a letters
    if not col:
        return col
    tail = col[1:]
    for _ in range(a):
        tail = cross(tail, 1 + col[0])
    return (1 - col[0],) + tail
def below(col, w, inside):                       # the place one level down: beginning of the run of w[2], or one step inside
    other, own = 2 - col[0], 1 + col[0]
    left, right = [own] * w[0] + [other] * w[1], [own] * w[2] + [other] * w[3]
    mark = col[1:]
    if inside:
        left.append(right.pop(0)); mark = cross(mark, own)
    return mark, (left[-2], left[-1], right[0], right[1])

# The two rules are compared with K itself.  (They follow from the definitions; this guards against slips.)
K = [1, 2, 2]; i = 2
while len(K) < 400000:
    K += [3 - K[-1]] * K[i]; i += 1
P = [0]
for x in K:
    P.append(P[-1] + x)
def digits(x, d):
    out = []
    for _ in range(d):
        out.append(x & 1); x = P[x]
    return tuple(out)
seen = set()
for x in range(3, 20000):
    c, w = digits(x, 6), tuple(K[x - 2:x + 2])
    assert digits(x + 1, 6) == cross(c, w[2])
    for inside in range(w[2]):
        y = P[x] + inside
        assert below(c, w, inside) == (digits(y, 5), tuple(K[y - 2:y + 2]))
    seen.add((c[:4], w))
print('rules agree with K at the cuts 3 to 19999;', len(seen), 'of', 16 * len(W4), 'places with 4 digits occur there')

# form[j, m][x][y] is the coefficient of the entry (x, y) of G_j(m), times SCALE and times the denominator of X.
XN, XD = 29999 ** 2, 20000 ** 2
form = {(j, m): [[0] * 10 for _ in W4] for j in range(LAST + 1) for m in marks(width[j])}
def put(j, m, A, B, v):
    M = form[j, m]
    for x in A:
        for y in B:
            M[idx[x]][idx[y]] += v
# Right side minus left side of (*): all entries of G_j add up to X^j E_j; the entries with third letters 2, 2 add up to S_0.
for j, d in enumerate(width):
    for m in marks(d):
        put(j, m, W4, W4, CAP[j] * XD)
        if j == 0:
            two = [w for w in W4 if w[2] == 2]
            put(j, m, two, two, -SCALE * XD)
# Equations (2): words ?bcd at the cut, words bcd? at the next cut, for a pair of triples bcd with the same middle letter c.
eq2 = eq3 = 0
for j, d in enumerate(width):
    for c in (1, 2):
        T = [t for t in W3 if t[1] == c]
        for m in marks(d):
            for i, s in enumerate(T):
                for t in T[:i + 1]:
                    z, = take(1); eq2 += 1
                    put(j, m, [w for w in W4 if w[1:] == s], [w for w in W4 if w[1:] == t], z * XD)
                    put(j, cross(m, c), [w for w in W4 if w[:3] == s], [w for w in W4 if w[:3] == t], -z * XD)
# Equations (3): X times the entries (s, t) at level j, minus the entries of all pairs of words above that lead to (s, t).
for j in range(LAST):
    for p in (0, 1):
        for inside in (0, 1):
            kids = [w for w in W4 if w[2] == 1 + p and (w[1] == w[2]) == bool(inside)]
            for q in marks(width[j + 1] - 1):
                par, low, up = (p,) + q, None, defaultdict(list)
                for w in W4:
                    if w[2] > inside:
                        low, v = below(par, w, inside); up[v].append(w)
                assert set(up) <= set(kids)
                fine = [m for m in marks(width[j]) if m[:len(low)] == low]
                for i, s in enumerate(kids):
                    for t in kids[:i + 1]:
                        z, = take(1); eq3 += 1
                        for m in fine:
                            put(j, m, [s], [t], z * XN)
                        put(j + 1, par, up[s], up[t], -z * XD)
print('equations used:', eq2, 'for moving over a letter,', eq3, 'for one expansion')

# M > 0: all pivots of the rational elimination are > 0.  c >= 0: what is left after subtracting M, symmetrised.
slack = []
for j, d in enumerate(width):
    for m in marks(d):
        A = [[0] * 10 for _ in W4]
        for r in range(10):
            for s, v in zip(range(r, 10), take(10 - r)):
                A[r][s] = A[s][r] = v
        L = [[F(v) for v in row] for row in A]
        for i in range(10):
            assert L[i][i] > 0
            for r in range(i + 1, 10):
                f = L[r][i] / L[i][i]
                for s in range(i, 10):
                    L[r][s] -= f * L[i][s]
        M = form[j, m]
        slack += [M[r][s] + M[s][r] - 2 * XD * A[r][s] for r in range(10) for s in range(r, 10)]
assert pos == len(num) and min(slack) >= 0
print('positive definite matrices:', len(form), '; remaining coefficients >= 0:', len(slack), ', least', min(slack))

# Step C with the two lower bounds s for the mean letter.
X = F(XN, XD)
for s, limit in ((F(29999, 20000), F(67285, 10 ** 5)), (F(13, 9), F(72806, 10 ** 5))):
    v = (1 + sum(F(c, SCALE) * (X / s ** 2) ** j for j, c in enumerate(CAP))) / s ** 2
    assert v < limit
    print('mean letter >=', s, ': a_t <=', '%.8f' % float(v), '<', '%.5f' % float(limit), 'for t >= 2')
assert (1 - F(67285, 10 ** 5)) / 2 > F(1635, 10 ** 4)
print('where E_t(N)/N^2 tends to e_t, the lower limit of D_t/E_t is at least (1 - 0.67285)/2 > 0.1635')
