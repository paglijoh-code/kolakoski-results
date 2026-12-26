"""Exact check of the weight T(n) in the proof of Proposition 4.  Fractions only.  Python 3, standard library.
T(n) = 1.7n - 0.3 except at eight values, G(n) = T(n) - n + 1, m(n) = ceil(10(n+1)/7).  Checked for all 0 <= n <= 200:
  (i) T(n+1) > T(n) and T(n) >= 0,   (ii) G(n) >= 0.7(n+1),   (iii) T(m(n)) >= 3.44 G(n).
For larger n all of it follows from the straight line, see below."""
from fractions import Fraction as F
from itertools import product
from math import log
D = lambda s: F(s)
SPECIAL = {0: D('0'), 2: D('3.44'), 3: D('4.82'), 5: D('8.4'), 9: D('15.14'), 10: D('16.86'), 16: D('27.05'), 20: D('33.72')}
line = lambda n: D('1.7') * n - D('0.3')
T = lambda n: SPECIAL.get(n, line(n))
G = lambda n: T(n) - n + 1
m = lambda n: -(-10 * (n + 1) // 7)
q, TOP = D('3.44'), 200
CASES = [0, 1, 2, 3, 5, 6, 9, 10, 13, 16, 20]
print('  n  m(n)  T(m(n))  3.44*G(n)')
for n in CASES:
    assert T(m(n)) >= q * G(n)
    print('%3d  %4d  %7s  %9s' % (n, m(n), float(T(m(n))), float(q * G(n))))
for n in range(TOP + 1):
    assert T(n + 1) > T(n) >= 0 and T(n) >= line(n)
    assert G(n) >= D('0.7') * (n + 1)
    assert T(m(n)) >= q * G(n)
    if n not in CASES:                           # the criterion of the text: T(n) is on the line and the line is enough
        assert n not in SPECIAL
        assert n >= 14 or (n >= 2 and (n + 1) % 7)
        assert (F(17, 7) - D('2.408')) * (n + 1) + D('1.7') * (m(n) - F(10, 7) * (n + 1)) >= D('0.3')
print('(i), (ii), (iii) hold for all n from 0 to', TOP)
# n > 200: T(n) is on the line, T(m(n)) >= line(m(n)) and m(n) >= 10(n+1)/7.  So (iii) follows from slope*(n+1) >= 0.3.
slope = F(17, 7) - q * D('0.7')
assert slope > 0 and slope * (TOP + 2) >= D('0.3') and max(SPECIAL) < TOP
print('n >', TOP, ': the line is enough, slope', slope)

# 3B - 4A <= 4 for a common word with A letters 2 and B letters 1: end runs are single letters, and for the lengths of the
# inner runs no three neighbours are equal, and no three taken at every second place.  Largest value by number of inner runs:
def largest(j):
    best = None
    for r in product((1, 2), repeat=j):
        if any(r[i] == r[i + 1] == r[i + 2] for i in range(j - 2)) or any(r[i] == r[i + 2] == r[i + 4] for i in range(j - 4)):
            continue
        runs = (1,) + r + (1,)
        for first in (0, 1):                     # 0: the word begins with 1
            ones, twos = sum(runs[first::2]), sum(runs[1 - first::2])
            v = 3 * ones - 4 * twos
            best = v if best is None else max(best, v)
    return best
row = [largest(j) for j in range(13)]
assert row[:6] == [-1, 2, 1, 4, 3, 2] and max(row) == 4 and all(row[j + 6] <= row[j] - 1 for j in range(7))
print('largest 3B-4A for 0 to 12 inner runs:', *row)

# Thresholds a* = 0.7(3.44-L)/L and the rate for a = 0.370 - eps: factor 1 - 0.934 eps or less.
star = lambda L: D('0.7') * (q - L) / L
LH, LC = F(14, 9) ** 2, D('1.50005') ** 2
assert star(LH) > D('0.295') and star(LC) > D('0.370')
assert LC / q * (1 + D('0.370') / D('0.7')) < 1 and LC / q / D('0.7') > D('0.934')
print('a* = %.6f with 14/9, %.6f with 1.50005' % (float(star(LH)), float(star(LC))))
r = log(3.44 / (float(LH) * (1 + 0.2 / 0.7)))
print('a = 0.2 with 14/9: r = %.4f, and 3.06/log(0.842/r) = %.4f' % (r, 3.06 / log(0.842 / r)))
