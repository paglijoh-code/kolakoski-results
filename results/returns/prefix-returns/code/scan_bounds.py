"""Arithmetic of Section 4.3 in exact numbers, and a finite test of the step from A_j to leading zeros."""
from fractions import Fraction as Q
g = Q(7499, 5000); C = 10811872312
assert 400 * g - 184 >= 400 and g ** 57 > C and C > 108 * 10 ** 8
assert (C + 1) * 8622646 == 93226947552200198 and Q(1, C) < Q(1, 10 ** 10)
print('g^57 =', float(g ** 57), '  1/C =', float(Q(1, C)))
log = open('orbit.log').read()
for s in ('P^60(2) = 72214051912', 'H_36 = 8622646,', 'H_37 = 12933971, P^39(2) - H_37 = 1544602', 'P^48(2) = 556582010'): assert s in log
assert 79161021730 > 72214051912
N = 3000000
K = bytearray([0, 1, 2, 2]); r = 3
while len(K) <= N: K.extend([1 if r % 2 else 2] * K[r]); r += 1
P = [0] * (N + 1)
for i in range(1, N + 1): P[i] = P[i - 1] + K[i]
def lead(m, b):                                     # number of leading digits b of C(m), as far as P is stored
    n = 0
    while m <= N and m % 2 == b: n += 1; m = P[m]
    return n
c = 0
for m in range(3, 200000, 2):                       # here 6 digits of C(P(m)-1) and 7 of C(m) are known
    j, b = lead(m, 1) - 1, P[m] - 1
    assert K[P[m]] == 1 and b >= 1 and min(lead(b, 0), 6) == min(j, 6)
    c += 1
print('m odd with j+1 leading ones: P(m)-1 has j leading zeros (j < 6, or both >= 6); cuts m tested:', c)
