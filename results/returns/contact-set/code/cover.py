"""The cylinders certified by cert.txt and cert-rest.txt, together with [1121] and [1211], partition the set of all
rays: the list is prefix-free and its measure is exactly 1 (exact rationals).  usage: python3 -I cover.py"""
from fractions import Fraction
cyl = ['1' * (k - 1) + '2' for k in range(4, 19)] + ['2', '122', '1212', '1122', '1' * 18]
P = cyl + ['1121', '1211']
assert len(set(P)) == len(P)
assert all(not q.startswith(p) for p in P for q in P if p != q)
assert sum(Fraction(1, 2 ** len(p)) for p in P) == 1
print('%d certified cylinders + [1121] + [1211]: prefix-free, total measure 1' % len(cyl))
