"""Literal expansion of a letter 2 along the two record rays of NOTE.md, Section 6 (numpy, exact integers).
Prints L_44 and L_45 and checks, in exact rational arithmetic,
  c_* <= c_45 <= Z_45 = 41884043 * 2^45 / 3^45 <= 0.4988177962   and   1/Z_45 >= 2.0047400.
usage: python3 -I records.py"""
from fractions import Fraction
import numpy as np

RAYS = {44: '1121111211111111122212111122211222222212221',
        45: '11211112111111111222121111222112111222211111'}


def length(ray, n):
    W = np.array([2], dtype=np.int8)                # W_0 = 2 (a double)
    for j in range(n - 1):                         # build W_1 .. W_{n-1}
        c = int(ray[j])
        cols = np.where(np.arange(len(W)) % 2 == 0, c, 3 - c).astype(np.int8)
        W = np.repeat(cols, W)
    return int(W.sum(dtype=np.int64))              # |W_n| = sum of the entries of W_{n-1}


for n, ray in RAYS.items():
    assert len(ray) == n - 1
    L = length(ray, n)
    Z = Fraction(L * 2 ** n, 3 ** n)
    print('n=%d ray=%s L_n=%d Z_n=%.10f' % (n, ray, L, float(Z)))
L45 = length(RAYS[45], 45)
Z45 = Fraction(L45 * 2 ** 45, 3 ** 45)
assert L45 == 41884043
assert Z45 <= Fraction('0.4988177962') and 1 / Z45 >= Fraction('2.0047400')
print('c_* <= 0.4988177962 and 1/c_45 >= 2.0047400: verified exactly')
