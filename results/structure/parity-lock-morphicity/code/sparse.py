#!/usr/bin/env python3
"""Checks for Section C.4 (sparse relations).  Standard library, exact arithmetic."""
from fractions import Fraction as F
from math import ceil, floor, gcd

print("1. the identity (C.8), C(P^2(r)) = P^2(r) - P(r) - floor(r/2)")
SIZE = 3 * 10 ** 6
K, i = [1, 2, 2], 2
while len(K) < SIZE:
    K += [1 + i % 2] * K[i]
    i += 1
P = [0]
for x in K:
    P.append(P[-1] + x)
C, two = [0] * 4, ((1, 1, 2, 2), (2, 2, 1, 1))      # C[n]: occurrences inside the first n letters
for n in range(4, len(K) + 1):
    C.append(C[-1] + (tuple(K[n - 4:n]) in two))
r = 0
while P[r] < len(P) and P[P[r]] < len(C):
    assert C[P[P[r]]] == P[P[r]] - P[r] - r // 2
    r += 1
print("   holds for all r <", r)

print("2. fractions other than 1/9 in the closed interval for the slope kappa")
g = lambda t, u: 1 - 1 / u - 1 / (2 * t * u)
for name, h in (("[1.499975, 1.500025]", F(25, 10 ** 6)), ("[1.49992, 1.50008]", F(8, 10 ** 5))):
    a, b = F(3, 2) - h, F(3, 2) + h
    lo, hi = g(a, a), g(b, b)
    q = 1
    while True:
        found = [F(p, q) for p in range(ceil(lo * q), floor(hi * q) + 1) if gcd(p, q) == 1 and 9 * p != q]
        if found:
            break
        q += 1
    print(f"   {name}: 1/9 - {float(F(1, 9) - lo):.5e} to 1/9 + {float(hi - F(1, 9)):.5e}; least denominator {q}:", *found)
