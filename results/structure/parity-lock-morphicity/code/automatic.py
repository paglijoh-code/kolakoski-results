#!/usr/bin/env python3
"""Checks for Appendix D (automatic words).  Standard library, exact integers.  No proof rests on part 2."""
from fractions import Fraction as F

print("1. integers d with 1.499975^p <= d <= 1.500025^p")
lo, hi = F(1499975, 10 ** 6), F(1500025, 10 ** 6)
found = []
for p in range(1, 21):
    d = -(-lo ** p // 1)
    if d <= hi ** p:
        found.append((p, int(d)))
print("   p <= 20:", found)
assert found[0][0] == 15

print("2. control: the word over {2,4} that starts with 2 and equals its own run-length word")
w = [2, 2]
i = 1
while len(w) < 400000:
    w += [4 if i % 2 else 2] * w[i]
    i += 1
P = [0]
for x in w:
    P.append(P[-1] + x)
p, d, h = 1, 3, 2
E = [P[n] - d * n for n in range(len(P))]
C = max(map(abs, E))
n = 0
while P[P[n]] < len(P) and P[P[P[n]]] < len(P):
    assert E[P[P[P[n]]]] == E[P[P[n]]]
    n += 1
print("   first letters", "".join(map(str, w[:16])), "; |P(n) - 3n| <=", C, "for n <", len(P), "; (D.2) holds with p = 1, d = 3, h = 2 for n <", n)
# the recurrence D(dn+r) = g_r(D(n)) of the proof of (2) => (1), with the radius used there
R = max(w) + C + d


def D(n):
    v = []
    for m in range(n - R, n + R + 1):
        if m < 0:
            v.append(None)
        else:
            e = [E[m], E[P[m]], E[P[P[m]]]]
            v.append((w[m], m % 2, *e))
    return tuple(v)


top = n - R - d
g, values = {}, {}
for n in range(top // d - 1):
    a = values.setdefault(n, D(n))
    for r in range(d):
        b = values.setdefault(d * n + r, D(d * n + r))
        assert g.setdefault((a, r), b) == b
print("   radius", R, "; D(3n+r) is a function of D(n) and r for n <", top // d - 1, "; values of D:", len(set(values.values())))
