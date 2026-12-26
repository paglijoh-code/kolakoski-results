"""Verify just the uncovered starts for the eight specified one-root cases."""
from itertools import accumulate
import json

ROOTS = ((6, 0), (7, 0), (7, 1), (8, 0), (8, 1), (9, 0), (10, 1), (11, 1))
N = 2228
# One-based. Seed covers runs 1 and 2.
K = [0, 1, 2, 2]
run = 3
while len(K) <= N:
    K.extend([2 - run % 2] * K[run])
    run += 1
P = list(accumulate(K[:N+1]))


def separate(a, y):
    x, z = a, y
    i = 0
    while (x - z) % 2 == 0:
        if z > N:
            raise RuntimeError((a, y, i, "unresolved"))
        x, z = P[x], P[z]
        i += 1
    return [i, x, z]


def report(a, d):
    l, r = a, a+d
    trace, excluded = [], []
    while True:
        nxt = P[l] - 1
        assert r-l >= d and nxt > l
        trace.append([l, r, nxt-r])
        if nxt-r <= -d:
            break
        for y in range(r-d+1, nxt):
            excluded.append([y, *separate(a, y)])
        l, r = nxt, P[r]+1
    return dict(root=[a, d], bands=trace, cuts=excluded)


for root in ROOTS:
    print(json.dumps(report(*root), separators=(',', ':')))
