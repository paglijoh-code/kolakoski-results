# Section 9.4: Lemma 22(a), (b) and the symmetry p_{y*}(u*) = p_y(u), for n <= 6, in exact fractions, by counting sites
# in the tiles. No proof depends on it. Python 3, standard library only. A key is a tuple (y_0, y_1, ..., y_n).
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product


def g(c, v):                                    # (1.2): the colours after crossing the letter c
    if not v: return v
    r = v[1:]
    for _ in range(c): r = g(v[0], r)
    return (3 - v[0],) + r


@lru_cache(None)
def tiles(y, d):                                # keys of the subtiles d levels below y, from left to right
    if d == 0: return (y,)
    out, v = (), y[2:]
    for _ in range(y[0]):                       # the row below y_0 consists of y_0 letters y_1
        out += tiles((y[1],) + v, d - 1)
        v = g(y[1], v)
    return out


def keys(n): return product((1, 2), repeat=n + 1)
def last(y): return tiles(y, len(y) - 1)        # the last row, as keys of depth 0
def length(y): return len(last(y))
def star(y): return y[:-1] + (3 - y[-1],)


def site(n):                                    # law q_n of the key of a typical site
    return {y: Q(length(y), 2 * 3**n) for y in keys(n)}
def pair(n):                                    # law of (Y_n, Y_{n+2})
    P = {}
    for z, w in site(n + 2).items():
        for y in tiles(z, 2): P[y, z] = P.get((y, z), 0) + w * Q(length(y), length(z))
    return P


N, count = 6, 0
S, P = {n: site(n) for n in range(1, N + 1)}, {n: pair(n) for n in range(1, N + 1)}
for n in range(1, N + 1):
    assert sum(S[n].values()) == 1 and sum(P[n].values()) == 1
rho = {}
for l in range(1, N):
    for y in keys(l):
        d = sum(2 * x[0] - 3 for x in last(y))
        rho[y] = 1 + Q(d, 3 * length(y))
    assert all(rho[y] <= Q(4, 3) and rho[y] + rho[star(y)] == 2 for y in keys(l))
    for m in range(1, l + 1):
        for y in keys(l): assert tiles(star(y), l - m) == tuple(star(u) for u in tiles(y, l - m))
for n in range(2, N + 1):
    for l in range(1, n):
        a, b = {}, {}
        for y, w in S[n].items(): a[y[:l+1]] = a.get(y[:l+1], 0) + w
        assert a == {y: rho[y] * w for y, w in S[l].items()}
        for (y, z), w in P[n].items(): b[y[:l+1], z[:l+3]] = b.get((y[:l+1], z[:l+3]), 0) + w
        assert b == {k: rho[k[0]] * w for k, w in P[l].items()}
        count += 1
print("Lemma 22(a), (b) and the symmetry of the subtiles: ok for all", count, "pairs l < n <= 6")
