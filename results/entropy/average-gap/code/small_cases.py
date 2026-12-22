"""Tests of the identities of the note on small cases (standard library, exact fractions). No proof depends on this file.

Keys are written out: crossing a letter changes colour j exactly when row j-1 of its tile has odd length.
"""
import itertools
import random
import sys
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import log


def expand(w, c):
    """the word with run lengths w and first letter c"""
    r = []
    for x in w:
        r += [c] * x
        c = 3 - c
    return r


def rows(c, v):
    w = [[c]]
    for b in v:
        w.append(expand(w[-1], 1 + b))
    return w


@lru_cache(None)
def cross(c, v):
    return tuple(b ^ (len(w) & 1) for b, w in zip(v, rows(c, v)))


def table(n):
    cube = list(itertools.product((0, 1), repeat=n))
    g = {c: {v: cross(c, v) for v in cube} for c in (1, 2)}
    return g, {c: {y: x for x, y in g[c].items()} for c in g}


# section 1.1: the recursions for A = g_1 and B = g_2, the lengths, the discrepancies and the crossing
for n in range(1, 8):
    g, _ = table(n)
    G, _ = table(n + 1)
    for v in g[1]:
        A, B = g[1], g[2]
        assert G[1][(0,) + v] == (1,) + A[v] and G[1][(1,) + v] == (0,) + B[v]
        assert G[2][(0,) + v] == (1,) + A[A[v]] and G[2][(1,) + v] == (0,) + B[B[v]]
        for c in (1, 2):
            y, Ty = rows(c, v)[-1], rows(c, g[c][v])[-1]
            assert rows(1, (c - 1,) + v)[-1] == y and rows(2, (c - 1,) + v)[-1] == y + Ty
            assert len(expand(y, 1)) == (3 * len(y) + y.count(2) - y.count(1)) / 2
print("recursions for A, B and the rows: n <= 7")

# section 2.2: the two-step loss is the energy of the ten families of edges
random.seed(5)
n = 6
(g, gi), (G, Gi) = table(n), table(n + 1)
keys = [(c, v) for c in (1, 2) for v in g[1]]


def parents(y, inverse):
    c, v = y
    return [(1, (c - 1,) + v), (2, (c - 1,) + v), (2, (c - 1,) + inverse[c][v])]


for _ in range(3):
    w = {y: Q(random.randint(1, 40)) for y in keys}
    f = {y: Q(random.randint(-9, 9)) for y in keys}
    lists = defaultdict(list)
    for y in keys:
        for z in parents(y, gi):
            for zz in parents(z, Gi):
                lists[zz].append((w[y] / 9, f[y]))
    loss = sum(sum(p * x * x for p, x in l) - sum(p * x for p, x in l)**2 / sum(p for p, _ in l) for l in lists.values())
    A, B, a, b = g[1].__getitem__, g[2].__getitem__, gi[1].__getitem__, gi[2].__getitem__
    w1, w2 = (lambda v: w[1, v]), (lambda v: w[2, v])
    S1 = lambda v: w1(v) + w1(A(v)) + w2(A(A(v))) + w2(B(A(A(v))))
    S2 = lambda v: w2(v) + w2(B(v)) + w1(B(B(v))) + w1(A(B(B(v))))
    energy = 0
    for v in g[1]:
        def edge(p, q, *sums):
            return sum(2 * w[p] * w[q] / S for S in sums) * (f[p] - f[q])**2
        energy += edge((2, v), (2, B(v)), w2(v) + w2(B(v)), S2(v), S1(a(a(v))))
        energy += edge((1, v), (1, A(v)), w1(v) + w1(A(v)), S1(v), S2(b(b(v))))
        energy += edge((1, v), (2, A(v)), w1(v) + w2(A(v)), S1(a(v))) + edge((2, v), (1, B(v)), w2(v) + w1(B(v)), S2(b(v)))
        energy += edge((1, v), (2, A(A(v))), S1(v)) + edge((1, v), (2, B(A(A(v)))), S1(v)) + edge((1, v), (2, B(A(v))), S1(a(v)))
        energy += edge((2, v), (1, B(B(v))), S2(v)) + edge((2, v), (1, A(B(B(v)))), S2(v)) + edge((2, v), (1, A(B(v))), S2(b(v)))
    assert energy == 18 * loss
print("two-step loss = energy of ten families: n = 6, three random weights and functions")

# Lemma 2: the paths of the certificate as maps of keys, on all strings of 9 colours
n = 9
g, gi = table(n)
FAMILY = {'b': (2, 2, 'B'), 'a': (1, 1, 'A'), 'o1': (1, 2, 'A'), 'o2': (2, 1, 'B'), 'd1': (1, 2, 'AA'), 'd2': (1, 2, 'BAA'),
          'd3': (1, 2, 'BA'), 'd4': (2, 1, 'BB'), 'd5': (2, 1, 'ABB'), 'd6': (2, 1, 'AB')}


def act(word, v):
    for l in reversed(word.replace('-', '')):
        v = (g if l.isupper() else gi)[1 if l in 'Aa' else 2][v]
    return v


count = 0
for line in open(sys.argv[1]):
    if line.startswith('path'):
        _, step, edges = line.split()[:3]
        count += 1
        for v in g[1]:
            at = (2, v)
            for e in edges.split(','):
                t, base = e[1:].split('@')
                s0, s1, word = FAMILY[t]
                x = act(base, v)
                ends = [(s0, x), (s1, act(word, x))]
                if e[0] == '-':
                    ends.reverse()
                assert at == ends[0]
                at = ends[1]
            assert at == (2, g['AB'.index(step) + 1][v])
print("%d paths join the right keys: n = 9" % count)


# section 5: records and smooth words
def J(q, w):
    if not w:
        return [3 - q, q]
    r = expand(w, 1)
    if r[-1] != 3 - q:
        r = [3 - x for x in r]
    return [3 - r[0]] + r + [q]


for k in range(1, 9):
    for first in (1, 2):
        seen = set()
        for pads in itertools.product((1, 2), repeat=k):
            w = J(first, [])
            i = w.index(2)
            lo, hi, col = i, i + 1, []
            for q in pads:
                new = J(q, w)
                lo, hi = 1 + sum(w[:lo]), 1 + sum(w[:hi])
                col.append(new[lo] - 1)
                w = new
            assert w[lo:hi] == rows(2, col)[-1]
            seen.add(tuple(col))
        assert len(seen) == 2**k
print("coupling of Lemma 8: depth <= 9")


def derivative(w):
    r = [len(list(run)) for _, run in itertools.groupby(w)]
    if max(r) > 2:
        return None
    if len(r) == 1:
        return [2] if r[0] == 2 else []
    if r[0] == 1:
        r = r[1:]
    if r[-1] == 1:
        r = r[:-1]
    return r


def smooth(w):
    while w:
        w = derivative(w)
        if w is None:
            return False
    return True


D = log(2) / log(1.5)
count, level = [1], [[]]
for m in range(1, 36):
    level = [w + [c] for w in level for c in (1, 2) if smooth(w + [c])]
    count.append(len(level))
for n in range(1, 35):
    stack, front = [[]], 0
    while stack:
        w = stack.pop()
        if len(w) >= n:
            front += 1
        else:
            stack += [J(1, w), J(2, w)]
    assert count[n + 1] - count[n] == front >= (n / 6)**D and count[n] >= n**(1 + D) / 400
print("p(n+1) - p(n) = |F| >= (n/6)^D and p(n) >= n^(1+D)/400: n <= 34; p(35) = %d" % count[35])
