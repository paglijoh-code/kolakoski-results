"""Exact check (fractions) of the path and mass certificate in certificate.txt, used in Lemmas 2 and 3 of the note.

A, B and their inverses a, b act on strings of colours from the left. Paths are followed with free cancellation only,
so no relation between A and B is used. '-' is the empty word. Edge t@g is the edge of family t with base g v.
"""
import sys
from fractions import Fraction as Q

# family: (seed at the base v, seed at the other end, word taking v to the other end)
FAMILY = {'b': (2, 2, 'B'), 'a': (1, 1, 'A'), 'o1': (1, 2, 'A'), 'o2': (2, 1, 'B'), 'd1': (1, 2, 'AA'), 'd2': (1, 2, 'BAA'),
          'd3': (1, 2, 'BA'), 'd4': (2, 1, 'BB'), 'd5': (2, 1, 'ABB'), 'd6': (2, 1, 'AB')}
RESISTANCE, MASS = Q(212, 100), Q(256, 1000)


def reduced(word):
    out = []
    for letter in word:
        if out and out[-1] == letter.swapcase():
            out.pop()
        else:
            out.append(letter)
    return ''.join(out)


def maps(n):
    """A and B on strings of n colours, written as numbers with the first colour on top."""
    A, B = [0], [0]
    for _ in range(n):
        k = len(A)
        A, B = [k + x for x in A] + B, [k + A[x] for x in A] + [B[x] for x in B]
    return A, B


A4, B4 = maps(4)
MAP = {'A': A4, 'B': B4, 'a': [A4.index(i) for i in range(16)], 'b': [B4.index(i) for i in range(16)]}


def act(word, c):
    for letter in reversed(word):
        c = MAP[letter][c]
    return c


cap, ratio, mass, share, paths = {}, {}, {}, {}, []
for line in open(sys.argv[1]):
    if line[0] == '#':
        continue
    f = line.split()
    if f[0] in ('path', 'share'):
        v = list(map(int, f[3:]))
        assert len(v) == 16 and min(v) >= 0
        if f[0] == 'path':
            paths.append((f[1], [(e[0], *e[1:].split('@')) for e in f[2].split(',')], v))
        else:
            t, g = f[2].split('@')
            share[f[1], t, g.replace('-', '')] = v
    else:
        v = list(map(int, f[2:]))
        assert len(v) == 16 and min(v) >= 0
        {'cap': cap, 'ratio': ratio, 'mass': mass}[f[0]][f[1]] = v
assert set(cap) == set(FAMILY) and set(ratio) == set(mass) and len(mass) == 8

# 1. every path runs from (2,v) to (2,Av) or (2,Bv); the weights sum to 1
flow = {}
for step, edges, v in paths:
    at = (2, '')
    for sign, t, g in edges:
        g = g.replace('-', '')
        s0, s1, w = FAMILY[t]
        start, end = (s0, g), (s1, reduced(w + g))
        if sign == '-':
            start, end = end, start
        assert at == start
        at = end
        for c in range(16):
            flow[step, t, g, c] = flow.get((step, t, g, c), 0) + (1 if sign == '+' else -1) * v[c]
    assert at == (2, step)
for step in 'AB':
    for c in range(16):
        assert sum(v[c] for s, _, v in paths if s == step) == 1000
print("paths: %d, endpoints and weights ok" % len(paths))

# 2. resistance of the flows
worst = Q(0)
for step in 'AB':
    for c in range(16):
        worst = max(worst, sum(Q(x, 1000)**2 / Q(share[s, t, g][c], 10**5) for (s, t, g, d), x in flow.items() if s == step and d == c and x))
assert worst <= RESISTANCE
print("largest resistance %.6f <= 2.12" % worst)

# 3. the shares at an edge do not exceed its cap
used = {}
for (step, t, g), v in share.items():
    for c in range(16):
        used[t, act(g, c)] = used.get((t, act(g, c)), 0) + v[c]
assert all(x <= 10 * cap[t][c] for (t, c), x in used.items())
print("shares <= caps for all %d pairs (family, class)" % (len(cap) * 16))

# 4. the mass certificate
for c in range(16):
    assert sum(mass[j][c] for j in mass) == 1000
worst = max(sum(Q(mass[j][c], 1000)**2 / Q(ratio[j][c], 10**4) for j in mass) for c in range(16))
assert worst <= MASS
print("largest sum p_j^2/r_j = %.6f <= 0.256" % worst)
