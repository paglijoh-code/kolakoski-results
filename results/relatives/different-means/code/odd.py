"""Check of the four sequences over {1,3}: rows from their first letters alone, the two substitutions, the cubic."""
from collections import Counter
from fractions import Fraction
from itertools import groupby

A = {'1_1': ['1_1'], '1_3': ['3_3'], '3_1': ['1_1', '1_3', '1_1'], '3_3': ['3_3', '3_1', '3_3']}
B = {'1_1': ['1_3'], '1_3': ['3_1'], '3_1': ['1_3', '1_1', '1_3'], '3_3': ['3_1', '3_3', '3_1']}
START = [1, 3, 3, 1]
LIMIT = 200000

# rows from the first letters
Y = [[c] for c in START]
while min(map(len, Y)) < LIMIT:
    for j in range(4):
        c = START[(j + 1) % 4]
        out = []
        for r, n in enumerate(Y[j]):
            out += [c if r % 2 == 0 else 4 - c] * n
            if len(out) > 2 * LIMIT: break
        if len(out) > len(Y[(j + 1) % 4]):
            Y[(j + 1) % 4] = out
Y = [y[:LIMIT] for y in Y]
for j in range(4):
    r = [len(list(g)) for _, g in groupby(Y[(j + 1) % 4])][:-1]
    assert r == Y[j][:len(r)]
print('beginnings', *[''.join(map(str, y[:20])) for y in Y])

# the same rows from the substitutions
V = ['1_3']
while len(V) < LIMIT:
    V = [z for x in V for y in A[x] for z in B[y]]
    V = [z for x in V for y in A[x] for z in B[y]]
rows = [V]
for s in (A, B, A):
    rows.append([y for x in rows[-1][:LIMIT] for y in s[x]])
for j in range(4):
    assert [int(x[0]) for x in rows[j][:LIMIT]] == Y[j]
print('substitutions give the same rows on', LIMIT, 'letters each')

# theta = B after A is primitive
theta = {x: [z for y in A[x] for z in B[y]] for x in A}
reach = {x: {x} for x in A}; n = 0
while any(len(r) < 4 for r in reach.values()):
    reach = {x: set().union(*(reach[y] for y in theta[x])) for x in A}; n += 1
print('theta: all entries positive after', n, 'rounds')

# frequencies: exact root enclosure and the eigenvector identities modulo the cubic
def red(p):                                              # reduce a polynomial in a modulo 2a^3+5a^2+a-1
    p = [Fraction(x) for x in p]
    while len(p) > 3:
        t = p.pop() / 2
        for e, q in zip((1, 2, 3), (-1, 1, 5)): p[len(p) - 4 + e] -= t * q
    return p + [Fraction(0)] * (3 - len(p))
def mul(p, q):
    r = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i + j] += x * y
    return r
s = [0, 2, 2]
p = {'1_1': [1, -2, -2], '1_3': [1, -1, 0], '3_1': s, '3_3': [0, 1, 0]}
q = {x: [sum(p[y][e] * Counter(theta[y])[x] for y in p) for e in range(3)] for x in p}
for x in p:                                              # a * (p theta) = (1+a) * p
    assert red(mul([0, 1], q[x])) == red(mul([1, 1], p[x]))
print('eigenvector identities hold modulo 2a^3+5a^2+a-1')
lo, hi = Fraction(0), Fraction(1)
for _ in range(60):
    m = (lo + hi) / 2
    if 2 * m ** 3 + 5 * m ** 2 + m - 1 < 0: lo = m
    else: hi = m
a = float(lo)
print('a = %.6f, frequencies of 3: %.6f and %.6f, means %.6f and %.6f' % (a, (1 + 2 * a) / (2 + 2 * a), 1 / (2 + 2 * a), 2 + a / (1 + a), 2 - a / (1 + a)))
print('shares of 3 in the first', LIMIT, 'letters', *['%.4f' % (y.count(3) / LIMIT) for y in Y])
