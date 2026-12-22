#!/usr/bin/env python3
"""Theorem I, tested without Lemma 2: for j = 2..5 the group G_{j+1} is listed and grouped over its image G_j.  For every
g_j with a fixed vertex, the mean of exp(-th * sum of s_Q) over the whole fibre is compared with formula (6), where rho is
computed by the recursion in the theorem and the starting signs are those of one element of the fibre."""
from itertools import product
from math import cosh, exp, tanh
def g(c, b):
    if not b: return b
    u = b[1:]
    for _ in range(c): u = g(1+b[0], u)
    return (1-b[0],)+u
def group(n):
    V = list(product((0, 1), repeat=n)); ix = {v: i for i, v in enumerate(V)}
    gens = [tuple(ix[g(c, v)] for v in V) for c in (1, 2)]
    e = tuple(range(1 << n)); seen = {e}; fr = [e]
    while fr:
        nx = []
        for x in fr:
            for s in gens:
                y = tuple(s[i] for i in x)
                if y not in seen: seen.add(y); nx.append(y)
        fr = nx
    return seen
def node(lo, height, sign, th):
    """returns (determined, rho, product over Con, number of Con nodes) for the node whose first quartet is lo"""
    if height == 0: return (lo in sign, -sign.get(lo, 0)*tanh(th), 1.0, 0)
    h = 1 << (height-1)
    a, b = node(lo, height-1, sign, th), node(lo+h, height-1, sign, th); p, c = a[2]*b[2], a[3]+b[3]
    if height % 2: return (a[0] and b[0], a[1]*b[1], p, c)
    if a[0] and b[0]: r = 1+a[1]*b[1]; return (True, (a[1]+b[1])/r, p*r, c+1)
    return (a[0] or b[0], a[1] if a[0] else b[1], p, c)
for j in range(2, 6):
    fib = {}
    for x in group(j+1): fib.setdefault(tuple(x[2*i] >> 1 for i in range(1 << j)), []).append(x)
    cases = con = 0; worst = 0.0
    for k, xs in fib.items():
        fix = [i for i, a in enumerate(k) if a == i]
        if not fix: continue
        quart = sorted({i >> 2 for i in fix}); assert fix == [4*q+r for q in quart for r in range(4)]
        signs = []
        for x in xs:
            b = [[(x[2*(4*q+r)] ^ 2*(4*q+r)) & 1 for r in range(4)] for q in quart]
            assert all(len(set(z)) == 1 for z in b); signs.append([1-2*z[0] for z in b])
        S = [sum(z) for z in signs]; Z = len(quart); n = len(S)
        assert sum(S) == 0 and sum(z*z for z in S) == Z*n and sum(z**3 for z in S) == 0
        cases += 1
        for th in (0.05, 0.5, 1.0, 3.0):
            _, _, p, c = node(0, j-2, dict(zip(quart, signs[0])), th)
            worst = max(worst, abs(sum(exp(-th*z) for z in S)/n/(cosh(th)**Z*p)-1))
        con += c
    print(f"j={j}: elements of G_j with a fixed vertex: {cases}, nodes in Con (total): {con}, relative error of (6) < 1e-12: {worst < 1e-12}")
    assert worst < 1e-12
print("ALL CHECKS PASSED")
