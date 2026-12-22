# Literal words against the formulas of NOTE.md, exact fractions, all strings of at most 8 letters. No proof rests on this file.
from fractions import Fraction as F
from itertools import product
def expand(w, i):                                 # runs of lengths w[0], w[1], ..., first letter i
    out = []
    for c in w: out += [i]*c; i = 3-i
    return out
def rows(w, y):
    for i in y: w = expand(w, i)
    return w
def g(c, y):                                      # (1.1)
    if not y: return ()
    u = y[1:]
    for _ in range(c): u = g(y[0], u)
    return (3-y[0],)+u
C = lambda y: tuple(3-i for i in y)
def length(c, w):                                 # after len(w)+1 expansions; the last first letter must not matter
    a, b = (len(rows([c], w+(i,))) for i in (1, 2)); assert a == b; return a
N = 8
strings = [w for m in range(N+1) for w in product((1, 2), repeat=m)]
S = {w: length(1, w) for w in strings}; L = {w: length(2, w) for w in strings}
sg = {w: F(S[w], 3**len(w)) for w in strings}; nu = {w: F(L[w], 2*3**len(w)) for w in strings}
for w in strings:
    m = len(w)
    for c in (1, 2):                              # crossing: the block c,2 is c followed by a 2 with first letters g_c
        for i in (1, 2): assert rows([c, 2], w+(i,)) == rows([c], w+(i,))+rows([2], g(c, w+(i,)))
        assert C(g(c, C(g(c, w)))) == w           # (C g_c)^2 = 1, that is C g_c C = g_c^(-1)
    assert sg[C(g(1, w))] == sg[w] and nu[C(g(2, w))] == nu[w] and sg[w] <= 2*nu[w]
    if m < N:
        for law in (sg, nu): assert law[w] == law[w+(1,)]+law[w+(2,)]
        assert sg[(1,)+w] == sg[w]/3 and sg[(2,)+w] == 2*nu[w]/3
        assert nu[(1,)+w] == (sg[w]+sg[g(1, w)])/6 and nu[(2,)+w] == (nu[w]+nu[g(2, w)])/3
        R = lambda y: sum((-1)**k*c for k, c in enumerate(rows([2], y)))   # §8: r(w) = R(w)/L(w), row of a 2 after |w| steps
        assert nu[w+(1,)]/nu[w] == F(1, 2)-F(R(w), 6*L[w]) and sum(rows([2], w)) == L[w]
        X, Y, Z, V = sg[w], sg[g(1, w)], nu[C(w)], nu[g(2, C(w))]
        D = (X+Y+2*Z+2*V)/6; p = (X+Y)/(6*D)      # §4: law and posterior on the branch of a first letter 1
        assert D == nu[(1,)+w]+nu[(2,)+C(w)] and p == nu[(1,)+w]/D
print('lengths, crossing maps, reflections, consistency, (1.4) and the quantities of section 4: exact for strings of at most', N, 'letters')
two = list(product((1, 2), repeat=2))
print('two letters 11 12 21 22: sigma', *(sg[w] for w in two), ' nu', *(nu[w] for w in two))
for m in (1, 2, 4, 7):
    W = list(product((1, 2), repeat=m)); q = [((sg[w]+sg[g(1, w)]+2*nu[C(w)]+2*nu[g(2, C(w))])/6, (sg[w]+sg[g(1, w)])) for w in W]
    print('m =', m, ' total mass of D', sum(d for d, _ in q), ' mean of p', sum(x for _, x in q)/6)
