# Tests for NOTE.md. Standard library, a few seconds.
# No test is used in a proof. The two values of theta in part 1 are quoted in Section 3.2 of NOTE.md.
import random
from math import log
from itertools import product
random.seed(1)
print("1. theta = %.6f (letter bound of [BD]), %.6f (by hand)" % (log(1.499925)/log(1.500075), log(4/3)/log(5/3)))

def E(first, w):
    out = []; c = first
    for x in w: out += [c]*x; c = 3-c
    return out
def ln(v, x):                                               # length of the expansion of v with first letters x
    for a in x: v = E(a, v)
    return len(v)

# 2. Lemma 4.1: a 2 is no longer than three letters other than 111
for n in range(9):
    for x in product((1, 2), repeat=n):
        a = ln([2], x)
        assert all(a <= ln(list(v), x) for v in product((1, 2), repeat=3) if v != (1, 1, 1))
print("2. Lemma 4.1: ok for all heights n <= 8")

# 3. K: descendants on both sides of a cut, prefixes, ancestor intervals
K = [1, 2, 2]; i = 2
while len(K) < 400000: K += [1+i % 2]*K[i]; i += 1
P = [0]
for x in K: P.append(P[-1]+x)
def it(m, n):
    for _ in range(n): m = P[m]
    return m
def col(s, n): return [1+it(s, j) % 2 for j in range(n)]
for s in range(1, 1500):
    for n in (1, 4, 8):
        f = it(s, n)-it(s-1, n)
        assert f == ln([K[s-1]], col(s-1, n)) == ln([K[s-1]], [3-a for a in col(s, n)])
for u in range(2, 200):
    a = u
    while a < len(P) and P[a] < len(P): assert a <= 3*(P[a]-a)+2; a = P[a]
run = []
for r, x in enumerate(K): run += [r]*x
for _ in range(4000):
    m = random.randint(2, 3000); a = random.randint(0, len(K)-m-1)
    p, q = run[a], run[a+m-1]
    assert q-p+1 <= 3*m/4+5/2
print("3. K: masses from both sides of a cut, the prefix bound and the count of runs: ok")

# 4. Data only: the largest ratio L_n(x)/L_n(Cx) for small n
g = {1: lambda y: (3-y[0],)+(cross(y[0], 1, y[1:])) if y else y, 2: lambda y: (3-y[0],)+(cross(y[0], 2, y[1:])) if y else y}
def cross(i, c, u):
    for _ in range(c): u = g[i](u)
    return u
S, L = {(): 1}, {(): 1}
for n in range(1, 15):
    S2, L2 = {}, {}
    for u in S:
        S2[(1,)+u], S2[(2,)+u] = S[u], L[u]
        L2[(1,)+u], L2[(2,)+u] = S[u]+S[g[1](u)], L[u]+L[g[2](u)]
    S, L = S2, L2
    if n == 5: assert all(L[x] == ln([2], x) and S[x] == ln([1], x) for x in L)
print("4. data: max over x of L_n(x)/L_n(Cx) at n = 14 is %.3f" % max(L[x]/L[tuple(3-a for a in x)] for x in L))
