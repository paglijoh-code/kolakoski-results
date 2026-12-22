#!/usr/bin/env python3
"""Finite checks for the note.  NumPy, one core, fixed seed.  No proof rests on this program."""
import math
import numpy as np

def E(c, w):
    out = []
    for r in w:
        out += [c]*r; c = 3-c
    return tuple(out)
def P(c, u):
    m = E(3-c, u)
    return (c,)+m+(3-m[-1],) if m else (c, 3-c)
def h(u): return len(u)+u.count(2)+6
def levels(root, n, f):
    """lists of words by generation, in lexicographic order of the bit string (first bit = first step)"""
    lev = [[root]]
    for _ in range(n): lev.append([f(c, w) for w in lev[-1] for c in (1, 2)])
    return lev
ROOTS = ((), (1,), (2,))
BITS = lambda n: [tuple(x >> (n-1-i) & 1 for i in range(n)) for x in range(1 << n)]

# 1. Lemma 1 and (4), (5)
M = 13; T2, T1 = levels((2,), M, E), levels((1,), M, E)
L = [np.array([len(w) for w in r], float) for r in T2]; L1 = [np.array([len(w) for w in r], float) for r in T1]
for m in range(M+1):
    assert L[m].max() <= 2*(5/3)**m
    if m >= 2: assert all(5*w.count(2) >= len(w) and 2 in w for w in T2[m])
    if m: assert abs(L[m].sum()-4*3**(m-1)) < 1e-6
for t in (0, .4, 1, 2, 3.2):
    Z = [(x**t).sum() for x in L]
    assert all((L1[m]**t).sum() <= Z[m]*(1+1e-12) for m in range(M+1))
    for m in range(1, M+1):
        for l in range(1, M+1-m):
            if t >= 1: assert Z[m+l] <= Z[m]*Z[l]*(1+1e-12)
            if t <= 1: assert Z[m+l] >= .5*Z[m]*Z[l]*(1-1e-12)
print("1 Lemma 1, (4), (5): ok for m <= 13")

# 2. Lemma 2: first moment identity, child fractions, embedding in tiles
SEED = {(): (2, 2, 1, 1), (1,): (2, 2, 1, 1), (2,): (2, 2, 1, 2)}
N = 8
for a in ROOTS:
    tr = levels(a, N, P)
    for n in range(N):
        for i, u in enumerate(tr[n]):
            x, y = h(tr[n+1][2*i]), h(tr[n+1][2*i+1])
            assert x+y == 3*h(u) and len(tr[n+1][2*i])+4 == h(u)
            if n: assert 4/9 <= x/(x+y) <= 5/9
        assert min(map(len, tr[n]))+4 >= 4*(4/3)**n-1e-9
    w = (2,)
    for c in SEED[a]: w = E(c, w)
    assert w[3:3+len(a)] == a
    state = [(w, 3, a, ())]                    # row, buffer length |A|, tree word, history
    for n in range(N):
        new = []
        for w, A, u, v in state:
            kids = {}
            for c in (1, 2):
                r = E(c, w); A2 = sum(w[:A])-1; x = r[A2]; u2 = P(x, u)
                assert r[A2:A2+len(u2)] == u2 and A2 >= 3 and len(r)-A2-len(u2) >= 3
                kids[x] = (r, A2, u2, v+(x-1,))
            assert len(kids) == 2              # the pad is a bijective function of the new colour
            new += [kids[1], kids[2]]
        state = new
        assert [s[2] for s in state] == tr[n+1] and [s[3] for s in state] == BITS(n+1)
        assert all(len(s[0])+s[0].count(2) >= h(s[2])+2 for s in state)
print("2 Lemma 2: ok for n <= 8, all three roots")

# 3. Lemma 6: block law (t <= 1) and marginals (12) of the size-weighted law (t >= 1)
def block(w, s, d):
    a, b, tau = s, s+1, []
    for c in d:
        pos, ln = sum(w[:a]), sum(w[a:b]); w = E(c, w); tau.append(w[pos]-1); a, b = pos, pos+ln
    return tuple(tau), b-a
for l, K in ((2, 3), (3, 2), (4, 2)):
    B = BITS(l); LL = dict(zip(B, map(len, T2[l])))
    for t in (.3, .7, 1.):
        Zl = sum(x**t for x in LL.values()); law = [(1., (2,))]
        for _ in range(K):
            new = []
            for p, w in law:
                S = [s for s in range(len(w)) if w[s] == 2]; q = dict.fromkeys(B, 0.)
                for s in S:
                    im = set()
                    for d in B:
                        tau, ln = block(w, s, [1+i for i in d]); assert ln == LL[tau]
                        im.add(tau); q[d] += ln**t/Zl/len(S)
                    assert len(im) == 1 << l
                for d in B:
                    x = w
                    for i in d: x = E(1+i, x)
                    new.append((p*q[d], x))
            law = new
        assert abs(sum(p for p, _ in law)-1) < 1e-9
        assert all(p <= 5**(t*K)*len(w)**t/Zl**K*(1+1e-9) for p, w in law)
for t in (1., 2., 3.2):
    Z = [(x**t).sum() for x in L]
    for m in range(1, M+1):
        for j in range(m+1):
            marg = (L[m]**t).reshape(1 << j, -1).sum(1)
            assert (marg <= L[j]**t*Z[m-j]*(1+1e-9)).all()
print("3 Lemma 6: block law and (12) ok")

# 4. the group on {0,1}^n: g_c(it) = (1-i) g_{1+i}^c(t)
def gens(n):
    x, y = np.zeros(1, int), np.zeros(1, int)
    for d in range(n):
        k = 1 << d
        x, y = np.concatenate([k+x, y]), np.concatenate([k+x[x], y[y]])
    return x, y
def group(n):
    gs = gens(n); seen = {gs[0].tobytes(): gs[0]}; front = [gs[0]]
    while front:
        nxt = []
        for g in front:
            for s in gs:
                k = s[g]; b = k.tobytes()
                if b not in seen: seen[b] = k; nxt.append(k)
        front = nxt
    return np.array(list(seen.values()))
G = {n: group(n) for n in range(1, 7)}
for n in range(1, 6):
    cos = {}
    for g in G[n+1]: cos.setdefault(tuple(g[::2] >> 1), []).append(1-2*(g[::2] & 1))
    assert len(cos) == len(G[n])
    for S in cos.values():
        S = np.array(S); C = S.T @ S
        assert not S.sum(0).any() and set(np.unique(np.abs(C))) <= {0, len(S)}
        for v, w in zip(*np.nonzero(C)): assert v >> 2 == w >> 2
    print("4 Lemma 3, level %d: |G_%d| = %d, signs centred, correlated only inside quartets" % (n, n+1, len(G[n+1])))

# 5. E R_n = 1, R_k = 1 and Lemma 4 over all of G_6; laws lambda_a and the laws of section 5
def overlap(lam, eta, g, n): return 2**n*(lam[None]*eta[g]).sum(1)
def bound(lam, eta, k, n):
    mx = lambda x, j: x.reshape(1 << j, -1).sum(1).max()
    return 4*sum(2**j*mx(lam, j)*mx(eta, j) for j in range(k, n))
n = 6; HH = {a: [np.array([h(u) for u in r], float) for r in levels(a, 12, P)] for a in ROOTS}
for a, b in (((), ()), ((), (2,)), ((1,), (2,))):
    lam, eta = HH[a][n]/HH[a][n].sum(), HH[b][n]/HH[b][n].sum(); R = overlap(lam, eta, G[n], n)
    assert abs(R.mean()-1) < 1e-12 and ((R-1)**2).mean() <= bound(lam, eta, 0, n)
    print("5 lambda_a, a=%s b=%s: E R_6 = 1, sd %.4f, range [%.4f, %.4f]" % (a, b, R.std(), R.min(), R.max()))
def marked(a, k, n, t):
    lam = np.zeros(1 << n); m = n-k
    for p, u in enumerate(levels(a, k, P)[k]):
        rows = [(u, u.index(2), u.index(2)+1)]
        for _ in range(m):
            rows = [(P(c, w), 1+sum(w[:i]), 1+sum(w[:e])) for w, i, e in rows for c in (1, 2)]
        x = np.array([e-i for _, i, e in rows], float)
        assert np.allclose(np.sort(x), np.sort(L[m]))          # Lemma 2(c): each tile once
        lam[p << m:(p+1) << m] = x**t/(x**t).sum()/(1 << k)
    return lam
for k in (1, 2, 3):
    for s, t in ((.5, .5), (1, 2), (3.2, 3.2)):
        lam, eta = marked((), k, n, s), marked((2,), k, n, t); R = overlap(lam, eta, G[n], n)
        Rk = overlap(lam.reshape(1 << k, -1).sum(1), eta.reshape(1 << k, -1).sum(1), G[n][:, ::1 << (n-k)] >> (n-k), k)
        assert np.allclose(Rk, 1) and abs(R.mean()-1) < 1e-12 and ((R-1)**2).mean() <= bound(lam, eta, k, n)
print("5 section 5: R_k = 1 for every g, E R_6 = 1, bound of Lemma 4 holds")

# 6. n = 12: long random products of generators (only approximately Haar), and (10)
n = 12; X, Y = gens(n); rng = np.random.default_rng(12); els = []
for _ in range(20):
    g = np.arange(1 << n)
    for b in rng.integers(0, 2, 3000): g = (X if b else Y)[g]
    els.append(g)
for g in els[:3]:
    g1 = g[::2] >> 1
    for a in ROOTS:
        for b in ROOTS:
            y = lambda c: np.repeat(HH[c][n-1], 2)            # |u|+4 in generation n
            assert (y(a)*y(b)[g]).sum() == 2*(HH[a][n-1]*HH[b][n-1][g1]).sum()
tops = [HH[a][n] for a in ROOTS]
for s, t in ((.5, .5), (1, 1), (2, 2), (3.2, 3.2)):
    q = [math.log(2**n*(x**s*(y**t)[g]).sum()/(x**s).sum()/(y**t).sum())/n for x in tops for y in tops for g in els]
    print("6 n=12, s=t=%.1f: (1/n) log(sum/mean) in [%.4f, %.4f]" % (s, min(q), max(q)))

# 7. constants
print("7 log2/(2 log(10/9)) = %.4f; with 1.50008: %d; log(1.50008/1.5) = %.2e; 2*3.48e-10/log 2 = %.3e; control %.4f, %.4f" % (
    math.log(2)/2/math.log(10/9), math.log(2)/2/math.log(1.50008/1.5), math.log(1.50008/1.5), 2*3.48e-10/math.log(2),
    .5*math.log(.58*.42), -math.log(2)))
