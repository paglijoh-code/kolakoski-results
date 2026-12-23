#!/usr/bin/env python3
"""Finite checks for Corollary 7.5 and Section 8. Standard library, one core, a few seconds, fixed seeds.
Masses are exact fractions; logarithms are floating point. The limit statements are not tested."""
from fractions import Fraction as F
from math import log
from random import Random
R = Random(5)

# ---- (1) Step 2 of Corollary 7.5 on finite mixtures of periodic laws --------------------------------
# A cyclic word over {1,b} stands for the ergodic law on its shifts. Start from a mixture invariant under the
# exchange C of 1 and b, and lift it several levels: each run gets a length from the row above and a fair colour.
def expand(c, w, b):
    out = []
    for l in w: out += [c]*l; c = 1+b-c
    return tuple(out)
def canon(w):                                  # least rotation of the primitive root
    n = len(w); p = next(p for p in range(1, n+1) if n % p == 0 and w[p:]+w[:p] == w); w = w[:p]
    return min(w[i:]+w[:i] for i in range(p))
def comp(w, b): return canon(tuple(1+b-l for l in w))
def mean(w): return F(sum(w), len(w))
def lifts(w, b): return [canon(expand(1, w+w, b))] if len(w) % 2 else [canon(expand(1, w, b)), canon(expand(b, w, b))]
cases = 0; worst = 0.0; shares = set()
for b, depth, trials in ((2, 6, 8), (3, 4, 5), (8, 2, 5)):
    q = F(1+b, 2)
    for _ in range(trials):
        pi = {}; tops = [(tuple(R.choice((1, b)) for _ in range(R.randint(1, 5))), R.randint(1, 5)) for _ in range(R.randint(1, 3))]
        tot = sum(m for _, m in tops)
        for w, m in tops:
            for u in (canon(w), comp(w, b)): pi[u] = pi.get(u, 0)+F(m, 2*tot)
        for lev in range(depth):
            assert sum(pi.values()) == 1 and sum(m*mean(w) for w, m in pi.items()) == q
            assert all(pi[comp(w, b)] == m for w, m in pi.items())                    # invariant under C
            sigma = {w: m*mean(w)/q for w, m in pi.items()}                           # law of the component of Delta^i x, i>=1
            sym = {w for w in pi if comp(w, b) == w}
            bb = sum(pi[w] for w in sym); assert bb == sum(sigma[w] for w in sym)     # equal mass under pi and sigma
            assert all(mean(w) == q for w in sym)
            h_back = sum(float(s)*log((1+b)/mean(w)) for w, s in sigma.items() if w not in sym)
            Elog = sum(float(s)*log(mean(w)) for w, s in sigma.items())
            phi = sum(float(m)*sum((1+s*t)*log(1+s*t) for s in (1, -1))/2 for w, m in pi.items() for t in [float(mean(w)/q-1)])
            worst = max(worst, abs(h_back-(log(1+b)-Elog-float(bb)*log(2))), abs(Elog-log(q)-phi))
            shares.add(bb); cases += 1
            new = {}
            for w, m in pi.items():
                L = lifts(w, b)
                for u in L:
                    new[u] = new.get(u, 0)+m*mean(w)/q/len(L)
                    assert len(set(u)) == 1 or F(sum(u[i] != u[i-1] for i in range(len(u))), len(u)) == 1/mean(w)
            pi = new
print("(1) h_back = log(1+b) - E_sigma log(mean letter) - bb*log 2, and E_sigma log(mean/q) = E_pi phi:")
print("    %d exchange-invariant mixtures over {1,2}, {1,3}, {1,8}, %d different values of bb, error below 1e-12: %s" % (cases, len(shares), worst < 1e-12))

# ---- (2) the product formula of Step 1, in the mean -------------------------------------------------
tiles = [(1,), (2,)]; S = 2; last = 0.0; ok = True
for h in range(13):
    rhs = sum(sum(w)*log(sum(w)/len(w)) for w in tiles)/(S*1.5)                       # law mu' of x^(1)
    tiles = [expand(c, w, 2) for w in tiles for c in (1, 2)]; S = sum(map(len, tiles)); assert S == 2*3**(h+1)
    a = sum(len(w)*log(len(w)) for w in tiles)/S
    ok &= abs(a-last-rhs) < 1e-10; last = a
print("(2) E log L_(h+1) - E log L_h = E' log(mean letter of the h-tile), h<=12:", ok)

# ---- (3) Lemma 8.2 inside one tile over {1,2} -------------------------------------------------------
H = 22; rows = [(2,)]
for _ in range(H): rows.append(expand(R.choice((1, 2)), rows[-1], 2))
rows = rows[::-1]; N = len(rows[0])
up = [[(j, k) for j, a in enumerate(rows[i+1]) for k in range(a)] for i in range(H)]
def addresses(h, r=0):
    out = []
    for s in range(len(rows[r])):
        a = [rows[r][s]]; p = s
        for i in range(r, r+h): p, k = up[i][p]; a.append((rows[i+1][p], k))
        out.append(tuple(a))
    return out
def nextret(ad):
    T = [None]*len(ad); seen = {}
    for s in range(len(ad)-1, -1, -1):
        if ad[s] in seen: T[s] = seen[ad[s]]-s
        seen[ad[s]] = s
    return T
def ancestors(r):
    anc = list(range(N))
    for i in range(r): anc = [up[i][p][0] for p in anc]
    return anc
T = {h: nextret(addresses(h)) for h in range(11)}; n1 = n2 = 0
for h in range(1, 11):
    anc = ancestors(h); L = {}
    for p in anc: L[p] = L.get(p, 0)+1
    for s in range(N):
        if T[h][s] is not None: n1 += 1; assert T[h][s] >= L[anc[s]]
for r in (1, 2, 3):
    anc = ancestors(r)
    for h in range(8):
        U = nextret(addresses(h, r))
        for s in range(N):
            if T[h+r][s] is not None: n2 += 1; assert U[anc[s]] is not None and T[h+r][s] >= U[anc[s]]
print("(3) Lemma 8.2 in one tile of %d sites: (a) %d cases, (b) %d cases, no failure" % (N, n1, n2))

# ---- (4) the control of Proposition 8.5 -------------------------------------------------------------
def model(n):
    w = [1]
    for _ in range(n): w = [e*a for a in w for e in (1, 1, 1, -1)]
    return w
def sums(w):
    W = [0]
    for a in w: W.append(W[-1]+a)
    return W
w = model(9); W = sums(w); n = len(w)
assert all(W[4**i*(j+1)]-W[4**i*j] == 2**i*e for i in range(1, 6) for j, e in enumerate(model(9-i)))
def first(v, V, j, mod):                       # first m >= 1 with the same letter and letter sum 0 (mod `mod` if mod > 0)
    return next((m for m in range(1, len(v)-j) if v[j+m] == v[j] and ((V[j+m]-V[j]) % mod if mod else V[j+m]-V[j]) == 0), None)
c = 0
for h in (1, 2, 3):
    v = model(9-h); V = sums(v)
    for _ in range(100):
        s = R.randrange(n//2); j, o = divmod(s, 4**h)
        brute = next((t for t in range(1, n-s) if (s+t) % 4**h == o and v[(s+t)//4**h] == v[j] and (W[s+t]-W[s]) % 3**h == 0), None)
        f = first(v, V, j, 3**h); g = first(v, V, j, 0)
        assert brute == (None if f is None else f*4**h) and (g is None or 4**h <= brute <= g*4**h); c += 1
S = [first(w, W, R.randrange(n//2), 0) for _ in range(4000)]
tail = [sum(x is None or x > 2*4**k for x in S)/len(S) for k in range(7)]
print("(4) control: T_h by brute force lies between 4^h and 4^h*j(y^(h)), %d cases; sampled tail of j below (15/16)^(floor(k/2)+1): %s"
      % (c, all(t <= (15/16)**(k//2+1) for k, t in enumerate(tail))))
print("(5) 1 + (27/67) log 2/log(3/2) = %.6f; log 12/log 4 = %.6f; 18*3.48e-10 = %.3e" % (1+27*log(2)/(67*log(1.5)), log(12)/log(4), 18*3.48e-10))

# ---- (6) Corollary 8.6 on periodic laws: formula (8.1), and the mean length of the i-th neighbour ----
c = 0
for _ in range(200):
    P = R.randint(1, 14); w = [R.choice((1, 2)) for _ in range(P)]
    for n in (1, 2, 3, 5):
        W = [tuple(w[(i+j) % P] for j in range(n)) for i in range(P)]
        r = [next(t for t in range(1, P+1) if W[(s+t) % P] == W[s]) for s in range(P)]
        for M in (1, 2, 5, 9, 20, 40):
            assert sum(len({W[(s+i) % P] for i in range(M)}) for s in range(P)) == sum(t > k for t in r for k in range(M)); c += 1
d = 0
for _ in range(500):
    L = [R.randint(1, 12) for _ in range(R.randint(1, 9))]; m = len(L)
    for i in (1, 2, 3, 7):
        for A in range(1, 13): assert sum(L[a]*L[(a+i) % m] for a in range(m) if L[a] <= A) <= A*sum(L); d += 1
print("(6) mean number of different words = sum of Pr(return > k), %d cases; mean neighbour length at most A, %d cases, no failure" % (c, d))
