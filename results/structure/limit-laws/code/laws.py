# Tests for NOTE.md. Standard library, a few seconds. No proof uses them.
from collections import Counter
from fractions import Fraction as F
from itertools import groupby, product
from math import log

def smooth(w):
    w = list(w)
    while w:
        r = [len(list(g)) for _, g in groupby(w)]
        if max(r) > 2: return False
        if r[0] == 1: r = r[1:]
        if r and r[-1] == 1: r = r[:-1]
        w = r
    return True
def E(w, c, m=0):                      # expansion of w in which letter number m gives a run of the letter c; start of that run
    out = []; st = 0
    for j, x in enumerate(w):
        if j == m: st = len(out)
        out += [c if (j-m) % 2 == 0 else 3-c]*x
    return tuple(out), st

# 1. Before (1.2) of NOTE.md: the words read at the run starts of a row are those of the row before; the same for prefixes
K = [1, 2, 2]; i = 2
while len(K) < 200000: K += [3-K[-1]]*K[i]; i += 1
P = [0]
for x in K: P.append(P[-1]+x)
a = [2]
while P[a[-1]] < 60000: a.append(P[a[-1]])
def runlengths(lo, l):                 # lengths of the l runs of K that start at the cut lo
    r = []; i = lo
    for _ in range(l):
        j = i
        while K[j] == K[i]: j += 1
        r.append(j-i); i = j
    return tuple(r)
ok = True
for l in (1, 2, 3, 4):
    for lo, hi, lo2, hi2 in [(a[j], a[j+1], a[j-1], a[j]) for j in range(3, len(a)-1)] + [(0, P[m], 0, m) for m in (700, 9001)]:
        r = Counter(runlengths(s, l) for s in range(lo, hi) if s == 0 or K[s-1] != K[s])
        ok &= r == Counter(tuple(K[s:s+l]) for s in range(lo2, hi2))
print("1. words at run starts of rows and prefixes:", ok)

# 2. The letter band (1.4) and the constants
six = [r for r in product((1, 2), repeat=6) if smooth(r)]
print("2. %d smooth words of six run lengths; totals of one letter: %s" % (len(six), sorted({sum(r[k::2]) for r in six for k in (0, 1)})))
R = lambda u: u**-2-1+1/(1+u*u)
for name, lo, hi in (("by hand", F(13, 9), F(14, 9)), ("computer", F(1499925, 10**6), F(1500075, 10**6))):
    print("2. %s: prefixes %.7f, rows %s, period 2 %.6f, R(u) %.6f" % (name, 1-1/hi, (hi-lo)/(hi+lo), (1-1/hi)/(1-hi**-2), R(lo/hi)))
print("2. by hand 1-1/b = %s, period 2 %s, R(13/14) = %s" % (1-F(9, 14), F(5, 14)/(1-F(81, 196)), R(F(13, 14))))
print("2. log 1.499975/log 1.5 = %.7f, log(13/9)/log 1.5 = %.5f, log(13/9)/log(14/9) = %.5f" % (log(1.499975)/log(1.5), log(13/9)/log(1.5), log(13/9)/log(14/9)))

# 3. Formula (3.2): (2/3)^h * sum over the 2^(h+1) tiles of 2^(-h-1) * (number of occurrences)
for u, val in (((2,), F(1, 2)), ((1, 1), F(1, 6)), ((1, 2, 1, 2), F(1, 18))):
    row = []
    T = [(1,), (2,)]
    for h in range(1, 13):
        T = [E(w, c)[0] for w in T for c in (1, 2)]
        if h in (6, 9, 12): row.append(float(F(2, 3)**h*F(1, 2**(h+1))*sum(w[j:j+len(u)] == u for w in T for j in range(len(w)))))
    print("3. word %s: h = 6, 9, 12: %s; mass under Dekking's measure %s" % ("".join(map(str, u)), " ".join("%.4f" % x for x in row), val))

# 4. Theorem 4, for all smooth words with every step free (p = 1): row w of T^k against the direct k-fold expansions
for r, kk in ((1, 5), (2, 4)):
    W = [w for w in product((1, 2), repeat=2*r+1) if smooth(w)]; ix = {w: i for i, w in enumerate(W)}
    T = [[0]*len(W) for _ in W]
    for w in W:
        for c in (1, 2):
            o, st = E(w, c, r)
            for j in range(st, st+w[r]): T[ix[w]][ix[o[j-r:j+r+1]]] += 1
    mul = lambda A, B: [[sum(x*B[k][j] for k, x in enumerate(R) if x) for j in range(len(W))] for R in A]
    A = T; k = 1; pos = None; ok = True
    while pos is None or k <= kk:
        if k <= kk:
            for w in W:
                c = Counter()
                for h in product((1, 2), repeat=k):
                    o = w; lo, hi = r, r+1            # sites of the descendants of the middle letter
                    for e in h:
                        o2, _ = E(o, e, lo); q = [0]
                        for x in o: q.append(q[-1]+x)
                        o, lo, hi = o2, q[lo], q[hi]
                    for j in range(lo, hi): c[o[j-r:j+r+1]] += 1
                ok &= all(A[ix[w]][ix[u]] == c[u] for u in W) and sum(c.values()) == sum(A[ix[w]])
        if pos is None and all(x > 0 for R in A for x in R): pos = k
        A = mul(A, T); k += 1
    v = [1/len(W)]*len(W)
    for _ in range(200):
        v = [sum(v[i]*T[i][j] for i in range(len(W))) for j in range(len(W))]; s = sum(v); v = [x/s for x in v]
    print("4. radius %d, %d windows: rows agree up to k = %d: %s; first positive power %d; largest eigenvalue %.6f" % (r, len(W), kk, ok, pos, s))

# 5. Theorem 10 on models of (6.1). Laws are labels on a cycle x_0 -> x_1 -> ... of the map T, of type S (fixed by C) or N (not
#    fixed), two S never adjacent. A label of type N may have a twin Cx of mass t with the same image. By (6.1) the twin
#    then has preimages of masses at least u*t, u^2*t, ...; we take these numbers, with laws of type N.
from random import Random
rng = Random(5); u = 13/14; best = 0; models = tries = 0
while models < 20000:
    tries += 1
    n = rng.randint(1, 5); ty = [rng.choice("SN") for _ in range(n)]
    if any(ty[k] == ty[(k+1) % n] == "S" for k in range(n)): continue
    a = [rng.uniform(.85, 1.15) for _ in range(n)]
    t = [rng.uniform(0, .3)*rng.randint(0, 1) if x == "N" else 0 for x in ty]
    if not all(u*a[k] <= a[k-1]+t[k-1] <= a[k]/u for k in range(n)): continue     # (6.1); k-1 = -1 is the last label
    models += 1
    same = sum(x*x for x in a)+sum(x*x for x in t)/(1-u*u)
    refl = sum(x*x for x, y in zip(a, ty) if y == "S")+2*sum(x*y for x, y in zip(a, t))
    assert refl <= R(u)*same; best = max(best, refl/same)
print("5. Theorem 10 holds in %d random models with u = 13/14; largest quotient %.3f, bound %.3f" % (models, best, R(u)))
