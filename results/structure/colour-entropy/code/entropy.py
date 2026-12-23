# Tests for NOTE.md. Standard library, a few seconds, one core. No proof uses them.
# Colours are 0, 1 (for the first and the second letter of the alphabet). A closed word stands for its periodic sequence.
from collections import defaultdict
from itertools import product
from math import log2, sqrt
import random

def ent(joint):                                   # H(second | first), from {(first, second): mass} with total mass 1
    tot = defaultdict(float)
    for (y, c), q in joint.items(): tot[y] += q
    return -sum(q*log2(q/tot[y]) for (y, c), q in joint.items() if q > 0)

# 1. Lemma 2.2, input (In4) and the coding step of Theorem 1, inside K: columns and records
N = 400000
K = [1, 2, 2]; i = 2
while len(K) < N: K += [3-K[-1]]*K[i]; i += 1
P = [0]
for x in K: P.append(P[-1]+x)
def at(g, k):                                     # column (c_1..c_k), record (e_1..e_k, first step first), both ends of the block, at cut g
    a = l = r = g; col = []; rec = []
    for _ in range(k):
        if P[r]+1 >= len(P): return None
        col.append(a % 2); a = P[a]; l = P[l]-1; r = P[r]+1; rec.append(K[r-1])
    return tuple(col), tuple(rec), l, a, r
k = 9; to = {}; back = {}; good = True; six = 0; g = 5
while True:
    t = at(g, k); u = at(g+3, k)
    if t is None or u is None: break
    col, rec, l, a, r = t
    good &= to.setdefault(col, rec) == rec and back.setdefault(rec, col) == col
    lo = at(g-3, k)[3]
    good &= lo <= l and r <= u[3]
    six = max(six, (r-l)/(u[3]-lo)); g += 1
print("1. depth 9, cuts 5 to", g-1, ": column and record determine each other, the block of the record lies in six expansions:", good)
print("   columns:", len(to), " records:", len(back), " largest quotient of the two lengths: %.3f" % six)
j, k = 5, 4; seen = {}; good = True; g = 3        # one marked cut in M(v), depth j; its next k colours determine the next k record letters
while True:
    t = at(g, j+k)
    if t is None: break
    v = t[1][:j]; l = g
    for _ in range(j): l = P[l]-1
    c = at(l+2, k)
    if c is None: break
    good &= seen.setdefault((v, c[0]), t[1][j:]) == t[1][j:]; g += 1
print("   the 4 colours at a marked cut of M(v), |v| = 5, determine the next 4 record letters:", good)

# 2. Theorem 2: the identity (3.2) on closed words
def prim(w):
    n = len(w)
    return next(w[:d] for d in range(1, n+1) if n % d == 0 and w == w[:d]*(n//d))
def canon(w):
    w = prim(w); return min(w[i:]+w[:i] for i in range(len(w)))
def runs(w):                                      # places of the run starts of a closed word, lengths and letters of the runs
    s = [i for i in range(len(w)) if w[i-1] != w[i]]
    return s, tuple((s[(i+1) % len(s)]-s[i]) % len(w) for i in range(len(s))), tuple(w[i] for i in s)
def D(w): return canon(runs(w)[1])
def expand(y, c, al):                             # y closed; twice around if the letters do not close up
    y = y*(1+len(y) % 2); out = ()
    for x in y: out += (al[c],)*x; c ^= 1
    return canon(out)
def starts(w, k):                                 # (place, k-th derivative, colours) at the k-starts of w
    if k == 0: return [(i, w[i:]+w[:i], ()) for i in range(len(w))]
    s, r, c = runs(w)
    return [(s[i], y, z+(c[i],)) for i, y, z in starts(r, k-1)]
random.seed(5)
for bases, k in ((((1, 2, 2), (1, 1, 2, 2, 1, 2)), 4), (((1, 2), (1, 1, 2)), 5), (((1, 2, 1, 2, 2), (2, 2, 1, 1)), 4)):
    al = (1, 2); layer = {canon(b) for b in bases}
    for _ in range(k): layer = {expand(y, c, al) for y in layer for c in (0, 1)}
    al_w = {w: random.random()**3 for w in sorted(layer)}; s = sum(al_w.values()); al_w = {w: q/s for w, q in al_w.items()}
    joint = defaultdict(float); mean_ok = True
    for w, q in al_w.items():
        st = starts(w, k); b = 1; u = w
        for _, y, c in st: joint[prim(y), c] += q/len(st)
        for _ in range(k): u = D(u); b *= sum(u)/len(u)
        mean_ok &= abs(len(w)/len(st)-b) < 1e-9
    left = ent(joint); right = 0; a = al_w; over = 0
    for _ in range(k):
        nx = defaultdict(float); jt = defaultdict(float)
        for w, q in a.items():
            cw = canon(tuple(3-x for x in w)); nx[D(w)] += q; jt[D(w), w] += q
            right += q*(cw == w); over += min(q, a.get(cw, 0))
        right += ent(jt); a = nx
    print("2. closed words %s, k = %d, %d laws: H(string | row) = %.6f, sum of F + G = %.6f, sum of overlaps = %.6f, product of means:" % (bases, k, len(al_w), left, right, over), mean_ok)

# 3. The law mu_k of Section 4 on closed words, and formula (4.1); over {1,3} the mean letters differ
def muk(y, k, F, al):
    F = set(F); n = len(y); seen = set(); law = defaultdict(float)
    for i in range(n):
        for s in sorted(F):
            if (i, s) in seen: continue
            q, u = i, s; W = ()
            while (q, u) not in seen:
                seen.add((q, u)); assert u in F   # moving by one letter keeps F
                row = (y[q],); v = ()
                for c in u:
                    v += (c ^ (len(row) & 1),); z = ()
                    for m, x in enumerate(row): z += (al[c ^ (m & 1)],)*x
                    row = z
                W += row; q = (q+1) % n; u = v
            assert (q, u) == (i, s)
            law[canon(W)] += len(W)
    t = sum(law.values()); return {w: m/t for w, m in law.items()}
def step(law):                                    # J(mu) and the derivative of mu
    jt = defaultdict(float); new = defaultdict(float)
    for w, m in law.items():
        s, r, c = runs(w); q = m*len(r)/len(w); new[canon(r)] += q
        for i in range(len(r)): jt[prim(r[i:]+r[:i]), c[i]] += q/len(r)
    t = sum(new.values())
    return ent({a: q/t for a, q in jt.items()}), {w: q/t for w, q in new.items()}
full = lambda k: list(product((0, 1), repeat=k))
gold = lambda k: [s for s in full(k) if all((s[i] ^ s[i+1])*(s[i+1] ^ s[i+2]) == 0 for i in range(k-2))]
for y, k, F, al, name in (((1, 2, 2, 1, 1, 2), 4, full(4), (1, 2), "{1,2}, all strings"),
                          ((1, 3, 3, 1), 5, gold(5), (1, 3), "{1,3}, golden strings"),
                          ((1, 1, 1, 3), 6, gold(6), (1, 3), "{1,3}, golden strings")):
    law = muk(y, k, F, al); S = 0
    for _ in range(k): J, law = step(law); S += J
    print("3. %s, k = %d: sum of J = %.4f, log2 of the number of strings = %.4f" % (name, k, S, log2(len(F))))

# 4. The model over {1,3} of Section 6: h, the zero of the pressure, and the quotient of Theorem 2(b)
def ex(v, c):                                     # v[letter][parity of its place] = number; the letters are odd, so parities pass on
    o = [[0, 0], [0, 0]]
    for a in (0, 1):
        for p in (0, 1):
            for t in range((1, 3)[a]): o[c ^ p][(p+t) & 1] += v[a][p]
    return o
size = lambda v: sum(map(sum, v))
def sizes(k):                                     # lengths of the k-fold expansions of a 3 with golden strings
    lay = {(c, 0): [ex([[0, 0], [1, 0]], c)] for c in (0, 1)}
    for _ in range(k-1):
        nx = defaultdict(list)
        for (c, d), vs in lay.items():
            for e in (0, 1):
                if not d & e: nx[c ^ e, e] += [ex(v, c ^ e) for v in vs]
        lay = nx
    return [size(v) for vs in lay.values() for v in vs]
A, B = sizes(12), sizes(20)
pr = lambda s: log2(sum(x**-s for x in B)/sum(x**-s for x in A))/8
lo, hi = 0.0, 2.0
for _ in range(40):
    m = (lo+hi)/2; lo, hi = (m, hi) if pr(m) > 0 else (lo, m)
d = lo; h = log2((1+sqrt(5))/2)
def growth(p):                                    # rate of E log2(length) if a difference 1 follows a 0 with probability p
    w = [(1.0, 0, 0, ex([[0, 0], [1, 0]], 0))]; res = []
    for _ in range(16):
        w = [(q*pe, c ^ e, e, ex(v, c ^ e)) for q, c, dd, v in w for e, pe in (((0, 1.0),) if dd else ((0, 1-p), (1, p)))]
        res.append(sum(q*log2(size(v)) for q, _, _, v in w))
    return (res[-1]-res[-7])/6
best = (0,)
for n in range(1, 20):
    p = n/20; H = (-p*log2(p)-(1-p)*log2(1-p))/(1+p); best = max(best, (H/growth(p), p, H))
print("4. {1,3}, golden strings: h = %.5f (counted %.5f), zero of the pressure = %.4f, h/log2(2) = %.4f" % (h, pr(0), d, h))
print("   best quotient G / (mean of log2 b) of a Markov law: %.4f at p = %.2f, not above the zero: %s" % (best[0], best[1], best[0] <= d))

# 5. Constants
print("5. 1/log2(5/3) = %.4f, 1/log2(1.500075) = %.4f, log 2/log(3/2) = %.4f" % (1/log2(5/3), 1/log2(1.500075), 1/log2(1.5)))
