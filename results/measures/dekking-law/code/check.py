#!/usr/bin/env python3
"""Finite checks for NOTE.md. Standard library, one core, a few seconds.
Exact arithmetic (integers, fractions) except where the output says "floating point".
Compare the output with expected/check.expected."""
from fractions import Fraction as Fr
from functools import lru_cache
from collections import defaultdict
from itertools import product
from math import log, sqrt

def runs(w):
    out = []
    for i, c in enumerate(w):
        if i and w[i-1] == c: out[-1] += 1
        else: out.append(1)
    return out

def expand(row, first, ab=(1, 2)):
    out, c = [], first
    for n in row:
        out += [c]*n
        c = ab[0]+ab[1]-c
    return tuple(out)

# ---- word masses: recursion of Lemma 2.2, and its form for a general alphabet {a,b}, a<b -------------
@lru_cache(None)
def mass(w):                                         # alphabet {1,2}
    if not w: return Fr(1)
    if len(w) == 1: return Fr(1, 2)
    r = runs(w)
    if max(r) > 2: return Fr(0)
    if r[0] == 1: r = r[1:]
    if r and r[-1] == 1: r = r[:-1]
    return mass(tuple(r))/3

def levels(N, m=mass, ab=(1, 2)):                    # words of positive mass, by length
    lev = [[()]]
    for _ in range(N):
        lev.append([w+(c,) for w in lev[-1] for c in ab if m(w+(c,)) > 0])
    return lev

def tiles(h, ab=(1, 2)):                             # rows h, h-1, ..., 0 of every h-tile
    def rec(rows, d):
        if d == h: yield rows; return
        for f in ab: yield from rec(rows+[expand(rows[-1], f, ab)], d+1)
    for c in ab: yield from rec([(c,)], 0)

def site_masses(n, H, ab):
    """Mass of n-words under the law with independent uniform labels, using sites whose window stays in the H-tile;
    returns (dictionary, undetermined mass)."""
    s = sum(ab); d = defaultdict(int); lost = 0
    for rows in tiles(H, ab):
        w = rows[-1]
        for i in range(len(w)):
            if i+n <= len(w): d[w[i:i+n]] += 1
            else: lost += 1
    den = 2*s**H
    return {w: Fr(c, den) for w, c in d.items()}, Fr(lost, den)

print("== Section 2")
for n in range(1, 8):
    d, lost = site_masses(n, 9, (1, 2))
    assert all(v <= mass(w) <= v+lost for w, v in d.items()) and lost <= (n-1)*Fr(2, 3)**9
    assert sum(mass(w) for w in product((1, 2), repeat=n)) == 1
print("masses of all n-words, n<=7: recursion agrees with the law of labels (depth 9, undetermined part bounded)")
LEV = levels(21)
def D(w):
    k = -1
    while w:
        r = runs(w)
        if r[0] == 1: r = r[1:]
        if r and r[-1] == 1: r = r[:-1]
        w = tuple(r); k += 1; last = w
    return k
def formula(w):
    k, v = 0, w
    while True:
        r = runs(v)
        if r[0] == 1: r = r[1:]
        if r and r[-1] == 1: r = r[:-1]
        if not r: return Fr(1, (1+len(v))*3**k)
        v = tuple(r); k += 1
assert all(mass(w) == formula(w) for n in range(1, 15) for w in LEV[n])
assert all(mass(w) == mass(w+(1,))+mass(w+(2,)) == mass((1,)+w)+mass((2,)+w) for n in range(15) for w in LEV[n])
print("formula (1.1) and additivity on both sides: ok for all smooth words, n<=14")
for h in range(1, 10):
    L = [len(r[-1]) for r in tiles(h)]
    assert sum(L) == 2*3**h and len(L) == 2**(h+1)
print("sum of L_h over (type, l_0) is 2*3^h, h<=9")

def P(q, u): return (q,)+expand(u, 3-q)+((q if len(u) % 2 else 3-q),)
TREE = {a: [[a]] for a in ((), (1,), (2,))}
for a in TREE:
    for _ in range(11): TREE[a].append([P(q, u) for u in TREE[a][-1] for q in (1, 2)])
gen = {}
for a in TREE:
    for k, G in enumerate(TREE[a]):
        assert len(set(G)) == 2**k
        for u in G: assert u not in gen; gen[u] = (a, k)
for n in range(0, 20):
    for v in LEV[n]:
        T = [[mass((a,)+v+(b,)) for b in (1, 2)] for a in (1, 2)]
        bis = all(map(sum, T)) and all(T[0][j]+T[1][j] for j in (0, 1))
        assert bis == (v in gen)
        if bis:
            a, k = gen[v]; e = sorted(x*6*3**k for r in T for x in r)
            assert e == ([1, 1, 2, 2] if a == () else [0, 1, 1, 1])
print("Lemma 2.3: the three trees list the bispecial words, with the stated tables, |v|<=19")

print("== Section 3")
def missing(N, m, ab, lev):
    """rows n, p(n), s(n), E(n), M(n+1)"""
    pos = [set(l) for l in lev]; out = []; M = sum(m((c,)) == 0 for c in ab)
    for n in range(N):
        E = s = 0
        for u in lev[n]:
            x = [m(u+(c,)) for c in ab]
            if all(x): s += 1; E += x[0] == x[1]
        if n >= 1:
            for u in lev[n]:
                for c in ab:
                    if u+(c,) not in pos[n+1] and u[1:]+(c,) in pos[n]: M += 1
        out.append((n, len(lev[n]), s, E, M))
    return out
rows = missing(20, mass, (1, 2), LEV)
assert all(M == s-2+E for n, p, s, E, M in rows)
print("Theorem 3.1 for n<=19; n, s(n), E(n), M(n+1):", " ".join("%d:%d,%d,%d" % (n, s, E, M) for n, p, s, E, M in rows if n in (0, 1, 2, 3, 5, 10, 15, 19)))
for n in range(18):
    for u in LEV[n]:
        x, y = mass(u+(1,)), mass(u+(2,))
        if x and y:
            q = min(x, y)/(x+y); assert q in (Fr(1, 2), Fr(1, 3))
            seq = [gen[u[i:]][0] == () for i in range(n, 0, -1) if u[i:] in gen]
            assert all(t == (j % 2 == 0) for j, t in enumerate(seq)) and (q == Fr(1, 2)) == (len(seq) % 2 == 0)
print("Theorem 3.2 for all right-special u, |u|<=17")

def general_mass(ab):
    """Recursion for the analogous law over {a,b}: factor 1/(a+b)."""
    a, b = ab; s = a+b
    @lru_cache(None)
    def m(w):
        if not w: return Fr(1)
        if len(w) == 1: return Fr(1, 2)
        r = runs(w)
        if len(r) == 1:                              # inside one run of length l: l-n+1 offsets, colour fair
            n = r[0]; return sum(Fr(l-n+1, 2*s) for l in ab if l >= n)
        if max(r) > b or any(x not in ab for x in r[1:-1]): return Fr(0)
        l = () if r[0] <= a else (b,)                # an end run of length <= a puts no condition on its run
        t = () if r[-1] <= a else (b,)
        return m(l+tuple(r[1:-1])+t)/s
    return m
m12 = general_mass((1, 2)); assert all(m12(w) == mass(w) for n in range(12) for w in LEV[n])
m23 = general_mass((2, 3))
for ab, m, H in (((2, 3), m23, 5), ((1, 3), general_mass((1, 3)), 6)):
    for n in range(1, 6):
        d, lost = site_masses(n, H, ab); assert all(v <= m(w) <= v+lost for w, v in d.items())
l23 = levels(5, m23, (2, 3))
r23 = missing(4, m23, (2, 3), l23)
assert m23((2, 2, 2)) == Fr(1, 10) and m23((2, 2, 3)) == Fr(1, 5) and m23((2, 3, 2)) == 0
print("control {2,3}, n: M(n+1) against s(n)-2+E(n):", " ".join("%d: %d,%d" % (n, M, s-2+E) for n, p, s, E, M in r23[:3]))

print("== Section 4")
stop = {h: [] for h in range(9)}; HM = 46
front = {(): (Fr(1), Fr(1))}
def affinity(front): return sum(sqrt(m*l) for m, l in front.values())
rho = 1/sqrt(6)+1/sqrt(3); a_ = log(1/rho)/log(5/3); b_ = log(1/rho)/log(4/3)
n = 0
while n < HM:
    new = {}
    for w, (m, l) in front.items():
        ch = [(w+(c,), mass(w+(c,))) for c in (1, 2)]; ch = [x for x in ch if x[1]]
        for v, mv in ch:
            lv = l/len(ch); new[v] = (mv, lv)
            for h in stop:
                if mv <= Fr(1, 2*3**h) < m: assert mv == Fr(1, 2*3**h); stop[h].append((v, lv))
    front = new; n += 1; An = affinity(front)
    assert rho**3*n**-b_ <= An <= min(1, 7**a_/rho*n**-a_)
    assert rho**3*n**-.0505 <= An <= min(1, 7**.0283/rho*n**-.0283)
H = 0
while H in stop and len(stop[H]) == 2*3**H: H += 1
for h in range(H):
    assert abs(sum(sqrt(Fr(1, 2*3**h)*l) for v, l in stop[h])-rho**h) < 1e-9
    assert h < 2 or min(len(v) for v, l in stop[h]) >= 2+(4/3)**(h-2)
    if h+1 < H:
        par = {v: l for v, l in stop[h]}; kids = defaultdict(list)
        for v, l in stop[h+1]:
            u = next(v[:i] for i in range(len(v), 0, -1) if v[:i] in par); kids[u].append(l/par[u])
        assert all(sorted(k) == [Fr(1, 4), Fr(1, 4), Fr(1, 2)] for k in kids.values()) and len(kids) == len(par)
print("Theorem 4.1: stopped sets complete for h<=%d (all prefixes of length <=%d), three-way split and rho^h ok; bounds (c) ok for n<=%d" % (H-1, HM, HM))
print("rho=%.6f a=%.6f b=%.6f heuristic=%.6f; range (5/3)log2/log(5/3)=%.4f to (5/3)log2/log(4/3)=%.4f; floating point" % (rho, a_, b_, log(1/rho)/log(1.5), 5/3*log(2)/log(5/3), 5/3*log(2)/log(4/3)))
# {1,3}
@lru_cache(None)
def mm(w):
    if not w: return Fr(1)
    r = runs(w)
    if len(r) == 1: return {1: Fr(1, 2), 2: Fr(1, 4), 3: Fr(1, 8)}.get(r[0], Fr(0))
    if max(r) > 3 or 2 in r[1:-1]: return Fr(0)
    e = [3 if r[0] == 2 else r[0]] + r[1:-1] + [3 if r[-1] == 2 else r[-1]]
    if e[0] == 1: e = e[1:]
    if e and e[-1] == 1: e = e[:-1]
    return mm(tuple(e))/4
m13 = general_mass((1, 3)); L13 = levels(14, mm, (1, 3))
for n in range(14):
    for w in L13[n]:
        x = [mm(w+(c,)) for c in (1, 3)]
        assert sum(x) == mm(w) == mm((1,)+w)+mm((3,)+w) == m13(w)
        assert not all(x) or x[0] == x[1]
print("Proposition 4.2: additivity, agreement with the law of independent labels, and fair forks over {1,3}, n<=13")

print("== Section 5")
def series(r, n):
    t = Fr(1, 3**r); K = n//2
    c = {(): 1-Fr(4, 2**r)+Fr(2, 3**r)+Fr(2, 6**r)}; c[(1,)] = c[(2,)] = Fr(1, 2**r)-Fr(2, 3**r)+Fr(1, 6**r)
    S = sum(c[a]*t**k*sum(max(0, len(u)+1-n) for u in TREE[a][k]) for a in TREE for k in range(K))
    S += c[()]*(4*(3*t)**K/(1-3*t)-(n+3)*(2*t)**K/(1-2*t))
    return S+c[(1,)]*(10*(3*t)**K/(1-3*t)-2*(n+3)*(2*t)**K/(1-2*t))
for r in (2, 3, 4):
    for n in range(21): assert series(r, n) == sum(mass(w)**r for w in LEV[n])
print("closed form (5.3) equals the direct sum, r=2,3,4, n<=20; r=2:", ", ".join(str(series(2, n)) for n in range(1, 7)))
for k in range(12):
    assert sum(len(u)+4 for u in TREE[()][k]) == 4*3**k
    assert sum(len(u)+4 for a in ((1,), (2,)) for u in TREE[a][k]) == 10*3**k
print("length sums (5.2): ok for k<=11")
def W(v):
    row = (2,)
    for c in v: row = expand(row, c)
    return row
assert W((2, 2, 1, 1)) == tuple(map(int, "121122122")) and W((2, 2, 1, 2)) == tuple(map(int, "212211211"))
def contains(big, u): return any(big[i:i+len(u)] == u for i in range(3, len(big)-len(u)-2))
for a, seed in (((), (2, 2, 1, 1)), ((1,), (2, 2, 1, 1)), ((2,), (2, 2, 1, 2))):
    for k in range(1, 6):
        row_of = {W(seed+v) for v in product((1, 2), repeat=k)}
        assert all(any(contains(big, u) for big in row_of) for u in TREE[a][k])
print("four-step seed for the upper comparison: ok, containment checked for k<=5")

# lengths of tiles by recursion on types: entry (length, flips) for letter c and start letters coded in bits
def length_tables(H):
    """yield h, [lengths of tiles with letter 1], [.. letter 2], indexed by the h-1 start letters of rows h-1..1"""
    one, two = [(1, 0)], [(2, 0)]                    # level 1: row 1 is a letter c, row 0 has c letters
    yield 1, [x[0] for x in one], [x[0] for x in two]
    for h in range(2, H+1):
        size = 2**(h-2); no, nt = [None]*(2*size), [None]*(2*size)
        for top, tab in ((0, one), (1, two)):        # start letter l_{h-1} = 1 or 2
            for s in range(size):
                l1, e1 = tab[s]; l2, e2 = tab[s ^ e1]
                i = top*size+s
                no[i] = (l1, e1 | size); nt[i] = (l1+l2, (e1 ^ e2) | size)
        one, two = no, nt
        yield h, [x[0] for x in one], [x[0] for x in two]
prev = None; inc = []; Zs = {}
for h, A1, A2 in length_tables(18):
    assert sum(A1)+sum(A2) == 3**h and len(A1)+len(A2) == 2**h
    if h <= 9: assert sorted(A1+A2)*1 == sorted(len(r[-1]) for r in tiles(h) )[::2]
    if h <= 11:
        for t in (1, 2, 3):
            Z = sum(x**t for x in A1+A2); M = sum(x**t for x in A2); assert M <= Z <= 2*M
            for a in TREE:
                Y = sum((len(u)+4)**t for u in TREE[a][h]); assert Z <= 2**t*Y and Y <= 2**(4*t+5)*Z
    E = sum(x*log(x) for x in A1+A2)/3**h
    if prev is not None: inc.append(E-prev)
    prev = E
assert all(x >= y-1e-12 for x, y in zip(inc, inc[1:]))
print("comparison 2^-t Z <= Y <= 2^(4t+5) Z: ok for t=1,2,3, 1<=k<=11")

print("== Sections 6 and 7 (floating point)")
print("E log L_h - E log L_(h-1), h=16,17,18: %.8f %.8f %.8f; log(3/2)=%.8f" % (inc[-3], inc[-2], inc[-1], log(1.5)))
print("log 3 / increment at h=18 above 2.7095:", log(3)/(inc[-1]+1e-9) > 2.7095, "; log 3/log(3/2) = %.5f" % (log(3)/log(1.5)))
print("lower bound log 3/log(79/50) = %.5f; log 3/log 1.50008 = %.5f" % (log(3)/log(1.58), log(3)/log(1.50008)))
hb = -(4/9*log(4/9)+5/9*log(5/9))/2
print("half of h2(4/9), the bound in version 1.1: %.8f nats" % hb)
print("(40/67) h2(13/27): %.8f nats" % (-40/67*(13/27*log(13/27)+14/27*log(14/27))))

# Lemma 6.2: windows [-n,n] of one h-address if at least three tiles lie strictly between 0 and each end
H = 9; ok = 0
for n in range(5, 11):
    adr = defaultdict(set); good = defaultdict(set)
    for rows in tiles(H):
        w = rows[-1]
        if len(w) < 2*n+1: continue
        idx, lab = [list(range(len(w)))], [[(c,) for c in w]]
        for h in range(1, 4):
            up = rows[H-h]; starts = [(k, o) for k, r in enumerate(up) for o in range(r)]
            idx.append([starts[j][0] for j in idx[-1]])
            lab.append([lab[-1][s]+((up[idx[h][s]], starts[idx[h-1][s]][1]),) for s in range(len(w))])
        for s in range(n, len(w)-n):
            key = w[s-n:s+n+1]
            for h in (1, 2, 3):
                adr[h, key].add(lab[h][s])
                if min(idx[h][s]-idx[h][s-n], idx[h][s+n]-idx[h][s]) >= 4: good[h].add(key)
    for h in good:
        for key in good[h]: assert len(adr[h, key]) == 1; ok += 1
print("Lemma 6.2: %d windows (5<=n<=10, h<=3) with three tiles on each side have one address" % ok)
