"""Checks for NOTE.md. Python 3, standard library, one core. Parts A and C are the two finite computations that the note
uses; the other parts test statements on small cases. A row is a string over 1, 2; a column letter is the first letter of
the next row."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import groupby, product

BL = {c: {''.join(p): None for k in (1, 2, 3, 4) for p in product('12', repeat=k)} for c in '12'}
for c in '12':
    for w in BL[c]:
        o, d = '', c
        for a in w:
            o += d * int(a); d = '2' if d == '1' else '1'
        BL[c][w] = o

def I(w, c):
    """run lengths w, first letter c, alternating letters"""
    return ''.join([BL[c][w[i:i+4]] for i in range(0, len(w), 4)])

def chi(w): return 2*len(w) - w.count('1')

def tiles(r):
    """all r-fold expansions of 2, with the cut between the two halves"""
    rows = [('11', 1), ('22', 1)]
    for _ in range(r - 1):
        rows = [(I(w, c), chi(w[:k])) for w, k in rows for c in '12']
    return rows

# ------------------------------------------------------------------ A
def literal(d, M=8):
    N = Counter()
    for w, k in tiles(d):
        for i in range(1, min(k, M - 1) + 1):
            for j in range(1, min(len(w) - k, M - i) + 1):
                N[w[k-i:k], w[k:k+j]] += 1
    return N

def step(N, M=8):
    """contexts one row lower: choose the letter at the cut, keep targets whose shortest source is (u,v)"""
    R = Counter()
    for (u, v), n in N.items():
        for c in '12':
            left = I(u, c if len(u) % 2 == 0 else ('2' if c == '1' else '1')); right = I(v, c)
            for i in range(len(left) - int(u[0]) + 1, len(left) + 1):
                for j in range(len(right) - int(v[-1]) + 1, len(right) + 1):
                    if i + j <= M: R[left[len(left)-i:], right[:j]] += n
    return R

def partA():
    N = {1: literal(1)}
    for d in range(1, 12): N[d+1] = step(N[d])
    assert all(N[d] == literal(d) for d in range(1, 10))
    keys = set().union(*N.values())
    ok = [d for d in range(1, 11) if all(N[d+2][x] == 3*N[d+1][x] - 2*N[d][x] for x in keys)]
    bd = [d for d in range(1, 12) if all(2*N[d][x] <= N[d+1][x] <= 3*N[d][x] for x in keys)]
    print('A. contexts with at most 8 letters: numbers for d=1..9', [len(N[d]) for d in range(1, 10)])
    print('   N(d+2)=3N(d+1)-2N(d) for d in', ok, '; 2N(d)<=N(d+1)<=3N(d) for d in', bd)
    assert 7 in ok and 7 in bd

# ------------------------------------------------------------------ B
def tables(n):
    """for letters 1, 2 and all n-columns: image under crossing, and the lengths l_n and l_(n+1) of the piece below"""
    cols = [''.join(p) for p in product('12', repeat=n)]
    g, L = {}, {}
    for a in '12':
        for s in cols:
            w, t = a, ''
            for c in s:
                t += c if len(w) % 2 == 0 else ('2' if c == '1' else '1'); w = I(w, c)
            g[a, s] = t; L[a, s] = (len(w), chi(w))
    return cols, g, L

def births(H):
    b = {}
    for h in range(1, H + 1):
        for w, k in tiles(h):
            for i in range(k):
                for j in range(k, len(w)): b.setdefault(w[i:j+1], h)
    return b

def partB():
    print('B. next copy to the right, exact: weights of pairs by birth height h and S-h = 0,1,2,...')
    BR = births(7)
    for n, R in ((1, 12), (2, 12)):
        cols, g, L = tables(n)
        W = defaultdict(int); C = {}; Q = {}; J = {}; one = {}
        for r in range(1, R + 1):
            c = q = 0; ow = 0
            for w, k in tiles(r):
                for s in cols:
                    last = {}; cnt = {}; t = s
                    for i, a in enumerate(w):
                        key = (a, t)
                        if i >= k and key in last and last[key] < k:
                            p = last[key]; l = L[key]; c += l[0]; q += l[1]
                            h = BR.get(w[p:i+1])
                            W[h, r] += l[0]
                        last[key] = i
                        t = g[key]
            C[r] = Fr(c, 2*3**(n+r)); Q[r] = Fr(q, 3**(n+1+r))
        assert C == Q            # site law at n letters and Q agree
        for h in range(1, 8):
            v = [W[h, h+d] for d in range(R - h + 1)]
            if any(v):
                print('   n =', n, 'h =', h, v)
                for d in range(7, len(v) - 2): assert v[d+2] == 3*v[d+1] - 2*v[d]
                if len(v) > 8: assert 2*v[7] <= v[8] <= 3*v[7]
        tot = sum(C.values())
        assert all(h for h, _ in W)                # every pair met has birth height at most 7
        for k in range(0, 5):
            far = sum(Fr(W[h, r], 2*3**(n+r)) for h, r in W if h and r - h >= 7 + k)
            assert far <= Fr(4*2**k*1 - 1, 3**(k+1)) * tot
        print('   n = %d: Pr(S <= %d) = %.6f, equal under the site law and under Q' % (n, R, float(tot)))

# ------------------------------------------------------------------ C
def depth(w, cap):
    """largest n <= cap such that w fixes a string of n letters; 0 if |w| is odd"""
    if len(w) % 2 or cap == 0: return 0
    if chi(w) % 2 or cap == 1: return 1
    return 1 + max(depth(I(w, c), cap - 1) for c in '12')

def partC():
    print('C. gap words inside tiles of height r (equal end letters, even length); longest string of letters fixed by one')
    seen = {}; best = 0
    for r in range(1, 7):
        for w, k in tiles(r):
            for i in range(k):
                for j in range(k, len(w)):
                    v = w[i:j]
                    if w[i] == w[j] and (j - i) % 2 == 0 and v not in seen: seen[v] = depth(v, 40)
        best = max(seen.values(), default=0)
        print('   r <=', r, 'words', len(seen), 'longest', best)
    assert best == 26
    print('   so no word between two sites of one tile of height <= 6 fixes a string of 27 letters')

# ------------------------------------------------------------------ D
def partD():
    out = []
    F = set()
    for w, k in tiles(9): F.update(w[i:i+9] for i in range(len(w) - 8))
    for h in range(1, 8):
        T = {'1', '2'}
        for _ in range(h): T = {I(w, c) for w in T for c in '12'}
        T = '#'.join(sorted(T)); m = 1
        for u in F:
            for s in product('12', repeat=h):
                x = u; ends = list(range(1, 10))
                for c in s:
                    ends = [chi(x[:e]) for e in ends]; x = I(x, c)
                # word from the last site of cell 1 to the first site of cell k
                for k in range(m + 1, 10):
                    if x[ends[0]-1:ends[k-2]+1] in T: m = k
        out.append(m)
    print('D. most h-cells touched by a word that fits into an h-tile, h = 1..7:', out, '(Lemma 5: at most 8)')
    assert max(out) <= 8

# ------------------------------------------------------------------ E
def partE():
    n = 3; cols, g, L = tables(n); lifts = 0
    for r in range(2, 10):
        for y, k in tiles(r - 1):
            for c in '12':
                w = I(y, c); par = [(p, o) for p, a in enumerate(y) for o in range(int(a))]
                for s in cols:
                    t = s; ty = []
                    for a in w: ty.append((a, t)); t = g[a, t]
                    pos = defaultdict(list)
                    for i, a in enumerate(ty): pos[a].append(i)
                    for q in pos.values():
                        for i in q:
                            for j in q:
                                if i < j and i > 0 and j < len(w) - 1:
                                    assert (j - i) % 2 == 0
                                    a, b = w[i-1] == w[j-1], w[i+1] == w[j+1]
                                    assert a == (ty[i-1] == ty[j-1]) and b == (ty[i+1] == ty[j+1])
                                    if a and b:
                                        P, R = par[i], par[j]; lifts += 1
                                        assert P[1] == R[1] and y[P[0]] == y[R[0]]
                                        assert P[0] < R[0] <= P[0] + (j - i) - 2
    print('E. pairs of equal 3-types with equal neighbours:', lifts, '; parents equal with equal offset, distance at least 2 smaller: all')

# ------------------------------------------------------------------ F
def partF():
    for h in range(1, 13):
        out = []                                   # length of the h-cell and of its halves, for every h-type
        for a in '12':
            st = [(c * int(a), 1) for c in '12']
            for _ in range(h - 1): st = [(I(w, c), chi(w[:k])) for w, k in st for c in '12']
            for w, k in st: out.append((len(w), (k, len(w) - k) if a == '2' else (len(w),)))
        assert len(out) == 2**(h+1) and sum(l for l, _ in out) == 2*3**h
        for r in (2, 3, 5, 10, 50, 200):           # Pr(R_h > r): sites in a half shorter than L_h/r
            assert sum(Fr(x, 2*3**h) for l, hs in out for x in hs if l > r*x) <= Fr(1, r)
        for l0 in (1, 5, 25, 125):
            assert sum(Fr(l, 2*3**h) for l, _ in out if l <= l0) <= l0*Fr(2, 3)**h
    print('F. Lemma 1(i), (ii): exact for h <= 12')

# ------------------------------------------------------------------ G
def partG():
    for k in range(2, 9, 2):
        for v in map(''.join, product('12', repeat=k)):
            for first in ('fair', '1', '2'):
                # returns list of (forced nodes, mass) of the strings of n letters fixed by v
                def walk(w, x, m, left):
                    if left == 0: return {0: m}
                    if len(w) % 2: return None
                    res = []
                    for c in '12':
                        y = I(x, c); p = Fr(1, 2) if first == 'fair' else Fr(chi(y), 3*len(y))
                        assert p <= Fr(2, 3)
                        a = walk(I(w, c), y, m*p, left - 1)
                        if a: res.append(a)
                    if not res: return None
                    o = Counter(); f = len(res) == 1
                    for a in res:
                        for q, z in a.items(): o[q + f] += z
                    return o
                if len(v) > 6 and first != 'fair': continue
                o = walk(v, first if first != 'fair' else '1', Fr(1), 7)
                if not o: continue
                p = Fr(1, 2) if first == 'fair' else Fr(2, 3)
                for F in range(0, 8):
                    assert sum(z for q, z in o.items() if q >= F) <= p**F
    print('G. Proposition 7(a) on strings of 7 letters, words of length <= 8 (fair) and <= 6 (length laws): no violation')

if __name__ == '__main__':
    partA(); partB(); partC(); partD(); partE(); partF(); partG()
    t = lambda k: (4*(2/3)**k - (1/3)**k)/3
    print('H. theta_k for k = 0..12:', ' '.join('%.4f' % t(k) for k in range(13)))
