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
def expand(y, c):
    """row below y with first letter c; for each site its parent and its offset in the run"""
    par = [(p, o) for p, a in enumerate(y) for o in range(int(a))]
    return I(y, c), par

def first(y):
    """number of sites below the first i letters of y, for all i"""
    r = [0]
    for a in y: r.append(r[-1] + int(a))
    return r

def partF():
    # Lemma 1(b): the digits D_(m-1),...,D_(m-M) against (letter, M-1 letters, place)
    for M in range(1, 9):
        seen = set(); n = 0
        for a in '12':
            for s in product('12', repeat=M - 1):
                y, paths = a, [()]
                for c in s + ('1',):               # the last letter does not change lengths or digits
                    x, par = expand(y, c)
                    paths = [paths[p] + ((y[p], o),) for p, o in par]; y = x
                n += len(paths); seen.update(paths)
        assert n == len(seen) == 3**M
    print('F. digits and (type, place): a bijection with 3^M elements for M = 1..8')
    # Step 2: agreement of two copies laid over each other at sites of equal K-type
    K = 5; cols, g, _ = tables(K); steps = ends = 0; least = 99
    for y, _ in tiles(7)[::4]:
        for s in cols:
            t = s; ty = []
            for a in y: ty.append((a, t)); t = g[a, t]
            pos = defaultdict(list)
            for i, a in enumerate(ty): pos[a].append(i)
            for q in pos.values():
                for i, j in zip(q, q[1:]):
                    x, c0 = y, s; p, r = i, j; strip = None
                    for d in range(K + 1):
                        l = 0
                        while p - l > 0 and x[p-l-1] == x[r-l-1]: l += 1
                        m = 0
                        while r + m < len(x) and x[p+m] == x[r+m]: m += 1
                        L = p - l > 0; R = r + m < len(x)          # is the end a true disagreement?
                        assert m > 0
                        if d:
                            if want[0] is not None: assert l == want[0]; ends += 1
                            if want[1] is not None: assert m == want[1]; ends += 1
                            steps += 1
                        if strip is None and R and p + m + 4 <= len(x): strip = p + m + 4
                        if strip is not None: least = min(least, strip - (p + m)); assert strip - (p + m) >= 4
                        if d == K: break
                        f = first(x)
                        want = (f[p] - f[p-l] + 1 if L else None, f[p+m] - f[p] + 1 if R else None)
                        if strip is not None: strip = f[strip]
                        p, r = f[p], f[r]; x = I(x, s[d])
    print('   one extra letter at each end of the agreement:', steps, 'steps,', ends, 'ends; least distance to the end of the strip:', least)
    # Step 1: a copy of N_h letters carries the first site of cell 5 to the first site of an h-cell of the same h-type
    top = '2'
    for i in range(23): top = I(top, '12'[i*i % 7 % 2])
    out = []
    for h, s in ((1, '1'), (2, '21'), (3, '121')):
        x = top; cut = list(range(len(top) + 1)); T = list(top)
        for c in s:
            f = first(x); x = I(x, c); cut = [f[z] for z in cut]
            T = [T[i] + x[cut[i]] for i in range(len(T))]
        at = {z: i for i, z in enumerate(cut[:-1])}
        byn = defaultdict(list)
        for i in range(len(top) - 12):
            for start in range(cut[i], cut[i+1]): byn[cut[i+1] - cut[i] + cut[i+10] - start].append((start, i))
        tot = 0
        for n in byn:
            pos = defaultdict(list)
            for z in range(len(x) - n + 1): pos[hash(x[z:z+n])].append(z)
            for start, i in byn[n]:
                for z in pos[hash(x[start:start+n])]:
                    if z != start and x[z:z+n] == x[start:start+n]:
                        v = cut[i+5] + z - start; tot += 1
                        assert v in at and T[at[v]] == T[i+5]
        assert tot > 0
        out.append((len(x), tot))
    print('   (row length, copies of words of length N_h) for h = 1, 2, 3:', out, '; fifth cell carried to a cell of the same type: all')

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
