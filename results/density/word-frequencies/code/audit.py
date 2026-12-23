"""audit.py DIR LEVELS... : a second route from the certificate lists to the tables, written from the statements of NOTE.md; it imports no other file.
Reads cert_dX.txt, table_dX.txt, classes_dX.txt, parity_dX.txt in DIR for each X in LEVELS.
1. Classes (Lemma 5): in literally expanded towers over random words, the occurrences of every smooth word of length <= 38 are exactly one class of
   host letters, shifted by one constant.
2. Phases (Theorem 3(b)): flipping an initial phase of level 1, 2, 3 relabels the signed class sums; for levels >= 4 it does not.
3. Hand bounds (Theorem 2): the closed forms, maximised over a grid of the region allowed by the inputs.
4. Identity (7): places in K against counts one row down, literally in a prefix of K, for every word of length <= 25.
Then for each list
5. Coverage: every smooth word of length <= 38 and depth >= 3 is linked to a word of the list by equality of classes up to c_1, c_2, c_3 and reversal
   (one row), and for depth 3, 4 by equality of classes, complement and reversal, with both signs (several rows).
6. Tables, recomputed level by level from the list; must agree with the tables by length (table), by class (classes) and for Corollary 2 (parity).
At the end the shares counted in a prefix of K must lie below the bounds of Corollary 2 from the last list."""
import random
import re
import sys
from fractions import Fraction as F
from itertools import groupby

DIR, LEVELS = sys.argv[1], sys.argv[2:]
rnd = random.Random(20261223)
other = {'1': '2', '2': '1'}
flip = lambda w: ''.join(other[x] for x in w)


def deriv(w):
    r = [len(list(g)) for _, g in groupby(w)]
    if max(r) > 2:
        return None
    if r[0] == 1:
        r.pop(0)
    if r and r[-1] == 1:
        r.pop()
    return ''.join(map(str, r))


level = {'': 0, '1': 0, '2': 0}             # depth of every smooth word met so far
def known(w):
    if w not in level:
        v = deriv(w)
        level[w] = None if v is None or known(v) is None else 1+known(v)
    return level[w]


words, layer = [], ['']
for n in range(38):
    layer = [w+x for w in layer for x in '12' if known(w+x) is not None]
    words += layer
bylevel = [[w for w in words if level[w] == k] for k in range(7)]
print(len(words), 'smooth words of length <= 38; by depth', [len(x) for x in bylevel])


def tower(X, first):
    """literal expansion of X; first[j] = initial letter of the j-th expansion.  Bottom row, start of the image of every letter of X, and its phases."""
    row, start, ph = X, list(range(len(X))), [()]*len(X)
    for c in first:
        out, begin, n = [], [], 0
        for i, y in enumerate(row):
            begin.append(n)
            out.append((c if i % 2 == 0 else other[c])*int(y))
            n += int(y)
        ph = [p+(c if s % 2 == 0 else other[c],) for p, s in zip(ph, start)]
        start = [begin[s] for s in start]
        row = ''.join(out)
    return row, start, ph                   # phases listed from the top level down


cls = {}
for k in range(1, 7):
    for trial in range(2):
        X = ''.join(rnd.choice('12') for _ in range(2500))
        T, start, ph = tower(X, [rnd.choice('12') for _ in range(k)])
        at = {s: q for q, s in enumerate(start)}
        lo, hi = start[40], start[-40]
        size = {}
        for q in range(len(X)):
            if lo <= start[q] < hi:
                for a in (X[q], ''):
                    size.setdefault((a, ph[q]), set()).add(start[q])
        for n in sorted({len(w) for w in bylevel[k]}):
            places = {}
            for p in range(lo-60, hi+60):
                places.setdefault(T[p:p+n], []).append(p)
            for w in (w for w in bylevel[k] if len(w) == n):
                P, hits, mid = places[w], [], None
                mid = P[len(P)//2]
                for o in range(n+1):
                    if mid+o in at:
                        q = at[mid+o]
                        for a in (X[q], ''):
                            if {p+o for p in P if lo <= p+o < hi} == size[(a, ph[q])]:
                                hits.append((a, ph[q]))
                assert len(hits) == 1, (w, hits)
                assert cls.setdefault(w, hits[0]) == hits[0], w
print('classes: every word of depth 1..6 is one class of host letters;', len(set(cls.values())), 'classes')
assert all(cls[flip(w)] == (cls[w][0], cls[w][1][:-1]+(other[cls[w][1][-1]],)) for w in cls)


def sums(X, first):
    T, start, ph = tower(X, first)
    Z = {}
    for x, p in zip(X, ph):
        Z[(x, p[:-1])] = Z.get((x, p[:-1]), 0)+(1 if p[-1] == '1' else -1)
    return Z


for k in (3, 4, 5):
    verdict = []
    for lev in range(1, k+1):
        good = True
        for trial in range(4):
            X = ''.join(rnd.choice('12') for _ in range(20000))
            f = [rnd.choice('12') for _ in range(k)]
            g = f[:]
            g[k-lev] = other[g[k-lev]]
            A, B = sums(X, f), sums(X, g)
            if lev <= 3:                    # the relabelling stated in Theorem 3(b)
                for (x, c), z in A.items():
                    d = list(c)
                    s = -1 if lev == 1 else 1
                    if lev >= 2:
                        d[k-lev] = other[d[k-lev]]
                    if lev == 3 and c[-1] != f[k-2]:
                        s = -1
                    good &= B.get((x, tuple(d)), 0) == s*z
            else:
                good &= all(any(abs(abs(z)-abs(y)) <= 3 for y in A.values()) for z in B.values())
        verdict.append(good)
    assert verdict == [True]*3+[False]*(k-3), verdict
print('phases: levels 1, 2, 3 relabel the signed class sums exactly; levels 4, 5 do not')

# hand bounds, from the closed forms (6) and the allowed region
b = F(1, 20000)
assert sum((2/(3-4*b))**i for i in range(15)) < 3                       # proof of Lemma 2
assert ((1+b)/(1-b)-b)/(1-b) <= 1+3*b and ((1+b)/(1-b))**2 < F(10003, 10000)   # section 4, section 5
def share(a, x):
    return {'': F(1), '1': (1-x)/2, '2': (1+x)/2}[a]
stated = {}
for st, x in (('K', b), ('all', 3*b)):
    grid = [x*i/4 for i in range(-4, 5)]
    for w in bylevel[0]+bylevel[1]+bylevel[2]:
        c = [w]
        while level[c[-1]] or len(c) == 1 and len(w) > 1:
            c.append(deriv(c[-1]))
        k, a = level[w], c[-1]
        key = (st, k, a if k else '')
        if key in stated:
            continue
        m = share(a, F(0))/3**k
        worst = F(0)
        if k == 0:
            worst = x/2
        for dV in grid if k else ():
            capT = x if st == 'K' else 3*b-(1-b)*2/(3+dV)*abs(dV)
            capt = 3*b*(1+3*b)-(1-b)*2/(3+dV)*abs(dV)
            for dU in grid if k == 2 else (0,):
                for s1 in (-1, 1):
                    if k == 1:
                        mid, spread = 2/(3+dV)*share(a, dV)/2, capT/2 if a else 0     # #12 - #21 = O(1)
                    else:
                        mid = 2/(3+dV)*(2/(3+dU)*share(a, F(dU))+(s1*dV if a else 0))/4
                        spread = {'1': capT, '2': capt, '': capT+capt}[a]/2
                    worst = max(worst, mid+spread-m, m-mid+spread)
        stated[key] = worst
hand = {}
for (st, k, a), v in stated.items():
    hand.setdefault(f'depth {k}, last derivative {a or ("empty" if k else "letter")}', {})[st] = v
for name, v in hand.items():
    print(f"hand: {name}: K {float(v['K'])*1e6:.3f} ppm, every long smooth word {float(v['all'])*1e6:.3f} ppm")

# Corollary 2
N, K, i = 10**6, bytearray(b'122'), 2
while len(K) < 5*N//2:
    K += (b'2' if K[-1] == 49 else b'1')*(K[i]-48)
    i += 1
K = K.decode()
P = [0]
for x in K[:N]:
    P.append(P[-1]+int(x))                  # P[i] = sum of the first i letters
PP = [P[x] if x <= N else None for x in P]


def places(S, u, end):
    """starts (from 0) of the occurrences of u inside S[:end]"""
    i = S.find(u, 0, end)
    while i >= 0:
        yield i
        i = S.find(u, i+1, end)


M, worst, tested = 20000, 0, 0
for w in words:
    if len(w) <= 25:
        assert level[w] <= 5
        u = ''.join(('1' if i % 2 == 0 else '2')*int(x) for i, x in enumerate(w))
        u = ('2' if w[0] == '1' else '')+u+(other[u[-1]] if w[-1] == '1' else '')
        assert deriv(u) == w and (len(w) == 1 or len(u) > 38 or level[u] == level[w]+1)
        left = sum(1 if i % 2 == 0 else -1 for i in places(K, w, M))       # place i+1 odd minus even
        right = sum(1 for _ in places(K, u, P[M]))-sum(1 for _ in places(K, flip(u), P[M]))
        worst, tested = max(worst, abs(left-right)), tested+1
assert worst <= 2
print('parity: identity between odd and even places and the next row, K(0,20000], for', tested, 'words of length <= 25: largest error', worst)


for X in LEVELS:
    LIST, TABLE, CLASSES, PARITY = (f'{DIR}/{x}_d{X}.txt' for x in ('cert', 'table', 'classes', 'parity'))
    print('== list with', X, 'levels')
    # coverage
    one, several = [], {}
    for line in open(LIST):
        if line[0] != '#':
            w, r, s, d, ppm = line.split()[:5]
            if r == '1':
                one.append((w, F(int(ppm), 10**6)))
            else:
                several.setdefault(w, {})[s] = F(int(ppm), 10**6)
    parent = {}
    def root(x):
        while parent.setdefault(x, x) != x:
            x = parent[x]
        return x
    for w in cls:
        a, c = cls[w]
        parent[root(('1', w))] = root(('1', a, c[:-3] if len(c) >= 3 else c, len(c)))     # one row: forget c_1, c_2, c_3
        parent[root(('1', w))] = root(('1', w[::-1]))
        parent[root(('r', w))] = root(('r', cls[w]))                                      # several rows: complement and reversal only
        parent[root(('r', w))] = root(('r', w[::-1]))
        parent[root(('r', w))] = root(('r', flip(w)))
    P1, PK = {}, {}
    for w, p in one:
        q = root(('1', w))
        P1[q] = min(P1.get(q, 1), p*F(10003, 10000))
    for w, s in several.items():
        if len(s) == 2:
            q = root(('r', w))
            PK[q] = min(PK.get(q, 1), max(s.values()))
    deep = [w for w in words if level[w] >= 3]
    miss1 = [w for w in deep if root(('1', w)) not in P1]
    missK = [w for w in deep if level[w] <= 4 and root(('r', w)) not in PK]
    print('coverage: one row,', len(deep), 'words of depth 3 to 6,', len({root(('1', w)) for w in deep}), 'orbits,', len(one), 'certificates,', len(miss1), 'words missing')
    print('coverage: several rows,', sum(level[w] <= 4 for w in deep), 'words of depth 3, 4,', len({root(('r', w)) for w in deep if level[w] <= 4}), 'classes,',
          sum(map(len, several.values())), 'certificates,', len(missK), 'words missing')
    assert not miss1

    # the table, level by level
    val = {}
    for w in sorted(words, key=lambda w: level[w]):
        k = level[w]
        for st, x in (('K', b), ('all', 3*b)):
            if k <= 2:
                v = w
                for _ in range(max(k, 0)):
                    v = deriv(v)
                m = share(v if k else '1', F(0))/3**k
                e = stated[(st, k, v if k else '')]
                val[w, st] = (m, m-e, m+e)
            else:
                m, lo, hi = val[deriv(w), st]
                p = P1[root(('1', w))]
                if st == 'K':
                    p = min(p, PK.get(root(('r', w)), 1))
                val[w, st] = (m/3, lo/(3+x)-p/2, hi/(3-x)+p/2)
    n = 0
    for line in open(TABLE):
        f = re.findall(r'[\d.]+', line)
        if len(f) != 7:
            continue
        n += 1
        W = [w for w in words if len(w) == int(f[0])]
        assert (len(W), max(level[w] for w in W)) == (int(f[1]), int(f[2])), line
        for st, i in (('K', 3), ('all', 5)):
            d = [(max(val[w, st][0]-val[w, st][1], val[w, st][2]-val[w, st][0]), val[w, st][0]) for w in W]
            for true, shown, unit in ((max(x for x, m in d)*10**6, F(f[i]), F(1, 10)), (max(x/m for x, m in d)*100, F(f[i+1]), F(1, 100))):
                assert shown-unit < true <= shown, (line, st, float(true))
    assert n == 38
    print('table: all 38 lines recomputed and equal (rounded up)')
    seen = set()
    for line in open(CLASSES):
        if line.count('|') != 3 or not line[0].isdigit():
            continue
        left, inK, every, _ = line.split('|')
        k, m, w = left.split()
        seen.add(cls.get(w, w))
        assert level[w] == int(k) and val[w, 'K'][0] == F(m)
        for st, t in (('K', inK), ('all', every)):
            lo, hi = map(F, t.split())
            u = F(1, 10**7)
            assert lo <= val[w, st][1] < lo+u and hi-u < val[w, st][2] <= hi, (line, st)
    assert seen == set(cls.values()) | {'1', '2'}
    print('classes: both intervals of', len(seen), 'classes recomputed and equal (rounded outwards)')
    least = {st: min(val[w, st][1]/val[w, st][0] for w in words) for st in ('K', 'all')}
    assert min(least.values()) > 0
    print(f"least lower bound / value: K {float(least['K']):.4f}, every long smooth word {float(least['all']):.4f}")

    def mirror(st, a, c):                       # c from the top level down
        x, t = {'K': b, 'all': 3*b}[st], 3*b*(1+3*b)
        if len(c) == 1:
            return x if a else 0
        if len(c) == 2:
            return {'': x+t, '1': x, '2': t}[a]
        q = P1[root(('1', a, c[:-3], len(c)))]
        return min(q, PK.get(root(('r', (a, c))), 1)) if st == 'K' else q


    def bound(n, j, st):
        """2^-j + bound: with j-1 digits known to a share at most B, the j-th digit gives at most (B + sum of the signed sums)/2"""
        x, B = {'K': b, 'all': 3*b}[st], F(1)
        for i in range(1, j+1):
            total = F(0)
            for w in words:
                if len(w) == n:
                    a, c = cls.get(w, (w, ()))
                    D = [()]
                    for _ in range(i):
                        D = [y+z for y in D for z in (('1',), ('2',))]
                    total += max(mirror(st, a, c+y) for y in D)
            B = (B+((3+x)/2)**i*total)/2
        return B


    n = 0
    for line in open(PARITY):
        f = re.findall(r'[\d.]+', line)
        if len(f) == 4 and line[0].isdigit():
            n += 1
            j, m = int(f[0]), int(f[1])
            for st, shown in (('K', F(f[2])), ('all', F(f[3]))):
                true = bound(m, j, st)-F(1, 2**j)
                assert shown-F(1, 10**4) < true <= shown, (line, st, float(true))
    print('parity:', n, 'lines recomputed and equal (rounded up)')
    top = {st: max((3+x)/2*mirror(st, a, c+('1',)) for w in words if level[w] <= 5 for a, c in [cls.get(w, (w, ()))]) for st, x in (('K', b), ('all', 3*b))}
    print(f"parity: largest bound for |#odd - #even| per letter, depth <= 5: K {float(top['K']):.6f}, every long smooth word {float(top['all']):.6f}")

for j, m in ((1, 4), (1, 6), (1, 8), (1, 10), (1, 12), (1, 16), (1, 25), (2, 16), (3, 10)):
    top = N//2 if j == 3 else N
    count = {}
    for i in range(top):
        key = (K[i:i+m], i & 1) if j == 1 else (K[i:i+m], i & 1, P[i] & 1) if j == 2 else (K[i:i+m], i & 1, P[i] & 1, PP[i] & 1)
        count[key] = count.get(key, 0)+1
    best = {}
    for key, v in count.items():
        best[key[0]] = max(best.get(key[0], 0), v)
    share, limit = sum(best.values())/top, float(bound(m, j, 'K'))
    assert share < limit
    print(f'parity: {j} digit(s), windows of {m} letters, first {top} places of K: best share {share:.6f}, bound {limit:.4f}')
