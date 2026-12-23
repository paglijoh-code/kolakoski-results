"""Checks for NOTE.md, exact arithmetic. Python 3, standard library, one core. A row is a tuple or list of letters."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product

def expand(w, c, A):
    """word with run lengths w, first letter c, alternating letters of the alphabet A"""
    o = []
    for a in w:
        o += [c]*a; c = A[0] + A[1] - c
    return o

# ------------------------------------------------------------------ phi from the definition
def phi_literal(n, H, qs, A):
    """build every tile as a word, cut it into n-cells, count the runs between the starts of the cells"""
    res = [Fr(0) for _ in qs]; mass = 0
    for top in product(A, repeat=H + 1):
        w = [top[0]]
        for c in top[1:H-n+1]: w = expand(w, c, A)
        rows = [w]; ends = [list(range(1, len(w) + 1))]        # right ends of the n-cells in each lower row
        for c in top[H-n+1:]:
            v = rows[-1]; s = [0]
            for a in v: s.append(s[-1] + a)
            ends.append([s[e] for e in ends[-1]]); rows.append(expand(v, c, A))
        x = rows[-1]; starts = [[0] + e[:-1] for e in ends]
        types = [tuple(rows[k][starts[k][i]] for k in range(n + 1)) for i in range(len(w))]
        runs = [0]                                             # runs[k]: runs of x that start before site k
        for k in range(len(x)): runs.append(runs[-1] + (k == 0 or x[k] != x[k-1]))
        by = defaultdict(list)
        for i, t in enumerate(types): by[t].append((runs[starts[n][i]], ends[n][i] - starts[n][i]))
        mass += len(x)
        for t, cp in by.items():
            assert len({l for _, l in cp}) == 1 and all((a - cp[0][0]) % 2 == 0 for a, _ in cp)   # N is even
            for k, q in enumerate(qs):
                bad = sum((a - b) % 2**q != 0 for a, _ in cp for b, _ in cp)
                res[k] += Fr(cp[0][1]*bad, len(cp))
    tot = 2*(A[0] + A[1])**H
    assert mass == tot
    return [z/tot for z in res]

# ------------------------------------------------------------------ phi by carrying the first letters along the upper word
def phi(n, r, qs, A):
    Q = 2**max(qs); cols = list(product(A, repeat=n - 1)); nx = {}; L = {}
    for a in A:
        for i, s in enumerate(cols):
            w, t = [a], []
            for c in s:
                t.append(c if len(w) % 2 == 0 else A[0] + A[1] - c); w = expand(w, c, A)
            L[a, i] = sum(w); j = cols.index(tuple(t))         # length of the n-cell; len(w) = number of its runs
            for e in range(Q): nx[a, i*Q + e] = j*Q + (e + len(w)) % Q
    acc = [defaultdict(int) for _ in qs]; mass = 0
    for top in product(A, repeat=r + 1):
        w = [top[0]]
        for c in top[1:]: w = expand(w, c, A)
        for i0 in range(len(cols)):
            st = i0*Q; cn = Counter()
            for a in w:
                cn[a, st] += 1; st = nx[a, st]
            cl = defaultdict(list)
            for (a, st), m in cn.items(): cl[a, st//Q, st % 2].append((st % Q, m))
            for (a, i, _), z in cl.items():
                K = sum(m for _, m in z); mass += K*L[a, i]
                for k, q in enumerate(qs):
                    d = Counter()
                    for e, m in z: d[e % 2**q] += m
                    acc[k][K] += L[a, i]*(K*K - sum(m*m for m in d.values()))
    tot = (A[0] + A[1])**(n + r)                               # the last first letter does not matter: factor 2 left out
    assert mass == tot
    return [sum(Fr(v, K) for K, v in z.items())/tot for z in acc]

def partA():
    for A, top in (((1, 2), 8), ((1, 3), 6)):
        k = 0
        for H in range(1, top + 1):
            for n in range(1, H + 1):
                assert phi_literal(n, H, (2, 3, 4), A) == phi(n, H - n, (2, 3, 4), A); k += 1
        print('A. alphabet', A, ': both programs agree for all 1 <= n <= H <= %d and q = 2, 3, 4 (%d pairs)' % (top, k))

def table(name, A, ns, Hs, qs):
    """rows n, columns H; also checks that phi falls in n and grows in H"""
    print(name, 'alphabet', A)
    T = {(n, H): phi(n, H - n, qs, A) for n in ns for H in Hs if H >= n}
    for (n, H), v in T.items():
        for k, q in enumerate(qs):
            assert v[k] <= 1 - Fr(2, 2**q)
            if (n + 1, H) in T: assert T[n+1, H][k] <= v[k]
            if (n, H + 1) in T: assert v[k] <= T[n, H+1][k]
    for k, q in enumerate(qs):
        print('   q = %d   H =' % q, '    '.join('%2d' % H for H in Hs))
        for n in ns: print('     n = %d:  ' % n, ' '.join('%.3f' % float(T[n, H][k]) if H >= n else '  -  ' for H in Hs))

def partD():
    """alphabet {1,3}: the upper word of the proof, the four sums, and the lower bound"""
    A = (1, 3); w = [3]
    for c in (3, 3, 1): w = expand(w, c, A)
    s = ''.join(map(str, w)); assert '111' in s and '333' in s and '313' in s and len(w) == 21
    for m in range(0, 9):
        l = {}
        for c in A:
            for t in product(A, repeat=m):
                v = [c]
                for d in t: v = expand(v, d, A)
                l[c, t] = len(v); assert len(v) % 2
        assert m == 0 or sum(l[1, t] for t in product(A, repeat=m)) == 2*4**(m - 1)
        for t in product(A, repeat=m):
            u = tuple(4 - c for c in t)
            S = [l[1, t] + l[1, u], l[3, t] + l[3, u], l[3, t] + l[1, u], l[1, t] + l[3, u]]
            assert sum(z % 4 == 2 for z in S) in (2, 4) and all(z % 2 == 0 for z in S)
    lo = Fr(1, 4**4)
    for n in range(1, 7): assert phi(n, 3, (2,), A)[0] >= lo
    print('D. {1,3}: upper word', s, '; two or four of the sums are 2 mod 4 for m <= 8; phi(n,n+3) >=', lo, 'for n <= 6')

def partE():
    """the contraction of Lemma 9: site law with n + 2 first letters, condition on the upper word, the cell and s_1..s_(n-2)"""
    A = (1, 2); least = None; groups = 0
    for n in (2, 3, 4):
        N = n + 2; cols = list(product(A, repeat=N)); g = {}
        for a in A:
            for s in cols:
                w, t, l = [a], [], [1]
                for c in s: t.append(c if len(w) % 2 == 0 else 3 - c); w = expand(w, c, A); l.append(len(w))
                g[a, s] = (tuple(t), l[n-1], l[N])             # new letters, runs of the n-cell, sites of the (n+2)-cell
        for r in range(1, 6):
            share = Fr(0); mass = 0; low = defaultdict(int); base = {}; wt = defaultdict(int)
            for top in product(A, repeat=r + 1):
                w = [top[0]]
                for c in top[1:]: w = expand(w, c, A)
                for s in cols:
                    st, e, cells = s, 0, []
                    for a in w:
                        t, l, L = g[a, st]; cells.append((a, st, e, L)); st = t; e += l
                    c2 = Counter((a, x) for a, x, _, _ in cells); c1 = Counter((a, x[:n]) for a, x, _, _ in cells)
                    cp = Counter((a, x[:n], e % 4) for a, x, e, _ in cells)
                    for i, (a, x, e, L) in enumerate(cells):
                        K = c1[a, x[:n]]; V = K - cp[a, x[:n], e % 4]; key = (top, i, x[:n-2])
                        assert base.setdefault(key, (K, V)) == (K, V)      # K_n and V_n are functions of the condition
                        low[key] += L*c2[a, x]; wt[key] += L; share += Fr(L*V, K); mass += L
            assert mass == 2*3**(N + r) and share/mass == phi(n, r, (2,), A)[0]      # the share is phi(n, n+r)
            for key, (K, V) in base.items():
                drop = K - Fr(low[key], wt[key]); groups += 1
                assert drop >= Fr(V, 3)
                if V: least = drop/V if least is None else min(least, drop/V)
    print('E. contraction, n = 2, 3, 4 and r <= 5: %d conditions, least (K_n - mean K_(n+2))/V_n = %s, at least 1/3' % (groups, least))

def partF():
    """the numbers in Theorem 10, exact"""
    e0, q, c = Fr(14766, 10000), Fr(3, 2), Fr(202, 81)
    assert 3 - e0 == Fr(15234, 10000) and (3 - e0)/e0 < Fr(1032, 1000)
    w = (1/q)*(1/e0)*(1/e0 - 1/q)                        # W <= w * tau
    assert w < Fr(48, 10000) and 1 - Fr(48, 60000) == Fr(9992, 10000)
    t = Fr(9992, 10000); b = (1 - t/2)/(c - t)           # crossing of tau = 1/2 - b with c*b + t*tau = 1
    assert 2 - c/t < 0 and 2*b + (1 - c*b)/t == Fr(1, 2) + b
    assert (Fr(1, 2) + b) < Fr(8348, 10000) and 1 - Fr(8348, 10000) == Fr(1652, 10000)
    assert 1 - Fr(11652, 10000)/4 == Fr(7087, 10000)
    assert 0 < 1 - t*2*Fr(81, 202) < Fr(1, 5)
    assert 1 - (3 - e0)/6 > Fr(746, 1000) and e0/3 >= Fr(4922, 10000) and e0/6 > Fr(246, 1000)
    print('F. by hand: b* = %.6f, beta_2 < %.7f' % (b, Fr(1, 4) + b/2))
    for name, k, top in (('computer-assisted, c = 1.49995/3', Fr(149995, 300000), Fr(41667, 100000)), ('c = 1/2', Fr(1, 2), Fr(5, 12))):
        v = Fr(1, 4) + 1/(4 + 4*k); assert v <= top
        print('   %s: beta_2 < %.7f' % (name, v))

if __name__ == '__main__':
    partA()
    table('B. phi(n,H),', (1, 2), range(1, 7), range(3, 15), (2, 3))
    print('   H = n + 12, q = 2 and 3:', '  '.join('n = %d: %.4f %.4f' % ((n,) + tuple(map(float, phi(n, 12, (2, 3), (1, 2))))) for n in (2, 3, 4, 5)))
    table('C. phi(n,H),', (1, 3), range(1, 5), range(2, 11), (2, 3))
    partD()
    partE()
    partF()
