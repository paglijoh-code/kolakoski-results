#!/usr/bin/env python3
"""Exact checks of Lemma 2 and Theorems A and B.  Builds the two letter maps on binary words, computes a
level-by-level basis of the group they generate on depth 9 (closure under conjugation by the generators, squares and
commutators), and compares the level-(2m+2) pattern space with the cut space of the diamond graph D_m, m = 0,1,2,3.
Then compares the flip-count polynomial, from a list of all elements (m = 0,1,2), with the decimation recursion, and
the recursion with formula (3)."""
from math import cosh, exp, log
from collections import Counter
N = 9                                   # depth; levels 0..N-1
def maps(n):
    """x(0w)=1x(w), x(1w)=0y(w); y(0w)=1x(x(w)), y(1w)=0y(y(w)); first letter = top bit"""
    x, y = [0], [0]
    for d in range(n):
        h = 1 << d
        x, y = [h + x[w] for w in range(h)] + [y[w] for w in range(h)], \
               [h + x[x[w]] for w in range(h)] + [y[y[w]] for w in range(h)]
    return tuple(x), tuple(y)
def mul(u, v): return tuple(u[i] for i in v)          # u after v
def inv(u):
    r = [0]*len(u)
    for i, j in enumerate(u): r[j] = i
    return tuple(r)
def portrait(g, t):
    """bit v = 1 iff the element (fixing depth t) swaps the two children of the depth-t vertex v"""
    s = N - t - 1; b = 0
    for v in range(1 << t):
        if (g[v << (s+1)] >> s) & 1: b |= 1 << v
    return b
X, Y = maps(N)
ID = tuple(range(1 << N))
basis = [dict() for _ in range(N)]       # level -> {pivot: (portrait, element)}
def sift(g):
    """returns None, or (level, portrait) after adding the residue to the basis"""
    for t in range(N):
        p = portrait(g, t)
        while p:
            k = p.bit_length()-1
            if k not in basis[t]:
                basis[t][k] = (p, g); return t, g
            q, h = basis[t][k]
            g = mul(inv(h), g); p = portrait(g, t)
    assert g == ID
    return None
queue = [X, Y]; gens = [X, Y]; igens = [inv(X), inv(Y)]; done = []
while queue:
    r = sift(queue.pop())
    if r is None: continue
    g = r[1]; gi = inv(g)
    queue.append(mul(g, g))
    for s, si in zip(gens, igens): queue.append(mul(si, mul(g, s)))
    for h, hi in done: queue.append(mul(mul(gi, hi), mul(g, h)))
    done.append((g, gi))
dims = [len(b) for b in basis]
print("dim V_t, t=0..%d:" % (N-1), dims)
assert dims == [1] + [-(-2**(t-1)//3) for t in range(1, N)]

def diamond(m):
    """edges of D_m, indexed by the quartet address w1 w2 ... w_2m: w1 = branch, w2 = place on the branch,
    the remaining letters the address inside that copy of D_{m-1}"""
    if m == 0: return 2, [(0, 1)]
    k, E = diamond(m-1); nv = 2; out = []
    for branch in range(2):
        mid = nv; nv += 1
        for a, b in ((0, mid), (mid, 1)):
            f = {0: a, 1: b}
            for v in range(2, k): f[v] = nv; nv += 1
            out += [(f[p], f[q]) for p, q in E]
    return nv, out
def reduce_(rows):
    piv = {}
    for p in rows:
        while p:
            k = p.bit_length()-1
            if k in piv: p ^= piv[k]
            else: piv[k] = p; break
    return piv
def member(piv, p):
    while p:
        k = p.bit_length()-1
        if k not in piv: return False
        p ^= piv[k]
    return True
def pmul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): c[i+j] += x*y
    return c
def padd(a, b):
    n = max(len(a), len(b)); a = a+[0]*(n-len(a)); b = b+[0]*(n-len(b))
    return [x+y for x, y in zip(a, b)]
A, C = [1], [0, 1]                        # flip polynomials with bit 0 and bit 1, D_0
for m in range(4):
    t = 2*m+2
    comp = []
    for p, _ in basis[t].values():
        q = 0
        for e in range(4**m):
            nib = (p >> (4*e)) & 15; assert nib in (0, 15)
            q |= (nib & 1) << e
        comp.append(q)
    nv, E = diamond(m)
    cuts = []
    for v in range(nv):
        cuts.append(sum(1 << e for e, (a, b) in enumerate(E) if (a == v) != (b == v)))
    P, Q = reduce_(comp), reduce_(cuts)
    same = len(P) == len(Q) and all(member(P, c) for c in cuts) and all(member(Q, c) for c in comp)
    print(f"m={m}: |E|={len(E)} |V|={nv} dim flip space={len(P)} dim cut space={len(Q)} equal={same}")
    assert same and len(Q) == nv-1 == (2*4**m+1)//3
    # control, wrong addresses: exchange branch and place in the innermost copy (the last two address letters).
    # For m = 1 this leaves the cut space unchanged; for m = 2, 3 it must fail.
    if m >= 2:
        def swap(q):
            r = 0
            for e in range(4**m):
                if q >> e & 1: r |= 1 << ((e & ~3) | (e & 1) << 1 | (e >> 1) & 1)
            return r
        bad = all(member(P, swap(c)) for c in cuts); assert not bad
        print("     control, wrong addresses: equal =", bad)
    poly = padd(A, C)
    if m <= 2:
        rows = list(P.values()); cnt = Counter(); cur = 0; cnt[0] = 1
        for i in range(1, 1 << len(rows)):
            cur ^= rows[(i & -i).bit_length()-1]; cnt[bin(cur).count("1")] += 1
        assert [cnt[i] for i in range(len(poly))] == poly
        print("     flips -> elements:", {k: v for k, v in enumerate(poly) if v})
    assert sum(poly) == 2**len(P)
    # formula (3) and the terminal-bit law of Theorem B
    for u in (-1.7, -0.4, 0.3, 1.2, 2.5):
        tot = sum(c*exp(u*i) for i, c in enumerate(poly)); s, uk = 4**m*u/2, u
        for k in range(1, m+1): uk = 2*log(cosh(uk)); s += 4**(m-k)*uk/2
        assert abs(log(tot/sum(poly)) - s - log(cosh(uk/2))) < 1e-9
        if m: assert abs(sum(c*exp(u*i) for i, c in enumerate(C))/tot - 1/(1+exp(uk))) < 1e-9
    A2, C2 = pmul(A, A), pmul(C, C); s = padd(A2, C2); d = [2*z for z in pmul(A, C)]
    A, C = pmul(s, s), pmul(d, d)
print("ALL CHECKS PASSED")
