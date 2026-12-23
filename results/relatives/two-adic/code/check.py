#!/usr/bin/env python3
"""Checks for NOTE.md. Python 3, standard library, exact integer arithmetic. No proof uses them.
A column of n digits is a tuple of digits 0 (letter 1) and 1 (letter b); y[0] is the first digit."""
from itertools import product
from collections import deque

# ---------- tools ----------
def tables(b, n):
    """Permutation tables of g_1, g_b on the columns of length 0..n. Index = digits as a binary number, y0 on top."""
    T = [([0], [0])]
    def power(p, e):
        r, q = list(range(len(p))), p
        while e:
            if e & 1: r = [q[x] for x in r]
            q = [q[x] for x in q]; e >>= 1
        return r
    for l in range(1, n + 1):
        h, (p1, pb) = 1 << (l - 1), T[-1]
        T.append(tuple([h + x for x in power(p1, c)] + power(pb, c) for c in (1, b)))
    return T, power
def dig(x, k, n): return x >> (n - 1 - k) & 1
def first_change(x, y, n): return n if x == y else n - (x ^ y).bit_length()
def orbits(gens, N):
    f = list(range(N))
    def find(x):
        while f[x] != x: f[x] = f[f[x]]; x = f[x]
        return x
    for g in gens:
        for x in range(N):
            a, c = find(x), find(g[x])
            if a != c: f[a] = c
    return [find(x) for x in range(N)]
def expand(i, W, b):
    out, l = [], i
    for d in W: out += [l] * (b if d else 1); l ^= 1
    return out
def rows(w, y, b):
    R = [list(w)]
    for i in y: R.append(expand(i, R[-1], b))
    return R

# ---------- 1. the example ----------
K = [1, 2, 2]
i = 2
while len(K) < 200: K += [3 - K[-1]] * K[i]; i += 1
def col(m, n):
    y = []
    for _ in range(n): m = sum(K[:m]); y.append(K[m])
    return y
print('example: columns after 3 and 5 letters of K:', col(3, 4), col(5, 4))

# ---------- 2. Lemma 1 on real expansions ----------
cnt = 0
for b, n, L in ((2, 6, 5), (4, 4, 4), (6, 4, 3), (8, 3, 3)):
    T, _ = tables(b, n)
    for y in range(1 << n):
        d = [dig(y, k, n) for k in range(n)]
        for l in range(1, L + 1):
            for w in product((0, 1), repeat=l):
                z = y
                for c in w: z = T[n][c][z]
                R = rows(w, d[:-1], b)
                assert all((dig(z, k, n) != d[k]) == len(R[k]) % 2 for k in range(n)); cnt += 1
print('Lemma 1:', cnt, 'pairs (word, column) agree with real expansions')

# ---------- 3. Theorem 1(a), (b): crossing full runs, all residues mod 256, 8 digits ----------
n, N = 8, 256
for r in range(2, 256, 2):
    if r % 8 == 0: continue
    T, power = tables(r, n)
    A, B = power(T[n][0], r), power(T[n][1], r)
    for y in range(N):
        same = dig(y, 0, n) == dig(y, 1, n)
        if r % 4 == 2: assert first_change(y, A[y], n) == 2 and first_change(y, B[y], n) == 3
        else: assert first_change(y, A[y], n) == (4 if same else 6)
print('full runs: first changed digit as stated for all 96 even residues mod 256 not divisible by 8')

# ---------- 4. vectors of section 5 ----------
def vec_words(w, y, b):
    W = rows(w, y, b)[-1]; return (W.count(0) % 2, W.count(1) % 2)
def vec_perm(g, v, k, n):
    """vector at the prefix v (k digits) read from the action on the next two digits (Lemma 2(D))"""
    x = v << (n - k); z = g[x]; assert z >> (n - k) == v
    a, c = dig(z, k, n), dig(z, k + 1, n); return (c, (a + c) % 2)
def check_vectors(get1, get2):
    for v in range(64):
        p, q, r, s, y4, y5 = (dig(v, k, 6) for k in range(6))
        e = (1, 0) if r == s else (0, 1)
        assert get1(v >> 2, 4) == (e if p == q else (0, 0))
        assert get2(v >> 2, 4) == ((1, 1) if q == r else (0, 0))
        if p != q: assert sum(get1(v, 6)) == 1
        if q != r: assert get2(v, 6) == (1, 1)
bits = lambda v, k: [dig(v, j, k) for j in range(k)]
check_vectors(lambda v, k: vec_words([0] * 4, bits(v, k), 4), lambda v, k: vec_words([1, 1], bits(v, k), 4))
for r in range(4, 256, 8):
    T, power = tables(r, 8)
    A, B2 = power(T[8][0], r), power(T[8][1], 2)
    check_vectors(lambda v, k: vec_perm(A, v, k, 8), lambda v, k: vec_perm(B2, v, k, 8))
print('section 5: vectors of 1^b and bb at depth 4 and 6 as stated (b = 4 by words, 32 residues mod 256 by the maps)')

# ---------- 5. orbits ----------
def label(y, b, n):
    d = [dig(y, k, n) for k in range(min(n, 6))]
    if b % 4 == 2: return d[1]
    if d[1] == d[2]: return tuple(d[1:4])
    return tuple(d[1:4]) + ((d[5],) if d[2] != d[3] else (d[4] ^ d[5],))
for b in (2, 6, 10, 4, 12, 20, 28):
    lo = 2 if b % 4 == 2 else 6
    T, power = tables(b, 12); c = []
    for n in range(1, 13):
        o = orbits((power(T[n][0], b), T[n][1]), 1 << n); c.append(len(set(o)))
        if n >= lo:
            pairs = {(label(y, b, n), o[y]) for y in range(1 << n)}
            assert len(pairs) == len({x for x, _ in pairs}) == c[-1] == (2 if b % 4 == 2 else 12)
        assert len(set(orbits(T[n], 1 << n))) == 1
    print('b =', b, 'number of orbits of H on levels 1 to 12:', c)

# ---------- 6. Lemma 3 and Theorem 1(c) ----------
def pre(a, t, n): return int(''.join(map(str, (a + t * n)[:n])), 2)
def C(x, n): return x ^ ((1 << n) - 1)
for b in (8, 16, 24, 40):
    T, power = tables(b, 13); c = []
    for n in range(1, 14):
        g1, gb = T[n]; alt = [0, 1]
        z, zz = pre([], alt, n), pre([1, 1], alt, n)
        P = [z, pre([1, 0, 1, 1], alt, n), pre([0, 1, 1, 1], alt, n), pre([1, 0], alt, n)]
        PP = [pre(h + a, alt, n) for h in ([0, 0], [1, 1]) for a in ([], [1, 0, 1, 1], [0, 1, 1, 1], [1, 0])]
        g8, gbb, g1b = power(g1, 8), power(gb, b), power(g1, b)
        for f in (lambda x: x, lambda x: C(x, n)):
            assert gb[f(z)] == f(zz) and gb[f(zz)] == f(z)
            assert all(g8[f(x)] == f(x) for x in PP) and all(gbb[f(x)] == f(x) for x in P)
        assert all(g1[P[j]] == P[(j + 1) % 4] for j in range(4))
        assert all(g1[C(P[(j + 1) % 4], n)] == C(P[j], n) for j in range(4))
        o = orbits((g1b, gb), 1 << n); c.append(len(set(o)))
        assert o.count(o[z]) == 2 and (n == 1 or c[-1] >= 2 * (n - 1))
    print('b =', b, 'Lemma 3 holds on levels 1 to 13; number of orbits of H:', c)

# ---------- 7. Theorem 2 ----------
def crosser(b):
    memo = {}
    def g(c, y):
        if not y: return y
        if (c, y) not in memo:
            u = y[1:]
            seen, e = [u], (b if c else 1)
            while len(seen) <= e:                       # orbit of u under g_i, stopped when it closes
                u = g(y[0], u)
                if u == seen[0]: break
                seen.append(u)
            memo[c, y] = (1 - y[0],) + (seen[e] if len(seen) > e else seen[e % len(seen)])
        return memo[c, y]
    return g
def types(b, start, D=14):
    """Types generated by (b, start), compared on their first D digits. Returns (types, all runs of b return).
    A run that does not return on D digits ends the search, before any longer column is crossed."""
    g, (T, power) = crosser(b), tables(b, D)
    runs = [power(p, b) for p in T[D]]
    seen, todo = {}, deque([(1, tuple(start))])
    while todo:
        c, y = todo.popleft()
        assert len(y) > D
        if (c, y[:D]) in seen: continue
        seen[c, y[:D]] = y
        i, u, v = y[0], y[1:], y[1:]
        x = int(''.join(map(str, u[:D])), 2)
        if c and runs[i][x] != x: return seen, False
        for _ in range(b if c else 1): todo.append((i, v)); v = g(i, v)
        assert not c or v == u
    return seen, True
for b in (8, 16, 24):
    S, ret = types(b, [0, 1] * 25)
    assert ret and all(all(y[k] != y[k + 1] for k in range(8, len(y) - 1)) for y in S.values())
    print('b =', b, 'types generated by (b, 1b1b...):', len(S), '- every run of length b returns, all columns end alternately')
# Theorem 2(ii) on periodic columns x: follow the types of a returning set that contains (b,x) by the rules in
# the proof (g_b changes the first digit of u for a type (b,u); orbits (7) under g_1) until some j >= 2 appears.
def largest_j(x):
    """1 if all orbits that arise have j <= 1; otherwise the first j >= 2 found (at most 9 is reported)."""
    P = len(x)
    def norm(a, m):                                     # column = the finite word a, then x from place m on
        while a and a[-1] == x[(m - 1) % P]: a, m = a[:-1], m - 1
        return a, m % P
    def take(s, k):
        a, m = s
        while len(a) < k: a, m = a + (x[m % P],), m + 1
        return a[:k], norm(a[k:], m)
    seen, todo = set(), deque([(1, ((), 0))])
    while todo:
        c, s = todo.popleft()
        if (c, s) in seen: continue
        seen.add((c, s))
        (i,), u = take(s, 1)
        if c == 0: todo.append((i, u)); continue
        if i == 1:
            (d,), r = take(u, 1)
            todo += [(1, u), (1, norm((1 - d,) + r[0], r[1]))]; continue
        j = 0
        while j < 9 and len(set(take(u, 2 * j + 2)[0][-2:])) == 1: j += 1
        if j >= 2: return j
        _, r = take(u, 2 * j + 3)
        for e in product((0, 1), repeat=j + 2):         # beta_1..beta_j, t, a
            w = sum(((d, d) for d in e[:j]), ()) + (e[j], 1 - e[j], e[j + 1])
            todo.append((0, norm(w + r[0], r[1])))
    return 1
tot = 0
for per in range(1, 11):
    for x in product((0, 1), repeat=per):
        assert (largest_j(x) == 1) == all(x[k] != x[(k + 1) % per] for k in range(per)); tot += 1
print('Theorem 2(ii):', tot, 'periodic columns (period up to 10): j <= 1 throughout only for 1b1b... and b1b1...')
