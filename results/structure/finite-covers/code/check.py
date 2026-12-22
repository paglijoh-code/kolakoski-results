"""Finite checks for NOTE.md (standard library, exact integer arithmetic).

1. Lemma 2 and its failure for q >= p+2: extension graphs of all short words.
2. Lemma 5: components and periods of the lifted graph agree for all windows.
3. Proposition 2: the failing letter labelling for q >= p+2.
4. Lemma 1: address coding, the shift rule, and invariance of the site law.
5. Theorem 4: r(phi,d) from the graph of psi, against the graph of S^d itself.
No step of a proof depends on this program.
"""
import random
from itertools import product
from math import gcd


# ---------- words ----------
def expand(v, c, pq):
    out = []
    for r in v:
        out.append(str(c) * int(r))
        c = sum(pq) - c
    return "".join(out)


def language(p, q, N):
    """Factors of length <= N of points of X_{p,q}: closure of the letters under expansion and factors."""
    S, new = {""}, {str(p), str(q)}
    while new:
        S |= new
        nxt = set()
        for v in new:
            for c in (p, q):
                w = expand(v, c, (p, q))
                for i in range(len(w)):
                    for l in range(1, min(N, len(w) - i) + 1):
                        nxt.add(w[i:i + l])
        new = nxt - S
    by = [[] for _ in range(N + 1)]
    for w in S:
        by[len(w)].append(w)
    return [sorted(x) for x in by]


def ext_components(S, v, A):
    E = [(x, y) for x in A for y in A if x + v + y in S]
    comp = {}
    for x, y in E:
        a, b = comp.setdefault("l" + x, {"l" + x}), comp.setdefault("r" + y, {"r" + y})
        if a is not b:
            a |= b
            for z in b:
                comp[z] = a
    return len({id(c) for c in comp.values()})


# ---------- graphs ----------
def weak(V, E):
    """component of each vertex, and gcd of the signed lengths of closed walks per component"""
    adj = {v: [] for v in V}
    for s, t in E:
        adj[s].append((t, 1))
        adj[t].append((s, -1))
    lev, cid, g = {}, {}, []
    for root in V:
        if root in lev:
            continue
        k = len(g)
        g.append(0)
        lev[root], cid[root], st = 0, k, [root]
        while st:
            u = st.pop()
            for w, d in adj[u]:
                if w not in lev:
                    lev[w], cid[w] = lev[u] + d, k
                    st.append(w)
                else:
                    g[k] = gcd(g[k], lev[u] + d - lev[w])
    return cid, g


def is_strong(V, E, cid, k):
    """every weak component is strongly connected"""
    F, B, first = {v: [] for v in V}, {v: [] for v in V}, {}
    for s, t in E:
        F[s].append(t)
        B[t].append(s)
    for v in V:
        first.setdefault(cid[v], v)
    for G in (F, B):
        seen = set(first.values())
        st = list(seen)
        while st:
            for w in G[st.pop()]:
                if w not in seen:
                    seen.add(w)
                    st.append(w)
        if len(seen) < len(V):
            return False
    return len(first) == k


def lifted(L, a, b, n, phi, m):
    N = a + b
    V = [(w, i) for w in L[N] for i in range(m)]
    E = [((e[:-1], i), (e[1:], phi[e[a:a + n]][i])) for e in L[N + 1] for i in range(m)]
    return V, E


def lifted_power(L, N, n, phi, m, d):
    """the same for S^d: one edge for each word of length N+d"""
    V = [(w, i) for w in L[N] for i in range(m)]
    E = [((e[:N], i), (e[d:], phi[e[:n]][i])) for e in L[N + d] for i in range(m)]
    return V, E


def perm(m, rng):
    s = list(range(m))
    rng.shuffle(s)
    return tuple(s)


def labelling(words, m, rng, trial):
    pool = [perm(m, rng) for _ in range(rng.choice([1, 2, 3]))]
    if trial % 3 == 0:                         # one permutation only: long periods are likely
        pool = pool[:1]
    return {w: rng.choice(pool) for w in words}


rng = random.Random(14)
NMAX = 13
PAIRS = [(1, 2), (2, 3), (3, 4), (1, 3), (1, 4), (2, 4), (2, 5)]
LANG = {pq: language(*pq, NMAX) for pq in PAIRS}

print("1. words v, |v| <= 11, with disconnected E(v)")
for (p, q), L in LANG.items():
    S, A = set().union(*L), L[1]
    bad = [v for N in range(NMAX - 1) for v in L[N] if ext_components(S, v, A) > 1]
    assert (q == p + 1) == (not bad)
    if bad:
        assert bad[:2] == [str(p) * (q - 1), str(q) * (q - 1)]
    print(f"   {{{p},{q}}}: p(1..8) = {[len(x) for x in L[1:9]]}, disconnected: {len(bad)} {bad[:2]}")

print("2. random labellings, all windows with a <= 3 and a+b <= 8 (a+b <= 6 for most)")
for pq in ((1, 2), (2, 3)):
    L, tests, profiles = LANG[pq], 0, set()
    for n, m in product(range(1, 6), range(1, 7)):
        for trial in range(8):
            phi = labelling(L[n], m, rng, trial)
            V0, E0 = lifted(L, 0, n - 1, n, phi, m)
            c0, g0 = weak(V0, E0)
            assert is_strong(V0, E0, c0, len(g0))
            profiles.add(tuple(sorted(g0)))
            for a in range(4):
                for b in range(n - 1, 9 - a):
                    if a + b > 6 and trial > 1:
                        continue
                    V, E = lifted(L, a, b, n, phi, m)
                    c, g = weak(V, E)
                    pairs = {(c[v], c0[(v[0][a:a + n - 1], v[1])]) for v in V}
                    assert len(pairs) == len(g) == len(g0) == len({y for _, y in pairs})
                    assert all(g[x] == g0[y] for x, y in pairs)
                    assert is_strong(V, E, c, len(g))
                    tests += 1
    print(f"   {pq}: {tests} comparisons agree; {len(profiles)} different lists of periods")

print("3. Proposition 2: components of the base graph, and of the window (0,q)")
for p, q in PAIRS[3:]:
    d, L = q - p, LANG[(p, q)]
    phi = {str(p): tuple((i + 1) % d for i in range(d)), str(q): tuple((i - 1) % d for i in range(d))}
    base, high = (len(weak(*lifted(L, 0, b, 1, phi, d))[1]) for b in (0, q))
    assert base == 1 and high >= d
    print(f"   {{{p},{q}}}, d = {d}: {base} and {high}")


# ---------- 4. addresses ----------
def addresses(N, pq):
    for a in product(pq, repeat=N + 1):
        for j in product(*[range(a[h + 1]) for h in range(N)]):
            yield a, j


def step(a, j, pq):
    """level-N addresses of Sx, given that of x"""
    N, a, j = len(j), list(a), list(j)
    for h in range(N):
        if j[h] < a[h + 1] - 1:
            j[h] += 1
            return [(tuple(a), tuple(j))]
        j[h], a[h] = 0, sum(pq) - a[h]
    # Every level below N carries. Under nu the letter at level N then stays the same with
    # probability (p+q-2)/(p+q) (1/3 for {1,2}) and flips otherwise. The balance checked below
    # holds for any split (w, 1-w) between the two outcomes; 1/2 is used.
    return [(tuple(a[:N]) + (c,), tuple(j)) for c in pq]


def decode(a, j, pq):
    """the word forced around site 0, and the index of site 0 in it"""
    w, o = [a[-1]], 0
    for h in range(len(j) - 1, -1, -1):
        out, c = [], a[h] if o % 2 == 0 else sum(pq) - a[h]
        for i, l in enumerate(w):
            if i == o:
                at = len(out) + j[h]
                assert c == a[h]
            out += [c] * l
            c = sum(pq) - c
        w, o = [sum(pq) - out[0]] + out + [c], at + 1
    return w, o


print("4. addresses: decoding, shift rule, invariance; components and periods of the address graph")
for pq, top in (((1, 2), 7), ((2, 3), 5), ((1, 3), 4)):
    L = [set(x) for x in LANG[pq]]
    for N in range(1, 4):
        for a, j in addresses(N, pq):
            w, o = decode(a, j, pq)
            assert w[o] == a[0] and o >= N and len(w) - 1 - o >= N
            assert "".join(map(str, w[o - N:o + N + 1])) in L[2 * N + 1]
            for b, k in step(a, j, pq):
                z, t = decode(b, k, pq)
                l, r = min(o + 1, t), min(len(w) - o - 1, len(z) - t)
                assert w[o + 1 - l:o + 1 + r] == z[t - l:t + r]
    row = []
    for N in range(1, top + 1):
        V = list(addresses(N, pq))
        assert len(V) == 2 * sum(pq) ** N
        E = [(v, w) for v in V for w in step(*v, pq)]
        mass = dict.fromkeys(V, 0)
        for v in V:
            out = step(*v, pq)
            for w in out:
                mass[w] += 2 // len(out)
        assert set(mass.values()) == {2}
        row.append(sorted(weak(V, E)[1]))
    if pq[1] == pq[0] + 1:
        assert all(g == [1] for g in row)
    print(f"   {pq}: periods by component, levels 1..{top}: {row if pq == (1, 3) else 'one component of period 1'}")

print("5. r(phi,d): gcd of periods for psi divided by d, against the graph of S^d")
for pq in ((1, 2), (2, 3)):
    L, tests, values = LANG[pq], 0, {}
    for trial in range(400):
        n, m, d = rng.randint(1, 3), rng.randint(1, 6), rng.randint(1, 4)
        phi = labelling(L[n], m, rng, trial)
        psi = {w: tuple(phi[w][i] * d + 1 % d if j == 0 else i * d + (j + 1) % d
                        for i in range(m) for j in range(d)) for w in L[n]}
        r = gcd(*weak(*lifted(L, 0, n - 1, n, psi, m * d))[1])
        assert r % d == 0 and m % (r // d) == 0
        direct = gcd(*weak(*lifted_power(L, 8, n, phi, m, d))[1])
        assert direct == r // d
        values[r // d] = values.get(r // d, 0) + 1
        tests += 1
    print(f"   {pq}: {tests} labellings agree; values {dict(sorted(values.items()))}")
print("all checks passed")
