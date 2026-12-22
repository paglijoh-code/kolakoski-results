"""Checks for Proposition 5, Lemma 6 and Theorems B and C.  Python 3 with NumPy; about 10 seconds.
Words are expanded letter by letter; eigenvectors are dense and in floating point (numerical).  No code is shared
with entropies.py.  Return loops are sampled with a fixed seed; the tests are of inequalities, not of probabilities."""
import itertools, math, random
import numpy as np
q = 1.5

def expand(w, t):
    """the rows W_0(w;t), ..., W_h(w;t)"""
    rows = [list(w)]
    for c in t:
        r = []
        for k in rows[-1]: r += [c] * k; c = 3 - c
        rows.append(r)
    return rows
def theta(w, t):
    rows = expand(w, t)
    return tuple(c if len(rows[i]) % 2 == 0 else 3 - c for i, c in enumerate(t))

def base(h):
    """H_h, the law f_h of a depth-h tile, tile lengths L_h, maps theta, phases"""
    Q = list(itertools.product((1, 2), repeat=h)); ix = {t: i for i, t in enumerate(Q)}
    L = {(t, a): len(expand([a], t)[h]) for t in Q for a in (1, 2)}
    th = {(t, a): theta([a], t) for t in Q for a in (1, 2)}
    def B(s):
        M = np.zeros((len(Q), len(Q)))
        for (t, a), x in L.items(): M[ix[t], ix[th[t, a]]] += math.exp(-s * x)
        return M
    lo, hi = 0.4 * q ** -h, 1.2 * q ** -h
    for _ in range(48):
        s = (lo + hi) / 2
        if max(np.linalg.eigvals(B(s)).real) > 1: lo = s
        else: hi = s
    H = (lo + hi) / 2; M = B(H)
    def vec(M):
        e, U = np.linalg.eig(M); return np.abs(U[:, e.real.argmax()].real)
    r, l = vec(M), vec(M.T); l /= l @ r
    return H, {(t, a): l[ix[t]] * math.exp(-H * L[t, a]) * r[ix[th[t, a]]] for (t, a) in L}, L, th, Q

HM = 7; D = [base(h) for h in range(HM + 1)]; A = [q ** h * D[h][0] for h in range(HM + 1)]
rng = random.Random(5); lag = {}; worst = worst2 = 1e9; loops = 0
for h in range(HM):
    H, f, L, th, Q = D[h]; mu = {t: f[t, 1] + f[t, 2] for t in Q}
    assert abs(sum(f.values()) - 1) < 1e-9
    if h: assert max(abs(f[t, a] - f[t[:-1] + (3 - t[-1],), a]) for t in Q for a in (1, 2)) < 1e-9      # (9)
    E = sum(f[e] * L[e] for e in f); assert E <= q ** h + 1e-9                                         # (10)
    for k in range(400):
        t = t0 = rng.choice(Q); w = []; d = 1.0; cost = 0.0
        while True:                               # return loop of the base chain, or (k >= 300) of fair steps
            a = 1 if rng.random() * (mu[t] if k < 300 else 1) < (f[t, 1] if k < 300 else 0.5) else 2
            d = min(d, f[t, a]); cost -= math.log(f[t, a] / mu[t]); w.append(a); t = th[t, a]
            if t == t0: break
        lam = len(expand(w, t0)[h]); assert abs(cost - H * lam) < 1e-6 * max(1, cost)                   # (8)
        if lam > 3000: continue
        s = t0 + tuple(rng.choice((1, 2)) for _ in range(9)); rows = expand(w, s); j = h
        while j < h + 8 and 2 * len(rows[j + 1]) == 3 * len(rows[j]): j += 1
        assert lam % 2 ** (j - h) == 0 and theta(w, s[:j]) == s[:j]; loops += 1                          # Lemma 6
        if j + 1 > HM: continue
        N = len(w); bound = d * 2.0 ** (h - j) * A[h] ** 2 * (2 / 3) ** (2 * j + 2) / (16 * N * N)       # Proposition 5
        worst = min(worst, (A[j + 1] - A[h]) / bound); lag[j - h] = lag.get(j - h, 0) + 1
        if j > 5 or j == 0: continue
        if 2 * len(rows[j + 1]) > 3 * len(rows[j]): s = s[:j - 1] + (3 - s[j - 1],) + s[j:]
        s = s[:j]; _, _, L1, _, _ = D[j + 1]; thj, Qj = D[j][3], D[j][4]                                 # the competitor
        g = {(x, a): f[x[:h], a] * 2.0 ** (h - j) for x in Qj for a in (1, 2)}
        V = A[h] * (2 / 3) ** (j + 1); beta = N * N * 2.0 ** (j - h) / d; x = s
        for a in w: g[x, a] += V / (2 * beta); x = thj[x, a]
        assert x == s
        Ent = -sum(g[x, a] * math.log(g[x, a] / (g[x, 1] + g[x, 2])) for x in Qj for a in (1, 2))
        Lam = sum(g[x, a] * L1[x + (1,), a] for x in Qj for a in (1, 2))
        assert Lam <= 2 * q ** (j + 1) and Ent / Lam <= D[j + 1][0] + 1e-10
        worst2 = min(worst2, (Ent - V * Lam) / (V * V / (8 * beta)))
assert worst >= 1 and worst2 >= 1 - 1e-6
print(f'Lemma 6 on {loops} return loops, h <= 6: ok')
print(f'Proposition 5 on these loops, number by j - h: {dict(sorted(lag.items()))}; least (true increment)/(bound) = {worst:.1f}')
print(f'competitor of Proposition 5: least (Ent - V Lambda)/(V^2/8 beta) = {worst2:.2f} (must be at least 1)')

print('Theorem C: shortest walk with L_h odd from the heaviest phase')
for h in range(1, HM):
    H, f, L, th, Q = D[h]; t0 = max(Q, key=lambda t: (round(f[t, 1] + f[t, 2], 9), t)); T1 = D[h + 1][3]
    a0, b0 = t0 + (1,), t0 + (2,); prev = {a0: None}; fr = [a0]
    while b0 not in prev:
        nx = []
        for x in fr:
            for a in (1, 2):
                y = T1[x, a]
                if y not in prev: prev[y] = (x, a); nx.append(y)
        fr = nx
    x = b0; es = []
    while prev[x]: x, a = prev[x]; es.append((x[:h], a))
    lam = sum(L[e] for e in es); m = min(f[e] for e in es)
    assert lam % 2 == 1 and m >= 2.0 ** -h * math.exp(-H * lam) and lam <= 8 / 3 * 3 ** h                 # (11)
    print(f'h={h}: letters {len(es)}, L_h={lam}, H_h L_h={H * lam:.2f}, allowed {8 / 3 * 2 ** h * A[h]:.1f}')

def unbalanced(h, delta):
    """is there a closed walk with M_h != 0 on the edges of mass >= delta?  (integer potentials on strong components)"""
    H, f, L, th, Q = D[h]; S = D[h + 1][2]
    M = {e: 2 * S[e[0] + (1,), e[1]] - 3 * L[e] for e in f if f[e] >= delta}
    out, inn = {}, {}
    for (t, a) in M: out.setdefault(t, []).append((th[t, a], M[t, a])); inn.setdefault(th[t, a], []).append((t, 0))
    def reach(s, G):
        pot = {s: 0}; st = [s]
        while st:
            x = st.pop()
            for y, w in G.get(x, []):
                if y not in pot: pot[y] = pot[x] + w; st.append(y)
        return pot
    left = set(out)
    while left:
        s = min(left); p = reach(s, out); C = set(p) & set(reach(s, inn)); left -= C | {s}
        if any(th[t, a] in C and p[th[t, a]] != p[t] + M[t, a] for (t, a) in M if t in C): return True
    return False
print('(L) at small depth: 2^(h+1) times the least mass of an edge, and times the largest threshold that keeps an unbalanced walk')
for h in range(HM):
    v = sorted(set(round(x, 12) for x in D[h][1].values())); lo, hi = 0, len(v) - 1
    assert unbalanced(h, v[0] - 1e-9)
    while lo < hi:
        k = (lo + hi + 1) // 2
        if unbalanced(h, v[k] - 1e-11): lo = k
        else: hi = k - 1
    print(f'h={h}: {v[0] * 2 ** (h + 1):.3f} {v[lo] * 2 ** (h + 1):.3f}')

l3 = math.log2(3); c = (4 / 9) * math.log(2) ** 2 / 2048 * (2 / 9) ** 2; e1 = 3 * math.log(2) + (1 + l3) * math.log(4.5); e2 = (1 + l3) * math.log(1.5)
assert c > 5e-6 and e1 < 6 and c / 6.75 > 7e-7 and e1 + e2 < 7.02
print(f'constants of Theorem B: {c:.3e} e^(-{e1:.4f} h), single gap {c / 6.75:.3e} e^(-{e1 + e2:.4f} h)')
