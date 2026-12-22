"""Checks for Section 10 of NOTE.md (the double pairs 1122 and 2211). One core, a few seconds. No proof step rests on this.
1. Lemma 10.1 (a)-(d) on 3*10^6 letters (exact integer arithmetic).
2. Gaps and letter sums between consecutive counted pairs; the identity of Step 3 of Proposition 10.2; the map T_kappa.
3. The graph computation behind input [DZ, (7.1)], redone without tags: words avoiding 1122 (or 2211) die after five pullbacks.
4. Sampled fitted costs (slopes near 1/18) and the control run list (2211)^infinity."""
import numpy as np
from fractions import Fraction as Q
def kol(n):
    k = np.zeros(n + 2, np.int8); k[0:3] = (1, 2, 2); i = 2; m = 3; c = 1
    while m < n:
        a = int(k[i]); k[m] = c
        if a == 2: k[m + 1] = c
        m += a; c = 3 - c; i += 1
    return k[:n]
n = 3 * 10**6
K = np.concatenate([[0], kol(n)]).astype(np.int64)      # K[1..n]
P = np.cumsum(K)
idx = np.arange(n + 1)
par = lambda j: np.where(j % 2 == 0, 1, -1)
def count(word):                                         # C_w(m), copies wholly inside the prefix of length m
    L = len(word); hit = np.ones(n + 1, bool); hit[:L] = False
    for t, a in enumerate(word): hit[L:] &= K[1 + t:n + 2 - L + t] == a
    return np.cumsum(hit)
def pairs(c):                                            # F_c(j) = #{1<=i<j : i = c mod 2, K_i K_{i+1} = 22}
    h = np.zeros(n + 1, np.int64)
    h[2:] = (K[1:-1] == 2) & (K[2:] == 2) & (idx[1:-1] % 2 == c)
    return np.cumsum(h)
J = np.searchsorted(P, idx, side='right') - 1            # completed runs
F1, F0 = pairs(1), pairs(0)
C1122, C2211 = count((1, 1, 2, 2)), count((2, 2, 1, 1))
print("1(a): C_1122 = F_1 o J, C_2211 = F_0 o J :", np.array_equal(C1122, F1[J]), np.array_equal(C2211, F0[J]))
r = 2 * (F1 + F0) - (2 * P - 2 * idx - J)
print("1(b): F_1+F_0-(P-j-J/2) takes the values", sorted(set((r[1:] / 2).tolist())))
m = int(J[-1]) - 1
alt = np.zeros(m + 1, np.int64); rr = np.arange(1, m + 1)
alt[1:] = np.cumsum(np.where((rr % 2 == 0) & (K[1:m + 1] == 2), par(P[rr - 1]), 0))
print("1(c): F_1-F_0 at run ends = signed sum on the derivative:", np.array_equal((F1 - F0)[P[1:m + 1]], alt[1:]))
e2 = 2 * P - 3 * idx                                     # twice the letter error
miss = 18 * (F1 - F0) - (36 * F1 - 2 * P) + 8 * e2 + 3 * e2[J]
print("1(d): the remainder of the formula at a = 1/18 lies in [%s, %s]" % (Q(int(miss[1:].min()), 18), Q(int(miss[1:].max()), 18)))
Kl = K.tolist()
for name, cs in (('odd starts', (1,)), ('even starts', (0,)), ('both', (0, 1))):
    last = None; g = t = 10**9; big = 0
    for i in range(1, 400000):
        if Kl[i] == Kl[i + 1] == 2 and i % 2 in cs:
            if last: g = min(g, i - last); t = min(t, int(P[i - 1] - P[last - 1])); big = max(big, i - last)
            last = i
    print("2. pairs with %-11s: least gap %d, least letter sum between %d, largest gap %d" % (name, g, t, big))
v = lambda i: Q(int(Kl[i] != Kl[i + 1]) - int(Kl[i] == 2), 2)
print("2. Step 3 identity [W(0)W(1)=22] = W(1)-1-[W(1)!=W(2)]/2+v(sW)-v(W):",
      all(int(Kl[i] == Kl[i + 1] == 2) == Kl[i + 1] - 1 - Q(int(Kl[i + 1] != Kl[i + 2]), 2) + v(i + 1) - v(i) for i in range(1, 200000)))
ok = True; win = []
for a in range(0, 201):
    k = Q(a, 1000); T = lambda t: (1 + 1 / (2 * t)) / (1 - k)
    ok &= all(1 <= T(1 + Q(x, 100)) <= 2 for x in range(101)) and 1 / (2 * (1 - k)) <= Q(5, 8)
    be = 1.5
    for _ in range(200): be = float(T(Q(be)))
    if 1.499 <= be <= 1.501: win.append(float(k))
print("2. T_kappa maps [1,2] into itself, |b| <= 5/8, for kappa in [0,1/5]:", ok, "; kappa (grid 0.001) with fixed point in [1.499,1.501]:", win)
def empt(w):                                             # graph of words avoiding w, pulled back and trimmed (no tags)
    w = [int(x) for x in w]; V = {}
    for k in range(4):
        for a in (1, 2):
            t = w[:k] + [a]; q = max(q for q in range(5) if q <= len(t) and (q == 0 or t[-q:] == w[:q]))
            if q < 4: V[(k, a)] = q
    G = (set(range(4)), V); sz = [4]
    while G[0] and len(sz) < 40:
        S, E = G; N = {(x, b) for x in S for b in (0, 1)}; M = {}
        for (x, b) in N:
            y = x
            for a in (1, 2):
                y = E.get((y, 1 + b))
                if y is None: break
                M[((x, b), a)] = (y, 1 - b)
        while True:
            out = {p for (p, a) in M}; inn = set(M.values()); keep = N & out & inn
            if keep == N: break
            N = keep; M = {e: t for e, t in M.items() if e[0] in N and t in N}
        ids = {x: i for i, x in enumerate(sorted(N, key=str))}
        G = (set(ids.values()), {(ids[p], a): ids[t] for (p, a), t in M.items()}); sz.append(len(N))
    return sz
for w in ('1122', '2211'): print("3. graph sizes for words avoiding", w, ":", empt(w))
rng = np.random.default_rng(1)
def cost(f, N, L, slopes, M=20000):
    i = rng.integers(1, N + 1, M); l = rng.integers(1, L + 1, M); d = f[i + l] - f[i]
    return min(np.log(2 + abs(d - a * l)).mean() for a in slopes)
for N, L in ((2**10, 2**8), (2**14, 2**12), (2**20, 2**18)):
    s = 1 / 18 + np.linspace(-1, 1, 201) * min(.02, 40 / L)
    print("4. sampled fitted cost at N=2^%d L=2^%d:  1122 %.2f  2211 %.2f  sum %.2f" % (np.log2(N), np.log2(L), cost(C1122, N, L, s), cost(C2211, N, L, s), cost(C1122 + C2211, N, L, 2 * s)))
R_ = np.tile([2, 2, 1, 1], 5000); W = np.repeat(np.tile([1, 2], 10000), R_)
s = ''.join(map(str, W[:600])); print("4. control: run list (2211)^inf gives period", s[:6], "; 1122 per period:", s.count("1122") / 100, "; 2211:", s.count("2211"))
