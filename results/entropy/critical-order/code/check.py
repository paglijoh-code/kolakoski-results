"""Checks for NOTE.md. Standard library only, one core, well under a minute.
Word lengths and counts are exact integers; masses, entropies, moments are floating point.
No proof depends on this program."""
from math import log, floor
from collections import Counter
from fractions import Fraction as Fr
from itertools import product

q = 1.5; LQ = log(q); D = log(2) / LQ; rho = 1 + D
phi = lambda x: x * log(x) if x > 0 else 0.0

def image(c, w):                      # R_c(w)
    o = []; d = 3 - c
    for i, x in enumerate(w): o += [c if i % 2 == 0 else d] * x
    return tuple(o)
def P(c, u):                          # padded expansion
    r = (c,) + image(3 - c, u); return r + (3 - r[-1],)
def runs(w):
    r = []; last = 0
    for x in w:
        if x == last: r[-1] += 1
        else: r.append(1); last = x
    return r
memo = {(): Fr(1), (1,): Fr(1, 2), (2,): Fr(1, 2)}
def mu(w):                            # (2.1), exact
    if w in memo: return memo[w]
    r = runs(w)
    if max(r) > 2: v = Fr(0)
    elif len(r) == 1: v = mu((2,)) / 3
    else: v = mu(tuple(r[(r[0] == 1):len(r) - (r[-1] == 1)])) / 3
    memo[w] = v; return v

# ---- 1. masses, tables, bispecial words, entropy
N = 24; words = [()]; H = [0.0]; count = [1]; by_len = [[()]]
for n in range(1, N + 1):
    words = [w + (c,) for w in words for c in (1, 2) if mu(w + (c,)) > 0]
    assert sum(mu(w) for w in words) == 1
    H.append(-sum(float(mu(w)) * log(mu(w)) for w in words)); count.append(len(words)); by_len.append(words)
g0 = 5 / 3 * log(2) - log(3); g1 = log(3) / 2 - 2 / 3 * log(2)
gam = {(): g0, (1,): g1, (2,): g1}; m = {(): 4.0, (1,): 14 / 3, (2,): 16 / 3}
assert abs(sum(gam[a] * m[a] for a in gam) - log(3)) < 1e-14 and abs(3 * (g0 + 2 * g1) - log(2)) < 1e-14
def info(v):
    t = [[float(mu((a,) + v + (b,))) for b in (1, 2)] for a in (1, 2)]; p = float(mu(v))
    return sum(t[i][j] * log(t[i][j] * p / (sum(t[i]) * (t[0][j] + t[1][j]))) for i in (0, 1) for j in (0, 1) if t[i][j])
tree = {}
for a in gam:
    lev = [a]; k = 0
    while lev:
        for u in lev: assert u not in tree; tree[u] = (a, k)
        lev = [z for u in lev for c in (1, 2) for z in [P(c, u)] if len(z) <= 16]; k += 1
for n in range(17):
    for v in by_len[n]:
        L = sum(mu((a,) + v) > 0 for a in (1, 2)); R = sum(mu(v + (a,)) > 0 for a in (1, 2))
        assert (L == R == 2) == (v in tree)
        i = info(v)
        if v in tree: a, k = tree[v]; assert abs(i - gam[a] / 3**k) < 1e-14
        else: assert abs(i) < 1e-14
print("Lemma 2.1 and I(v) = gamma_a/3^k: all smooth words v of length <= 16")

# ---- 2. padded trees by generation: exact histograms of Y
def hist(a, K):
    h = [Counter({len(a) + 4: 1})]; lev = [a]
    for k in range(1, K + 1):
        c = Counter()
        for u in lev: c[len(u) + sum(x == 2 for x in u) + 6] += 2
        h.append(c)
        if k < K: lev = [P(c_, u) for u in lev for c_ in (1, 2)]
    return h
KE = 15; HY = {(): hist((), KE), (1,): hist((1,), 11), (2,): hist((2,), 11)}
for a in gam:
    for k, h in enumerate(HY[a]):
        assert sum(h.values()) == 2**k
        if k: assert 3 * sum(y * c for y, c in h.items()) == round(3 * m[a]) * 3**k
print("Lemma 2.4: E Y_k = m_a (3/2)^k exactly, k <= 15 (root empty), k <= 11 (roots 1, 2)")
def Htree(n):                         # (3.1); generations beyond the last one have |u|+1 >= n
    s = 0.0
    for a in gam:
        h = HY[a]; K = len(h) - 1; assert min(h[K]) - 3 >= n
        s += gam[a] * (sum(3.0**-k * c * min(n, y - 3) for k, x in enumerate(h) for y, c in x.items()) + n * 3 * (2 / 3)**(K + 1))
    return s
assert max(abs(H[n] - Htree(n)) for n in range(N + 1)) < 1e-12
print("(3.1) agrees with the entropy of the word masses for n <= %d" % N)

# ---- 3. the exact formula (1.2), with K_a(n) from the stopped trees
def stopped(a, n):
    kk = tot = 0.0; st = [(a, 0)]
    while st:
        u, k = st.pop()
        if len(u) + 4 >= n + 3:
            X = (len(u) + 4) / (m[a] * q**k); kk += 2.0**-k * phi(X); tot += 2.0**-k * X
        else: st += [(P(1, u), k + 1), (P(2, u), k + 1)]
    assert abs(tot - 1) < 1e-12       # E X_tau = 1
    return kk
lo = hi = 0.0
for a in gam:
    b = len(a) + 4 - m[a] - 9 - m[a] / LQ * log(m[a])
    lo += gam[a] * (b + 1.5 * m[a]); hi += gam[a] * (b + m[a] / LQ * log(2) + 3 * m[a])
assert -4.68 < lo and hi < -1.14
print("\nTable 1.  n, H(n), rho log n - H(n), defect term of (1.2), r(n)")
old = {a: 0.0 for a in gam}
for n in list(range(6, 31)) + [60, 120, 250]:
    ks = {a: stopped(a, n) for a in gam}
    assert all(ks[a] >= old[a] - 1e-14 for a in gam); old = ks
    d = sum(gam[a] * m[a] * ks[a] for a in gam) / LQ; h = Htree(n); r = h - rho * log(n + 3) + d
    assert lo < r < hi
    if n in (6, 10, 20, 30, 60, 120, 250): print("%5d  %.6f  %.6f  %.6f  %.6f" % (n, h, rho * log(n) - h, d, r))

# ---- 4. tiles: Lemma 2.2, 2.5, relative entropies, both normalisations
def tile(z, ph):
    w = (z,)
    for c in ph: w = image(c, w)
    return w
for w in [(1, 2, 2, 1, 2), (2, 1, 1, 2)]:            # descendants of each letter and pair
    for i in range(len(w)):
        for l in (1, 2):
            if i + l > len(w): continue
            got = Counter(); want = Counter()
            for ph in product((1, 2), repeat=6):
                row = w; s, e = i, i + l
                for c in ph: s, e, row = sum(row[:s]), sum(row[:e]), image(c, row)
                got[row[s:e]] += 1
                x = w[i:i + l]
                for c in ph: x = image(c, x)
                want[x] += 1
            assert got == want
print("\nLemma 2.2: descendants of single letters and pairs, 6 steps, have the fair law")
assert tile(2, (2, 2, 1, 1)) == (1, 2, 1, 1, 2, 2, 1, 2, 2)
seen = set()
for ph in product((1, 2), repeat=7):
    A, z, B = (1, 2, 1), (), (1, 2, 2, 1, 2, 2); hist_ = []
    for c in ph:
        row = A + z + B; new = image(c, row); s, e = sum(A), sum(A) + sum(z)
        x = new[s - 1]; hist_.append(x); A, z2, B = new[:s - 1], new[s - 1:e + 1], new[e + 1:]
        assert z2 == P(x, z) and len(A) >= 3 and len(B) >= 3; z = z2
    seen.add(tuple(hist_))
assert len(seen) == 2**7
print("Lemma 2.5: padded words inside the tile 121122122, 7 steps, all phases")
KT = 14; T = {}
for z in (1, 2):
    lev = [(z,)]; T[z] = [Counter({1: 1})]
    for k in range(1, KT + 1):
        T[z].append(Counter())
        for u in lev: T[z][k][sum(u)] += 1             # length after k steps; the last phase is irrelevant
        if k < KT: lev = [image(c, u) for u in lev for c in (1, 2)]
def ent(h, mean): t = sum(h.values()); return sum(c * phi(y / mean) for y, c in h.items()) / t
def mom(h, mean): t = sum(h.values()); return sum(c * (y / mean)**-D for y, c in h.items()) / t
print("\nTable 2.  k, E phi(Lambda_k) for the letters 2 and 1, E phi(X_k) for root empty")
for k in (2, 4, 6, 8, 10, 12, 14):
    e2, e1 = ent(T[2][k], 2 * q**(k - 1)), ent(T[1][k], q**(k - 1))
    print("%5d  %.6f  %.6f  %.6f" % (k, e2, e1, ent(HY[()][k], 4 * q**k)))

# ---- 5. the count
HE = HY[()]
def p(n): return 1 + n + sum(c * (n + 3 - y) for h in HE for y, c in h.items() if y < n + 3)
assert [p(n) for n in range(N + 1)] == count
NM = min(HE[KE]) + 1
pn = [p(n) for n in range(NM + 1)]
low = lambda n: max(2**(h + 1) * (n + 3) - 2 * 3**(h + 1) for h in range(-1, 25))
assert all(pn[n] >= low(n) for n in range(1, NM + 1))
print("\n(6.1) = count of smooth words for n <= %d; (1.5) holds for 1 <= n <= %d" % (N, NM))
s = 4 * log(2) / (3 * log(3)); C0 = 2 / rho * 4**-D * s**D; M0 = 2 * log(2) * s**D
print("rho = %.8f  C0 = %.8f  M0 = %.8f" % (rho, C0, M0))
R = [(pn[n] / (n + 3)**rho, n) for n in range(NM // 2, NM + 1)]
print("p(n)/(n+3)^rho for %d <= n <= %d: min %.6f (n = %d), max %.6f (n = %d)" % ((NM // 2, NM) + min(R) + max(R)))
print("\nTable 3.  k, min X_k, max X_k, E X_k^-D (padded), E Lambda_k^-D (tile; Remark 2.6 only)")
last = 0
for k in range(1, KE + 1):
    M = mom(HE[k], 4 * q**k); assert M >= last - 1e-14; last = M
    if k in (3, 6, 9, 12, 14, 15):
        print("%5d  %.6f  %.6f  %.7f  %s" % (k, min(HE[k]) / (4 * q**k), max(HE[k]) / (4 * q**k), M,
              "%.6f" % mom(T[2][k], 2 * q**(k - 1)) if k <= KT else "-"))
assert all(max(HE[k]) <= min(HE[k + 1]) for k in range(KE))
print("longest word of generation k <= shortest of generation k+1 for k < %d" % KE)

# ---- 6. the profile, with X_15 in place of the limit
XK = [(y / (4 * q**KE), c / 2**KE) for y, c in HE[KE].items()]
def Phi(t): return 4**-D * sum(2**(j - t) * sum(c * max(0.0, 1 - q**(j - t) * x) for x, c in XK) for j in range(-40, 3))
print("\nTable 4.  n, p(n)/(n+3)^rho, profile with X_15")
for n in (300, 500, 1000, 1200, 1500):
    v = log((n + 3) / 4) / LQ; f = Phi(v - floor(v)); r = pn[n] / (n + 3)**rho
    assert abs(r - f) < 1e-3; print("%5d  %.6f  %.6f" % (n, r, f))
mean = sum(Phi(i / 200) for i in range(200)) / 200
assert abs(mean - 4**-D * mom(HE[KE], 4 * q**KE) / (rho * log(2))) < 1e-6
# Remark 6.2: density D x^(D-1)/c^D on [c, qc]: mean, moment and constant profile, by quadrature
c = rho / (2 * D); G = 4000; xs = [c * (1 + (i + .5) / (2 * G)) for i in range(G)]
ws = [D * x**(D - 1) / c**D * c / (2 * G) for x in xs]
XK = list(zip(xs, ws))
assert abs(sum(ws) - 1) < 1e-6 and abs(sum(w * x for x, w in XK) - 1) < 1e-6 and abs(sum(w * x**-D for x, w in XK) - M0) < 1e-6
assert all(abs(Phi(t / 7) - C0) < 1e-6 for t in range(7))
print("mean of the profile and Remark 6.2: checked by quadrature")
