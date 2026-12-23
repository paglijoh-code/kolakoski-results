"""Finite checks for NOTE.md. Python 3, standard library, one core. No proof depends on them.
Integers and fractions are exact; item 5 uses floating point and says so. Cuts and letters are numbered from 0."""
import math
from fractions import Fraction as F
from collections import defaultdict

def selfread(a, b, N):
    K = []; r = 0
    while len(K) < N:
        c = (a, b)[r % 2]
        K += [c] * (K[r] if r < len(K) else c)
        r += 1
    return K[:N]

def sums(K):
    P = [0]
    for x in K: P.append(P[-1] + x)
    return P

K = selfread(1, 2, 5_000_000); P = sums(K)
def it(n, j, P=P):
    for _ in range(j): n = P[n]
    return n
def D(n): return 2 * P[n] - 3 * n
def digits(n, J, P=P):
    o = []
    for _ in range(J): o.append(n % 2); n = P[n]
    return tuple(o)

# 1. elementary facts
N = 300_000; even = odd = 0
for n in range(N):
    assert (D(n) - n) % 2 == 0
    assert odd == P[P[n]] - P[n] - n // 2 and even == 2 * P[n] - P[P[n]] - (n + 1) // 2
    if K[n] == 2:
        if n % 2: odd += 1
        else: even += 1
for l in range(1, 200):
    v = [P[u + l] - P[u] for u in range(20_000)]
    assert 3 * min(v) >= 4 * l - 2 and 3 * max(v) <= 5 * l + 2
print("1 parity of D, 2s on even and odd places (n < 300000), growth (2.1): ok")

# 2. pairs (Proposition 4) and equation (3.1)
def pairs(L, J, NN):
    d = {}
    for n in range(NN):
        t = digits(n, J + 1)
        d.setdefault((tuple(K[n:n + L]), t[:J]), {}).setdefault(t[J], n)
    return [tuple(o.values()) for o in d.values() if len(o) == 2]
for L, J, NN in ((3, 0, 2000), (3, 3, 5000), (3, 8, 20000), (12, 2, 20000), (12, 6, 20000), (12, 8, 20000)):
    pr = pairs(L, J, NN)
    for n, m in pr[:40]:
        for a in range(L):
            for b in range(a + 1, L + 1):
                l = [it(n + b, i) - it(n + a, i) for i in range(J + 3)]
                k = [it(m + b, i) - it(m + a, i) for i in range(J + 3)]
                assert l[:J + 2] == k[:J + 2] and l[J + 2] + k[J + 2] == 3 * l[J + 1]
        s, t = it(n, J + 1), it(m, J + 1)
        assert all(K[s + i] + K[t + i] == 3 for i in range(it(n + L, J + 1) - s))
    print("2 pairs with L=%d, J=%d among the cuts below %d: %d classes; rows equal up to J, complementary at J+1: ok" % (L, J, NN, len(pr)))

# windows: classes of starts whose codes agree on the first j levels
def windows(c, T, L, rows, key, val, step):
    """yields (j, classes, images) after level j; val(cut) is the function g, step the number of rows per level"""
    im = list(range(c, c + T + L + 1)); cl = defaultdict(list)
    for x in range(c, c + T): cl[key(x)].append(x)
    for j in range(rows):
        A, B = im[0], im[-1]; gv = [val(z) for z in range(A, B + 1)]; top = max(gv); new = defaultdict(list)
        for k_, l in cl.items():
            for x in l:
                new[(k_, top - max(gv[im[x - c] - A: im[x - c + L] - A + 1])) + ((digits(im[x - c], 2),) if step == 2 else ())].append(x)
        im = [it(z, step) for z in im]; cl = new
        yield j, cl, im

# 3. Lemma 13 (rational h with odd denominators): code with parities only
def solve(M, b):
    n = len(b); A = [list(map(F, M[i])) + [F(b[i])] for i in range(n)]
    for i in range(n):
        p = next(r for r in range(i, n) if A[r][i]); A[i], A[p] = A[p], A[i]
        A[i] = [x / A[i][i] for x in A[i]]
        for r in range(n):
            if r != i: A[r] = [x - A[r][i] * y for x, y in zip(A[r], A[i])]
    return [A[i][n] for i in range(n)]
def v2(q):
    if q == 0: return 99
    a, b, v = q.numerator, q.denominator, 0
    while a % 2 == 0: a //= 2; v += 1
    while b % 2 == 0: b //= 2; v -= 1
    return v
def lemma12(h, I, c):
    k = len(h) - 1; h = [F(t) for t in h]; q = math.lcm(*[t.denominator for t in h]); hh = [int(t * q) for t in h]
    C = [[F(int(j == i + 1)) for j in range(k)] for i in range(k - 1)] + [[-t for t in h[:k]]]
    M = [[F(int(i == j)) - F(2, 3) * C[i][j] for j in range(k)] for i in range(k)]
    V = lambda n: [D(it(n, i)) for i in range(k)]
    np = bad = 0; lo, hi = 9.0, 0.0
    for j, cl, im in windows(c, 2 ** I, 3, I, lambda x: (tuple(K[x:x + 3]), digits(x, k)),
                             lambda n: sum(hh[i] * D(it(n, i)) for i in range(k + 1)), 1):
        for l in cl.values():
            for a, b in zip(l, l[1:]):
                np += 1; d0 = [F(s - t) for s, t in zip(V(b), V(a))]; d = d0
                for _ in range(j + 1): d = [sum(C[i][r] * d[r] for r in range(k)) for i in range(k)]
                real = [s - t for s, t in zip(V(im[b - c]), V(im[a - c]))]
                if real != d or any(t % 2 for t in real): bad += 1; continue
                S = solve(M, d0)[0] / 3
                if v2(b - a + S) < j + 1: bad += 1
                r = float((b - a + S) / (F(2, 3) ** (j + 1) * (im[b - c] - im[a - c]))); lo, hi = min(lo, r), max(hi, r)
    return np, bad, round(lo, 3), round(hi, 3)
for h in ([2, -2, 1], [F(16, 9), F(-8, 3), 1], [F(-7, 5), 0, 1], [F(-7, 5), 1], [-1, F(1, 3), 0, 1]):
    r = [lemma12(h, I, c) for I, c in ((9, 0), (9, 30000), (10, 7777))]
    assert all(t[1] == 0 for t in r)
    print("3 h (low to high)", [str(F(t)) for t in h], "(pairs, violations, least and largest (y0+S)/((2/3)^j y_j)):", r)
r = [lemma12([F(-5, 4), 1], I, c)[:2] for I, c in ((9, 0), (9, 30000), (10, 7777))]
assert any(t[1] for t in r)
print("3 h = X - 5/4, even denominator (pairs, violations):", r, "- the hypothesis is used")

# 4. Lemma 14: two rows at a time
for p, q in ((11, 5), (16, 7), (227, 101)):
    tot = 0
    for c in (0, 5000):
        for j, cl, im in windows(c, 600, 3, 5, lambda x: tuple(K[x:x + 3]), lambda n: q * it(n, 2) - p * n, 2):
            for l in cl.values():
                for a, b in zip(l, l[1:]):
                    tot += 1; assert (b - a) % q ** (j + 1) == 0 and (im[b - c] - im[a - c]) * q ** (j + 1) == p ** (j + 1) * (b - a)
    print("4 P(P(n)) - (%d/%d)n: %d pairs with equal codes, all divisible as claimed" % (p, q, tot))

# 5. Lemma 12 (real h): V in the code, deficits rounded down to integers. Floating point, tolerance 1e-6.
def lemma11(h, I, c):
    k = len(h) - 1; g = lambda n: sum(h[i] * D(it(n, i)) for i in range(k + 1)); T = 2 ** I; np = 0
    im = list(range(c, c + T + 4)); cl = defaultdict(list)
    for x in range(c, c + T): cl[(tuple(K[x:x + 3]), tuple(D(it(x, i)) for i in range(k)))].append(x)
    for j in range(I):
        A, B = im[0], im[-1]; gv = [g(z) for z in range(A, B + 1)]; top = max(gv); new = defaultdict(list)
        for k_, l in cl.items():
            for x in l: new[(k_, math.floor(top - max(gv[im[x - c] - A: im[x - c + 3] - A + 1]) + 1e-7))].append((x, gv[im[x - c] - A]))
        im = [P[z] for z in im]; cl = {}
        for k_, l in new.items():
            for (a, s), (b, t) in zip(l, l[1:]): np += 1; assert abs(s - t) < 1e-6 and (b - a) % 2 ** (j + 1) == 0
            cl[k_] = [x for x, _ in l]
    assert all(len(l) == 1 for l in cl.values()); return np
for name, h in (("X - sqrt 2", [-2 ** .5, 1]), ("X + pi/3", [math.pi / 3, 1]), ("X^2 - sqrt 2", [-2 ** .5, 0, 1])):
    print("5 (floating point)", name, ": pairs", [lemma11(h, I, c) for I, c in ((9, 0), (10, 20000))], "code injective")

# 6. Lemma 8: every y lies in at most m of the sets Y_j(x), and G(y) >= delta_j(x)
m, T, c, g = 3, 64, 1000, [D(it(n, 1)) - D(n) for n in range(60_000)]
for j in range(5):
    Lam = (it(c, j), it(c + T + 3 * m, j)); R0 = Lam[1] - Lam[0]; top = max(g[Lam[0]:Lam[1] + 1]); cnt = defaultdict(int)
    for x in range(c, c + T):
        delta = top - max(g[it(x, j): it(x + 3 * m, j) + 1])
        for y in range(it(x + m, j), it(x + 2 * m, j)):
            cnt[y] += 1; assert max(g[max(0, y - R0): y + R0 + 1]) - max(g[y - m: y + m + 1]) >= delta
    assert max(cnt.values()) <= m
print("6 multiplicity and pointwise bound of Lemma 8: ok")

# 7. constants, exact
e_, lo, hi = F(84, 100000), F(149916, 100000), F(150084, 100000)
assert hi == F(3, 2) + e_ and lo == F(3, 2) - e_
val = [2 ** e * e_ * (3 + e_) ** (e - 1) for e in range(2, 6)]
assert all(v < 1 for v in val[:3]) and val[3] > 1
assert hi / lo ** 2 < F(668, 1000) and 1 / lo < F(668, 1000) and e_ * (3 + e_) < F(1, 4 * 99)
assert 5 ** 100 > 2 ** 231
print("7 constants: 2^e*0.00084*3.00084^(e-1) for e=2..5:", [round(float(v), 3) for v in val])

# 8. the slopes of Section 7
def slopes(s, t, n):
    r = [F(3, 2)]
    for _ in range(n): r.append(t / (r[-1] - s))
    return r
for R, rho in ((F(3, 2), F(7, 5)), (F(1501, 1000), F(6, 5)), (F(1501, 1000), F(-7, 5))):
    r = slopes(R + rho, -R * rho, 12); w = lambda x: (x - R) / (x - rho)
    assert all(w(r[i]) == (R / rho) ** i * w(r[0]) for i in range(13))
R = F(1501, 1000); r = slopes(2 * R, -R * R, 12)
assert all(1 / (r[i] - R) == 1 / (r[0] - R) - i / R for i in range(13))
r = slopes(F(0), F(226, 100), 6); assert r[0] == r[2] == r[4] and r[1] == F(2, 3) * F(226, 100) == r[3]
print("8 slope recursion: ok")

# 9. controls
Q = sums(selfread(1, 3, 2_000_000))
print("9 letters 1,3: P^3-2P^2-n in", sorted({it(n, 3, Q) - 2 * it(n, 2, Q) - n for n in range(100_000)}), "; columns of depth 8:", len({digits(n, 8, Q) for n in range(3000)}))
W = sums(selfread(2, 4, 3_000_000))
print("9 letters 2,4: P^2-3P in", sorted({it(n, 2, W) - 3 * W[n] for n in range(600_000)}), "; P-3n in", sorted({W[n] - 3 * n for n in range(600_000)}), "; columns of depth 6:", len({digits(n, 6, W) for n in range(2000)}))
w = "a"
while len(w) < 200_000: w = "".join({"a": "ab", "b": "c", "c": "a"}[x] for x in w)
S = sums([2 if x == "a" else 1 for x in w]); DS = lambda n: 2 * S[n] - 3 * n
assert all(DS(it(n, 3, S)) - DS(it(n, 2, S)) - DS(n) == 0 for n in range(50_000))
print("9 substitution a->ab, b->c, c->a: D(P^3)-D(P^2)-D = 0 for n < 50000")
def ceil32(n): return -(-3 * n // 2)
for k in range(1, 13):
    seen = set()
    for n in range(2 ** k):
        d = []
        for _ in range(k): d.append(n % 2); n = ceil32(n)
        seen.add(tuple(d))
    assert len(seen) == 2 ** k
print("9 n -> ceil(3n/2): all 2^k parity vectors of length k occur, k <= 12")

# 10. data, not used: ranges on K
f1 = lambda n: 4 * it(n, 2) - 9 * n
f2 = lambda n: D(P[n]) - D(n)
for X in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
    a = [f1(n) for n in range(X)]; b = [f2(n) for n in range(X)]
    print("10 data, n < %d: 4P(P(n))-9n in [%d, %d], D(P(n))-D(n) in [%d, %d]" % (X, min(a), max(a), min(b), max(b)))
