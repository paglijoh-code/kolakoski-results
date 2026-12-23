# Finite tests for Section 8 (Theorem 3). Cut x is the place after the first x letters; K[x] is the letter after cut x.
# Tests only: they do not prove the theorem. Python 3 with numpy.
from fractions import Fraction as F
import numpy as np
def word(n, odd=2):
    a = np.array([1, odd] + ([odd] if odd == 2 else [odd, odd]), dtype=np.uint8)
    while len(a) < n:
        a = np.repeat(np.resize(np.array([1, odd], dtype=np.uint8), len(a)), a)
    return a[:n].copy()
def sums(w): return np.concatenate(([0], np.cumsum(w, dtype=np.int64)))
# 1. The exponents, by comparing integers.
def less(p, a, q, b): return F(p) ** a < F(q) ** b
lo, hi = F(1499925, 10**6), F(1500075, 10**6)
assert less(2 * hi, 369, lo, 1000) and less(hi, 9997, lo, 10000)            # 0.369 and 0.9997
assert less(F(10, 3), 2389, F(4, 3), 10000) and less(F(5, 3), 563, F(4, 3), 1000)   # 0.2389 and 0.563
import math
ln = math.log
print("1. exponents: exact comparisons pass; (floating point) %.6f %.6f %.6f %.6f" % (
    ln(lo) / ln(2 * hi), ln(lo) / ln(hi), ln(4 / 3) / ln(10 / 3), ln(4 / 3) / ln(5 / 3)))
print("   eta(theta) for theta = 0.1, 0.2, 0.3, 0.369 (floating point):",
      *["%.5f" % (t * ln(2) / (ln(lo) - t * ln(hi))) for t in (.1, .2, .3, .369)])
N = 1 << 24
def images(P, x, d):
    # start P^d(x), end e_d(x) with e_0 = x, e_{j+1} = P(e_j) + 1, and the first d column entries; None if beyond N
    s = e = x; c = []
    for _ in range(d):
        c.append(s & 1); s, e = int(P[s]), int(P[e]) + 1
        if e > N: return None
    return s, e, tuple(c)
def decided(w, P, cuts, depth):
    # Lemma 8.1: the letters K(P^d(x), e_d(x)] depend only on the first d entries. Returns tests and failures.
    tests = bad = 0
    for d in range(1, depth + 1):
        tab = {}
        for x in range(cuts):
            r = images(P, x, d)
            if r is None: break
            s, e, c = r; v = w[s:e].tobytes(); tests += 1
            bad += tab.setdefault(c, v) != v
            if w is K:
                assert e - s >= F(4, 3) ** d - 1 and e <= F(5, 3) ** d * (x + F(5, 2))
    return tests, bad
K = word(N); PK = sums(K)
assert bytes(K[:12]) == bytes([1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2])
print("2. Lemma 8.1 on K: tests, failures", *decided(K, PK, 3000, 14))
Z = K.copy(); Z[100::101] = 3 - Z[100::101]
print("   the same on a perturbed word: tests, failures", *decided(Z, sums(Z), 3000, 14))
# 3. Lemma 8.2: pairs of cuts among 0..2^D with the same first D entries.
def depth(x, y):
    d = 0
    while (x ^ y) & 1 == 0:
        x, y = int(PK[x]), int(PK[y]); d += 1
    return d
print("3. pairs among the cuts 0..2^D with equal first D entries, first different entry d >= D")
for D in range(1, 13):
    cls = {}; pairs = 0; best = None
    for y in range(2 ** D + 1):
        c = images(PK, y, D)[2]
        if c in cls:
            x = cls[c]
            try: d = depth(x, y)
            except IndexError: d = None
            r, q = (images(PK, x, d + 1), images(PK, y, d + 1)) if d is not None else (None, None)
            if q is not None:
                (s, e, _), (t, f, _) = r, q; L = e - s
                assert d >= D and f - t == L and L >= F(4, 3) ** (d + 1) - 1 and np.all(K[s:e] + K[t:f] == 3)
                pairs += 1
                if best is None or f < best[1]: best = (L, f, x, y, d)
        cls[c] = y
    L, f, x, y, d = best
    for b in (F(149, 100), F(3, 2), F(151, 100), F(31, 20)):    # R_f(b) >= L|b - 3/2|, in integers
        g = b.denominator * PK[:f + 1] - b.numerator * np.arange(f + 1)
        assert int(g.max() - g.min()) >= L * abs(b - F(3, 2)) * b.denominator
    print("   D=%d pairs tested %d; earliest: x=%d y=%d d=%d L=%d N=%d" % (D, pairs, x, y, d, L, f))
# 4. Distinct initial segments of columns among the first M cuts.
print("4. first M cuts: number of distinct initial segments of length k of their columns")
for m, k in ((8, 24), (10, 22), (12, 20), (14, 16)):
    z = np.arange(1 << m); c = np.zeros(1 << m, dtype=np.int64)
    for j in range(k): c |= (z & 1) << j; z = PK[z] if j < k - 1 else z
    print("   M=2^%d k=%d: %d" % (m, k, len(np.unique(c))))
# 5. Control over {1,3}: all partial sums P(x) have the parity of x, so there are two columns.
O = word(1 << 20, 3); PO = sums(O); n = np.arange(len(PO))
assert np.all((PO - n) % 2 == 0)
beta = float(np.count_nonzero(O == 3)) / len(O)
r = np.concatenate(([0], np.cumsum(O == 3))) - beta * n
print("5. {1,3}: two columns; share of 3s in 2^20 letters %.5f, range of the error %.2f (floating point)" % (beta, r.max() - r.min()))
