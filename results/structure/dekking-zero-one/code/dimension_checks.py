# Checks for Sections 11.1, 11.5 and 11.7, standard-library Python 3, exact rationals unless stated.
#   A  tower lengths L_{j+1}(u) by direct run-length expansion == first-return recursion (10.10);
#      rho-invariance; sum over |u| = j equals 2*3^j
#   B  the reference law beta_r: oriented prefix masses (11.4) have state marginal nu (Theorem 16(b))
#   C  closed form (11.6) for H(I | x_m) against the direct sum (floating point)
#   D  the root split (11.12) of delta_n, exactly
#   E  the renewal identity (R) and formula (11.13), exactly
#   F  the masses of the boundary prefixes 1^{n-1}2 and 1^n under the (x, w) pairing (both (3/2)3^{-n})
#   G  the two members of a state carry distinct first labels (k, i)
#   H  vertices of the domain and the maxima 5/18, 53/151 of the potentials (11.23), exactly;
#      a deterministic grid check of (11.23) with skewed signs and perturbed ratios (floating point)
#   K  the constants of Section 11.0: E_*, E_0 (exact rational brackets) and the ratio bounds
# Usage: python3 -I code/dimension_checks.py [NMAX]     (default NMAX = 12, about one second)
import sys, math
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12

def C(w): return tuple(3 - a for a in w)

@lru_cache(maxsize=None)
def g(a, w):                          # g_a(i u) = (3-i) g_i^a(u)
    if not w: return ()
    i, u = w[0], w[1:]
    v = u
    for _ in range(a): v = g(i, v)
    return (3 - i,) + v

def rho(w):                           # rho(i u) = i C g_i^2(u)
    if not w: return ()
    i, u = w[0], w[1:]
    return (i,) + C(g(i, g(i, u)))

def words(n):
    if n == 0: yield (); return
    for w in words(n - 1):
        yield w + (1,); yield w + (2,)

@lru_cache(maxsize=None)
def rows(u):                          # rows of the expansion of a 2 with orientation ray u
    A = [2]; out = [A]
    for s in range(len(u) + 1):
        col = u[s] if s < len(u) else 1
        B = []
        for a in A:
            B += [col] * a; col = 3 - col
        A = B; out.append(A)
    return out

def k_of(w):
    for t, a in enumerate(w):
        if a == 2: return t + 1
    return None

T = {}
for j in range(0, NMAX + 1):
    for u in words(j):
        T[u] = len(rows(u)[j + 1])    # L_{j+1}(u)
ok = True
for j in range(1, NMAX + 1):
    s = 0
    for u in words(j):
        tot = 0
        for w in (u, rho(u)):
            k = k_of(w)
            tot += 1 if k is None else T[w[k:]]
        ok &= (tot == T[u]); ok &= (T[rho(u)] == T[u]); s += T[u]
    ok &= (s == 2 * 3 ** j)
print("A  direct expansion = recursion (10.10), rho-invariance, sum 2*3^j, j<=%d:" % NMAX, ok)

def nut(p): return Fr(T[p], 2 * 3 ** len(p))          # nu~[p], (10.9)

def beta(w):                                          # beta_r on oriented prefixes, (11.4)
    m = len(w); k = k_of(w)
    if k is None: return Fr(1, 3 ** m)
    u = w[k:]
    if len(u) == 0: return Fr(2, 3 ** k)
    return Fr(1, 3 ** k) * 2 * nut(u)
okB = True
for m in range(2, NMAX + 1):
    for w in words(m):
        okB &= (beta(w) + beta(rho(w)) == 2 * nut(w))
print("B  beta_r (11.4) has state marginal nu, m<=%d:" % NMAX, okB)

def ent(ps): return -math.fsum(float(p) * math.log(float(p)) for p in ps if p)
G = {0: 0.0}
for j in range(1, NMAX + 1): G[j] = ent(nut(p) for p in words(j))
L2, L3 = math.log(2), math.log(3)
worst = 0.0
print("C  m   H(I|x_m) direct       closed form (11.6)    d_m - log 2")
for m in range(2, NMAX + 1):
    h = 0.0; terms = []
    for w in words(m):
        b = beta(w); tot = b + beta(rho(w))
        terms.append(-float(b) * math.log(float(b / tot)))
    h = math.fsum(terms)
    f = math.fsum([2 * 3.0 ** (-k) * (k * L3 - L2 + G[m - k]) for k in range(1, m)]
                  + [2 * 3.0 ** (-m) * (m * L3 - L2), 3.0 ** (-m) * m * L3, -(G[m] - L2)])
    worst = max(worst, abs(h - f))
    print("   %2d  %.15f  %.15f  %.3e" % (m, h, f, L3 - 2 * h / 3 - L2))
print("C  max |direct - closed form| < 1e-12:", worst < 1e-12)

def Lfun(n, y): return 1 if n == 0 else T[y[:n - 1]]
def delta(n, y):
    Ln = Lfun(n, y); Ln1 = T[y[:n]]
    return Fr(2 * Ln1 - 3 * Ln, 3 * Ln)
u = {0: Fr(1, 9)}; Vs = {}; okD = True; okE = True; okF = True; S = Fr(1, 9)
print("E  n   u_n                      V_n")
for n in range(1, NMAX):
    un = Fr(0); Vn = Fr(0); mass12 = Fr(0); mass11 = Fr(0)
    for x in words(n):
        wx = Fr(Lfun(n, x), 2 * 3 ** (n - 1)) / 2
        parts = []
        for w in (x, rho(x)):
            k = k_of(w)
            if k is None: parts.append((Fr(1), Fr(-1, 3), w))
            else:
                y = w[k:]; parts.append((Fr(Lfun(n - k, y)), delta(n - k, y) if n - k > 0 else Fr(1, 3), w))
        tot = sum(p[0] for p in parts)
        okD &= (tot == Lfun(n, x))
        p0, p1 = parts[0][0] / tot, parts[1][0] / tot
        okD &= (delta(n, x) == p0 * parts[0][1] + p1 * parts[1][1])
        un += wx * delta(n, x) ** 2
        Vn += wx * p0 * p1 * (parts[0][1] - parts[1][1]) ** 2
        for (Lw, dw, w), pw in zip(parts, (p0, p1)):
            if w == (1,) * (n - 1) + (2,): mass12 += wx * pw
            if w == (1,) * n: mass11 += wx * pw
    u[n] = un; Vs[n] = Vn
    rhs = sum(Fr(2, 3 ** k) * u[n - k] for k in range(1, n + 1)) + Fr(1, 9 * 3 ** n) - Vn
    S = un + S / 3
    okE &= (rhs == un) and (S == Fr(1, 6) - Fr(1, 18 * 3 ** n) - sum(Vs.values()))
    okF &= (mass12 == Fr(3, 2) / 3 ** n) and (mass11 == Fr(3, 2) / 3 ** n)
    print("   %2d  %.15e  %.15e" % (n, float(un), float(Vn)))
print("D  root split exact for all x, n<%d:" % NMAX, okD)
print("E  (R) and (11.13) exact, n<%d:" % NMAX, okE)
print("F  boundary masses (3/2)3^-n for 1^(n-1)2 and 1^n, n<%d:" % NMAX, okF)

okG = True
for m in range(3, NMAX + 1):
    for w in words(m):
        lab = []
        for v in (w, rho(w)):
            k = k_of(v)
            lab.append((k, v[k + 1]) if (k is not None and k + 1 < m) else (k, None))
        if None not in (lab[0][1], lab[1][1]) and lab[0][0] is not None and lab[1][0] is not None:
            okG &= (lab[0] != lab[1])
        if w[0] == 2: okG &= (lab[0][0] == 1 and lab[1][0] == 1)
print("G  distinct first labels on the two members of a state, m<=%d:" % NMAX, okG)

# ---- H: the potentials of (11.23)
r0 = Fr(2, 3)
base = [((0, -1, 0), 0), ((-1, 1, 0), 0), ((1, 0, 0), 1), ((0, 0, -1), 0), ((r0, 0, 1), 1)]
cuts = [((0, -r0, 1), 0), ((0, r0, -1), 0)]
def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
def solve3(A, b):
    d = det3(A)
    if d == 0: return None
    out = []
    for c in range(3):
        M = [[(b[r] if cc == c else A[r][cc]) for cc in range(3)] for r in range(3)]
        out.append(Fr(det3(M)) / d)
    return tuple(out)
def verts(cons):
    V = set()
    for tri in combinations(cons, 3):
        p = solve3([[Fr(a) for a in c[0]] for c in tri], [Fr(c[1]) for c in tri])
        if p is None: continue
        if all(sum(Fr(a) * v for a, v in zip(c[0], p)) <= c[1] for c in cons): V.add(p)
    return V
V = set()
for cut in cuts: V |= verts(base + [cut])
print("H  vertices (m,l,x):", sorted(tuple(str(c) for c in v) for v in V))
def f(P, m, l, x, det):
    a, b1, e = P
    s = (1 - e) * x * x - a * x + a * m + (b1 - a * r0) * l + e * (1 - r0 * r0) * l * l
    return s - b1 * abs(x - r0 * l) + 2 * e * r0 * x * l if det else s - b1 * max(x, r0 * l)
P1 = (Fr(5, 18), Fr(5, 18), Fr(1, 6)); P2 = (Fr(53, 151), Fr(17, 151), Fr(28, 151))
for name, P, det, bound in (("P1 fair sign ", P1, False, Fr(5, 18)), ("P2 worst sign", P2, True, Fr(53, 151))):
    vals = {v: f(P, *v, det) for v in V}; mx = max(vals.values())
    print("H  %s: max %s (= %s: %s), attained at %s" % (name, mx, bound, mx == bound,
          sorted(tuple(str(c) for c in v) for v in V if vals[v] == mx)))
print("H  e = 28/151 <= 1 - r0^2 = 5/9:", Fr(28, 151) <= 1 - r0 * r0)
A = 1 / 20000.0; ok1 = ok2 = True; npts = 0; N = 30
for im, il, ix in product(range(N + 1), repeat=3):
    m, l, x = im / N, il / N, ix / N
    if l > m or x + 2 / 3 * m > 1: continue
    for r in (2 / 3 - A, 2 / 3, 2 / 3 + A):
        vals = {}
        for P, key in ((P1, 1), (P2, 2)):
            a, b1, e = (float(c) for c in P)
            Mn = x + r * l
            vals[key] = [x * x + a * m + b1 * l + e * l * l - (a * Mn + b1 * H + e * H * H)
                         for H in (abs(x + r * l), abs(-x + r * l))]
        for t in range(-10, 11):
            tau = t / 10
            for sgn in (1, -1):
                v0, v1 = vals[1] if sgn == 1 else vals[1][::-1]
                ok1 &= (1 + tau) / 2 * v0 + (1 - tau) / 2 * v1 <= 5 / 18 + 8 * A / 9 + 2 / 9 * abs(tau) + 1e-12
        ok2 &= max(vals[2]) <= 53 / 151 + A + 1e-12
        npts += 1
print("H  grid check of (11.23), %d points x 3 ratios: fair/skewed %s, worst sign %s" % (npts, ok1, ok2))

# ---- K: constants
A = Fr(1, 20000); B = A * Fr(2001, 2000)
Ulo, Uhi = B, B / (1 - B * B)                 # B <= atanh B <= B/(1-B^2)
Cst = Fr(5, 18) + 8 * A / 9 + 2 * B / 9; Cdet = Fr(53, 151) + A
Elo, Ehi = Cst * Ulo ** 2 / 2, Cst * Uhi ** 2 / 2
E0hi = (Fr(5, 18) + 8 * A / 9) * Uhi ** 2 / 2
print("K  C_* = %.12f < C_det = %.12f: %s" % (float(Cst), float(Cdet), Cst < Cdet))
print("K  %.6e <= E_* <= %.6e; E_* < 3.48e-10: %s; E_* < 4e-10: %s" % (float(Elo), float(Ehi),
      Ehi < Fr(348, 10 ** 12), Ehi < Fr(4, 10 ** 10)))
print("K  E_0 <= %.6e < E_*: %s" % (float(E0hi), E0hi < Elo))
rr = 2 / (3 - 4 * A)
print("K  sum_{i<=14} (2/(3-4A))^i = %.6f < 3: %s" % (float(sum(rr ** i for i in range(15))), sum(rr ** i for i in range(15)) < 3))
x1 = (A / B) * (1 - A) / (1 - 3 * A); x2 = (A / B) * (1 + A) / (1 - 3 * A)
print("K  (A/B)(1-A)/(1-3A) = %.6f, (A/B)(1+A)/(1-3A) = %.6f, both < 1: %s" % (float(x1), float(x2), x1 < 1 and x2 < 1))
print("K  restoring cost a+b1+2e: P1 %s, P2 %s <= 1: %s" % (2 * Fr(5, 18) + Fr(1, 3), Fr(53 + 17 + 56, 151), Fr(126, 151) <= 1))
print("K  log 2/(log(3/2) - 4e-10) = %.6f < 2" % (math.log(2) / (math.log(1.5) - 4e-10)))
