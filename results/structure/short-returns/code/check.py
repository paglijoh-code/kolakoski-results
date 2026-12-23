# Exact checks for NOTE.md (integers and fractions only; Python 3, standard library). No proof depends on them.
import itertools, random
from fractions import Fraction as F
from collections import defaultdict

def I(c, w):
    out = []
    for z in w:
        out += [c] * z
        c = 3 - c
    return out

def rows(V, s):                       # W_0, ..., W_len(s)
    R = [list(V)]
    for c in s:
        R.append(I(c, R[-1]))
    return R

def cross(V, s):                      # g_n(V)s
    W, out = list(V), []
    for c in s:
        out.append(c if len(W) % 2 == 0 else 3 - c)
        W = I(c, W)
    return tuple(out)

def v2(x):
    return (x & -x).bit_length() - 1 if x else 10**9

def cols(n):
    return itertools.product((1, 2), repeat=n)

rng = random.Random(1)
def smooth_words(count, maxlen):      # factors of expansions of a 2, so smooth
    for _ in range(count):
        r = [2]
        while len(r) < 200:
            r = I(rng.choice((1, 2)), r)
        a = rng.randrange(0, 150)
        yield r[a:a + rng.randint(1, maxlen)]

# 1. crossing 22, and the case 1212
ok = all(cross((2, 2), s) == s[:3] + (3 - s[3],) for s in cols(4))
print("1. crossing 22 changes exactly entry 4 of every column of height 4:", ok)
print("   crossing 1212 fixes (2,1,1,1):", cross((1, 2, 1, 2), (2, 1, 1, 1)) == (2, 1, 1, 1))

# 2. (1.3), (1.4)
ok = True
for n in range(1, 11):
    tot = 0
    for c in (1, 2):
        L = [len(rows((c,), s)[-1]) for s in cols(n)]
        ok &= sum(L) == 2 * c * 3**(n - 1) and all((2 * x + 3) * 3**n <= 5 * 5**n for x in L)
        tot += sum(L)
    ok &= tot == 2 * 3**n
print("2. sums (1.3) and length bound (1.4), n <= 10:", ok)

# 3. the primitive in the proof of Lemma B
G = lambda a, c: (a // 2 + a * (1 + (c == 2))) % 2
print("3. primitive on the eight pairs (a,c):", all((G((a + 1) % 4, 3 - c) + G(a, c)) % 2 == (c == 2) for a in range(4) for c in (1, 2)))

# 4. Claims 1 and 2 of Section 6, every tile of height 2n
for n in (1, 2, 3):
    mass, marg, ok, pairs, copies = defaultdict(F), defaultdict(F), True, 0, 0
    for a in (1, 2):
        for w in cols(n):
            U = rows((a,), w)[-1]
            for s in cols(n):
                t = rows((a,), w + s)[-1]
                x = [cross(U[:i], s) for i in range(len(U))]
                cells = [rows((U[i],), x[i])[-1] for i in range(len(U))]
                ok &= sum(cells, []) == t
                PH = F(len(t), 2 * 9**n)
                for i in range(len(U)):
                    mass[a, w, i, x[i]] += PH * F(len(cells[i]), len(t))
                    marg[a, w, i] += PH * F(len(cells[i]), len(t))
                    for j in range(i + 1, len(U)):
                        pairs += 1
                        same = (U[i], x[i]) == (U[j], x[j])
                        copies += same
                        ok &= same == (U[i] == U[j] and cross(U[i:j], x[i]) == x[i])
    for (a, w, i, x), m in mass.items():
        ok &= m == F(len(rows((rows((a,), w)[-1][i],), x)[-1]), 2 * 9**n)
    for (a, w, i), m in marg.items():
        ok &= m == F(rows((a,), w)[-1][i], 3**(n + 1))
    ok &= sum(mass.values()) == 1 and len(mass) == 2**n * len(marg)
    print("4. n = %d: cells, law (6.3), its marginal and copies:" % n, ok, "(%d pairs of cells, %d of equal type)" % (pairs, copies))

# 4b. Claim 2 on longer rows U and low columns, where copies do occur
ok, pairs, copies = True, 0, 0
for U in list(smooth_words(12, 40)):
    for n in (1, 2, 3, 4):
        for s in cols(n):
            x = [cross(U[:i], s) for i in range(len(U))]
            for i in range(len(U)):
                for j in range(i + 1, len(U)):
                    same = (U[i], x[i]) == (U[j], x[j])
                    pairs += 1; copies += same
                    ok &= same == (U[i] == U[j] and cross(U[i:j], x[i]) == x[i]) and (not same or (j - i) % 2 == 0)
print("4. Claim 2 on longer rows, n <= 4:", ok, "(%d pairs of cells, %d of equal type)" % (pairs, copies))

# 5. Lemma 8 and Proposition 10
d = lambda w: sum(z if i % 2 == 0 else -z for i, z in enumerate(w))
def g(w):
    e, tot = 1, 0
    for z in w:
        if z == 2: e = -e
        else: tot += e
    return tot
ok, cases, second = True, 0, 0
words = list(smooth_words(300, 40)) + [list(w) for r in range(1, 8) for w in itertools.product((1, 2), repeat=r)]
for V in words:
    for m in range(1, 5):
        for s in ([rng.choice((1, 2)) for _ in range(m + 1)] for _ in range(3)):
            q = s[:]; q[m - 1] = 3 - q[m - 1]
            R, Q = rows(V, s), rows(V, q)
            L = [len(r) for r in R] + [sum(R[-1])]; M = [len(r) for r in Q] + [sum(Q[-1])]
            w, sm, sn = R[m - 1], 2 * s[m - 1] - 3, 2 * s[m] - 3
            ok &= 2 * L[m + 1] == 3 * L[m] + sm * d(w)
            if L[m] % 2: continue
            cases += 1; k = v2(L[m])
            ok &= L[m] == M[m] and 2 * (L[m + 2] + M[m + 2]) == 9 * L[m]
            ok &= 4 * L[m + 2] == 9 * L[m] + sm * (3 * d(w) + sn * g(w))
            ok &= 2 * d(R[m]) == sm * g(w)
            x, y = sorted((v2(L[m + 2]), v2(M[m + 2])))
            sec = x == k - 1 and y >= k
            ok &= sec or (x == y and x <= k - 2)
            ok &= sec == (v2(3 * d(w) + sn * g(w)) == k); second += sec
            x, y = sorted((v2(L[m + 1]), v2(M[m + 1])))
            ok &= (y > k) == (v2(d(w)) == k) and (y <= k or x == k)
print("5. Lemma 8 and Proposition 10:", ok, "(%d cases, second case of Lemma 8 in %d)" % (cases, second))

# 6. Theorem 3 by enumeration, with the exponent max(0, ceil((q-1)/(2a)) - 1) of its proof for q low levels
ok, tests, alive_total, worst = True, 0, 0, F(0)
tw = [([2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2], 11), ([1, 2, 1, 2], 9), ([1, 1, 2, 1, 2, 1, 2, 2, 1, 1], 11)]
tw += [(V, 8) for V in smooth_words(60, 24) if len(V) % 2 == 0]
for V, n in tw:
    H = defaultdict(int)
    for s in cols(n - 1):
        L = [len(r) for r in rows(V, s)]
        if any(x % 2 for x in L): continue
        alive_total += 1
        for a in (1, 2, 3): H[a, sum(v2(x) <= a for x in L)] += 1
    for a in (1, 2, 3):
        for q in range(1, n + 1):
            pr = F(sum(H[a, z] for z in range(q, n + 1)), 2**(n - 1))
            k = max(0, -(-(q - 1) // (2 * a)) - 1)
            bd = (1 - F(1, 2**a))**k
            ok &= pr <= bd; tests += 1; worst = max(worst, pr / bd)
print("6. Theorem 3 on small words:", ok, "(%d inequalities, %d living columns, largest quotient %.4f)" % (tests, alive_total, float(worst)))

# 7. Proposition 12: every sign sequence of the construction, A = 8
def nearest(x4, p):                   # multiple of p nearest to x4/4, the smaller one in a tie
    z = (x4 // (4 * p)) * p
    return z if 2 * (x4 - 4 * z) <= 4 * p else z + p
for K, beta, T in ((18, F(1, 4), 14), (20, F(1, 8), 14), (24, F(1, 100), 14)):
    A, ok = 8, True
    level = {(2**K, 0): 1}            # (length at an even level, already bad) -> number of sign sequences
    for t in range(T):
        new = defaultdict(int)
        for (l, bad), cnt in level.items():
            if bad: new[l, 1] += 2 * cnt; continue
            p = 1
            while 2 * p <= beta * l / 4: p *= 2
            z = nearest(9 * l, p); E = abs(2 * z - 9 * l // 2); L1 = 3 * l // 2
            ok &= l % 2 == 0 and p <= beta * l / 4 and E <= beta * L1 and L1 % 2**A == 0
            ok &= (3 * L1 + E) % 2 == 0 and {(3 * L1 + E) // 2, (3 * L1 - E) // 2} == {z, 9 * l // 2 - z}
            ok &= z % p == 0 and v2(9 * l // 2 - z) >= min(v2(p), v2(l) - 1) and min(z, 9 * l // 2 - z) >= 2 * l
            for x in (z, 9 * l // 2 - z): new[x, int(v2(x) <= A)] += cnt
        level = new
    dead = F(sum(c for (l, b), c in level.items() if b), 2**T)
    bound = F(2**(A + 4), 2**K) / beta
    print("7. K = %d, beta = %s, %d double steps: rules hold: %s; share that falls to exponent <= 8: %s <= %s: %s" % (K, beta, T, ok, dead, bound, dead <= bound))

# 8. Proposition 6: identity (5.3), and "change of row", on finite systems.
#    Top row: a mixture of periodic rows, invariant under exchange of letters; fair columns. Components are cycles.
def cycles(per, n):
    P, seen, out = len(per), set(), []
    for st in ((i, s) for i in range(P) for s in cols(n)):
        if st in seen: continue
        cyc = []
        while st not in seen:
            seen.add(st); cyc.append(st)
            i, s = st; st = ((i + 1) % P, cross((per[i],), s))
        out.append(cyc)
    return out
def freqs(per, cyc):
    f = defaultdict(F)
    for i, s in cyc: f[(per[i],) + s] += F(1, len(cyc))
    return f
ms = set()                            # the conditional probabilities m that occur
def model(tops, n):
    """tops: list of (periodic word, weight).  Returns the identity (5.3) and the comparison B_n = A_n."""
    good, AA, BB = True, defaultdict(F), defaultdict(F)
    for per, wt in tops:
        P = len(per); size = P * 2**(n + 1)
        low = {}
        for cyc in cycles(per, n):
            f = freqs(per, cyc)
            for st in cyc: low[st] = f[(per[st[0]],) + st[1]]
        for i in range(P):            # A_n: site law of the row at depth n; B_n: the same row seen from a site one row lower
            for s in cols(n):
                R = rows((per[i],), s)[-1]
                AA[low[i, s]] += wt * F(len(R), P * 2**n) * F(3, 2)
                BB[low[i, s]] += wt * F(sum(R), P * 2**n)
        for cyc in cycles(per, n + 1):
            f = freqs(per, cyc)
            site = defaultdict(F)     # mass of (v, position i in the parent cell, letter x_0)
            for i, s in cyc:
                W = rows((per[i],), s)[-2]
                for pos, z in enumerate(W):
                    site[(per[i],) + s[:-1], pos, s[-1] if pos % 2 == 0 else 3 - s[-1]] += z
            for (v, pos, x0), m in site.items():
                u = x0 if pos % 2 == 0 else 3 - x0
                tot = m + site.get((v, pos, 3 - x0), 0)
                ms.add(F(m) / tot)
                good &= F(m) / tot == f[v + (u,)] / (f[v + (1,)] + f[v + (2,)])
                i, s = next((i, s) for i, s in cyc if (per[i],) + s == v + (u,))
                good &= f[v + (1,)] + f[v + (2,)] == low[i, s[:-1]]
    return good, AA == BB
flip = lambda w: [3 - z for z in w]
for name, base in (("1", [1]), ("112", [1, 1, 2]), ("11212", [1, 1, 2, 1, 2]), ("1221121", [1, 2, 2, 1, 1, 2, 1])):
    res = [model([(base, F(1, 2)), (flip(base), F(1, 2))], n) for n in range(1, 5)]
    print("8. top row (%s) and its exchange, n = 1..4: (5.3): %s; A_n = B_n: %s" % (name, all(r[0] for r in res), all(r[1] for r in res)))

# Kac's lemma (5.11) and Theorem R(a) on the same systems: mean of the j-th return, by sites, given component and type, is j/f; mean of log2(tau) <= A_n
def returns(tops, n):
    good, mt, A = True, 0.0, 0.0
    for per, wt in tops:
        for cyc in cycles(per, n):
            f = freqs(per, cyc); at = defaultdict(list); N = len(cyc)
            for k, (i, s) in enumerate(cyc): at[(per[i],) + s].append(k)
            for v, ks in at.items():
                m = len(ks); L = len(rows(v[:1], v[1:])[-1]); w = wt * F(L, len(per) * 2**n)
                for j in (1, 2, 3):
                    tau = [ks[(a + j) % m] + N * ((a + j) // m) - ks[a] for a in range(m)]
                    good &= F(sum(tau), m) == j / f[v]
                    if j == 1: mt += sum(float(w) * log2(z) for z in tau)
                A += float(w) * m * log2(1 / f[v])
    return good and mt <= A + 1e-9
from math import log2
print("8. mean return (5.11) for j = 1, 2, 3, and Theorem R(a), on these systems:",
      all(returns([(b, F(1, 2)), (flip(b), F(1, 2))], n) for b in ([1], [1, 1, 2], [1, 1, 2, 1, 2], [1, 2, 2, 1, 1, 2, 1]) for n in range(1, 7)))
print("   conditional probabilities that occur:", ", ".join(str(z) for z in sorted(ms)))

# 9. constants of Corollary 9 (1 - z <= exp(-z)) and of Proposition 11
from math import log2
E10 = F(1, 10**10)
r = lambda a, rho: rho / (2 * a * 2**a)
print("9. constants:", F(348, 100) < F(35, 10), r(24, F(1, 2)) > F(62, 10) * E10, r(8, F(15, 10**7)) > F(366, 100) * E10, r(10, F(1, 10**5)) > F(48, 10) * E10,
      3**8 < F(10000, F(3, 2)) < 3**9, F(855, 1000) * F(58496, 10**5) > F(1, 2) and F(58496, 10**5) < log2(1.5))

# 10. Proposition D: entropy inside a tile = sum over h of the information of the n-type about the half (floating point logarithms, exact weights)
from math import log2
from itertools import product as prod
from collections import Counter
def ex(w, c):
    o = []
    for z in w: o += [c] * z; c = 3 - c
    return o
def cells(c, s, n):
    h, w = len(s), [c]
    for u in s[:h - n]: w = ex(w, u)
    col, out = list(s[h - n:]), []
    for z in w:
        out.append((z, tuple(col)))
        v, new = [z], []
        for u in col: new.append(u if len(v) % 2 == 0 else 3 - u); v = ex(v, u)
        col = new
    return out
def Len(t):
    w = [t[0]]
    for u in t[1]: w = ex(w, u)
    return len(w)
def ent(c):
    s = sum(c.values()); return -sum(z / s * log2(z / s) for z in c.values())
for n, H in ((1, 2), (2, 4), (3, 6), (4, 8), (5, 10), (6, 12), (2, 7)):
    E, info, two = {}, {}, {}
    M = {(c, s): Len((c, s)) for c in (1, 2) for s in prod((1, 2), repeat=n)}
    for h in range(n, H + 1):
        E[h] = info[h] = two[h] = 0.0
        for c in (1, 2):
            for s in prod((1, 2), repeat=h):
                cs = cells(c, s, n); C = Counter()
                for u in cs: C[u] += M[u]
                T = sum(C.values()); P = T / (2 * 3**h); E[h] += P * ent(C)
                if h > n and c == 2:
                    k = len(cells(s[0], s[1:], n)); A, B = Counter(), Counter()
                    for u in cs[:k]: A[u] += M[u]
                    for u in cs[k:]: B[u] += M[u]
                    lam = sum(A.values()) / T
                    info[h] += P * (ent(C) - lam * ent(A) - (1 - lam) * ent(B))
                    two[h] += P * sum(z for u, z in C.items() if u in A and u in B) / T
    print("10. n = %d, H = %d: (5.6): %s; mean probability that the type is in both halves: %.4f"
          % (n, H, abs(E[H] - sum(info.values())) < 1e-9, sum(two.values()) / (H - n)))

# 11. Theorem U(a): entropy >= mean of log2(L_k / L_n), k = min(rho_n - 1, H) (floating point logarithms); U(n,r) exactly
for n, H in ((1, 2), (2, 4), (3, 6), (4, 8), (5, 10), (6, 12), (1, 7), (2, 7), (3, 9)):
    M = {(c, s): Len((c, s)) for c in (1, 2) for s in prod((1, 2), repeat=n)}
    low = E = 0.0; U = [0] * (H - n + 1); ok = True
    for c in (1, 2):
        for s in prod((1, 2), repeat=H):
            cs = cells(c, s, n); T = sum(M[u] for u in cs); C = Counter()
            for u in cs: C[u] += M[u]
            E += T * ent(C)
            # below[k]: for each letter of row k (height H - k) the number of n-cells below it
            rows = [[c]]
            for u in s[:H - n]: rows.append(ex(rows[-1], u))
            below = [[1] * len(rows[-1])]
            for row in rows[-2::-1]:
                it = iter(below[0]); below.insert(0, [sum(next(it) for _ in range(z)) for z in row])
            ok &= sum(below[0]) == len(cs)
            last = [M[u] for u in cs]                   # length of the largest cell in which the type of cell i is unique
            alive = [True] * len(cs)
            for h in range(n + 1, H + 1):
                p = 0
                for m in below[H - h]:
                    B = Counter(cs[p:p + m]); S = sum(M[u] for u in cs[p:p + m])
                    for i in range(p, p + m):
                        one = B[cs[i]] == 1; ok &= alive[i] or not one; alive[i] = one
                        if one: last[i] = S; U[h - n] += M[cs[i]]
                    p += m
                ok &= p == len(cs)
            low += sum(M[u] * log2(b / M[u]) for u, b in zip(cs, last))
    N = 2 * 3**H; E /= N; low /= N
    print("11. n = %d, H = %d: Theorem U(a): %s; entropy/n %.4f, bound/n %.4f; U(n,H-n) = %s = %.4f"
          % (n, H, ok and E >= low - 1e-9, E / n, low / n, F(U[-1], N), U[-1] / N))
