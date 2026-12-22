# Checks for Section 11 (the free energy of old permutations).  Exact arithmetic except in Part 2.
# The group is built from s and x = (A, B), A = sx, B = sx^2, as permutations of strings (first bit most significant).
# Part 1: Theorem Q(a).  Part 2: Theorem Q(b), (c) by full sums over signs.  Part 3: Proposition 5, k <= 2.
# Part 4: Lemma 14(a) against full lists of G_n.  Part 5: Lemma 14(d) at depth 4 in G_6.
from collections import Counter
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import product
import random
import numpy as np
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "ok" if c else "FAIL"

def gens(n):
    if n == 0: return np.zeros(1, dtype=np.int64), np.zeros(1, dtype=np.int64)
    s1, x1 = gens(n - 1); h = 1 << (n - 1)
    return np.arange(2 * h) ^ h, np.concatenate([s1[x1], h + s1[x1[x1]]])

def swaps(g, n, d):
    """swap bits of g in G_n at the vertices of depth d < n"""
    return (g[np.arange(1 << d) << (n - d)] >> (n - d - 1)) & 1

def lifts(L):
    """one lift in G_{L+1} for each element of G_L, and generators (as bit patterns at depth L) of the image of S_L"""
    n = L + 1; S = gens(n); e = np.arange(1 << n); key = lambda g: (g[::2] >> 1).tobytes()
    seen = {key(e): e}; todo = [e]; pats = set()
    while todo:
        g = todo.pop()
        for a in S:
            h = a[g]; k = key(h)
            if k in seen: pats.add(tuple(swaps(h, n, L) ^ swaps(seen[k], n, L)))     # h = old.k, k in S_L
            else: seen[k] = h; todo.append(h)
    return list(seen.values()), pats

def span(pats):
    basis = []
    for p in pats:
        v = int("".join(map(str, p)), 2)
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v); basis.sort(reverse=True)
    return basis

def diamond(m):
    """edges (as pairs of vertices) in the order of their addresses, and the number of vertices; ends 0 and 1"""
    if m == 0: return [(0, 1)], 2
    sub, k = diamond(m - 1); edges = []; new = 2
    for i in range(2):
        z = new; new += 1
        for ends in ((0, z), (z, 1)):
            name = {0: ends[0], 1: ends[1]}
            for v in range(2, k): name[v] = new; new += 1
            edges += [(name[a], name[b]) for a, b in sub]
    return edges, new

data = {L: lifts(L) for L in (2, 4, 6)}
print("orders of G_2, G_4, G_6:", [len(data[L][0]) for L in data], " dim V_2, V_4, V_6:", [len(span(data[L][1])) for L in data])

print("PART 1")
count = bad = 0
for g in data[6][0]:
    for d in range(5):                                       # v of depth d, quartet at depth d + 2
        q = swaps(g, 7, d + 2).reshape(-1, 4); up = swaps(g, 7, d + 1).reshape(-1, 2); count += len(q)
        bad += int(((q[:, 0] != q[:, 1]) | (q[:, 2] != q[:, 3])).sum())
        bad += int((up[:, 0] != up[:, 1]).sum()) + int(((q.sum(1) == 2) != (up[:, 0] == 1)).sum())
print(f"patterns (x,x,x',x'), and n_e = 2 iff the bits at v0, v1 are 1: {count} quartets, exceptions {bad} {check(bad == 0)}")

print("PART 2")
rng = random.Random(1)
for m in range(3):
    j = 2 * m + 2; els, pats = data[j]; fibre = [0]
    for b in span(pats): fibre += [x ^ b for x in fibre]
    fibre = np.array([[x >> (2 ** j - 1 - i) & 1 for i in range(2 ** j)] for x in fibre])
    edges, nv = diamond(m); sg = 1 - 2 * np.array(list(product((0, 1), repeat=nv)))
    prod_ = np.array([sg[:, a] * sg[:, b] for a, b in edges]).T
    if m == 2: els = rng.sample(els, 12)
    err = 0.0; good = True
    for g in els:
        c = swaps(g, j + 1, j); eps = 1 - c.reshape(-1, 4).sum(1) / 2; Y4 = (fibre ^ c).sum(1)
        good &= 2 * int(Y4.sum()) == 4 ** (m + 1) * len(Y4)                                        # mean of Y is 4^m/2
        good &= int(((2 * Y4 - 4 ** (m + 1)) ** 2).sum()) == 16 * int((eps != 0).sum()) * len(Y4)  # variance of Y
        for t in (0.7, -1.9, 2.5):
            lhs = np.log(np.mean(np.exp(t * Y4 / 4))); rhs = 4 ** m * t / 2 + np.log(np.mean(np.exp(-t / 2 * (prod_ @ eps))))
            err = max(err, abs(lhs - rhs))
    print(f"m={m}: {len(els)} cosets of {len(fibre)} elements; mean and variance {check(good)}; (b) with error < 1e-11: {check(err < 1e-11)}")

print("PART 3")
def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for k, b in enumerate(q): r[i + k] += a * b
    return tuple(r)
def add(p, q):
    n = max(len(p), len(q)); return tuple((p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n))
@lru_cache(maxsize=None)
def rho(eps):
    """rho_k as a quotient of integer polynomials in tanh(tau/2)"""
    if len(eps) == 1: return (0, -eps[0]), (1,)
    q = len(eps) // 4; r = [rho(eps[i * q:(i + 1) * q]) for i in range(4)]
    n0, d0, n1, d1 = mul(r[0][0], r[1][0]), mul(r[0][1], r[1][1]), mul(r[2][0], r[3][0]), mul(r[2][1], r[3][1])
    return add(mul(n0, d1), mul(n1, d0)), add(mul(d0, d1), mul(n0, n1))
for k in range(3):
    L = 2 * k + 2; els, pats = data[L]; basis = span(pats); pure = zero = opposite = 0
    for g in els:
        c = swaps(g, L + 1, L); v = int("".join(map(str, c)), 2)
        for b in basis: v = min(v, v ^ b)
        pure += v == 0; eps = tuple(int(x) for x in 1 - c.reshape(-1, 4).sum(1) // 2)
        z = not any(rho(eps)[0]); zero += z
        if k and z:
            q = len(eps) // 4; opposite += any(rho(eps[:q])[0]) and any(rho(eps[q:2 * q])[0])
    N = len(els)
    print(f"k={k}: Pr(pure) = {Fr(pure, N)}, 2/|G_{L}| = {Fr(2, N)} {check(Fr(pure, N) == Fr(2, N))}; Pr(K_k = 0) = {Fr(zero, N)};",
          f"zero by cancellation of two nonzero branches: {opposite} of {N}")

print("PART 4")
@lru_cache(maxsize=None)
def law(c, i, dl, r):
    """Counter of the swap bits at depths 0, ..., r-1 for the type (c, i, dl) mod 2^(r-1), by Lemma 14(a)"""
    if r == 1: return Counter({((i,),): 1})
    M = 1 << (r - 1); M1 = M >> 1; cu, cv = (3 * c - dl) % M // 2, (3 * c + dl) % M // 2; out = Counter()
    for t in range(M1):
        if M1 > 1 and (t - cu) % 2: continue
        left = law(cu, c & 1, t, r - 1); right = law(cv, c & 1, (3 - t if c & 1 else -t) % M1, r - 1)
        for p, a in left.items():
            for q, b in right.items(): out[((i,),) + tuple(x + y for x, y in zip(p, q))] += a * b
    return out
def portrait(g, n): return tuple(tuple(swaps(g, n, d).tolist()) for d in range(n))
for r in (2, 4, 6):
    M = 1 << (r - 1); tot = Counter()
    for c, dl, i in product(range(M), range(M), (0, 1)):
        if (c - dl) % 2 == 0: tot.update(law(c, i, dl, r))
    G = {portrait(g >> 1, r) for g in (x[::2] for x in data[r][0])}
    print(f"n={r}: the type process gives {len(tot)} elements, all of G_{r}: {check(set(tot) == G)}, each with the same mass: {check(len(set(tot.values())) == 1)}")

print("PART 5")
P = [[swaps(g, 7, 4), swaps(g, 7, 5)] for g in data[6][0]]
def sec(p, x): return int(p[0][x]), int(p[1][2 * x]), int(p[1][2 * x + 1])
for x, y in ((0, 8), (5, 14), (3, 12)):
    J = Counter((sec(p, x), sec(p, y)) for p in P)
    print(f"sections of depth 2 at the vertices {x:04b}, {y:04b}: independent and uniform on G_2: {check(len(J) == 16 and set(J.values()) == {len(P) // 16})}")
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
