"""Checks for Part II of NOTE.md (the leading constant over {1,3}). Standard library, one core.
Exact integers unless a line says 'float'. No proof rests on this program."""
import math
from itertools import product

# ---- 1. words: P_q, record words W(p), Z = |W|+2, recursion (6) and N(n), formula (8) ----
def P(q, w, a, b):
    o = a + b - q
    out = [q] * a
    c = o
    for x in reversed(w):            # built from the right
        out += [c] * x
        c = a + b - c
    out += [c] * a                   # colour opposite to the first run of E
    return out[::-1]

def level(k, a, b):
    """all (bits in chronological order v1..vk, word)"""
    L = [((), [])]
    for _ in range(k):
        L = [(v + (q,), P(q, w, a, b)) for v, w in L for q in (a, b)]
    return L

bad = tot = 0
for v, w in level(9, 1, 3):
    Z = [2, 4, 8]
    for j in range(2, 9):
        e = v[j - 1] != v[j - 2]
        Z.append(2 * Z[j] + (Z[j - 2] if e else -Z[j - 2]))
    tot += 1
    bad += Z[9] != len(w) + 2
print("recursion on words, k=9:", tot, "histories, failures", bad)

def record(p, a, b):
    w = []
    for q in reversed(p):
        w = P(q, w, a, b)
    return w

def Nwords(nmax, a, b):
    """N(n) = number of n-suffixes of branching pasts, from explicit long records"""
    res = []
    long = {}
    def rec(p):
        w = record(p, a, b)
        if len(w) >= nmax: long[tuple(w[-nmax:])] = 1
        else:
            for q in (a, b): rec(p + (q,))
    rec(())
    return [len({w[nmax - n:] for w in long}) for n in range(1, nmax + 1)]

def G(x):
    """#{sign words w, any length >= 0 : Z_{|w|+2} < x}, {1,3}"""
    c = 0; st = [(8, 4, 2)]
    while st:
        z, y, u = st.pop()
        if z < x:
            c += 1
            st.append((2 * z - u, z, y)); st.append((2 * z + u, z, y))
    return c
Nw = Nwords(40, 1, 3)
print("N(n) = 4 + 4*#{sign words w: Z < n+2} for 3<=n<=40:", all(Nw[n - 1] == 4 + 4 * G(n + 2) for n in range(3, 41)))
print("N(1..12) =", Nw[:12])

# ---- 2. the ratio maps: invariant square and contraction (float, grid) ----
lo, hi = 1.5, 22 / 9
g = [lo + (hi - lo) * i / 12 for i in range(13)]
f = lambda e, r, s: 2 + (2 * e - 1) / (r * s)
vals = [f(e, r, s) for e in (0, 1) for r in g for s in g]
print("float: next ratio in [%.4f, %.4f], square [1.5, 2.4444]" % (min(vals), max(vals)))
pts = [(r, s) for r in g[::2] for s in g[::2]]
rho = lambda p, q: abs(p[0] - q[0]) + abs(p[1] - q[1]) / 2
k = max(rho((f(e, *p), p[0]), (f(e, *q), q[0])) / rho(p, q) for e in (0, 1) for p in pts for q in pts if p != q)
print("float: contraction factor on grid %.4f <= 43/54 = %.4f:" % (k, 43 / 54), k <= 43 / 54)

# ---- 3. transfer operator by Chebyshev collocation (float) ----
M = 9
ch = [math.cos(math.pi * (2 * i + 1) / (2 * M)) for i in range(M)]
node = [(lo + hi) / 2 + (hi - lo) / 2 * c for c in ch]
bw = [(-1) ** i * math.sin(math.pi * (2 * i + 1) / (2 * M)) for i in range(M)]
def lag(x):
    for i, c in enumerate(node):
        if abs(x - c) < 1e-14: return [float(i == j) for j in range(M)]
    t = [bw[i] / (x - node[i]) for i in range(M)]; s = sum(t)
    return [u / s for u in t]
S = [(r, s) for r in node for s in node]
LL = [lag(x) for x in node]
rows = [[(f(e, r, s), [u * v for u in lag(f(e, r, s)) for v in LL[i]]) for e in (0, 1)]
        for i, r in enumerate(node) for s in node]
def eig(d, left=False):
    n = M * M
    A = [[sum(R[e][0] ** -d * R[e][1][j] for e in (0, 1)) for j in range(n)] for R in rows]
    if left: A = [list(c) for c in zip(*A)]
    v = [1.0] * n if not left else [1.0 / n] * n
    for _ in range(45):
        w = [sum(map(lambda x, y: x * y, a, v)) for a in A]
        lam = sum(w) / sum(v)
        v = [x / lam for x in w]
    return lam, v
x0, x1 = 1.0, 1.06
y0, y1 = math.log(eig(x0)[0]), math.log(eig(x1)[0])
for _ in range(5):
    x2 = x1 - y1 * (x1 - x0) / (y1 - y0)
    x0, y0, x1, y1 = x1, y1, x2, math.log(eig(x2)[0])
    if abs(x1 - x0) < 1e-12: break
d = x1
h = eig(d)[1]; nu = eig(d, True)[1]
dot = lambda u, v: sum(x * y for x, y in zip(u, v))
nh = dot(nu, h)
h0 = dot([u * v for u in lag(2.0) for v in lag(2.0)], h)
gam = dot(nu, [sum(R[e][0] ** -d * math.log(R[e][0]) * dot(R[e][1], h) for e in (0, 1)) for R in rows]) / nh
kap = 4 * 8 ** -d * h0 * (sum(nu) / nh) / (d * gam)
print("float: d = %.8f, gamma = %.6f, value of the formula for kappa = %.6f" % (d, gam, kap))

# ---- 4. counts against the limit ----
T = [2 ** 7 * 1.3 ** i for i in range(33)]
T = [int(x) for x in T if x < 6e5]
zs = []
st = [(8, 4, 2)]; X = T[-1] + 2
cnt = [0] * len(T)
import bisect
Tx = [n + 2 for n in T]
while st:
    z, y, u = st.pop()
    if z < X:
        cnt[bisect.bisect_right(Tx, z)] += 1        # first index with n+2 > z
        st.append((2 * z - u, z, y)); st.append((2 * z + u, z, y))
c = 0; out = []
for n, k in zip(T, cnt):
    c += k; out.append((n, (4 + 4 * c) / n ** d))
for n, r in out[::4] + out[-3:]: print("  n=%7d  N/n^d = %.5f" % (n, r))
for i in range(0, len(out), 8):
    blk = [r for _, r in out[i:i + 8]]
    print("  n in [%d,%d]: range %.4f .. %.4f" % (out[i][0], out[min(i + 7, len(out) - 1)][0], min(blk), max(blk)))

# ---- 5. control {2,4} ----
ok = all({len(w) for _, w in level(k, 2, 4)} == {2 * 3 ** k - 2} for k in range(1, 6))
D = math.log(2) / math.log(3)
print("{2,4}: every |W| on level k is 2*3^k-2 (k<=5):", ok)
k = 20; L = 2 * 3 ** k - 2
print("{2,4}: N/n^D at n=L_20, L_20+1: %.4f, %.4f" % (2 ** k / L ** D, 2 ** (k + 1) / (L + 1) ** D))
