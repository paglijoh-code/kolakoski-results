"""Finite checks for the note "Density 1/2 and morphicity of the Kolakoski sequence, under a rate of cancellation".
Standard library only. Lengths and letter counts are exact integers; quotients are floating point,
compared with the tolerance EPS. No proof depends on this program."""
import math, random
from itertools import product
EPS = 1e-9
RHO = 0.892
random.seed(20261223)

def need(cond, what):
    if not cond:
        raise SystemExit("FAILED: " + what)

# ---------------------------------------------------------------- 1. tables for all columns
# A column y = y_1...y_h is stored as an integer with y_1 in the top bit (letter 1 -> 0, letter 2 -> 1).
HM = 16
g1, g2 = [[0]], [[0]]
L2, B2, L1, B1 = [[1]], [[1]], [[1]], [[-1]]     # length and #2 - #1 of the expansion of a 2 / of a 1
for h in range(1, HM + 1):
    half = 1 << (h - 1)
    a1, a2 = g1[-1], g2[-1]
    g1.append([half + a1[u] for u in range(half)] + [a2[u] for u in range(half)])
    g2.append([half + a1[a1[u]] for u in range(half)] + [a2[a2[u]] for u in range(half)])
    P_, Q_, p_, q_ = L2[-1], B2[-1], L1[-1], B1[-1]
    L2.append([p_[u] + p_[a1[u]] for u in range(half)] + [P_[u] + P_[a2[u]] for u in range(half)])
    B2.append([q_[u] + q_[a1[u]] for u in range(half)] + [Q_[u] + Q_[a2[u]] for u in range(half)])
    L1.append(p_ + P_)
    B1.append(q_ + Q_)
psi = [[b / l for b, l in zip(B2[h], L2[h])] for h in range(HM + 1)]
comp = lambda h, y: (1 << h) - 1 - y
letters = lambda h, y: [1 + (y >> (h - 1 - i) & 1) for i in range(h)]

def number(ls):
    n = 0
    for c in ls:
        n = 2 * n + c - 1
    return n

def expand(row, ls):
    for x in ls:
        new = []
        for r in row:
            new += [x] * r
            x = 3 - x
        row = new
    return row

for h in range(9):
    for y in range(1 << h):
        w = expand([2], letters(h, y))
        need(len(w) == L2[h][y] and 2 * sum(w) - 3 * len(w) == B2[h][y], "tables")
        need(expand([2], letters(h, comp(h, g2[h][y]))) == w[::-1], "Lemma 1(a)")
for h in range(1, HM + 1):
    need(all(B2[h][y ^ 1] == -B2[h][y] for y in range(1 << h)), "complementary last rows")
    need(h < 3 or min(L2[h]) >= 2 + (4 / 3) ** (h - 3) - EPS, "Lemma 1(b)")
eta = [0.0] + [max(abs(psi[h][y] - psi[h][comp(h, y)]) for y in range(1 << h)) for h in range(1, HM + 1)]
print("1. all columns up to height %d; e_m, m = 0..%d:" % (HM, HM - 1), " ".join("%.4f" % v for v in eta[1:]))

# ---------------------------------------------------------------- 2. Lemma 2: new first letter, crossing
u2 = u3 = 0.0
for n in range(2, HM + 1):
    half = 1 << (n - 1)
    for v in range(half):
        d = abs(psi[n][g2[n - 1][v]] - psi[n - 1][v])
        need(d <= eta[n] + eta[n - 1] + EPS, "(2.2)")
        u2 = max(u2, d / (eta[n] + eta[n - 1]))
        for j in (0, half):
            need(abs(psi[n][j + v] - psi[n - 1][v]) <= eta[n] + 2 * eta[n - 1] + EPS, "(2.3)")
for n in range(1, HM - 1):
    A = 5 * eta[n] + 5 * eta[n + 1] + 2 * eta[n + 2]
    for g in (g1[n], g2[n]):
        d = max(abs(psi[n][g[y]] - psi[n][y]) for y in range(1 << n))
        need(d <= A + EPS, "(2.4)")
        u3 = max(u3, d / A)
print("2. Lemma 2 for all columns; largest share used of (2.2) %.3f, of (2.4) %.3f" % (u2, u3))

# ---------------------------------------------------------------- 3. waiting letters
def fstar(h, lo):
    s = best = 0.0
    for n, t in enumerate(range(h, lo - 1, -1), 1):
        s += eta[t]
        best = max(best, s / n)
    return best

cnt = 0
use = dict.fromkeys(("(2.5)", "(2.6)", "(3.3)", "(3.2)"), 0.0)
R = [[None] * (1 << a) for a in range(HM)]          # R[a][u] = [(mass, gap D_i(u)) of R_i(u)]
for a in range(HM):
    for u in range(1 << a):
        tail = [1] + letters(a, g2[a][u])
        row = []
        for i in range(HM - a):
            y, h = number([2] * i + tail), a + 1 + i
            row.append((L2[h][y], abs(psi[h][y] - psi[a][u])))
        R[a][u] = row
fs = [[0.0] * (HM + 1) for _ in range(HM + 1)]
for a in range(HM):
    for u in range(1 << a):
        w, v, row = L2[a][u], comp(a, g2[a][u]), R[a][u]
        for i, (M, D) in enumerate(row):
            h, q = a + 1 + i, w / (w + M)
            cnt += 1
            if i >= 2:
                Mv, Dv = R[a][v][i - 2]
                b = eta[h] + Mv / (w + Mv) * Dv
                need(D <= b + EPS, "(2.5)")
                use["(2.5)"] = max(use["(2.5)"], D / b)
            if i >= 4:
                b = eta[h] + eta[h - 2] + (1 - q) * row[i - 4][1]
                need(D <= b + EPS, "(2.6)")
                use["(2.6)"] = max(use["(2.6)"], D / b)
            if a >= 1:
                b = 2 * q * sum((1 - q) ** (s // 5) * eta[h - s] for s in range(h - a + 1))
                need(q * D <= b + EPS, "(3.3)")
                use["(3.3)"] = max(use["(3.3)"], q * D / b)
            if 4 * a >= h:                          # sharpest cut-off that is allowed: k = h
                lo = -(-h // 4)
                fs[h][lo] = fs[h][lo] or fstar(h, lo)
                need(q * D <= 10 * fs[h][lo] + EPS, "(3.2), a >= h/4")
                use["(3.2)"] = max(use["(3.2)"], q * D / (10 * fs[h][lo]))
            elif h >= 3:
                need(q * D <= 5 * RHO ** h and 2 * q <= 5 * RHO ** h, "(3.2), a < h/4")
for h in range(3, HM + 1):
    need(2 / (1 + L2[h][(1 << h) - 1]) <= 5 * RHO ** h, "(3.2), column 1^j")
print("3. waiting letters: %d pairs (u, i); largest share used" % cnt, ", ".join("%s %.3f" % z for z in use.items()))

# ---------------------------------------------------------------- 4. the maximal inequality
worst = 0.0
for t in range(200):
    n = 50
    f = [random.random() ** random.randint(1, 12) for _ in range(n)]
    if t % 3 == 0:
        f = [(i + 1) ** -0.5 if i <= 1 + t % 45 else 0.0 for i in range(n)]
    if t % 3 == 1:
        f.sort(reverse=True)
    f += [0.0] * 250
    c = [0.0]
    for x in f:
        c.append(c[-1] + x)
    s = sum(max((c[h + 1] - c[m]) / (h + 1 - m) for m in range(h + 1)) ** 2 for h in range(len(f)))
    worst = max(worst, s / sum(x * x for x in f))
need(worst <= 4, "Lemma 5")
print("4. maximal inequality: 200 sequences, largest quotient %.3f (bound 4)" % worst)

# ---------------------------------------------------------------- 5. the partition on literal tiles
class Tile:
    """rows[h]: letters at height h; kid[h][i]: index of the first child; pos[h][i]: first site at height 0."""
    def __init__(s, col):
        s.H = H = len(col)
        s.rows, s.kid = {H: [2]}, {}
        for t, x in enumerate(col):
            h, r, kd = H - t, [], []
            for l in s.rows[h]:
                kd.append(len(r))
                r += [x] * l
                x = 3 - x
            s.rows[h - 1], s.kid[h] = r, kd + [len(r)]
        s.pos = {0: list(range(len(s.rows[0]) + 1))}
        for h in range(1, H + 1):
            s.pos[h] = [s.pos[h - 1][c] for c in s.kid[h]]
        s.cum = [0]
        for x in s.rows[0]:
            s.cum.append(s.cum[-1] + 2 * x - 3)
    def b(s, l, r):
        return (s.cum[r] - s.cum[l]) / (r - l)

def partition(T, k):
    leaves, splits, kids = [], [], {}
    def split(l, m, r, lab, bound):
        need(l < m < r and m in cutset[lab], "a split at a cut of its height")
        splits.append((lab, abs(T.b(l, m) - T.b(m, r)), bound))
        kids[(l, r)] = m
    def two(h, p, path):
        l, r = T.pos[h][p], T.pos[h][p + 1]
        need(T.rows[h][p] == 2, "a 2-tile")
        if h <= k:
            return leaves.append((l, r, path))
        j, c = h - 1, T.kid[h][p]
        if T.rows[j][c] == 2:
            split(l, T.pos[j][c + 1], r, j, eta[j])
            two(j, c, path + [j])
            return two(j, c + 1, path + [j])
        e = [T.kid[j][c], T.kid[j][c + 1]]
        side = 0 if T.rows[j - 1][e[0]] == 1 else 1        # the child that waits
        need(T.rows[j - 1][e[side]] == 1 and T.rows[j - 1][e[1 - side]] == 2, "one child waits")
        a, z = j - 1, e[side]
        while a >= 0 and T.rows[a][z] == 1:
            z = T.kid[a][z] if a else z
            a -= 1
        wl, wr = T.pos[j][c + side], T.pos[j][c + side + 1]
        h1, pr = j - 1, e[1 - side]                         # R_i, a 2 at height h1 = a+1+i
        path = list(path)
        while True:
            rl, rr = T.pos[h1][pr], T.pos[h1][pr + 1]
            bl, br = min(wl, rl), max(wr, rr)
            need(br - bl == wr - wl + rr - rl, "W and R_i are neighbours")
            if h1 == a + 1:                                 # only W R_0 is left
                if a + 1 < k:
                    return leaves.append((bl, br, path))
                split(bl, wl if side else wr, br, a + 1, eta[a] + eta[a + 1])
                two(a, z, path + [a + 1])
                return two(a + 1, pr, path + [a + 1])
            lab = h1 - 1
            if lab < k:
                return leaves.append((bl, br, path))
            c2 = T.kid[h1][pr]
            need(T.rows[lab][c2] == T.rows[lab][c2 + 1] == 2, "R_(i+1) has two children 2")
            near, far = (c2 + 1, c2) if side else (c2, c2 + 1)
            nl, nr, w = T.pos[lab][near], T.pos[lab][near + 1], wr - wl
            split(bl, T.pos[lab][c2 + 1], br, lab, eta[lab] + w / (w + nr - nl) * abs(T.b(nl, nr) - T.b(wl, wr)))
            path.append(lab)
            two(lab, far, list(path))
            h1, pr = lab, near
    cutset = {h: set(T.pos[h]) for h in T.pos}
    two(T.H, 0, [])
    return leaves, splits, kids

st = dict(tiles=0, splits=0, twice=0)
mass = 0.0
top = dict.fromkeys(("(3.1)", "(4.1)", "(5.1)", "Theorem 6"), 0.0)
def study(col, k):
    global mass
    T = Tile(col)
    H, n = T.H, len(T.rows[0])
    lv, sp, kids = partition(T, k)
    lv.sort()
    need(lv[0][0] == 0 and lv[-1][1] == n and all(p[1] == r[0] for p, r in zip(lv, lv[1:])), "blocks fill T in order")
    lo, D = -(-k // 4), {}
    for lab, d, bd in sp:
        need(k <= lab <= H - 1 and d <= bd + EPS, "difference at a split")
        D[lab] = max(D.get(lab, 0.0), d)
        if k >= 8:
            b = 11 * fstar(lab, lo) + 5 * RHO ** lab
            need(d <= b + EPS, "(3.1)")
            top["(3.1)"] = max(top["(3.1)"], d / b)
    st["tiles"] += 1
    st["splits"] += len(sp)
    X, beta = [], T.b(0, n)
    for l, r, path in lv:
        need(r - l <= 2 ** (k + 1), "mass of a block")
        mass = max(mass, (r - l) / 2 ** (k + 1))
        need(all(x >= y for x, y in zip(path, path[1:])) and all(path.count(x) <= 2 for x in path), "labels")
        st["twice"] += any(path.count(x) == 2 for x in path)
        X.append((r - l, T.b(l, r) - beta))
    if not D:
        return
    Dm, V, big = max(D.values()), 0.5 * sum(x * x for x in D.values()) + 1e-15, max(x[0] for x in X)
    for (l, r), m in list(kids.items())[:12]:               # (4.1) with the actual D and block size
        M, bb = r - l, T.b(l, r)
        for s in range(1, M + 1, 1 + M // 300):
            b = Dm * s * (1 + math.log(M / s)) + 2 * big
            x = max(abs(T.cum[l + s] - T.cum[l] - s * bb), abs(T.cum[r] - T.cum[r - s] - s * bb))
            need(x <= b + EPS, "(4.1)")
            top["(4.1)"] = max(top["(4.1)"], x / b)
    for lam in (-100, -30, -10, -3, -1, 1, 3, 10, 30, 100):  # (5.1) with V = half the sum of the actual D_h^2
        mx = max(lam * d for _, d in X)
        lm = mx + math.log(sum(c * math.exp(lam * d - mx) for c, d in X) / n)
        need(lm <= lam * lam * V / 2 + EPS, "(5.1)")
        top["(5.1)"] = max(top["(5.1)"], lm / (lam * lam * V / 2) if V > 1e-12 else 0.0)
    for N in {n // 40 + 1, n // 9 + 1, n // 3 + 1}:          # Theorem 6 with the actual V and block size
        dev = [abs((T.cum[s + N] - T.cum[s]) / N - beta) for s in range(n - N + 1)]
        for t in (0.03, 0.06, 0.1, 0.2, 0.3, 0.5):
            b = 2 * math.exp(-max(0.0, t - 4 * big / N) ** 2 / (2 * V))
            x = sum(d >= t for d in dev) / n
            need(x <= b + EPS, "Theorem 6")
            top["Theorem 6"] = max(top["Theorem 6"], x / b)

for H in range(2, 9):
    for y in range(1 << H):
        study(letters(H, y), 1 + y % min(H, 4))
K = [1, 2, 2]
i = 2
while len(K) < 1200000:
    K += [3 - K[-1]] * K[i]
    i += 1
P = [0]
for c in K:
    P.append(P[-1] + c)
cuts = [2]
while cuts[-1] < len(P) and P[cuts[-1]] < len(K):
    cuts.append(P[cuts[-1]])
kappa = [K[c] for c in cuts[1:]]
for H in (12, 14, 15):
    jobs = [[1] * H, [2] * H, kappa[:H]] + [[1] + [1] * l + [2] + [random.randint(1, 2) for _ in range(H - l - 2)] for l in range(1, H - 2)]
    jobs += [[random.randint(1, 2) for _ in range(H)] for _ in range(8)]
    for c in jobs:
        for k in (4, 8, 10):
            study(c, k)
print("5. partition: %(tiles)d literal tiles, %(splits)d splits, %(twice)d blocks with a label used twice;" % st,
      "largest block %.2f * 2^(k+1)" % mass)
print("   largest share used:", ", ".join("%s %.3f" % z for z in top.items()))

# ---------------------------------------------------------------- 6. the cuts of K
D0 = 14
Kc = [0]
for c in K:
    Kc.append(Kc[-1] + 2 * c - 3)
def column(x, d):
    ls = []
    for _ in range(d):
        x = P[x]
        ls.append(K[x])
    return ls
def bias_h(x, h):
    """F_h(x)"""
    return psi[h][number(cols[x][:h])]
NC = 3000                                                    # P^14 of the cuts below NC must stay inside K
while True:
    x = NC
    try:
        for _ in range(D0):
            x = P[x]
        K[x]
        break
    except IndexError:
        NC = NC * 9 // 10
cols = [column(x, D0) for x in range(NC)]
need(all(cols[P[x]][:D0 - 1] == cols[x][1:] for x in range(NC) if P[x] < NC), "(6.1), image of a cut")
need(all(number(cols[x + 1]) == (g1 if K[x] == 1 else g2)[D0][number(cols[x])] for x in range(NC - 1)), "(6.1), crossing")
for x in range(NC):
    if K[x] == 2:
        a, b = x, x + 1
        for h in range(1, 9):
            a, b = P[a], P[b]
            need(abs((Kc[b] - Kc[a]) / (b - a) - bias_h(x, h)) < EPS, "F_h is the bias of the tile")
om = [0.0] * D0
for h in range(1, D0):
    om[h] = max([abs(bias_h(x + 1, h) - bias_h(x, h)) for x in range(NC - 1)]
                + [abs(bias_h(x, h + 1) - bias_h(P[x], h)) for x in range(NC) if P[x] < NC])
    need(h + 2 > HM or om[h] <= 5 * eta[h] + 5 * eta[h + 1] + 2 * eta[h + 2] + EPS, "omega_h")
from bisect import bisect_right
up = lambda x: bisect_right(P, x) - 1
steps = near = 0
for t in range(60000):
    p = random.randrange(NC) if t % 3 else t % 40
    w = 1 + int(2 ** (random.random() * 18))
    q, g = p + w, max(1, math.ceil(math.log(max(w, 2)) / math.log(4 / 3)))
    x, y = p, q
    for _ in range(g):
        nx, ny = up(x), up(y)
        need(x - P[nx] <= 1 and y - P[ny] <= 1 and 4 * (ny - nx - 5) <= 3 * (y - x - 5), "distances shrink")
        x, y, steps = nx, ny, steps + 1
    need(y - x <= 5, "distance at most 5 after g steps")
used = 0.0
for t in range(60000):
    p = random.randrange(NC)
    w = random.randint(1, 12)
    q, g = p + w, max(1, math.ceil(math.log(max(w, 2)) / math.log(4 / 3)))
    if q >= NC:
        continue
    for h in range(1, D0 - g):
        b = 5 * sum(om[h:h + g + 1])
        d = abs(bias_h(p, h) - bias_h(q, h))
        need(d <= b + EPS, "Lemma 6")
        near, used = near + 1, max(used, d / b)
m = [(Kc[b] - Kc[a]) / (b - a) for a, b in zip(cuts, cuts[1:])]
for H in range(1, HM):
    need(abs(m[H] - m[H - 1]) <= eta[H] + (eta[H - 1] if H > 1 else 2) + EPS, "neighbouring rows")
print("6. K: (6.1) at %d cuts, depth %d; %d contraction steps; Lemma 6 in %d cases (distance <= 12), largest share used %.3f"
      % (NC, D0, steps, near, used))
print("   row biases m_H, H = 5, 10, 15, 20, 25:", " ".join("%.5f" % m[H] for H in (5, 10, 15, 20, 25)))

# ---------------------------------------------------------------- 7. trimming and first failures
tested = 0
for t in range(1500):
    n = random.randint(30, 400)
    p = random.random()
    w = [1 if random.random() < p else -1 for _ in range(n)]
    b0 = random.uniform(-1, 1)
    dv = abs(sum(w) / n - b0)
    c = [0]
    for x in w:
        c.append(c[-1] + x)
    for frac in (1.0, 0.6):
        t0 = dv * frac
        for d in {1, int(t0 * n / 16)}:
            if 1 <= d <= t0 * n / 16:
                good = sum(abs((c[s + d] - c[s]) / d - b0) >= t0 / 2 - EPS for s in range(n - d + 1))
                need(good >= t0 * n / 8 - EPS, "Lemma 7")
                tested += 1
cases = fails = 0
def follow(row, Lw, ep, step, hmax):
    """count first failures in Lemma 8 along the images of the row; step gives the next row and its cuts"""
    global cases, fails
    alive = [(s, s, s + Lw) for s in range(len(row) - Lw + 1)]
    Dh = 1.0
    for h in range(hmax):
        c = [0]
        for x in row:
            c.append(c[-1] + 2 * x - 3)
        beta = c[-1] / len(row)
        bad = [z for z in alive if abs((c[z[2]] - c[z[1]]) / (z[2] - z[1]) - beta) >= ep]
        need(all(z[2] - z[1] >= Lw * Dh - EPS for z in alive), "length before the first failure")
        d = int(ep * Lw * Dh / 16)
        if d >= 1:
            total = sum(abs((c[s + d] - c[s]) / d - beta) >= ep / 2 - EPS for s in range(len(row) - d + 1))
            cls = [0] * Lw
            for z in bad:
                cls[z[0] % Lw] += 1
            need(max(cls) * ep * Lw * Dh / 8 <= total + EPS, "counting in Lemma 8")
            cases, fails = cases + 1, fails + len(bad)
        bs = set(bad)
        cut = [0]
        for x in row:
            cut.append(cut[-1] + x)
        alive = [(z[0], cut[z[1]], cut[z[2]]) for z in alive if z not in bs]
        Dh *= (3 + beta) / 2 - ep / 2
        row = step(row)
def below(a):
    """next row below the tile of K that starts at the cut a"""
    def step(row):
        nonlocal a
        row = expand(row, [1 + a % 2])
        a = P[a]
        need(a + len(row) > len(K) or row == K[a:a + len(row)], "image in K")
        return row
    return step
for q in (2, 6, 9, 11, 14, 18):                              # tiles of K
    a, b = q, q + 1
    while b - a < 600:
        a, b = P[a], P[b]
    follow(K[a:b], 200, 0.09, below(a), 7)
print("7. Lemma 7 in %d cases; the count in Lemma 8: %d rows below tiles of K, %d failures;" % (tested, cases, fails), end=" ")
cases = fails = 0
for t in range(60):                                          # synthetic rows, letters free, with large local biases
    def rough(n):
        out, v = [], 0.5
        while len(out) < n:
            v = min(0.95, max(0.05, v + random.uniform(-0.5, 0.5)))
            out += [1 + (random.random() < v) for _ in range(random.randint(5, 60))]
        return out[:n]
    follow(rough(300), 60, random.choice((0.3, 0.4, 0.5)), lambda row: rough(sum(row)), 5)
print("%d synthetic rows, %d failures" % (cases, fails))

# ---------------------------------------------------------------- 8. columns fixed by a word and a sign
def alt(U, sign, depth):
    """number of strings y of length depth such that all expansions of U have a bias of this sign"""
    alive = [U]
    for _ in range(depth):
        new = []
        for W in alive:
            for x in (1, 2):
                Z = expand(W, [x])
                if sign * (2 * sum(Z) - 3 * len(Z)) > 0:
                    new.append(Z)
        alive = new
    return len(alive)
words = [u for L in (2, 3, 4, 5, 6) for u in product((1, 2), repeat=L) if not any(a == b == c for a, b, c in zip(u, u[1:], u[2:]))]
res = [alt(list(u), s, 11) for u in words for s in (1, -1)]
need(max(res) <= 1, "Lemma 9: at most one column")
print("8. Lemma 9: %d pairs (word, sign), depth 11: one column in %d cases, a zero bias stops the other %d" % (len(res), sum(res), len(res) - sum(res)))

# ---------------------------------------------------------------- 9. the substitution on letters with columns
def sub(t):
    c, y = t
    i, u = y[0], y[1:]
    if c == 1:
        return [(i, u)]
    d = len(u)
    return [(i, u), (i, tuple(letters(d, (g1 if i == 1 else g2)[d][number(u)])))]
types = [(K[x], tuple(cols[x])) for x in range(1, NC)]
out = [z for t in types[:NC // 2] for z in sub(t)]
need(all(z == (t[0], t[1][:D0 - 1]) for z, t in zip(out, types)), "letters with columns reproduce themselves")
print("9. K_2K_3...: the substitution on (letter, column) reproduces the sequence, %d places" % min(len(out), len(types)))

# ---------------------------------------------------------------- 10. {1,3}: a tower with changing signs (numerical)
def psi13(dig):
    """bias (#3 - #1)/length of the expansion of a 3; crossing any letter exchanges 1 and 3 in the column"""
    cur = {1: [(1, -1)] * 2, 3: [(1, 1)] * 2}
    for z in reversed(dig):
        cur = {a: [tuple(sum(cur[z if c == 0 else 4 - z][(c + t) % 2][k] for t in range(a)) for k in (0, 1))
                   for c in (0, 1)] for a in (1, 3)}
    return cur[3][0][1] / cur[3][0][0]
def expand13(col):
    row = [3]
    for x in col:
        new = []
        for r in row:
            new += [x] * r
            x = 4 - x
        row = new
    return row
for h in (3, 5, 7):
    for col in product((1, 3), repeat=h):
        w = expand13(col)
        need(abs(psi13(col) - (sum(w) - 2 * len(w)) / len(w)) < EPS, "{1,3} recursion")
dig, k = [], 2
while len(dig) < 300:
    dig += [3] * k + [1]
    k += 1
vals = [psi13(dig[:h]) for h in range(6, 301)]
print("10. {1,3}, column 3^2 1 3^3 1 3^4 1 ...: smallest |bias| at heights 6..300 is %.4f; negative at %d heights"
      % (min(map(abs, vals)), sum(v < 0 for v in vals)))
print("all checks passed")
