"""Finite checks for the note "One mean letter in every limit law of the Kolakoski sequence".
Standard library only. Lengths and letter counts are exact integers; quotients are floating point,
compared with the tolerance EPS. No proof depends on this program."""
import math, random
EPS = 1e-9
random.seed(20261223)

def need(cond, what):
    if not cond:
        raise SystemExit("FAILED: " + what)

# ---------------------------------------------------------------- tables
# A column y = y_1...y_h is stored as an integer with y_1 in the top bit (letter 1 -> 0, letter 2 -> 1).
HM = 15
g1, g2 = [[0]], [[0]]
L2, B2, L1, B1 = [[1]], [[1]], [[1]], [[-1]]    # length and (#2 - #1) of the expansion of a 2 / of a 1
for h in range(1, HM + 1):
    half = 1 << (h - 1)
    a1, a2 = g1[-1], g2[-1]
    g1.append([half + a1[u] for u in range(half)] + [a2[u] for u in range(half)])
    g2.append([half + a1[a1[u]] for u in range(half)] + [a2[a2[u]] for u in range(half)])
    P, Q, p, q = L2[-1], B2[-1], L1[-1], B1[-1]
    L2.append([p[u] + p[a1[u]] for u in range(half)] + [P[u] + P[a2[u]] for u in range(half)])
    B2.append([q[u] + q[a1[u]] for u in range(half)] + [Q[u] + Q[a2[u]] for u in range(half)])
    L1.append(p + P)
    B1.append(q + Q)

def psi(h, y):
    return B2[h][y] / L2[h][y]

def comp(h, y):
    return (1 << h) - 1 - y

def letters(h, y):
    return [1 + (y >> (h - 1 - i) & 1) for i in range(h)]

def number(ls):
    n = 0
    for c in ls:
        n = 2 * n + c - 1
    return n

def expand(c, ls):
    row = [c]
    for f in ls:
        new, x = [], f
        for r in row:
            new += [x] * r
            x = 3 - x
        row = new
    return row

for h in range(0, 9):
    for y in range(1 << h):
        for c, LT, BT, g in ((1, L1, B1, g1), (2, L2, B2, g2)):
            ls = letters(h, y)
            w = expand(c, ls)
            need(len(w) == LT[h][y] and 2 * sum(w) - 3 * len(w) == BT[h][y], "tables")
            back = expand(c, letters(h, comp(h, g[h][y])))
            need(back == w[::-1], "reading backwards")
print("tables, crossing maps and backward reading agree with literal words, h <= 8")

eta = [None] + [max(abs(psi(h, y) - psi(h, comp(h, y))) for y in range(1 << h)) for h in range(1, HM + 1)]
e = eta[1:]                                      # e[m] = eta[m+1]
R = [1.0]
for h in range(1, HM + 1):
    R.append(max(R[-1], max(L2[h][y] / L2[h][comp(h, y)] for y in range(1 << h))))
for h in range(1, HM + 1):
    need(math.log(R[h]) <= sum(e[:h - 1]) / 2 + EPS, "log R_m <= half the sum of e_j")
    if h >= 3:
        need(min(L2[h]) >= 2 + (4 / 3) ** (h - 3) - EPS, "lower bound for lengths")
print("e_m, m = 0..14:", " ".join("%.4f" % v for v in e))
print("R_m, m = 0..15:", " ".join("%.3f" % v for v in R))

# ---------------------------------------------------------------- Lemma 2 and Lemma 3 (heights)
used = 0.0
for n in range(2, HM + 1):
    for v in range(1 << (n - 1)):
        lhs = abs(psi(n, g2[n - 1][v]) - psi(n - 1, v))          # top bit 0: column 1 g_2 v
        need(lhs <= eta[n] + eta[n - 1] + EPS, "Lemma 2")
        used = max(used, lhs / (eta[n] + eta[n - 1]))
print("Lemma 2 (new first letter): all columns, n <= 15; largest share of the bound used %.3f" % used)

cnt = 0
mx_lam = mx_G = mx_E = 0.0
for j in range(3, 14):
    for x in range(1 << (j - 1)):                # first letter 1
        ls = letters(j, x)
        l = 0
        while l < j and ls[l] == 1:
            l += 1
        a = j - l - 1
        if a < 1:
            continue
        u = number(ls[l + 1:])
        w, su = L2[a][u], psi(a, u)
        need(w == L1[j][x], "singleton")
        v = [number([2] * i + [1] + letters(a, g2[a][u])) for i in range(l)]
        N = [L2[a + 1 + i][v[i]] for i in range(l)]
        Ps = [psi(a + 1 + i, v[i]) for i in range(l)]
        sib = g1[j][x]
        need(N[-1] == L1[j][sib] and abs(Ps[-1] - B1[j][sib] / L1[j][sib]) < EPS, "sibling")
        need(w <= R[a] * (1 + R[a]) * N[0] + EPS, "Lemma 3")
        p = [(N[i + 1] - N[i]) / N[i + 1] for i in range(l - 1)]
        for i in range(l - 1):
            need(abs(Ps[i + 1] - Ps[i]) <= p[i] * eta[a + 1 + i] + EPS, "chain step")
        G = eta[a] + eta[a + 1] + sum(p[i] * eta[a + 1 + i] for i in range(l - 1))
        need(abs(su - Ps[-1]) <= G + EPS, "bound (3.2)")
        need(G <= 2 * sum(eta[a:j]) + EPS, "bound (3.3)")
        lam = max(0.0, math.log(w / N[0]))
        E = w * N[-1] / (w + N[-1]) * (su - Ps[-1]) ** 2
        bd = 6 * w * (eta[a] ** 2 + eta[a + 1] ** 2)
        for i in range(l - 1):
            bd += (3 * w * lam + 6 * (N[i + 1] - N[i])) * eta[a + 1 + i] ** 2
        # the bound must hold for w G^2 itself, not only for the true energy
        need(w * G * G <= bd + EPS, "bound (3.5)")
        cnt += 1
        mx_lam, mx_G, mx_E = max(mx_lam, w / N[0]), max(mx_G, abs(su - Ps[-1]) / G), max(mx_E, E / bd)
print("runs 11: %d splits with j <= 13, a >= 1; largest w/N_0 %.3f; used: (3.2) %.3f, (3.5) %.3f"
      % (cnt, mx_lam, mx_G, mx_E))

# ---------------------------------------------------------------- literal tiles: energy and charging
def tile(H, ls):
    """Rows of the tile as lists of (letter, first child index, parent index), top row first."""
    rows, row = [[(2, None)]], [2]
    for f in ls:
        new, x = [], f
        for idx, r in enumerate(row):
            new += [(x, idx)] * r
            x = 3 - x
        rows.append(new)
        row = [c for c, _ in new]
    return rows

def study(H, ls):
    rows = tile(H, ls)                            # rows[H - h] = letters at height h
    mass, bias = {}, {}
    for h in range(H + 1):
        r = rows[H - h]
        if h == 0:
            mass[0], bias[0] = [1] * len(r), [2 * c - 3 for c, _ in r]
        else:
            mass[h], bias[h] = [0] * len(r), [0] * len(r)
            for i, (_, par) in enumerate(rows[H - h + 1]):
                mass[h][par] += mass[h - 1][i]
                bias[h][par] += bias[h - 1][i]
    T = mass[H][0]
    kids = {}
    for h in range(1, H + 1):
        kids[h] = [[] for _ in rows[H - h]]
        for i, (_, par) in enumerate(rows[H - h + 1]):
            kids[h][par].append(i)
    b = lambda h, i: bias[h][i] / mass[h][i]
    total, late = 0.0, 0.0
    single, second = set(), set()
    for h1 in range(1, H + 1):
        j = h1 - 1
        for i, (c, _) in enumerate(rows[H - h1]):
            if c == 1:
                continue
            s, t = kids[h1][i]
            en = mass[j][s] * mass[j][t] / mass[h1][i] * (b(j, s) - b(j, t)) ** 2
            total += en
            if rows[H - j][s][0] == 2:
                if j >= 1:
                    late += en
                continue
            # follow both children; the singleton is the one that stays a 1 for one more step
            if j == 0:
                continue
            ks = kids[j][s][0]
            if rows[H - j + 1][ks][0] == 1:
                side = 1
            else:
                s, t, side = t, s, -1
            need(rows[H - j + 1][kids[j][s][0]][0] == 1 and rows[H - j + 1][kids[j][t][0]][0] == 2, "one child waits")
            chain, q, h = [(j, s)], s, j
            while h > 0 and rows[H - h][q][0] == 1:
                q = kids[h][q][0]
                h -= 1
                chain.append((h, q))
            if rows[H - h][q][0] == 1:            # x = 1^j
                continue
            a = h
            for pair in chain:
                need(pair not in single, "(Ch1)")
                single.add(pair)
            T_, h = kids[j][t][0], j - 1          # T_{l-1}
            while h > a + 1:
                near, far = kids[h][T_] if side == 1 else kids[h][T_][::-1]
                need((h - 1, far) not in second, "(Ch2)")
                second.add((h - 1, far))
                need(abs(near - dict(chain)[h - 1]) == 1, "T_i is next to the singleton")
                T_, h = near, h - 1
            if a >= 2 and 4 * a >= j:
                late += en
    M = bias[H][0] / T
    need(abs(total / T - (1 - M * M)) < 1e-9, "energies add up")
    for h in range(H + 1):
        need(sum(mass[h][i] for (hh, i) in single if hh == h) <= T, "mass in (Ch1)")
    bound = 0.0
    i = 0
    while (1 << i) <= H - 1:
        block = range(1 << i, min(2 << i, H))
        bound += min(sum(e[m] for m in block) ** 2, sum((1 + math.log(R[m])) * e[m] ** 2 for m in block))
        i += 1
    bound += e[0] ** 2 / 4                         # runs 22 with j = 1
    need(late / T <= 61 * bound + EPS, "the sum over blocks")
    return total / T, late / T, bound, len(single), len(second)

n = ns = nt = 0
worst = 0.0
P = [0]
K = [1, 2, 2]
i = 2
while len(K) < 700000:
    K += [3 - K[-1]] * K[i]
    i += 1
for c in K:
    P.append(P[-1] + c)
cuts = [2]
while cuts[-1] < len(P) and P[cuts[-1]] < len(K):
    cuts.append(P[cuts[-1]])
kappa = [K[c] for c in cuts[1:]]                    # first letters at the cuts P(2), P^2(2), ...
jobs = [(H, letters(H, y)) for H in (5, 7, 9) for y in range(1 << H)]
jobs += [(13, kappa[:13])] + [(13, [random.choice((1, 2)) for _ in range(13)]) for _ in range(60)]
for H, ls in jobs:
    t, late, bd, s1, s2 = study(H, ls)
    n, ns, nt = n + 1, ns + s1, nt + s2
    worst = max(worst, late / bd)
print("literal tiles: %d; singleton letters %d and second children %d, each charged once" % (n, ns, nt))
print("largest quotient (energy with a >= max(2, j/4), and runs 22)/(sum over blocks): %.3f, against 61 in the proof" % worst)

# ---------------------------------------------------------------- the rows of K
m = []
for H in range(len(cuts) - 1):
    lo, hi = cuts[H], cuts[H + 1]
    m.append((2 * (P[hi] - P[lo]) - 3 * (hi - lo)) / (hi - lo))
kp = kappa[:HM + 1]
for H in range(0, HM + 1):
    need(expand(2, kp[:H]) == K[cuts[H]:cuts[H + 1]], "row H is an expansion of K_3")
for H in range(0, HM):
    y = number(kp[:H])
    need(letters(H, g2[H][y]) == kp[1:H + 1], "g_2 kappa is kappa without its first letter")
for H in range(2, HM + 1):
    need(abs(m[H] - m[H - 1]) <= eta[H] + eta[H - 1] + EPS, "neighbouring rows")
print("rows of K: expansions of K_3, g_2 kappa = shifted kappa, |m_H - m_(H-1)| <= e_(H-1) + e_(H-2), H <= 15")
print("m_H for H = 5, 10, 15, 20, 25:", " ".join("%.5f" % m[H] for H in (5, 10, 15, 20, 25)))

# ---------------------------------------------------------------- the barrier model, three waves
s = {2: 0.5, 3: 0.5, 4: 0.5}
H = 16
eps = [2.0 ** -j + sum(s[i] * 2.0 ** (j - 2 ** i) for i in s if 2 ** i > j) for j in range(H + 1)]
theta = lambda t: sum(s[i] * math.cos(2 * math.pi * t / 2 ** (2 ** i)) for i in s)
G, X, f = 0.0, 0, []
for t in range(1 << H):
    G += 0.5 * math.sin(theta(t))
    lo = math.floor(G - 1) + 1                      # integers in (G - 1, G + 1]
    Y = lo if (lo - t - 1) % 2 == 0 else lo + 1
    need(G - 1 < Y <= G + 1 and abs(Y - X) == 1, "signs")
    f.append(float(Y - X))
    X = Y
c1 = 0.0
sq = []
for j in range(H + 1):
    sq.append(sum(v * v for v in f) / len(f))
    if j < H:
        d = max(abs(f[p + 1] - f[p]) for p in range(len(f) - 1))
        c1 = max(c1, d / eps[j])
        need(d <= 14 * eps[j], "slopes of the model")
        f = [(f[2 * p] + f[2 * p + 1]) / 2 for p in range(len(f) // 2)]
print("model, 2^16 signs, s_2 = s_3 = s_4 = 1/2: largest neighbour difference %.2f eps_j (bound 14)" % c1)
print("  E M_j^2 for j = 2, 4, 8, 16:", " ".join("%.4f" % sq[j] for j in (2, 4, 8, 16)))
print("all checks passed")
