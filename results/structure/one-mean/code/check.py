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
HM = 16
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
_N = [2]
_K = [1, 2, 2]
def cutN(i):
    """N_i = P^i(2): read from K."""
    while len(_N) <= i:
        while len(_K) < _N[-1]:
            _K.extend([3 - _K[-1]] * _K[_K_state[0]])
            _K_state[0] += 1
        _N.append(sum(_K[:_N[-1]]))
    return _N[i]
_K_state = [2]
print("tables, crossing maps and backward reading agree with literal words, h <= 8")

eta = [None] + [max(abs(psi(h, y) - psi(h, comp(h, y))) for y in range(1 << h)) for h in range(1, HM + 1)]
e = eta[1:]                                      # e[m] = eta[m+1]
for h in range(3, HM + 1):
    need(min(L2[h]) >= 2 + (4 / 3) ** (h - 3) - EPS, "lower bound for lengths")
print("e_m, m = 0..15:", " ".join("%.4f" % v for v in e))

# ---------------------------------------------------------------- Lemma 2
used = 0.0
for n in range(2, HM + 1):
    for v in range(1 << (n - 1)):
        lhs = abs(psi(n, g2[n - 1][v]) - psi(n - 1, v))          # top bit 0: column 1 g_2 v
        need(lhs <= eta[n] + eta[n - 1] + EPS, "Lemma 2")
        used = max(used, lhs / (eta[n] + eta[n - 1]))
print("Lemma 2 (new first letter): all columns, n <= 16; largest share of the bound used %.3f" % used)

# ---------------------------------------------------------------- the opposite column (Lemma 3)
TT = [{} for _ in range(HM + 1)]                    # TT[a][u] = [(mass, bias) of T_i(u), i = 0, 1, ...]
for a in range(1, HM):
    for u in range(1 << a):
        tail = [1] + letters(a, g2[a][u])
        row = []
        for i in range(HM - a):
            y = number([2] * i + tail)
            row.append((L2[a + 1 + i][y], psi(a + 1 + i, y)))
        TT[a][u] = row

n3 = n4 = 0
u3 = u4 = 0.0
for a in range(1, HM):
    for u in range(1 << a):
        w, b = L2[a][u], psi(a, u)
        v = comp(a, g2[a][u])                       # v = C g_2 u
        need(L2[a][v] == w and abs(psi(a, v) - b) < EPS and comp(a, g2[a][v]) == u, "u and v")
        gap = lambda z, i: abs(TT[a][z][i][1] - b)
        for i in range(2, HM - a):
            h = a + 1 + i
            opp = number([1] * i + [2] + letters(a, v))
            M, B = TT[a][v][i - 2]
            need(L2[h][opp] == w + M and abs(psi(h, opp) - (w * b + M * B) / (w + M)) < EPS, "opposite tile")
            bd = eta[h] + M / (w + M) * gap(v, i - 2)
            need(gap(u, i) <= bd + EPS, "inequality (2.2)")
            n3, u3 = n3 + 1, max(u3, gap(u, i) / bd)
            if i >= 4:
                M4 = TT[a][u][i - 4][0]
                bd = eta[h] + M / (w + M) * (eta[h - 2] + M4 / (w + M4) * gap(u, i - 4))
                need(gap(u, i) <= bd + EPS, "(2.2) used twice")
                n4, u4 = n4 + 1, max(u4, gap(u, i) / bd)
print("opposite column: (2.2) in %d cases, largest share used %.3f; used twice in %d cases, %.3f" % (n3, u3, n4, u4))

# ---------------------------------------------------------------- one split 11
cnt = heavy = small = 0
mE = mS = mG = mp = 0.0
for j in range(2, HM):
    dl = [None] + [max(eta[a:j]) if a < j else 0 for a in range(1, j + 1)]
    for x in range(1 << (j - 1)):                    # first letter 1
        ls = letters(j, x)
        l = 0
        while l < j and ls[l] == 1:
            l += 1
        sib = g1[j][x]
        S, sb = L1[j][sib], B1[j][sib] / L1[j][sib]
        w, wb = L1[j][x], B1[j][x] / L1[j][x]
        d, p = abs(wb - sb), w / (w + S)
        a = j - l - 1 if l < j else 0                # x = 1^j: a single 1, w = 1
        need(p <= 4 * 4.0 ** a / cutN(j) + EPS, "share of a waiting child")
        mp = max(mp, p * cutN(j) / (4 * 4.0 ** a))
        if j >= 8 and (l == j or 4 * a < j):
            q = w * S / (w + S) ** 2 * d * d
            need(q <= 13 * 0.892 ** j, "small waiting children")
            small, mS = small + 1, max(mS, q / 0.892 ** j)
        if a < 1:
            continue
        u = number(ls[l + 1:])
        T = TT[a][u][:l]
        need(T[-1][0] == S and abs(T[-1][1] - sb) < EPS and w == L2[a][u], "sibling")
        D = [abs(t[1] - wb) for t in T]
        need(D[0] <= eta[a] + eta[a + 1] + EPS, "(3.2), first part")
        for i in range(l - 1):
            need(D[i + 1] <= D[i] + (1 - T[i][0] / T[i + 1][0]) * eta[a + 1 + i] + EPS, "(3.2), second part")
        q = 0
        for i in range(l):
            if T[i][0] <= w:
                q = i
                need(D[i] ** 2 <= 7 * sum(v * v for v in eta[a:a + 2 + i]) + EPS, "(3.3)")
        heavy += q > 0
        bd = 14 * w * sum(v * v for v in eta[a:a + 2 + q])
        bd += 4 * sum((T[i + 1][0] - T[i][0]) * eta[a + 1 + i] ** 2 for i in range(q, l - 1))
        need(w * d * d <= bd + EPS, "(3.4)")
        g = dl[a] * (6 + math.log(1 / p))
        need(d <= g + EPS, "(8.3)")
        cnt, mE, mG = cnt + 1, max(mE, w * d * d / bd), max(mG, d / g)
print("splits 11 with a >= 1, j <= %d: %d; share used of (3.4) %.3f, of (8.3) %.3f; splits with q > 0: %d"
      % (HM - 1, cnt, mE, mG, heavy))
print("small waiting children, 8 <= j <= %d: %d, constant at most %.2f (bound 13); share used of (8.1) %.3f"
      % (HM - 1, small, mS, mp))

# ---------------------------------------------------------------- constants of Section 8
N = [cutN(i) for i in range(HM + 1)]
need(N[8] == 50, "N_8")
need(all(L2[h][(1 << h) - 1] == N[h] - 1 for h in range(HM + 1)), "column 2^h")
rho = 2 ** 0.25 * 0.75
need(4 * 50 / 48 / (1 - rho) < 40 and 16 / 3 / (1 - rho) < 50 and rho < 0.892, "constants 40 and 50")
need(18 * math.e ** 3 * 8 / 7 < 414 and 6624 * 256 < 2e6, "constants 414 and 5e-7")
need(all(math.sqrt(p / 1e4) * (6 - math.log(p / 1e4)) ** 2 <= 36 + EPS for p in range(1, 10001)), "maximum 36")
for h in range(8, HM):
    y = 0                                            # column 1^(h+1): children of mass 1 and N_(h-1) - 1
    need(L2[h + 1][y] == N[h - 1] and L1[h][0] == 1 and B1[h][0] == -1, "extreme tile")
print("constants of Section 8 and the extreme tiles 1^(k+1), 8 <= k <= %d" % (HM - 1))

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
    total, late, low = 0.0, 0.0, H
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
                    late, low = late + en, min(low, j - 1)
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
                late, low = late + en, min(low, a - 1)
    M = bias[H][0] / T
    need(abs(total / T - (1 - M * M)) < 1e-9, "energies add up")
    for h in range(H + 1):
        need(sum(mass[h][i] for (hh, i) in single if hh == h) <= T, "mass in (Ch1)")
    bound = sum(e[m] ** 2 for m in range(low, H - 1))
    need(late / T <= 19 * bound + EPS, "the sum over heights")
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
print("largest quotient (energy with a >= max(2, j/4), and runs 22)/(sum of e_m^2 over the heights used): %.3f, against 19 in the proof" % worst)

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

# ---------------------------------------------------------------- complementary tiles in the rows of K
cells = 0
text = "".join(map(str, K))
flip = str.maketrans("12", "21")
for H in range(4, 21):
    lo, hi = cuts[H], cuts[H + 1]
    mH = m[H]
    for j in range(1, H + 1):
        weight = {}
        for s0 in range(cuts[H - j], cuts[H - j + 1]):
            x, y = s0, s0 + 1
            for _ in range(j):
                x, y = P[x], P[y]
            word = text[x:y]
            weight[word] = weight.get(word, 0) + y - x
        tot = hi - lo
        need(sum(weight.values()) == tot, "tiles fill the row")
        omega = sum(min(c, weight.get(v.translate(flip), 0)) for v, c in weight.items()) / tot
        second = far = 0.0
        for v, c in weight.items():
            beta = (2 * v.count("2") - len(v)) / len(v)
            second += c * (beta - mH) ** 2 / tot
            far += c * (abs(beta - mH) >= abs(mH) - EPS) / tot
        need(mH * mH * omega <= second + EPS and omega <= 2 * far + EPS, "(9.1) and the proof of Corollary 6")
        cells += 1
print("complementary tiles: (9.1) and omega_j <= 2 Pr(|M_j - m_H| >= |m_H|) for %d pairs j <= H, 4 <= H <= 20" % cells)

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
