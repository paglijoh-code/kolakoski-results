"""Tests of Sections 5 to 7 on the first N letters of K, for the tree at cut 1. Gaps are suprema over the occurrences
whose images end inside these N letters, so they are at most the true ones; every inequality below only uses gaps at
occurrences that fit, so it can be tested with the measured suprema. Letter counts are exact, quotients are floating
point (tolerance 1e-9). No proof rests on this program.
"""
N = 400000
K = [0, 1, 2, 2]                                  # K[1..]
i = 3
while len(K) <= N:
    K += [1 if i % 2 == 1 else 2] * K[i]
    i += 1
K = K[:N + 1]
P, D = [0], [0]                                   # P(x) and #2 - #1 among the first x letters
for x in range(1, N + 1):
    P.append(P[-1] + K[x])
    D.append(D[-1] + 2 * K[x] - 3)
TOL = 1e-9
lev = [list(range(N + 1))]                        # lev[t][x] = P^t(x) as long as it is at most N
while len(lev[-1]) > 8:
    lev.append([lev[-1][P[x]] for x in range(len(lev[-1])) if P[x] < len(lev[-1])])
T = len(lev)


def fits(x, t):
    return t < T and x < len(lev[t])


def beta(x, y, t):
    p, q = lev[t][x], lev[t][y]
    return (D[q] - D[p]) / (q - p)


worst = {}


def note(name, value, bound):
    assert value <= bound + TOL, (name, value, bound)
    if bound > 0:
        worst[name] = max(worst.get(name, 0.0), value / bound)


# Section 5: the tree at cut 1. A piece is (p, q); level j must spell K(1, N_j].
SPLIT = {(2, 2): 1, (1, 2, 2): 2, (2, 1, 1): 1, (2, 2, 1): 1, (1, 1, 2): 2}
levels, splits, kinds = [[(1, 2)]], set(), set()
parent = [[None]]
while True:
    new, par = [], []
    for k, (p, q) in enumerate(levels[-1]):
        if P[q] > N:
            break
        w = tuple(K[P[p] + 1:P[q] + 1])
        if w in ((1, 1), (1, 2), (2, 1)):
            new.append((P[p], P[q])); par.append(k)
        else:
            c = P[p] + SPLIT[w]                   # a KeyError would mean a division outside the five
            kinds.add(w); splits.add((P[p], c, P[q]))
            new += [(P[p], c), (c, P[q])]; par += [k, k]
    else:
        levels.append(new); parent.append(par)
        continue
    break
NJ = [2]
while P[NJ[-1]] <= N:
    NJ.append(P[NJ[-1]])
for j, L in enumerate(levels):
    assert L[0][0] == 1 and L[-1][1] == NJ[j] and all(u[1] == v[0] for u, v in zip(L, L[1:]))
    assert all(tuple(K[p + 1:q + 1]) in ((2,), (1, 1), (1, 2), (2, 1)) for p, q in L)
assert len(kinds) == 5 and levels[1][0] == (1, 2)
print("levels:", len(levels), " N_j of the last:", NJ[len(levels) - 1], " divisions seen:", len(kinds), " splits:", len(splits))

x = [2.0] + [0.0] * (T - 1)                        # x_t over the splits of the tree
cs = [2.0] + [0.0] * (T - 1)                       # c*_t over the releases 2|11 and 11|2
b = [2.0] + [0.0] * (T - 1)                        # b_t over all 22 of K
for t in range(1, T):
    for (p, c, q) in splits:
        if fits(q, t):
            g = abs(beta(p, c, t) - beta(c, q, t))
            x[t] = max(x[t], g)
            if tuple(K[p + 1:q + 1]) in ((2, 1, 1), (1, 1, 2)):
                cs[t] = max(cs[t], g)
    for p in range(len(lev[t]) - 2):
        if K[p + 1] == 2 and K[p + 2] == 2:
            b[t] = max(b[t], abs(beta(p, p + 1, t) - beta(p + 1, p + 2, t)))

# Lemma 6 (telescoping) and the drift of M_h.
F = lambda pq, h: beta(pq[0], pq[1], h)
for j in range(len(levels)):
    for w in range(1, len(levels) - j):
        for k in range(0, len(levels[j + w]), max(1, len(levels[j + w]) // 40)):
            a = k
            for s in range(w):
                a = parent[j + w - s][a]
            V, W = levels[j][a], levels[j + w][k]
            for h in range(0, T - w):
                if not fits(V[1], h + w):
                    break
                note("Lemma 6, telescoping, against the sum of x", abs(F(W, h) - F(V, h + w)), sum(x[h:h + w]))
for h in range(T - 1):
    if fits(2, h + 1):
        note("(5.2), drift of M_h, against x_h", abs(beta(1, 2, h + 1) - beta(1, 2, h)), x[h])

# Lemma 7: shares of the two parts of a split.
for (p, c, q) in splits:
    for s in range(0, 4):
        for h in range(1, T - s):
            if not fits(q, s + h):
                break
            pi = [(lev[u][c] - lev[u][p]) / (lev[u][q] - lev[u][p]) for u in (s, s + h)]
            note("Lemma 7, change of the share", abs(pi[1] - pi[0]), sum(x[s:s + h]) / 8)

# Lemma 12: the sheds 12|2 and 2|21, with the wait of their 1.
def wait(p):                                       # letter 1 after the cut p: steps during which its image stays 1
    k, y = 0, p
    while fits(y, 1) and P[y] < N and K[P[y] + 1] == 1:
        k, y = k + 1, P[y]
    return k if fits(y, 1) and P[y] < N else None  # None: the prefix ends first
longest = 0
for (p, c, q) in splits:
    w = tuple(K[p + 1:q + 1])
    if w not in ((1, 2, 2), (2, 2, 1)):
        continue
    one = p if w == (1, 2, 2) else q - 1
    k = wait(one)
    if k is None:
        continue
    longest = max(longest, k)
    for t in range(3, T):
        if not fits(q, t):
            break
        g = abs(beta(p, c, t) - beta(c, q, t))
        bound = b[t] + (sum(b[t - j] for j in range(1, k + 1)) + cs[t - k - 1] if k <= t - 2 else 5 * 0.75 ** t)
        note("Lemma 12, a shed, against its bound", g, bound)
print("largest finite wait of the 1 of a shed seen:", longest)

for name in sorted(worst):
    print("%-50s largest quotient %.3f" % (name, worst[name]))
print("t     x_t     b_t    c*_t")
for t in range(1, 16):
    print("%2d  %.4f  %.4f  %.4f" % (t, x[t], b[t], cs[t]))

# Lemma 13: b_h <= e_{h-1} and x_h <= 13(e_{h-1}+e_h+e_{h+1}), e_m over all columns (heights up to 15).
g = {1: [0], 2: [0]}
size, diff = {1: [1], 2: [1]}, {1: [-1], 2: [1]}
e = []
for d in range(1, 16):
    half = 1 << (d - 1)
    ng = {c: [0] * (2 * half) for c in (1, 2)}
    ns = {c: [0] * (2 * half) for c in (1, 2)}
    nd = {c: [0] * (2 * half) for c in (1, 2)}
    for letter in (1, 2):
        for u in range(half):
            y = (letter - 1) * half + u
            for c in (1, 2):
                v = u
                for _ in range(c):
                    ns[c][y] += size[letter][v]
                    nd[c][y] += diff[letter][v]
                    v = g[letter][v]
                ng[c][y] = (2 - letter) * half + v
    g, size, diff = ng, ns, nd
    psi = [nd[2][y] / ns[2][y] for y in range(2 * half)]
    e.append(max(abs(psi[y] - psi[2 * half - 1 - y]) for y in range(2 * half)))
assert all(b[h] <= e[h - 1] + TOL for h in range(1, 16))
q = max(x[h] / (13 * (e[h - 1] + e[h] + e[h + 1])) for h in range(1, 14))
assert q <= 1
print("b_h = e_{h-1} (to 1e-9) for h =", [h for h in range(1, 16) if abs(b[h] - e[h - 1]) < TOL])
print("Lemma 13: x_h <= 13(e_{h-1}+e_h+e_{h+1}) for h <= 13, largest quotient %.3f" % q)
