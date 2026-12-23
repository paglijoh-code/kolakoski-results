"""Tests for Lemma 2, Lemma 5 and Lemma 4 of NOTE.md at small heights, by literal placements. No proof uses them."""
from collections import Counter, defaultdict
from itertools import product
from math import log2

HMAX = 9


def levels(code):                     # tile with cell ends of every height: ends[j] = starts of the j-cells, in sites
    rows, parents = [[code[0]]], []
    for c in code[1:]:
        row, par = [], []
        for i, y in enumerate(rows[-1]):
            row += [c if i % 2 == 0 else 3 - c] * y; par += [i] * y
        rows.append(row); parents.append(par)
    return rows, parents


def ent(c):
    n = sum(c); return sum(-x/n*log2(x/n) for x in c if x)


B = defaultdict(float); X = defaultdict(float); Y = defaultdict(float); G = defaultdict(float); E = defaultdict(float)
for H in range(HMAX + 1):
    for code in product((1, 2), repeat=H + 1):
        rows, par = levels(code)
        size = [1] * len(rows[H]); w = 1 / (2 * 3**H)          # each site has mass w
        E[H] += len(rows[H]) * w * log2(len(rows[H]))
        typ = {H: [(c,) for c in rows[H]]}; top = {H: list(range(len(rows[H])))}
        # an m-cell is a place in row m counted from below = rows[H-m]; its type: letter and first letters below
        for m in range(H + 1):
            r = rows[H - m]
            # sizes, first letters
            length = [1] * len(r); first = [[] for _ in r]; lo = list(range(len(r)))
            cur = {i: (i, i + 1) for i in range(len(r))}
            for k in range(H - m, H):
                start = []
                last = -1
                for q, p in enumerate(par[k]):
                    if p != last: start.append(q); last = p
                start.append(len(par[k]))
                for i in cur:
                    a, b = cur[i]; a, b = start[a], start[b]; cur[i] = (a, b); first[i].append(rows[k+1][a])
            cls = defaultdict(list)
            for i in range(len(r)):
                child = i
                for k in range(H - m - 1, 0, -1): child = par[k][child]
                off = 0
                if m < H:
                    p = par[H-m-1][i]; off = i - par[H-m-1].index(p); off = (rows[H-m-1][p], off)
                cls[r[i], tuple(first[i])].append((cur[i][1] - cur[i][0], child, off))
            d = H - m
            for v, L in cls.items():
                mass = len(L) * L[0][0] * w
                B[m, d] += mass * log2(len(L))
                if d:
                    X[m, d] += mass * ent(Counter(z[1] for z in L).values())
                    Y[m, d] += mass * ent(Counter(z[2] for z in L).values())
ok = lambda a, b: abs(a - b) < 1e-9
for (m, d) in X:
    assert ok(X[m, d], B[m, d] - B[m, d-1]) and ok(Y[m, d], B[m, d] - B[m+1, d-1])
    assert X[m, d] <= Y[m, d] + 1e-9 and (d == 1 or Y[m, d-1] <= Y[m, d] + 1e-9)
G = [E[l] - E[l-1] for l in range(1, HMAX + 1)]
assert all(G[i+1] <= G[i] + 1e-9 for i in range(HMAX - 1))
print('Lemma 2: X, Y as differences of B, X <= Y, Y increasing in d: true for m + d <=', HMAX)
print('Lemma 5: G_l for l = 1 ..', HMAX, ':', ' '.join('%.4f' % g for g in G))

# Lemma 4: placements of a closed word at its birth height
seen, most = set(), []
for d in range(1, 9):
    count = Counter()
    for code in product((1, 2), repeat=d + 1):
        w = ''.join(map(str, levels(code)[0][-1]))
        for i in range(len(w)):
            for j in range(i + 2, len(w) + 1): 
                if w[i] == w[j-1]: count[w[i:j]] += 1
    most.append(max([c for u, c in count.items() if u not in seen], default=0)); seen |= set(count)
print('Lemma 4: greatest number of placements of a closed word at its birth height d = 1 .. 8:', most)
