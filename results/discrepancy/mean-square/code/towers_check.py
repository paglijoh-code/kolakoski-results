"""Checks for Section 7 of NOTE.md (aligned towers). One core, under half a minute, standard library.
All tests are finite and exact (integers or fractions) except the averages in part 5, which are floating point.
No proof step rests on them; the parameters of Theorem 4 itself are far out of reach of a computation."""
from fractions import Fraction as F
from itertools import product
import random

def show(name, ok):
    assert ok, name
    print("ok  " + name)

def periodic(colours, n):
    """rows of the p-periodic tower with these first colours, by the recursion of Lemma 5"""
    p = len(colours); rows = [[c] for c in colours]
    while min(map(len, rows)) < n:
        rows = [expand(rows[a - 1], colours[a], n + 2) for a in range(p)]
    return [r[:n] for r in rows]

def expand(row, colour, n):
    """expansion of a prefix, with the first letter of the next run added; cut to n letters"""
    out = []; c = colour
    for v in row:
        out += [c] * v; c = 3 - c
        if len(out) >= n: return out[:n]
    return out + [c]

def heights(row):
    h = [0]
    for v in row: h.append(h[-1] + 2 * v - 3)
    return h

def runs(w):
    out = []; k = 0
    for i, v in enumerate(w):
        k += 1
        if i + 1 == len(w) or w[i + 1] != v: out.append(k); k = 0
    return out

print("1. periodic towers (Lemma 5)")
K = [1, 2, 2]; i = 2
while len(K) < 5000: K += [1 + i % 2] * K[i]; i += 1
show("first colour 1, p = 1: the Kolakoski sequence", periodic((1,), 4000)[0] == K[:4000])
show("first colour 2, p = 1: the same without its first letter", periodic((2,), 4000)[0] == K[1:4001])
ok = ok2 = True
for p in (1, 2, 3, 4):
    for col in product((1, 2), repeat=p):
        X = periodic(col, 600); Y = periodic(tuple(3 - c for c in col), 600)
        for a in range(p):
            r = runs(X[a])[:-1]; ok &= r == X[a - 1][:len(r)] and X[a][0] == col[a]
            z = Y[a][::-1] + X[a]; prev = Y[a - 1][::-1] + X[a - 1]     # bi-infinite word, cut in the middle
            left = len(runs(Y[a])); s = runs(z)[1:-1]
            ok2 &= s == prev[600 - left + 1:600 - left + 1 + len(s)]
show("30 towers, p <= 4: run lengths of row a+1 are row a", ok)
show("the same for the words extended to the left", ok2)

print("2. one-row facts, on periodic towers and on a tower with random first colours")
random.seed(7)
towers = {"K": periodic((1,), 40000) * 9, "(1,2)": (periodic((1, 2), 40000) * 5)[:9],
          "(1,1,2)": periodic((1, 1, 2), 40000) * 3}
row = periodic((1,), 41000)[0][777:]; R = [row[:40000]]
for _ in range(8): R.append(expand(R[-1], random.choice((1, 2)), 40000))
towers["random"] = R
sig = {}; hh = {}
for name, X in towers.items():
    H = [heights(x) for x in X]; hh[name] = H
    step = grow = end = mono = low = True; sig[name] = []
    for h in H:
        s = [(3 * m + h[m]) // 2 for m in range(len(h))]; sig[name].append(s)
    for x, h, s in list(zip(X, H, sig[name]))[:3 if name != "random" else 9]:
        acc = s1 = s2 = 0; last = None
        for m in range(len(x)):
            step &= s[m] == acc and 2 * acc == 3 * m + h[m] and (h[m] - m) % 2 == 0; acc += x[m]
            grow &= m == 0 or 4 * m - 2 <= 3 * s[m] <= 5 * m + 2
            s1 += h[m]; s2 += h[m] ** 2; Y = m + 1; q = Y * s2 - s1 * s1        # q = Y^2 V(Y)
            low &= 4 * q >= Y * (Y - 1); b = abs(h[Y]); end &= (b ** 3 - b) * Y <= 12 * q
            if last is not None: mono &= q * (Y - 1) >= last * Y or Y == 1
            last = q
    show("%-8s exact step, growth, endpoint bound, monotonicity, trivial bound" % name, step and grow and end and mono and low)

print("3. the code of Step 2 is injective on chunks (L = 4, references random fractions)")
def code(name, k, I, c, L, rho, keep=True):
    seen = {}; coll = 0; X = towers[name]; H = hh[name]; S = sig[name]
    for x in range(c, c + 2 ** I):
        a, b = x, x + L; q = []
        for j in range(I):
            al = F(sum(H[k + j][a:b]), b - a) - rho[j]
            q.append(-((-(al - F(1, 2))).__floor__())); a, b = S[k + j][a], S[k + j][b]
        key = (tuple(X[k][x:x + L]), tuple(q) if keep else 0)
        coll += key in seen; seen[key] = x
    return coll
for name in towers:
    tot = 0; n = 0; base = 0
    for I in (3, 4, 5, 6):
        for k in range(0, 9 - I):
            for t in range(4):
                c = t * 2 ** I; rho = [F(random.randint(-40, 40), 7) for _ in range(I)]
                tot += code(name, k, I, c, 4, rho); base += code(name, k, I, c, 4, rho, False); n += 1
    show("%-8s %d chunks, no collision (without the q_j there are some)" % (name, n), tot == 0 and base > 0)

print("4. nested block means: energies add up to at most the variance")
ok = True
for name, H in hh.items():
    for h in H[:3]:
        for M in (1000, 4097):
            f = [[F(v) for v in h[:M]]]
            for b in (2, 8, 64, 1024):
                g = []
                for a in range(0, M, b):
                    m = min(b, M - a); g += [F(sum(h[a:a + m]), m)] * m
                f.append(g)
            V = F(sum(v * v for v in h[:M]), M) - F(sum(h[:M]), M) ** 2
            cells = [sum((u - v) ** 2 for u, v in zip(f[i], f[i + 1])) / M for i in range(4)]
            ok &= sum(cells) <= V
show("exact, 24 cases", ok)

print("5. weighted average of max V_a(Y), Y <= 40000 (floating point)")
for name, p in (("K", 1), ("(1,2)", 2), ("(1,1,2)", 3)):
    s1 = [0] * p; s2 = [0] * p; avg = HN = 0.0
    for m in range(40000):
        Y = m + 1; W = 0
        for a in range(p):
            v = hh[name][a][m]; s1[a] += v; s2[a] += v * v; W = max(W, Y * s2[a] - s1[a] ** 2)
        avg += W / Y ** 3; HN += 1 / Y
    print("%-8s %.2f   (bound below 0.001)" % (name, avg / HN))
