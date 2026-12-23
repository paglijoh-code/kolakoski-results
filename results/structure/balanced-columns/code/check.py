"""Tests for the note on uniform balance and columns.  Whole numbers and fractions; no part of a proof."""
import random
from fractions import Fraction as F
from itertools import combinations
from math import gcd, log2

random.seed(1)

print("1. Constants")
c1, c2, c3 = 1 / log2(log2(3)), 1 / log2(1 + log2(5 / 3)), 1 / log2(1 + log2(1.50005))
print("   1/log(log 3) = %.4f, 1/log(1+log(5/3)) = %.4f, 1/log(1+log 1.50005) = %.4f" % (c1, c2, c3))
assert c1 > 1.505 and c2 > 1.255 and c3 > 1.504


def det(M):
    M = [[F(x) for x in r] for r in M]
    d = F(1)
    for i in range(len(M)):
        p = next((r for r in range(i, len(M)) if M[r][i]), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, len(M)):
            f = M[r][i] / M[i][i]
            M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return int(d)


def minors(rows, m):                 # gcd of all minors of size m; 0 if the rank is less than m
    g = 0
    for rs in combinations(rows, m):
        for cs in combinations(range(len(rows[0])), m):
            g = gcd(g, det([[r[c] for c in cs] for r in rs]))
    return g


print("2. Lemma 1 on random rows")
tested = late = 0
while tested < 300:
    d, s = random.choice((2, 3)), random.randint(3, 7)
    k = random.randint(2, s)
    u = [2 ** s] + [random.randrange(1, 2 ** s) for _ in range(d - 2)] + [1]     # w = u / 2^s
    rows = []
    for j in range(k + 1):
        need = 3 ** j * 2 ** (s - j)
        if random.random() < .5:     # rows in a line, so that later pivots come late
            row = [need >> s] + [0] * (d - 2) + [need % 2 ** s]
        else:
            row = [random.randint(-3, 3) for _ in range(d - 1)]
            row += [need - sum(x * y for x, y in zip(row, u))]
        assert sum(x * y for x, y in zip(row, u)) == need
        rows.append(row)
    pivots, at = [], []
    for j, row in enumerate(rows):
        if len(pivots) < d and minors(pivots + [row], len(pivots) + 1):
            pivots.append(row)
            at.append(j)
        elif j:                      # not a pivot: the index grows by an even factor
            m = len(pivots)
            before, after = minors(rows[:j], m), minors(rows[:j + 1], m)
            assert before % after == 0 and before // after % 2 == 0
    m = len(pivots)
    index = F(minors(pivots, m), minors(rows, m))
    assert at[0] == 0 and index >= 2 ** (k + 1 - m)
    for a in (.4, log2(1.5), log2(5 / 3)):
        E = max(1, max(abs(x) / 2 ** (a * j) for j, row in enumerate(rows) for x in row))
        assert k + 1 <= (1 + log2(m * E)) * ((1 + a) ** m - 1) / a + 1e-9
    tested += 1
    late += at[-1] > m - 1
print("   %d examples, %d of them with a late pivot: index and inequality (2) hold" % (tested, late))
for k in range(1, 30):               # the example after Lemma 1: rank 1, entries too large
    assert all(F(2 ** (k - j) * 3 ** j, 2 ** k) == F(3, 2) ** j for j in range(k + 1))

print("3. Lemma 2: g_1 and g_2 are transitive on strings of k digits")


def maps(k):                         # strings as numbers, the first digit is the highest bit
    g = {1: [0], 2: [0]}
    for j in range(1, k + 1):
        h, new = 1 << (j - 1), {}
        for a in (1, 2):
            new[a] = []
            for x in range(2 * h):
                b, rest = x // h, x % h
                for _ in range(a):
                    rest = g[1 + b][rest]
                new[a].append((1 - b) * h + rest)
        g = new
    return g


for k in range(1, 13):
    g = maps(k)
    seen, todo = {0}, [0]
    while todo:
        x = todo.pop()
        for a in (1, 2):
            if g[a][x] not in seen:
                seen.add(g[a][x])
                todo.append(g[a][x])
    assert len(seen) == 2 ** k
print("   checked for k = 1, ..., 12")

print("4. Section 3 on a beginning of K")
K, i = [1, 2, 2], 2
while len(K) < 3 * 10 ** 6:
    K += [1 + i % 2] * K[i]
    i += 1
P = [0]
for x in K:
    P.append(P[-1] + x)


def image(n, j):
    for _ in range(j):
        n = P[n]
    return n


def lengths(a, t):                   # lengths of the expansions of the letter a with the digits t
    w, out = [a], [1]
    for b in t:
        new, letter = [], 1 + b
        for x in w:
            new += [letter] * x
            letter = 3 - letter
        w = new
        out.append(len(w))
    return out


for k in (6, 10, 14):
    N = 3000
    g = maps(k)
    digits = [[image(n, j) % 2 for j in range(k)] for n in range(N + 1)]
    code = [sum(b << (k - 1 - j) for j, b in enumerate(t)) for t in digits]
    total, edges = [0] * (k + 1), set()
    for n in range(N):
        assert g[K[n]][code[n]] == code[n + 1]
        edges.add((code[n], K[n]))
        for j, x in enumerate(lengths(K[n], digits[n])):
            assert x <= 2 * F(5, 3) ** j - 1
            total[j] += x
    assert all(total[j] == image(N, j) for j in range(k + 1))
    r = len(set(code))
    cycles = len(edges) - r + 1      # the graph is connected, as it is run through by one path
    assert r == 2 ** k or cycles <= r
    print("   k = %2d: %4d phases, %4d edges, cycle space of dimension %3d (first %d cuts); mean lengths / (3/2)^j between %.4f and %.4f"
          % (k, r, len(edges), cycles, N,
             min(total[j] / N / 1.5 ** j for j in range(k + 1)), max(total[j] / N / 1.5 ** j for j in range(k + 1))))

print("5. Section 6: letters 2 at even and at odd places")
N = 10 ** 6
odd = sum(K[n] == 2 for n in range(1, P[N], 2))
even = sum(K[n] == 2 for n in range(0, P[N], 2))
assert odd + even == sum(K[n] for n in range(1, N, 2))
print("   before the cut P(10^6): %d even places, %d odd places, share of all places %.5f and %.5f" % (even, odd, even / P[N], odd / P[N]))

print("6. The control over {1,3}")
T, i = [1, 3, 3, 3], 2
while len(T) < 5 * 10 ** 5:
    T += [1 + 2 * (i % 2)] * T[i]
    i += 1
Q = [0]
for x in T:
    Q.append(Q[-1] + x)
cols = set()
for n in range(1000):
    m, c = n, []
    while m < len(Q) and len(c) < 6:
        c.append(m % 2)
        m = Q[m]
    cols.add(tuple(c[:4]))
print("   columns of 4 digits:", sorted(cols), "; mean letter %.5f" % (Q[-1] / len(T)))
assert len(cols) == 2

print("7. Section 7: other alphabets {a,b}")


def expand(w, letter, ab):
    o = []
    for x in w:
        o += [letter] * x
        letter = sum(ab) - letter
    return o


for ab in ((1, 2), (2, 3), (1, 4), (3, 4), (1, 8), (2, 5), (2, 4), (1, 3)):
    a, b = ab
    beta, orbit, worst = F(a + b, 2), [], F(0)
    g = {a: [0], b: [0]}             # g_x(0u) = 1 g_a^x(u), g_x(1u) = 0 g_b^x(u)
    for k in range(1, 9):
        h, new = 1 << (k - 1), {}
        for x in ab:
            new[x] = []
            for y in range(2 * h):
                rest = y % h
                for _ in range(x):
                    rest = g[ab[y // h]][rest]
                new[x].append((1 - y // h) * h + rest)
        g = new
        seen, todo = {0}, [0]
        while todo:
            y = todo.pop()
            for x in ab:
                if g[x][y] not in seen:
                    seen.add(g[x][y])
                    todo.append(g[x][y])
        orbit.append(len(seen))
    assert orbit == ([2 ** k for k in range(1, 9)] if (a + b) % 2 else [2] * 8)
    for _ in range(200):             # lengths against (N/2)^j lambda, for random digits
        w, k = [random.choice(ab)], 4
        ell, G = [1], 0
        for j in range(k):
            D = sum(1 if x == b else -1 for x in w)
            w = expand(w, random.choice(ab), ab)
            assert len(w) == beta * ell[-1] + F((b - a) * D, 2)
            ell.append(len(w))
            G = max(G, abs(D))
        lam = ell[k] / beta ** k
        assert 0 < lam <= 1 + G and all(abs(x - beta ** j * lam) <= G for j, x in enumerate(ell))
    print("   {%d,%d}: orbit of the string 0...0 under g_a and g_b, k = 1, ..., 8:" % ab, *orbit)
w = [2, 2, 4, 4, 2, 2]               # the control {2,4}: ranges of at most 4 at all levels
for _ in range(9):
    w = expand(w, random.choice((2, 4)), (2, 4))
    low = high = at = 0
    for x in w:
        at += 1 if x == 4 else -1
        low, high = min(low, at), max(high, at)
    assert high - low <= 4
print("   {2,4}: ranges of at most 4 in 9 successive expansions")
