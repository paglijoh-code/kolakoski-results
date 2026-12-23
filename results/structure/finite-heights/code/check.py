"""Finite checks for the note "finite-heights". Python 3, standard library, one core.
No proof in the note depends on this program.

Permutations act on strings of n bits (integers, first bit = highest bit). The letter 1 is the bit 0, the letter 2
the bit 1. mul(p, q) is "first q, then p", so the action of a word V W is mul(action of W, action of V).
"""
import random
from fractions import Fraction as F
from itertools import product

random.seed(9)


def mul(p, q):
    return tuple([p[i] for i in q])


def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)


def one(n):
    return tuple(range(1 << n))


def cut(p, n, j):
    """action on the first j of n bits"""
    return tuple(p[i << (n - j)] >> (n - j) for i in range(1 << j))


LET = [((0,), (0,))]
for _ in range(12):
    A, B = LET[-1]
    m = len(A)
    AA, BB = mul(A, A), mul(B, B)
    LET.append((tuple(m + i for i in A) + B, tuple(m + i for i in AA) + BB))


def power(p, e):
    r = tuple(range(len(p)))
    while e:
        if e & 1:
            r = mul(p, r)
        p = mul(p, p)
        e >>= 1
    return r


def act(runs, n):
    """action of a word given by its runs (letter, length)"""
    g = one(n)
    for c, e in runs:
        g = mul(power(LET[n][c - 1], e), g)
    return g


def runs_of(w):
    return [(c, 1) for c in w]


# ------------------------------------------------------------ A. the odometer and its uniform products (Section 2)
def closure(gens, n):
    G, todo = {one(n)}, [one(n)]
    while todo:
        x = todo.pop()
        for g in gens:
            y = mul(g, x)
            if y not in G:
                G.add(y)
                todo.append(y)
    return G


def order(p):
    k, q = 1, p
    while q != tuple(range(len(p))):
        q, k = mul(p, q), k + 1
    return k


n = 4
gens = [act(runs_of(w), n) for w in ((1, 2, 2, 1), (2, 1, 1))]
H = closure(gens, n)
chain, sub = [], {one(n)}                       # an ascending chain of subgroups, each of index two in the next
while len(sub) < len(H):
    x = next(x for x in sorted(H) if x not in sub and mul(x, x) in sub
             and all(mul(mul(x, y), inv(x)) in sub for y in sub))
    chain.append(x)
    sub |= {mul(x, y) for y in sub}
chain.reverse()                                  # u_1, ..., u_t with u_i in F_{i-1} outside F_i
nonab = any(mul(x, y) != mul(y, x) for x in H for y in H)
U = [chain[0]] + chain                           # one digit before the uniform stretch
RAD = [order(u) for u in U]
RAD[0] = max(RAD[0], 2)


def P(z):
    g = one(n)
    for u, e in zip(U, z):
        g = mul(g, power(u, e))
    return g


count, step = {}, {}
zs = [tuple(reversed(z)) for z in product(*[range(b) for b in reversed(RAD)])]
for i, z in enumerate(zs):
    key = (z[0], P(z))
    count[key] = count.get(key, 0) + 1
    if i + 1 < len(zs):
        height = next(j for j, e in enumerate(z) if e < RAD[j] - 1) + 1
        step.setdefault(height, set()).add(mul(P(zs[i + 1]), inv(P(z))))
print(f"A. group of order {len(H)}, not commutative: {nonab}; {len(zs)} positions; (first digit, product) exactly uniform:",
      len(count) == RAD[0] * len(H) and len(set(count.values())) == 1,
      "; the step depends on the height only:", all(len(v) == 1 for v in step.values()))

# ------------------------------------------------------------ B. the blocks of heights 1, 2, 3 (Section 3)
N = 6
gens = [act(runs_of(w), N) for w in ((1, 2, 2, 1), (2, 1, 1))]
G, S, Bs = {}, [0, 4, 8, 32], [0, 6, 24, 40]


def word_for(target, j):
    """a shortest word with the given action on j bits"""
    if j not in G:
        G[j] = {one(j): ()}
        todo = [one(j)]
        for x in todo:
            for c in (1, 2):
                y = mul(LET[j][c - 1], x)
                if y not in G[j]:
                    G[j][y] = G[j][x] + (c,)
                    todo.append(y)
    return G[j][target]


def random_h():
    g = one(N)
    for _ in range(12):
        g = mul(random.choice(gens), g)
    return g


us = [None] + [random_h() for _ in range(3)]
a = {}
for i in (1, 2, 3):                              # a = u_i (u_1^(B_1-1) ... u_(i-1)^(B_(i-1)-1))^(-1)
    q = one(N)
    for j in range(1, i):
        q = mul(q, power(us[j], Bs[j] - 1))
    a[i] = mul(us[i], inv(q))


def build(start, z, steps):
    phi, words, hs, reset = start, {}, [], True
    for _ in range(steps):
        i = 1
        while i < 3 and z[i] == Bs[i] - 1:
            z[i] = 0
            i += 1
        z[i] += 1
        hs.append(i)
        c = word_for(mul(cut(a[i], N, i), inv(cut(phi, N, i))), i)
        w = [(1, S[i]), (2, S[i])]
        for r, x in enumerate(c, 1):
            w += [(x, 1), (2, S[i] << r)]
        words.setdefault(i, []).append(tuple(w))
        phi = mul(mul(act(w, N), phi), inv(a[i]))
        reset &= cut(phi, N, i) == one(i)
    return words, hs, reset


per_height, resets = {1: set(), 2: set(), 3: set()}, True
for _ in range(3):
    words, hs, ok = build(random_h(), [0, 0, 0, 0], Bs[1] * Bs[2] * 2 + 5)
    resets &= ok
    for i, v in words.items():
        first = {1: Bs[1] * Bs[2], 2: Bs[2], 3: 1}[i]            # after the first blocks of height 3
        per_height[i] |= set(v[first:])
print("B. one word per height, for three starts:", [len(v) for v in per_height.values()] == [1, 1, 1],
      "; reset at each carry:", resets, "; lengths", [sum(e for _, e in next(iter(v))) for v in per_height.values()])
W = {i: "".join(str(c) * e for c, e in next(iter(v))) for i, v in per_height.items()}
text = "".join(W[i] for i in hs[-(Bs[1] * Bs[2] + 60):])
runs1 = [len(x) for x in text.split("2") if len(x) > 1]
print("   runs of at least two letters 1 give back the heights:",
      [S.index(x) for x in runs1] == hs[-(Bs[1] * Bs[2] + 60):])
worst = max(F(len({text[i:i + n] for i in range(len(text) - n + 1)}), n) for n in (1, 2, 5, 13, 40, 100, 400, 1500))
print(f"   words of length n in a text of {len(text)} letters: at most {float(worst):.2f} n for the tested n (bound 32 n)")


# ------------------------------------------------------------ C. lifts (Sections 4 and 5)
def expand(w, cols):
    for c in cols:
        out = []
        for r in w:
            out += [c] * r
            c = 3 - c
        w = out
    return w


bad = 0
for _ in range(300):
    w = [random.randint(1, 2) for _ in range(random.randint(1, 9))]
    k, n = random.randint(1, 4), random.randint(1, 4)
    cols = [random.randint(1, 2) for _ in range(k)]
    g = act(runs_of(w), n + k)
    c = int("".join(str(x - 1) for x in cols), 2)
    e = act(runs_of(expand(w, cols)), n)
    bad += any((g[(c << n) + i] & ((1 << n) - 1)) != e[i] for i in range(1 << n))
print("C. the action of an expansion is a section of the action: failures", bad)
bad = 0
for _ in range(400):                             # five rows of expansions over a top row with long runs
    top = []
    while len(top) < 40:
        top += [random.randint(1, 2)] * random.choice((1, 1, 2, 9))
    k = 9
    rows = [top]
    for _ in range(k):
        rows.append(expand(rows[-1], [random.randint(1, 2)]))
        if len(rows[-1]) > 400:
            i = random.randrange(len(rows[-1]) - 400)
            rows[-1] = rows[-1][i:i + 400]
    n = random.randint(3, 13)                    # log_{4/3} 13 < 9
    i = random.randrange(5, len(rows[-1]) - n - 5)
    w = rows[-1][i:i + n]
    while len(w) > 2:                            # derive: inner runs exactly, end runs only if they have length 2
        r, last = [], 0
        for x in w:
            if x == last:
                r[-1] += 1
            else:
                r.append(1)
            last = x
        if max(r) > 2:
            bad += 1
            break
        w = r[r[0] == 1:len(r) - (r[-1] == 1)]
print("   words of length at most 13 after 9 lifts that are not smooth:", bad)

# ------------------------------------------------------------ D. the example with large groups (Section 5)
D = 6


def pair(u, v):
    return u + tuple(len(u) + x for x in v)


def swap(u, v):
    return tuple(len(u) + x for x in u) + v


def flip(n):
    return swap(one(n - 1), one(n - 1)) if n else (0,)


hh, aa = [(0,)], [(0,)]
u0, v0 = (0,), (0,)
for n in range(1, D + 1):
    h, s_ = hh[-1], flip(n - 1)
    r = power(inv(h), 3)
    new_a = pair(r, mul(mul(s_, r), s_))
    new_h = pair(u0, v0)
    u1 = swap(aa[-1], inv(aa[-1]))
    v1 = swap(mul(s_, power(h, 5)), mul(power(h, 4), s_))
    hh.append(new_h)
    aa.append(new_a)
    u0, v0 = u1, v1
t = [None] + [pair(hh[n - 1], inv(hh[n - 1])) for n in range(1, D + 1)]
k = [None, None] + [pair(t[n - 1], mul(mul(aa[n - 1], inv(t[n - 1])), inv(aa[n - 1]))) for n in range(2, D + 1)]
moves = lambda g: next((j for j in range(1, D + 1) if g(j) is not None and g(j) != one(j)), None)
k1 = lambda n: pair(k[n - 1], one(n - 1)) if n > 2 else None
print("D. first level moved by h, t, k, (k,1), ((k,1),1):", moves(lambda n: hh[n]), moves(lambda n: t[n]),
      moves(lambda n: k[n]), moves(k1), moves(lambda n: pair(k1(n - 1), one(n - 1)) if n > 3 else None))


# ------------------------------------------------------------ E. the maximal inequality of Section 6 on periodic data
# All cyclic words of length 12 over {0, 1}: 1 = "window w and symbol z", 0 = "window w and another symbol".
bad = zero = 0
LEN = 12
for bits in product((0, 1), repeat=LEN):
    m = sum(bits)
    if not m:
        continue
    for u in (2, 3, 4):
        above = reached = 0
        for i in range(LEN):
            if bits[i]:
                ones, best, hit = 0, False, False
                for s in range(1, 4 * LEN + 1):
                    ones += bits[(i + s - 1) % LEN]
                    best |= s > u * ones
                    hit |= s >= u * ones
                above += best
                reached += hit
        bad += (u - 1) * above > LEN - m
        if u * m == LEN:                         # mean zero: the ratio u is reached from each place
            zero += 1
            bad += reached != m
print(f"E. cyclic words of length {LEN}: failures of the maximal inequality and of the threshold: {bad} ({zero} words with mean zero)")
