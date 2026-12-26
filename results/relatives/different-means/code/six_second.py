"""Second check of the six-phase table, written separately from six.py, b = 16(2k+1), first letters 1,1,1,b,1,b in turn.
Digit 0 is the letter 1, digit 1 is b. Exact integers, standard library."""
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
PATH = '000101'
ORDER = [1, 4, 5, 0, 3, 2]

@lru_cache(None)
def cross(b, a, col):                      # colours of the rows below after one letter a is crossed
    if not col:
        return col
    c, v = col[0], col[1:]
    for _ in range(b if a == '1' else 1):
        v = cross(b, c, v)
    return ('0' if c == '1' else '1') + v

# ---- 1. the table: names (phase, letter, 15 digits), found at b = 16 from the six seeds
def seedcol(i, n):
    return ''.join(PATH[(i + j) % 6] for j in range(n))
def kids(b, a, col, n):
    c, v, out = col[0], col[1:], []
    for _ in range(n if a == '1' else 1):
        out.append((c, v)); v = cross(b, c, v)
    return out
D, STEPS = 15, 32
level = {(i, PATH[i - 1], seedcol(i, D + STEPS)) for i in range(6)}
for _ in range(STEPS):
    level = {((i + 1) % 6, c, v) for i, a, col in level for c, v in kids(16, a, col, 16)}
S = sorted(level)
name = {(i, a, col[:14]): (i, a, col) for i, a, col in S}
assert len(name) == len(S)
print('symbols per phase', [sum(s[0] == i for s in S) for i in range(6)], 'total', len(S), '; 14 digits are enough to tell them apart')
U, V = {}, {}
for s in S:
    w = [name[(s[0] + 1) % 6, c, v] for c, v in kids(16, s[1], s[2], 32)]
    U[s], V[s] = w[:16], w[16:]
seeds = [(i, PATH[i - 1], seedcol(i, D)) for i in range(6)]
assert all(s in U for s in seeds)
print('long symbols per phase', [sum(s[0] == i and s[1] == '1' for s in S) for i in range(6)], '; U = V for', sum(U[s] == V[s] for s in S if s[1] == '1'), 'of them')
def image(s, k):
    return U[s] + (V[s] + U[s]) * k if s[1] == '1' else U[s]

# ---- 2. runs: for k = 0,1,2,3 and, by the list of joints UV, VU, for all k
def closure(blocks):
    P = {p for w in blocks.values() for p in zip(w, w[1:])}
    todo = list(P)
    while todo:
        x, y = todo.pop()
        q = (blocks[x][-1], blocks[y][0])
        if q not in P:
            P.add(q); todo.append(q)
    return P
colour = {s: {t[1] for t in U[s] + V[s]} for s in S}
assert all(len(c) == 1 and c == {s[2][0]} for s, c in colour.items())
allk = closure({s: image(s, 1) for s in S})
assert closure({s: image(s, 2) for s in S}) == allk and closure({s: image(s, 0) for s in S}) <= allk
assert all(colour[x] != colour[y] for x, y in allk)
print('legal pairs per phase', [sum(x[0] == i for x, y in allk) for i in range(6)], '; neighbours always have runs of different letters')
assert all(U[seeds[i]][0] == seeds[(i + 1) % 6] for i in range(6))
reach, first = {s: {s} for s in S}, None
for n in range(1, 61):
    reach = {s: set().union(*(reach[t] for t in set(U[s]))) for s in S}
    if first is None and all(len(reach[s]) == sum(t[0] == (s[0] + n) % 6 for t in S) for s in S):
        first = n
    if n == 30:
        assert first is not None
print('every symbol reaches every symbol of the right phase, first after', first, 'steps (U alone)')

# ---- 3. true columns over {1,b}: follow first children, compare with the crossing maps of the alphabet itself
def column(s, n):
    out = ''
    for _ in range(n):
        out += s[2][0]; s = U[s][0]
    return out
LEN = 64
col = {s: column(s, LEN) for s in S}
for b in (16, 48, 80):
    k = (b // 16 - 1) // 2
    bad, where, places = [], set(), 0
    for s in S:
        v = col[s][1:]
        for t in image(s, k):
            assert v == col[t][:LEN - 1]; places += 1
            v = cross(b, s[2][0], v)
        if s[1] == '1' and v != col[s][1:]:
            bad.append(s); where.add(next(j for j in range(LEN - 1) if v[j] != col[s][1 + j]))
    print('b =', b, ': images are true children at', places, 'places; runs not returning', len(bad), 'phases', [sum(s[0] == i for s in bad) for i in range(6)], 'first changed digit', where)
    cross.cache_clear()

# ---- 4. returns for every k: lengths mod 2, both parities of k, through 650 steps
sets = []
for odd in (0, 1):
    val, hit = {s: 1 for s in S}, {}
    for h in range(1, len(S) + 10):      # 641 steps after the ninth one: then 0 for ever (Cayley-Hamilton)
        val = {s: sum(val[t] for t in image(s, odd)) % 2 for s in S}
        for s in S:
            if s[1] == '1' and val[s]:
                hit.setdefault(s, []).append(h)
    sets.append(set(hit))
    print('k', 'odd ' if odd else 'even', ':', len(hit), 'long symbols with an odd length, first at', {h[0] for h in hit.values()}, ', all odd steps', {tuple(h) for h in hit.values()}, "through step", len(S) + 9)
assert sets[0] == sets[1] == set(bad)
types = {(s[1], col[s]) for s in bad}
print('different types (letter, column) among them', len(types), '; different types in all', len({(s[1], col[s]) for s in S}))

# ---- 5. frequencies for all k: integers at k = K, a huge power of two, contain all coefficients
SHIFT = 700; K = 1 << SHIFT
def push(f, k):
    out = {}
    for s in S:
        x = sum(f[t] for t in U[s])
        out[s] = x + k * (x + sum(f[t] for t in V[s])) if s[1] == '1' else x
    return out
def tower(k, steps):
    n, z = {s: 1 for s in S}, {s: int(s[1]) for s in S}
    for _ in range(steps):
        n, z = push(n, k), push(z, k)
    return n, z
def positive(d):                             # d as polynomial in k: constant term > 0 and no negative coefficient
    j = 0
    while d:
        c = d & (K - 1); d >>= SHIFT
        if c >> (SHIFT - 1):
            return False
        if j == 0 and c == 0:
            return False
        j += 1
        if d < 0:
            return False
    return j > 0
n1, z1 = tower(1, 42)
assert 4 * max(n1.values()) ** 2 < K // 4    # so the coefficients of all products below are smaller than K/4
n, z = tower(K, 42)
checks = 0
for i, j in zip(ORDER, ORDER[1:]):
    p, q = z[seeds[i]] + z[seeds[j]], n[seeds[i]] + n[seeds[j]]
    for s in S:
        if s[0] == i:
            assert positive(p * n[s] - z[s] * q); checks += 1
        if s[0] == j:
            assert positive(z[s] * q - p * n[s]); checks += 1
for s in S:
    d = n[s] - 2 * z[s]
    assert positive(-d if s[0] in (2, 3) else d); checks += 1
print('order of the frequencies f1<f4<f5<f0<1/2<f3<f2 for every k >= 0:', checks, 'polynomials with constant term > 0 and no negative coefficient')

# ---- 6. numbers
for k in (0, 1):
    n, z = tower(k, 120)
    r = {s: int(s in sets[0]) for s in S}
    for _ in range(120):
        r = push(r, k)
    print('b =', 16 * (2 * k + 1))
    for i in range(6):
        T = [s for s in S if s[0] == i]
        f = [z[s] * 10 ** 12 // n[s] for s in T]; g = [r[s] * 10 ** 12 // z[s] for s in T]
        assert max(f) - min(f) <= 1 and max(g) - min(g) <= 1
        print('   row', i, 'share of b 0.%012d' % min(f), ' runs below its letters b that do not return 0.%012d' % min(g))

# ---- 7. real words: expand letters alone, first letters from the path
for k, steps in ((0, 7), (1, 5)):
    b = 16 * (2 * k + 1)
    for i in range(6):
        state, row = [seeds[i]], bytearray([int(seeds[i][1])]); p = i
        for _ in range(12):
            c, new = int(PATH[p % 6]), bytearray()
            for a in row:
                new += bytes([c]) * (b if a else 1); c ^= 1
            state = [t for s in state for t in image(s, k)]; row = new; p += 1
            assert row == bytearray(int(s[1]) for s in state)
            if len(state) > 50000: break
print('real expansions agree with the coded rows (b = 16, 48, six starts each)')
