"""Second check of the two loops, written separately from loops.py; only the 44 states and the two control words are the same.
The images come from the crossing maps of the note two-adic on long columns. Digit 0 is the letter 1, digit 1 is b. Exact integers."""
import random, sys
from fractions import Fraction
from functools import lru_cache
sys.setrecursionlimit(10000)
HEX = '02 03 04 05 08 0c 10 14 1a 1b 1c 1d 24 2c 34 3c 44 4c 54 5c 62 63 64 65 68 6c 70 74 7a 7b 7c 7d 84 94 9c a4 ac b4 c4 d4 dc e4 ec f4'
ROOT = sorted('{:08b}'.format(int(h, 16)) for h in HEX.split())
LOOP = ['101011010100100100', '100100100100100100']
S = set(ROOT)
print('start states', len(S))

@lru_cache(None)
def cross(b, a, col):                      # colours of the rows below, after one letter a of the upper row is crossed
    if not col:
        return col
    c, v = col[0], col[1:]
    for _ in range(b if a == '1' else 1):
        v = cross(b, c, v)
    return ('0' if c == '1' else '1') + v

def children(b, a, col):                   # types (letter, column) one row below, and the column after the last one
    c, v, out = col[0], col[1:], []
    for _ in range(b if a == '1' else 1):
        out.append((c, v)); v = cross(b, c, v)
    return out, v

# ---- 1. images from the crossing maps; the digits after the seventh are the controls and never move
def tables(e, b):
    tab, alph = [], S
    for i in range(18):
        f = {}
        for x in sorted(alph):
            got = set()
            for nxt in (0, 1):
                tail = LOOP[e][i:] + LOOP[nxt] + LOOP[1 - nxt]
                kids, end = children(b, x[0], x[1:] + tail)
                assert all(v[7:] == tail[1:] for _, v in kids)
                if x[0] == '1':
                    assert end == kids[0][1] and kids[:16] * (b // 16) == kids      # the run returns after 16
                got.add(tuple(c + v[:7] for c, v in kids[:16]))
            assert len(got) == 1                      # the same for both continuations
            f[x] = got.pop()
            assert len(f[x]) == (16 if x[0] == '1' else 1) and {y[0] for y in f[x]} == {x[1]}
        tab.append(f)
        alph = {y for w in f.values() for y in w}
    assert alph == S
    return tab, [len(f) for f in tab]
T = []
for e in (0, 1):
    tab, sizes = tables(e, 16)
    for b in (32,):
        assert tables(e, b)[0] == tab
    T.append(tab)
    print('loop', e, 'returns to the 44 states; numbers of states', sizes)

# ---- 2. pairs of neighbours, closed under both loops in any order
work, pairs, tests = [], set(), 0
def through(e, start):
    """all pairs at the end of loop e that come from the pairs in start or are born inside images"""
    global tests
    cur = set(start)
    for f in T[e]:
        for x, y in cur:
            tests += 1
            assert x[1] != y[1]                       # neighbouring runs have different letters
        new = {(f[x][-1], f[y][0]) for x, y in cur}
        for w in f.values():
            m = len(w)
            if m > 1:
                new |= {(w[j], w[(j + 1) % m]) for j in range(m)}
        cur = new
    return cur
while True:
    more = through(0, pairs) | through(1, pairs)
    if more <= pairs:
        break
    pairs |= more
print('legal pairs', len(pairs), '; tests of different letters', tests)
for x, y in pairs:                                    # stronger: the second column is the first one after crossing
    for e in (0, 1):
        for g in (0, 1):
            t = LOOP[e] + LOOP[g]
            assert cross(16, x[0], x[1:] + t) == y[1:] + t
print('every legal pair is a true crossing for the next 36 digits')

# ---- 3. every image of a loop contains all 44 states
for e in (0, 1):
    for x in ROOT:
        cur = {x}
        for f in T[e]:
            cur = {y for z in cur for y in f[z]}
        assert cur == S
print('every image of one loop contains all 44 states')

# ---- 4. shares: exact counts for many k, interpolation in u = k-1, comparison of coefficients
def counts(e, k, n=None, z=None):
    n = n or {x: 1 for x in ROOT}
    z = z or {x: int(x[0]) for x in ROOT}
    for f in reversed(T[e]):
        m = lambda x: k if x[0] == '1' else 1
        n, z = ({x: m(x) * sum(n[y] for y in w) for x, w in f.items()}, {x: m(x) * sum(z[y] for y in w) for x, w in f.items()})
    return n, z
DEG = 18
def interpolate(vals):                                # Newton form at u = 0..DEG, then coefficients
    d = list(vals); c = []
    for j in range(DEG + 1):
        c.append(d[0]); d = [b - a for a, b in zip(d, d[1:])]
    poly, base = [Fraction(0)] * (DEG + 1), [Fraction(1)]
    for j in range(DEG + 1):
        for i, a in enumerate(base):
            poly[i] += c[j] * a
        nb = [Fraction(0)] * (len(base) + 1)
        for i, a in enumerate(base):
            nb[i + 1] += a / (j + 1); nb[i] -= a * j / (j + 1)
        base = nb
    assert all(p.denominator == 1 for p in poly)
    return [int(p) for p in poly]
P = []
for e in (0, 1):
    data = [counts(e, k) for k in range(1, DEG + 2)]
    P.append([{x: interpolate([d[i][x] for d in data]) for x in ROOT} for i in (0, 1)])
    far = counts(e, 40)
    for i in (0, 1):
        assert all(sum(c * 39 ** j for j, c in enumerate(P[e][i][x])) == far[i][x] for x in ROOT)
def times(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, c in enumerate(q):
            r[i + j] += a * c
    return r
done, least = 0, None
for x in ROOT:
    for y in ROOT:
        d = [a - c for a, c in zip(times(P[1][1][y], P[0][0][x]), times(P[0][1][x], P[1][0][y]))]
        assert d[0] > 0 and min(d) >= 0
        done += 1
print('comparisons Z1(y)N0(x) - Z0(x)N1(y):', done, 'polynomials in k-1, constant term > 0, no negative coefficient')
def show(lo, hi):
    return '[%.9f, %.9f]' % (lo, hi)
for k in (1, 2, 3, 10, 1000):
    r = []
    for e in (0, 1):
        n, z = counts(e, k); s = [Fraction(z[x], n[x]) for x in ROOT]; r.append((min(s), max(s)))
    assert r[0][1] < r[1][0]
    print('b = %5d  loop 0' % (16 * k), show(*r[0]), ' loop 1', show(*r[1]))

# ---- 5. test on real words: expand letters alone, first letters from the column, letters alternate from run to run
rng = random.Random(1)
def expand(word, first):
    out, c = bytearray(), first
    for a in word:
        out += bytes([c]) * (16 if a else 1); c ^= 1
    return out
words = 0; longest = 0
plist = sorted(pairs)
for trial in range(8):
    e, g = rng.randrange(2), rng.randrange(2)
    x, y = rng.choice(plist)
    controls, tab = LOOP[e] + LOOP[g], T[e] + T[g]
    state = [x, y]; row = bytearray(int(s[0]) for s in state); i = 0
    while i < 36 and len(state) < 200000:
        colour = int(state[0][1])                     # first digit of the column at the left end
        row = expand(row, colour)
        state = [q for s in state for q in tab[i][s]]
        assert row == bytearray(int(s[0]) for s in state)
        i += 1
        if len(state) > 20000:                        # keep a piece that starts at a letter of the row
            longest = max(longest, len(state))
            j = rng.randrange(len(state) - 3); state = state[j:j + 3]; row = row[j:j + 3]
    words += 1; assert i == 36
print('real expansions agree with the coded rows through two loops:', words, 'starts, longest row', longest)
