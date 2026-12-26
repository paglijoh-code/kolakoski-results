"""Second check for b = 16k, written separately from check.py. Usage: columns.py TABLE
Part A uses no table: it makes the three rows from their first letters alone. Part B compares columns, part C the frequencies."""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import groupby
sys.setrecursionlimit(100000)

# ---------- A: rows from first letters only ----------
START = 'b11'                      # first letters of X0, X1, X2; X_{i+1} has the run lengths X_i
def rows(b, limit):
    """Longest prefixes found by mutual reading; X_{i+1} = expansion of X_i with first letter START[i+1]."""
    X = [[b if c == 'b' else 1] for c in START]
    done = [0, 0, 0]               # letters of X_i already used as run lengths
    X = [[], [], []]
    seed = [b if c == 'b' else 1 for c in START]
    out = [bytearray(), bytearray(), bytearray()]   # 1 = letter b, 0 = letter 1
    for i in range(3):
        out[i].append(START[i] == 'b')
    first = [True] * 3
    while min(map(len, out)) < limit:
        for i in range(3):
            j = (i + 1) % 3
            src, dst = out[i], out[j]
            end = min(len(src), done[i] + 200000)
            chunk = bytearray()
            for r in range(done[i], end):
                col = (START[j] == 'b') ^ (r & 1)
                chunk += bytes([col]) * (b if src[r] else 1)
            if first[j] and chunk:
                assert chunk[0] == dst[0]
                chunk = chunk[1:]; first[j] = False
            dst += chunk
            done[i] = end
    return out

def runs(w):
    return [(c, len(list(g))) for c, g in groupby(w)]

# ---------- B: the table as types (letter, column), with the crossing maps of the note two-adic ----------
def read(path):
    T = {}
    for line in open(path):
        i, x, c, w = line.split()
        T[int(i), x] = (c, w)
    return T

def main():
    T = read(sys.argv[1])
    n = [sum(k[0] == i for k in T) for i in range(3)]
    print('symbols per phase', n, 'total', len(T))
    colour = lambda i, x: T[i, x][0]
    below = lambda i, x: (T[i, x][1], (i + 1) % 3)
    run = {}
    for (i, x), (c, w) in T.items():
        assert len(w) == (16 if c == 'b' else 1)
        cs = {colour((i + 1) % 3, y) for y in w}
        assert len(cs) == 1
        run[i, x] = cs.pop()
    DEPTH = 60
    def column(i, x):
        s = ''
        for _ in range(DEPTH):
            s += run[i, x]
            x, i = T[i, x][1][0], (i + 1) % 3
        return s
    col = {k: column(*k) for k in T}
    types = {(k[0], T[k][0], col[k]) for k in T}
    print('different (phase, letter, column to depth %d): %d' % (DEPTH, len(types)))
    @lru_cache(None)
    def cross(a, y):               # a in {'1','b'}, b = 16 here: crossing one letter a from the column y
        if not y:
            return y
        c, v = y[0], y[1:]
        for _ in range(16 if a == 'b' else 1):
            v = cross(c, v)
        return ('b' if c == '1' else '1') + v
    ok = 0
    for (i, x), (c, w) in T.items():
        j = (i + 1) % 3
        v = col[i, x][1:]          # column below the cut, first digit = colour of what follows one row lower
        for y in w:
            m = DEPTH - 1
            assert col[j, y][:m] == v[:m], (i, x, y)
            v = cross(run[i, x], v)
            ok += 1
        if c == 'b':
            assert v[:DEPTH - 1] == col[j, w[0]][:DEPTH - 1]   # the run of 16 returns
    print('images are the children of the types, runs of 16 return:', ok, 'places')
    print('first columns', *[col[i, 'a'][:12] for i in range(3)])

    # exact comparison of infinite columns: refine by (letter below, class of the first child) until nothing changes
    cls = {t: run[t] for t in T}
    while True:
        key = {(i, x): (run[i, x], cls[(i + 1) % 3, w[0]]) for (i, x), (c, w) in T.items()}
        num = {v: q for q, v in enumerate(sorted(set(key.values()), key=str))}
        fresh = {t: num[key[t]] for t in T}
        done = len(set(fresh.values())) == len(set(cls.values()))
        cls = fresh
        if done: break
    print('different infinite columns:', len(set(cls.values())), '; different (phase, letter, infinite column):',
          len({(t[0], T[t][0], cls[t]) for t in T}))
    pairs = set()
    for (i, x), (c, w) in T.items():
        pairs |= {((i + 1) % 3, p, q) for p, q in zip(w, w[1:] + (w[0] if c == 'b' else ''))}
    while True:
        more = {((i + 1) % 3, T[i, p][1][-1], T[i, q][1][0]) for i, p, q in pairs} - pairs
        if not more: break
        pairs |= more
    places = [(i, p, q) for i, p, q in pairs if T[i, p][0] == 'b']
    for i, p, q in places:
        j = (i + 1) % 3
        assert cls[j, T[i, p][1][0]] == cls[j, T[i, q][1][0]]
    print('runs of length b return to their infinite column:', len(places), 'pairs (letter b, next letter)')

    # coded table against the rows of part A
    for b, lim in ((16, 300000), (32, 300000), (48, 300000)):
        X = rows(b, lim)
        U = ['a', 'a', 'a']
        while min(map(len, U)) < lim:
            V = []
            for i in range(3):
                h = (i + 2) % 3
                out = []; size = 0
                for x in U[h]:
                    c, w = T[h, x]
                    s = w * (b // 16) if c == 'b' else w
                    out.append(s); size += len(s)
                    if size > 4 * lim: break
                V.append(''.join(out))
            U = V
        for i in range(3):
            code = bytearray(colour(i, x) == 'b' for x in U[i][:lim])
            assert code == X[i][:lim], (b, i)
            r = runs(X[(i + 1) % 3][:lim])[:-1]
            assert {q for _, q in r} <= {1, b}
            assert bytearray(q == b for _, q in r) == X[i][:len(r)]
        print('b=%d: table = rows from first letters on %d letters each; run lengths in {1,b} and equal to the row above;'
              ' shares of b' % (b, lim), *['%.4f' % (sum(X[i]) / len(X[i])) for i in range(3)])

    # ---------- C: ordering for every k, by exact values and interpolation in u = k-1 ----------
    def tiles(k, steps=15):
        N = {t: 1 for t in T}; Z = {t: int(T[t][0] == 'b') for t in T}
        for _ in range(steps):
            f = lambda v: {(i, x): (k if c == 'b' else 1) * sum(v[(i + 1) % 3, y] for y in w) for (i, x), (c, w) in T.items()}
            N, Z = f(N), f(Z)
        return N, Z
    deg = 15
    pts = [tiles(u + 1) for u in range(deg + 1)]
    # change of basis: values at 0..deg -> power coefficients, exact
    rowsM = [[Fraction(u) ** e for e in range(deg + 1)] + [Fraction(int(u == v)) for v in range(deg + 1)] for u in range(deg + 1)]
    for c in range(deg + 1):
        p = next(r for r in range(c, deg + 1) if rowsM[r][c] != 0)
        rowsM[c], rowsM[p] = rowsM[p], rowsM[c]
        d = rowsM[c][c]; rowsM[c] = [q / d for q in rowsM[c]]
        for r in range(deg + 1):
            if r != c and rowsM[r][c]:
                f = rowsM[r][c]; rowsM[r] = [s - f * q for s, q in zip(rowsM[r], rowsM[c])]
    inv = [r[deg + 1:] for r in rowsM]
    def poly(which, t):
        vals = [p[which][t] for p in pts]
        co = [sum(a * v for a, v in zip(r, vals)) for r in inv]
        assert all(q.denominator == 1 for q in co)
        return [int(q) for q in co]
    N = {t: poly(0, t) for t in T}; Z = {t: poly(1, t) for t in T}
    chk = tiles(40)                                      # a value of k not used for the interpolation
    assert all(sum(c * 39 ** e for e, c in enumerate(N[t])) == chk[0][t] for t in T)
    assert all(sum(c * 39 ** e for e, c in enumerate(Z[t])) == chk[1][t] for t in T)
    def mul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, x in enumerate(p):
            if x:
                for j, y in enumerate(q): r[i + j] += x * y
        return r
    good = 0
    for lo, hi in ((1, 0), (0, 2)):
        for s in T:
            for t in T:
                if s[0] == lo and t[0] == hi:
                    d = [x - y for x, y in zip(mul(Z[t], N[s]), mul(Z[s], N[t]))]
                    assert d[0] > 0 and min(d) >= 0
                    good += 1
    half = 0
    for t in T:
        d = [n - 2 * z for n, z in zip(N[t], Z[t])]
        if t[0] == 2: d = [-q for q in d]
        assert d[0] > 0 and min(d) >= 0; half += 1
    print('ratio differences with positive constant term and no negative coefficient:', good, '; against 1/2:', half)
    for k in (1, 2, 3, 10):
        P = tiles(k, 99)
        f = []
        for i in range(3):
            q = [Fraction(P[1][t], P[0][t]) for t in T if t[0] == i]
            assert max(q) - min(q) < Fraction(1, 10 ** 12)
            f.append(float(min(q)))
        lam = [1 + (16 * k - 1) * q for q in f]
        print('b=%d' % (16 * k), 'f = %.12f %.12f %.12f' % tuple(f), 'means %.6f %.6f %.6f' % tuple(lam),
              'geometric mean %.6f, (1+b)/2 = %.1f' % ((lam[0] * lam[1] * lam[2]) ** (1 / 3), (16 * k + 1) / 2))

    # positivity: strongly connected and aperiodic for the three-step maps
    for i in range(3):
        reach = {}
        for x in [t[1] for t in T if t[0] == i]:
            cur = {x}; steps = 0
            while len(cur) < n[i]:
                for p in range(3): cur = {y for z in cur for y in T[(i + p) % 3, z][1]}
                steps += 3
                assert steps < 60
            reach[x] = steps
        print('phase', i, ': every symbol reaches all symbols of its phase after at most', max(reach.values()), 'steps')

main()
