#!/usr/bin/env python3
"""Exact classification of the fixed sequences of the 126 tier-3 rules.

    python3 classes.py TIER3_LIST STURMIAN_LIST     (standard library, 10 s; do not use -O)

Each line of a list:  NAME w(0,1) w(0,2) w(1,1) w(1,2) ...
Block i of a fixed sequence x is w(q, x_i) with phase q = (i-1) mod 2.
x ~ y means: x_n = y_{n+k} for all large n and some integer k, possibly after
exchanging the letters 1 and 2 in one of the sequences.
Every decision is made in integers, words, or exactly in Q(sqrt d).  Floating
point is used only to guess an optimal policy, which is then verified exactly.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from collections import Counter, defaultdict

NLET = 60000                       # letters generated per sequence
SWAP = str.maketrans("12", "21")


# ---------------------------------------------------------------- Q(sqrt d)
class Q:
    """a + b*sqrt(d), a and b rational."""
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b, d):
        self.a, self.b, self.d = Fr(a), Fr(b), d

    def _c(self, o):
        if isinstance(o, Q):
            assert o.d == self.d
            return o
        return Q(o, 0, self.d)

    def __add__(self, o):
        o = self._c(o)
        return Q(self.a + o.a, self.b + o.b, self.d)
    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b, self.d)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return Q(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - self.d * self.b * self.b
        return Q(self.a / n, -self.b / n, self.d)

    def __truediv__(self, o):
        return self * self._c(o).inv()

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return int(a > 0 or b > 0)
        if a <= 0 and b <= 0:
            return -1
        s = a * a - self.d * b * b          # opposite signs, never 0 here
        return (1 if s > 0 else -1) * (1 if a > 0 else -1)

    def __eq__(self, o):
        if isinstance(o, Q) and o.d != self.d:      # d, o.d squarefree and different
            return self.b == o.b == 0 and self.a == o.a
        o = self._c(o)
        return self.a == o.a and self.b == o.b

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __hash__(self):
        return hash((self.a, self.b, self.d))

    def __float__(self):
        return float(self.a) + float(self.b) * self.d ** 0.5

    def __repr__(self):
        return f"{self.a}{'+' if self.b >= 0 else '-'}{abs(self.b)}*sqrt{self.d}"


def quad_root(A, B, C):
    """The unique root in (0,1) of A t^2 + B t + C, A != 0, irrational."""
    A, B, C = Fr(A), Fr(B), Fr(C)
    disc = (B * B - 4 * A * C)
    n = disc.numerator * disc.denominator    # sqrt(disc) = sqrt(n)/denominator
    f, d, p = 1, n, 2
    while p * p <= d:
        while d % (p * p) == 0:
            d //= p * p
            f *= p
        p += 1
    assert d > 1
    r = Fr(f, disc.denominator) / (2 * A)
    roots = [Q(-B / (2 * A), e * r, d) for e in (1, -1)]
    good = [t for t in roots if t.sign() > 0 and (1 - t).sign() > 0]
    assert len(good) == 1
    return good[0]


# -------------------------------------------------------------------- rules
class Rule:
    def __init__(self, name, words):
        self.name = name
        self.w = {(0, 1): words[0], (0, 2): words[1], (1, 1): words[2], (1, 2): words[3]}
        self.L = {a: len(self.w[0, a]) for a in (1, 2)}
        assert all(len(self.w[q, a]) == self.L[a] for q in (0, 1) for a in (1, 2))
        self.swapped = False

    def generate(self, n):
        w = self.w
        first = 1 if w[0, 1][0] == "1" else 2
        assert w[0, first][0] == str(first)
        out = [w[0, first]]
        length, buf, i = len(out[0]), out[0], 1
        out = list(buf)
        while len(out) < n:
            out.extend(w[i & 1, int(out[i])])
            i += 1
        self.x = "".join(out[:n])

    def exchange(self):
        """Pass to the complementary sequence and its rule."""
        self.w = {(q, a): self.w[q, 3 - a].translate(SWAP) for q in (0, 1) for a in (1, 2)}
        self.L = {1: self.L[2], 2: self.L[1]}
        self.x = self.x.translate(SWAP)
        self.swapped = not self.swapped

    def check_fixed(self):
        out = "".join(self.w[i & 1, int(c)] for i, c in enumerate(self.x[:NLET // 2]))
        assert out[:NLET] == self.x[:len(out)]

    def constants(self):
        """alpha_0, alpha_1, alpha_2, rho, kappa for the letter 2."""
        c = {k: v.count("2") for k, v in self.w.items()}
        a0, a1, a2 = c[0, 1], c[0, 2] - c[0, 1], c[1, 1] - c[0, 1]
        assert c[1, 2] == a0 + a1 + a2 and a2 in (1, -1)
        self.l, self.de = self.L[1], self.L[2] - self.L[1]
        assert set(self.L.values()) == {2, 3}
        self.a2 = a2
        self.rho = quad_root(self.de, self.l - a1, -(a0 + Fr(a2, 2)))
        self.kappa = a1 - self.de * self.rho
        assert (1 - self.kappa).sign() > 0 and (1 + self.kappa).sign() > 0
        assert self.kappa.sign() != 0

    def hull(self):
        """End points of W_1, W_2 for W_c = U{ kappa W_a + t : w(q,a)_{r+1}=c }."""
        maps = {1: set(), 2: set()}
        for (q, a), w in self.w.items():
            for r in range(len(w)):
                t = Fr(-self.a2 * q, 2) + w[:r].count("2") - self.rho * r
                maps[int(w[r])].add((a, t))
        # the graph c -> a must be strongly connected (two letters)
        assert any(a == 2 for a, _ in maps[1]) and any(a == 1 for a, _ in maps[2])
        ks = self.kappa.sign()
        nodes = [(c, e) for c in (1, 2) for e in (1, -1)]        # e=1 max, e=-1 min
        opts = {(c, e): [((a, e * ks), t) for a, t in maps[c]] for c, e in nodes}
        k = float(self.kappa)
        v = dict.fromkeys(nodes, 0.0)
        for _ in range(300):
            v = {n: n[1] * max(n[1] * (float(t) + k * v[m]) for m, t in opts[n]) for n in nodes}
        pol = {n: max(opts[n], key=lambda o: n[1] * (float(o[1]) + k * v[o[0]])) for n in nodes}
        val = {}
        for n in nodes:                      # policy = functional graph; close its cycle
            path, m = [], n
            while m not in path:
                path.append(m)
                m = pol[m][0]
            const, kp = Q(0, 0, self.rho.d), Q(1, 0, self.rho.d)
            for u in path[path.index(m):]:
                const, kp = const + kp * pol[u][1], kp * self.kappa
            z = const / (1 - kp)
            for u in reversed(path[:path.index(m)]):
                z = pol[u][1] + self.kappa * z
            val[n] = z
        for n in nodes:                      # exact verification: optimality everywhere
            cand = [t + self.kappa * val[m] for m, t in opts[n]]
            assert val[n] in cand
            assert all(((val[n] - c) * n[1]).sign() >= 0 for c in cand)
        self.ends = (val[1, -1], val[1, 1], val[2, -1], val[2, 1])
        lo = min(val[1, -1], val[2, -1])
        hi = -min(-val[1, 1], -val[2, 1])
        self.span = hi - lo

    def orbit_check(self):
        """Sanity only (floats): the orbit lies in the hulls and nearly fills them."""
        rho, g = float(self.rho), 0.0
        e = [float(z) for z in self.ends]
        lo, hi = {1: 9., 2: 9.}, {1: -9., 2: -9.}
        D = 0
        for n, ch in enumerate(self.x):
            c = int(ch)
            g = D - rho * n
            if n > 1000:
                lo[c], hi[c] = min(lo[c], g), max(hi[c], g)
            assert e[2 * c - 2] - 1e-6 < g < e[2 * c - 1] + 1e-6
            D += c == 2
        return max(lo[1] - e[0], e[1] - hi[1], lo[2] - e[2], e[3] - hi[2])

    _F = None

    def closed(self, t):
        """Set of t-letter words containing every factor of x, closed under both phases."""
        self._F = self._F or {}
        if t not in self._F:
            seen, todo = {self.x[:t]}, [self.x[:t]]
            while todo:
                u = todo.pop()
                for p in (0, 1):
                    im = "".join(self.w[(p + i) & 1, int(c)] for i, c in enumerate(u))
                    for i in range(len(im) - t + 1):
                        f = im[i:i + t]
                        if f not in seen:
                            seen.add(f)
                            todo.append(f)
            self._F[t] = seen
        return self._F[t]

    def prefix(self):
        self.D = [0]
        for c in self.x:
            self.D.append(self.D[-1] + (c == "2"))

    def P(self, n):
        return self.l * n + self.de * self.D[n]


# ---------------------------------------------------------- the three proofs
def forced_shift(X, Y):
    """(k,j) with W_c(X) = W_c(Y) + k rho + j on all four end points, else None."""
    if not X.rho == Y.rho:
        return None
    tau = X.ends[0] - Y.ends[0]
    if any(not (u - v) == tau for u, v in zip(X.ends, Y.ends)):
        return None
    k = tau.b / X.rho.b
    j = tau.a - k * X.rho.a
    if k.denominator != 1 or j.denominator != 1:
        return None
    return int(k), int(j)


def offset(X, Y, k, j):
    """P_Y(n+k) - k - P_X(n) when D_X(n) - D_Y(n+k) = j."""
    assert (X.l, X.de) == (Y.l, Y.de)
    return X.l * k - X.de * j - k


def prove_equal(X, Y, k, j, local_only=False):
    """Block induction.  Returns (h, n0) or None."""
    s = offset(X, Y, k, j)
    for h in range(0, 5):
        ok = True
        for u in X.closed(2 * h + 1):
            for p in (0, 1):                                 # phase of the middle block of X
                left = "".join(Y.w[(p + k + i) & 1, int(u[h + i])] for i in range(-h, 0))
                rest = "".join(Y.w[(p + k + i) & 1, int(u[h + i])] for i in range(0, h + 1))
                yy, start = left + rest, len(left) - s       # index in yy of X's first letter
                b = X.w[p, int(u[h])]
                if start < 0 or yy[start:start + len(b)] != b:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            break
    else:
        return None
    if local_only:
        return h
    N = NLET - 10
    bad = [n for n in range(max(1, 1 - k), N + 1) if X.x[n - 1] != Y.x[n + k - 1]]
    n0 = bad[-1] + 1 if bad else max(1, 1 - k)
    if n0 > 1000 or X.D[n0] - Y.D[n0 + k] != j:
        return None
    # agreement on [n0,N] gives blocks n0+h..N-h, so letters P(n0+h-1)+1..P(N-h)
    assert X.P(n0 + h - 1) <= N and 2 * (N - h) > N
    return h, n0


def prove_different(X, Y, k, j):
    """No last mismatch.  Returns (t, depth, m) or None."""
    s = offset(X, Y, k, j)
    for t in range(2, 11):
        FX, FY = X.closed(t), Y.closed(t)
        front = set()

        def push(p, cx, cy, wx, wy):
            """wx, wy end at the same place; keep the state unless they disagree there."""
            c = min(len(wx), len(wy))
            assert c > 0
            if wx[len(wx) - c:] == wy[len(wy) - c:]:
                front2.add((p, cx, cy, wx[:len(wx) - c], wy[:len(wy) - c]))

        front2 = set()
        short = False
        for ux in FX:                        # letters x_m .. x_{m+t-1}
            uy = str(3 - int(ux[0])) + ux[1:]
            if uy not in FY:
                continue
            for p in (0, 1):
                wx = "".join(X.w[(p + i) & 1, int(c)] for i, c in enumerate(ux))
                wy = "".join(Y.w[(p + k + i) & 1, int(c)] for i, c in enumerate(uy))
                # right ends, relative to the end of block m of X
                rx = len(wx) - X.L[int(ux[0])]
                ry = len(wy) - Y.L[int(uy[0])] + s
                cut = min(rx, ry)
                nx, ny = len(wx) - (rx - cut), len(wy) - (ry - cut)
                if nx <= 0 or ny <= 0:       # no common stretch: take longer words
                    short = True
                    continue
                push(p, ux[:t - 1], uy[:t - 1], wx[:nx], wy[:ny])
        if short:
            continue
        front, depth = front2, 0
        while front and depth < 40 and len(front) < 200000:
            depth += 1
            front2 = set()
            for p, cx, cy, ox, oy in front:
                q = 1 - p
                for a in "12":
                    if a + cx not in FX:
                        continue
                    for b in "12":
                        if b + cy in FY:
                            push(q, (a + cx)[:t - 1], (b + cy)[:t - 1],
                                 X.w[q, int(a)] + ox, Y.w[(q + k) & 1, int(b)] + oy)
            front = front2
        if front:
            continue
        # block m-depth of X starts right of P_X(m-depth-1); this must be >= m, then it
        # is >= m' for every later m' too, because every block has at least 2 letters
        for m in range(depth + 2 + abs(k), NLET - 10 - abs(k)):
            if X.x[m - 1] != Y.x[m + k - 1] and X.P(m - depth - 1) >= m:
                return t, depth, m
        return None
    return None


# ------------------------------------------------------------ Sturmian rules
def sturmian(words):
    """(c, ch) for an open PCO-1 rule, b = letter with slope c, from the note's formulas."""
    w = {(0, 1): words[0], (0, 2): words[1], (1, 1): words[2], (1, 2): words[3]}
    for b in (1, 2):
        for ph in (0, 1):
            u, v = w[ph, 1], w[ph, 2]
            B = str(b)
            if u.count(B) != 1 or v.count(B) != 1 or B in w[1 - ph, 1] + w[1 - ph, 2]:
                continue
            l = len(w[0, 3 - b])
            de = len(w[0, b]) - l
            if u.index(B) == v.index(B):
                e, f = ph - 2, u.index(B) + 1
            elif len(u) - u.index(B) == len(v) - v.index(B):
                e, f = ph - 1, -(len(u) - 1 - u.index(B))
            else:
                continue
            assert de in (1, -1)
            c = quad_root(2 * de, 2 * l, -1)
            h = (1 - e * l - f - c * e) / (1 + c) if de == 1 else (e * l + f - c * e) / (c - 1)
            return c, c * h
    raise AssertionError("not PCO-1")


def read(fn):
    for line in open(fn):
        p = line.split()
        if p:
            yield p[0], p[1:5]


def main():
    rules = []
    worst = 0
    for name, words in read(sys.argv[1]):
        r = Rule(name, words)
        r.generate(NLET)
        r.constants()
        if (Fr(1, 2) - r.rho).sign() < 0:
            r.exchange()
            r.constants()
        assert (Fr(1, 2) - r.rho).sign() > 0
        r.check_fixed()
        r.hull()
        r.prefix()
        worst = max(worst, r.orbit_check())
        rules.append(r)
    print(f"tier-3 rules: {len(rules)}; letters exchanged in {sum(r.swapped for r in rules)}")
    print(f"end points verified exactly; sanity: orbit within hulls, largest distance to an end point {worst:.4f}")
    for rho, n in Counter(r.rho for r in rules).items():
        print(f"  rho = {rho} = {float(rho):.6f}: {n} rules, (L1,L2) =",
              sorted({(r.L[1], r.L[2]) for r in rules if r.rho == rho}))

    reps, members = [], defaultdict(list)
    eq, internal = [], 0
    for X in rules:
        home = None
        for R in reps:
            kj = forced_shift(X, R)
            if kj is None:
                continue
            e, f = prove_equal(X, R, *kj), prove_different(X, R, *kj)
            assert not (e and f), "contradiction"
            assert e or f, f"undecided {X.name} {R.name} {kj}"
            if e:
                assert home is None
                home = R
                eq.append((X.name, R.name, kj, e))
                # control: a wrong shift must not pass the block test together with its base
                for dk in (-1, 1):
                    for dj in (-1, 0, 1):
                        assert not prove_equal(X, R, kj[0] + dk, kj[1] + dj)
        if home is None:
            reps.append(X)
            home = X
        members[home.name].append(X.name)
    print(f"\nSTEP 1: {len(eq)} pairs (rule, representative) proved equal")
    print("  half-width h of the block window:", dict(sorted(Counter(e[3][0] for e in eq).items())))
    print("  n0:", dict(sorted(Counter(e[3][1] for e in eq).items())),
          " shifts k:", dict(sorted(Counter(e[2][0] for e in eq).items())))
    for a, b, (k, j), (h, n0) in eq:
        print(f"    {a} = {b} shifted: k={k} j={j} h={h} n0={n0}")
    print(f"\nCLASSES: {len(reps)}; sizes", dict(sorted(Counter(map(len, members.values())).items())))
    for R in reps:
        print("   ", *members[R.name])

    slope = wind = 0
    diff = []
    for X, Y in combinations(reps, 2):
        if not X.rho == Y.rho:
            slope += 1
            continue
        kj = forced_shift(X, Y)
        if kj is None:
            wind += 1
            continue
        f = prove_different(X, Y, *kj)
        assert f, f"undecided {X.name} {Y.name}"
        loc = prove_equal(X, Y, *kj, local_only=True)
        diff.append((X.name, Y.name, kj, f, loc))
    n = len(reps)
    print(f"\nSTEP 2: {n*(n-1)//2} pairs of representatives; {slope} differ in slope, "
          f"{wind} in windows, together {slope + wind}; left {len(diff)}")
    print(f"STEP 3: {len(diff)} pairs separated by 'no last mismatch'")
    print("  word length t:", dict(sorted(Counter(d[3][0] for d in diff).items())),
          " depth d:", dict(sorted(Counter(d[3][1] for d in diff).items())))
    print("  mismatch used: m from", min(d[3][2] for d in diff), "to", max(d[3][2] for d in diff))
    print("  control: pairs passing the block test of Step 1:", sum(d[4] is not None for d in diff))
    for a, b, (k, j), (t, dep, m), _ in diff:
        print(f"    {a} / {b}: k={k} j={j} t={t} d={dep} m={m}")

    st = [sturmian(w) for _, w in read(sys.argv[2])]
    cls = []
    for c, ch in st:
        assert (Fr(1, 2) - c).sign() > 0
        for i, (c2, ch2, cnt) in enumerate(cls):
            if c == c2:
                z = ch - ch2
                k = z.b / c.b
                if k.denominator == 1 and (z.a - k * c.a).denominator == 1:
                    cls[i] = (c2, ch2, cnt + 1)
                    break
        else:
            cls.append((c, ch, 1))
    print(f"\nSTURMIAN: {len(st)} rules, {len(cls)} classes, (d, size):", [(c.d, n) for c, _, n in cls])
    slopes = {c for c, _, _ in cls}
    same = [r for r in rules if r.rho in slopes]
    print(f"STEP 4: {len(same)} tier-3 rules have a Sturmian slope; total window lengths:")
    for (z, d), cnt in sorted(Counter((r.span, r.rho.d) for r in same).items(), key=lambda u: float(u[0][0])):
        print(f"    {z} = {float(z):.6f}  (rho = {next(r.rho for r in same if r.rho.d == d)}): {cnt} rules")
    assert all(not r.span == 1 for r in same)
    print("  none equals 1; the two families are disjoint")
    print(f"\nTOTAL: {len(cls)} + {len(reps)} = {len(cls) + len(reps)} classes")


main()
