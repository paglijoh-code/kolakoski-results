"""Exact checks of the ray and tower identities of Section 10 (NOTE.md, Appendix D).

Standard library only. Deterministic (fixed random seed). About twenty-five seconds.

  1. Formula (10.1) for the map Y (Upsilon) at a transition, on 3000 random towers of height 9.
  2. The reflection formula rho(iu) = i C g_i^2(u) equals the geometric reflection of a tower,
     for every orientation ray of length <= 12.
  3. The first-return recursion (10.10) equals the length of the expansion, and the extreme
     lengths l_-(n), l_+(n) and the fair mean 2(3/2)^(n-1), for n <= 16 (all rays).
  4. Theorem 16(b): nu[p] = L_{r+1}(p) / (2 * 3^r) is rho-symmetric and satisfies the cylinder
     form of stationarity (Section 10.9) for the maps chi_{k,i} with probabilities 3^(-k), as exact
     rational identities, for every word p of length r <= 10.

Conventions: letters 1, 2; C exchanges them; g_c(iu) = (3-i) g_i^c(u) crosses a letter c;
an orientation ray v at a letter 2 lists the colour of the first run of each level
(v_j = colour of the first run of level j+1).
"""
import itertools
import random
import sys
from fractions import Fraction
from functools import lru_cache

sys.setrecursionlimit(10000)


@lru_cache(maxsize=None)
def g(c, u):
    """Crossing a letter c, on finite prefixes: g_c(iu) = (3-i) g_i^c(u)."""
    if not u:
        return ()
    i = u[0]
    rest = u[1:]
    for _ in range(c):
        rest = g(i, rest)
    return (3 - i,) + rest


def g_inv(c, u):
    """Inverse of g_c on prefixes of the same length (brute force)."""
    for t in itertools.product((1, 2), repeat=len(u)):
        if g(c, t) == u:
            return t
    raise ValueError


def upsilon(r):
    """The cost-two map of (10.1) on letter-including rays."""
    if r[0] == 2:
        return g(r[1], r[2:])
    return g_inv(3 - r[1], r[2:])


@lru_cache(maxsize=None)
def rho(u):
    """Reflection of orientation rays: rho(iu) = i C g_i^2(u)."""
    if not u:
        return ()
    i = u[0]
    rest = g(i, g(i, u[1:]))
    return (i,) + tuple(3 - c for c in rest)


def expand(row, first_colour):
    out, parent, c = [], [], first_colour
    for k, a in enumerate(row):
        out += [c] * a
        parent += [k] * a
        c = 3 - c
    return out, parent


def tower(v, n):
    """Rows 0..n of the expansion of a single 2 with orientation ray v."""
    rows = [[2]]
    for j in range(n):
        rows.append(expand(rows[-1], v[j])[0])
    return rows


def L(n, v):
    """|W_n(v)| = sum of the letters of row n-1; uses v_0..v_{n-2} only."""
    return sum(tower(v, n - 1)[n - 1]) if n > 0 else 1


# 1. Formula (10.1).
random.seed(1)
bad = 0
for trial in range(3000):
    H = 9
    a = random.choice([1, 2])
    b = 3 - a
    row = [random.choice([1, 2]) for _ in range(2)] + [a, b] + [random.choice([1, 2]) for _ in range(2)]
    cut = 3  # the cut before index 3, between a and b: a transition
    rows, cuts, pars = [row], [cut], []
    for h in range(H):
        col = random.choice([1, 2])  # colour of the first child of the letter after the cut
        fc = col if cuts[-1] % 2 == 0 else 3 - col
        new, par = expand(rows[-1], fc)
        rows.append(new)
        cuts.append(par.index(cuts[-1]))
        pars.append(par)
    r = tuple(rows[k][cuts[k]] for k in range(H + 1))  # letter-including ray at the cut
    ch = [i for i, p in enumerate(pars[0]) if p == (cut - 1 if a == 2 else cut)]
    assert len(ch) == 2
    pos = pars[1].index(ch[1])  # the internal cut of the double, one row later
    chain = [rows[2][pos]]
    for k in range(3, H + 1):
        pos = pars[k - 1].index(pos)
        chain.append(rows[k][pos])
    if upsilon(r)[:len(chain)] != tuple(chain):
        bad += 1
print("formula (10.1): 3000 towers, mismatches", bad)

# 2. Reflection formula versus geometric reflection.
bad = 0
for n in range(1, 13):
    for v in itertools.product((1, 2), repeat=n):
        levels = tower(v, n)
        geometric = tuple(levels[j + 1][-1] for j in range(n))
        if rho(v) != geometric:
            bad += 1
print("reflection formula = reflected tower, rays of length <= 12, mismatches", bad)


# 3. First-return recursion, extreme lengths, fair mean.
def k_cost(w):
    for idx, c in enumerate(w):
        if c == 2:
            return idx + 1
    return None


def L_rec(v, n):
    if n == 0:
        return 1
    tot = 0
    for w in (v, rho(v)):
        k = k_cost(w[:n])
        tot += L_rec(w[k:], n - k) if (k is not None and k <= n) else 1
    return tot


random.seed(1)
bad = 0
for trial in range(300):
    n = random.randint(1, 14)
    v = tuple(random.choice((1, 2)) for _ in range(n + 3))
    if not (L(n, v) == L(n, rho(v)) == L_rec(v, n)):
        bad += 1
print("recursion (10.10) and reflection invariance, 300 random rays, mismatches", bad)
lo, hi = [], []
for n in range(1, 17):
    vals = [L_rec(v + (1, 1), n) for v in itertools.product((1, 2), repeat=max(n - 1, 0))]
    assert Fraction(sum(vals), len(vals)) == 2 * Fraction(3, 2) ** (n - 1)
    lo.append(min(vals))
    hi.append(max(vals))
print("l_-(n), n=1..16:", *lo)
print("l_+(n), n=1..16:", *hi)
print("fair mean 2(3/2)^(n-1), n=1..16: exact")


# 4. Theorem 16(b) as exact cylinder identities.
def nu(p):
    r = len(p)
    return Fraction(L(r + 1, p), 2 * 3 ** r)


def nu_pre(k, p):
    """nu(beta_k^{-1}[p]) with beta_k u = 1^(k-1) 2 u."""
    r = len(p)
    w = (1,) * (k - 1) + (2,)
    if r <= k:
        return Fraction(1) if w[:r] == p else Fraction(0)
    return nu(p[k:]) if p[:k] == w else Fraction(0)


def rhs(p):
    r = len(p)
    rp = rho(p)
    s = Fraction(0)
    for k in range(1, r + 1):
        s += Fraction(1, 3 ** k) * (nu_pre(k, p) + nu_pre(k, rp))
    s += Fraction(1, 2 * 3 ** r) * ((p == (1,) * r) + (rp == (1,) * r))  # all k > r
    return s


for r in range(1, 11):
    bad = 0
    for p in itertools.product((1, 2), repeat=r):
        assert rho(rho(p)) == p
        if nu(p) != nu(rho(p)) or nu(p) != rhs(p):
            bad += 1
    print("Theorem 16(b), words of length", r, "failures", bad)
