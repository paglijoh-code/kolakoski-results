"""Checks for sections 5 to 8 of NOTE.md (standard library only).

Lengths and counts are exact integers. Powers with a non-integer exponent are double precision;
the lines that use them are marked (fp). No proof in NOTE.md rests on this program.

A. Every alphabet: the size bounds, the mean, the bounds (1) and the three comparisons of section 5.
B. The stopping identity of section 6.
C. Odd letters: the positive recursion and the counting identity of section 7.
D. Odd letters: numerical values of d, and computed upper bounds for d.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import log

ALPHABETS = ((1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (3, 5))


def expand(lengths, first, a, b):
    """Runs with the given lengths, alternating letters, first run of letter `first`."""
    out, x = [], first
    for n in lengths:
        out += [x] * n
        x = a + b - x
    return tuple(out)


def P(q, w, a, b):
    lengths = (a,) + w + (a,)
    return expand(lengths, q if len(lengths) % 2 else a + b - q, a, b)


def smooth(w, a, b):
    while w:
        r, prev = [], None
        for x in w:
            if x == prev:
                r[-1] += 1
            else:
                r.append(1)
            prev = x
        if max(r) > b or any(n not in (a, b) for n in r[1:-1]):
            return False
        cut = [(b,) if n > a else () for n in ((r[0],) if len(r) == 1 else (r[0], r[-1]))]
        w = cut[0] + tuple(r[1:-1]) + (cut[1] if len(r) > 1 else ())
    return True


# ---------- A and B ----------
def tree(a, b, K):
    levels = [[()]]
    for _ in range(K):
        levels.append([P(q, w, a, b) for w in levels[-1] for q in (a, b)])
    return levels


def part_AB(a, b):
    m, c = Fraction(a + b, 2), Fraction(4 * a, a + b - 2)
    D = log(2) / log(m)
    K = {(1, 2): 11, (1, 3): 8, (2, 3): 8, (1, 4): 7, (2, 4): 7, (2, 5): 7, (3, 5): 6}[a, b]
    T = tree(a, b, K)
    lam = 1 + 1 / (b + 1 + c)
    for k in range(K + 1):
        assert len(set(T[k])) == 2 ** k
        assert sum(len(w) + c for w in T[k]) == 2 ** k * c * m ** k
        if k:
            for i, w in enumerate(T[k]):
                assert lam * (len(T[k - 1][i // 2]) + c) <= len(w) + c <= b * (len(T[k - 1][i // 2]) + c)
    # rows: k-fold plain expansions of the letter b
    rows = [[(b,)]]
    for _ in range(K):
        rows.append([expand(x, q, a, b) for x in rows[-1] for q in (a, b)])
    for level in rows[3:]:
        assert all(2 * (b + 1) * x.count(b) >= len(x) for x in level)
    B = max(b + 1, 2 * a)
    while B < c:
        B += 1
    h = next((h for h in range(1, K + 1) if min(map(len, rows[h])) >= 2 * B), None)
    worst = [0.0, 0.0, 0.0]
    for t in (-0.25, -D, -2 * D, -5.0):
        M = [sum(Counter(len(x) for x in r)[n] * n ** t for n in set(map(len, r))) for r in rows]
        S = [sum((len(w) + float(c)) ** t for w in lev) for lev in T]
        kap = (1 / (2 * (b + 1))) ** t
        for n in range(3, K + 1):
            for j in range(K + 1 - n):
                worst[0] = max(worst[0], M[n + j] / (kap * M[n] * M[j]))
        for k in range(1, K + 1):
            worst[1] = max(worst[1], S[k] / (2 * M[k - 1]))
            if h and h + k <= K:
                worst[2] = max(worst[2], M[h + k] / (2 ** h * S[k]))
    assert max(worst) <= 1
    # stopping identity: 1 + G(n) = sum over leaves = E 2^tau, and the bounds (1)
    top = min(map(len, T[K]))
    lens = sorted(len(w) for lev in T for w in lev)
    N = min(top, 60)
    for n in range(1, N + 1):
        G, leaves, mean = sum(x < n for x in lens), 0, Fraction(0)
        for k in range(1, K + 1):
            stopped = [w for i, w in enumerate(T[k]) if len(w) >= n > len(T[k - 1][i // 2])]
            leaves += len(stopped)
            mean += sum(Fraction(len(w) + c) / (c * m ** k) for w in stopped) / 2 ** k
        assert leaves == 1 + G and mean == 1
    words, p = [()], [1]
    for n in range(1, min(N, 40) + 1):
        words = [w + (x,) for w in words for x in (a, b) if smooth(w + (x,), a, b)]
        p.append(len(words))
        excess = sum(max(0, n - x - 1) for x in lens)
        assert 1 + n + excess <= p[n] <= 1 + n + 3 * excess
        if b == a + 1:
            assert p[n] == 1 + n + excess
    print(f"{{{a},{b}}}: levels 0..{K}: size bounds, mean c*m^k, 2^k words; "
          f"stopping identities for n <= {N}; (1) for n <= {len(p) - 1}, p({len(p) - 1}) = {p[-1]}")
    print("    largest ratio left/right in the three comparisons (fp): "
          + ", ".join(f"{x:.2f}" if x else "depth too small" for x in worst))


# ---------- C and D: odd letters ----------
def sign_levels(a, b, top):
    """Z_{l+2} for all sign words of length l, as Counters of (Z_j, Z_{j-1}, Z_{j-2})."""
    m, d2, dl = (a + b) // 2, ((b - a) // 2) ** 2, (b - a) // 2
    level = [(2 * a + 2 + 2 * a * m, 2 * a + 2, 2)]
    yield level
    for _ in range(top):
        level = [(m * z - 2 * (dl - 1) + s * d2 * x, z, y) for z, y, x in level for s in (-1, 1)]
        yield level


def matrices(a, b):
    m, dl = (a + b) / 2, (b - a) / 2
    if a == 1:
        r = dl
    else:
        lo, hi = dl, m
        f = lambda r: r * r * (m - r) - dl * dl
        lo = 2 * m / 3 if f(2 * m / 3) > 0 else lo          # f decreases beyond 2m/3
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
        r = (lo + hi) / 2
    eta = m - r
    C = 2.0 if r == 1 else 2 * (dl - 1) / (r - 1)
    Bs = [[[eta, r * eta, 2 * e * dl * dl, r], [1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2 * e * dl * dl, r]] for e in (0, 1)]
    Z = (2, 2 * a + 2, 2 * a + 2 + 2 * a * m)
    return Bs, [Z[2], Z[1], Z[0], Z[2] - eta * Z[1] - r * eta * Z[0] - C], C, r, eta


def part_C(a, b):
    m, dl = (a + b) // 2, (b - a) // 2
    Bs, A, C, r, eta = matrices(a, b)
    assert 0 <= C <= 2 and 0 < eta <= 1 and (abs(A[3]) < 1e-9 if a == 1 else A[3] > 0)
    # recursion against explicit words, four histories for each sign word
    K = {(1, 3): 9, (1, 5): 7, (1, 7): 6, (3, 5): 5}[a, b]
    hist = [((), ((),))]
    for _ in range(K):
        hist = [(v + (q,), w + (P(q, w[-1], a, b),)) for v, w in hist for q in (a, b)]
    seen = {}
    for v, w in hist:
        e = tuple(int(v[i] != v[i - 1]) for i in range(1, K - 1))
        z = (2 * a + 2 + 2 * a * m, 2 * a + 2, 2)
        for s in e:
            z = (m * z[0] - dl * dl * z[2] - 2 * (dl - 1) + 2 * dl * dl * s * z[2], z[0], z[1])
        assert z[0] == len(w[-1]) + 2
        seen.setdefault(e, []).append(z[0])
    assert all(len(x) == 4 for x in seen.values()) and len(seen) == 2 ** (K - 2)
    # B_w A <= V <= K0 B_w A, and Lambda Z <= Z' <= bZ
    pairs, K0, low = [(A[:], A[:])], 1.0, []
    for l in range(12):
        new = []
        for V, W in pairs:
            for B in Bs:
                BV = [sum(x * y for x, y in zip(row, V)) for row in B]
                BW = [sum(x * y for x, y in zip(row, W)) for row in B]
                V2 = [BV[0] + C] + BV[1:]
                assert (1 + 1 / (b + 1)) * V[0] <= V2[0] <= b * V[0]
                for x, y in zip(V2, BW):
                    assert x >= y * (1 - 1e-9) - 1e-9
                    if y > 1e-6:
                        K0 = max(K0, x / y)
                new.append((V2, BW))
        pairs = new
    print(f"{{{a},{b}}}: recursion on {len(hist)} words of level {K}; r = {r:.4f}, eta = {eta:.4f}, C = {C:.4f}, "
          f"H_1 = {abs(A[3]):.3f}; V/B_wA <= {K0:.2f} for 12 signs (fp)")


def zero(f, lo, hi):
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    return (lo + hi) / 2


def part_D(a, b, depth, qdepth):
    m = (a + b) / 2
    D = log(2) / log(m)
    prev, G_levels = None, []
    for l, level in enumerate(sign_levels(a, b, depth)):
        zs = [z[0] for z in level]
        G_levels.append(zs)
    d = zero(lambda s: sum(z ** -s for z in G_levels[-1]) - sum(z ** -s for z in G_levels[-2]), D, 1.3)
    # counting: G(n) = 3 + 4 * #{sign words with Z < n+2} = 4 * leaves - 1
    n0, top = 2 * a + 2 + 2 * a * int(m), min(G_levels[-1]) - 2
    everything = sorted(z for zs in G_levels[:-1] for z in zs)
    lo, hi, n, i = 9.9e9, 0.0, 64, 0
    while n <= top:
        while i < len(everything) and everything[i] < n + 2:
            i += 1
        g = (3 + 4 * i) / n ** d
        lo, hi = min(lo, g), max(hi, g)
        n = max(n + 1, n * 101 // 100)
    # J_l at d
    Bs = matrices(a, b)[0]
    Js, vecs = [], [[1.0] * 4]
    for l in range(13):
        if l:
            # rows of B_w summed over columns: multiply B_{w_l}...B_{w_1} (1,1,1,1)
            vecs = [[sum(x * y for x, y in zip(row, v)) for row in B] for v in vecs for B in Bs]
        Js.append(sum(sum(v) ** -d for v in vecs))
    # upper bound: beta_n(-s) < 1 with beta_n = sum over colour strings of (number of letters b)^(-s)
    ha, hb = a // 2, b // 2
    state = Counter({(0, 0, 1, 0): 1})
    for _ in range(qdepth):
        new = Counter()
        for (ao, ae, bo, be), k in state.items():
            qo, qe = ao * (ha + 1) + bo * (hb + 1), ao * ha + bo * hb
            oo, oe = ae * ha + be * hb, ae * (ha + 1) + be * (hb + 1)
            new[qo, qe, oo, oe] += k
            new[oo, oe, qo, qe] += k
        state = new
    count = Counter()
    for (ao, ae, bo, be), k in state.items():
        count[bo + be] += k
    assert sum(count.values()) == 2 ** qdepth
    Q = lambda s: sum(k * n ** -s for n, k in count.items())
    s0 = zero(lambda s: Q(s) - 1, D, 3.0)
    up = int(s0 * 100 + 2) / 100
    assert Q(up) < 1
    print(f"{{{a},{b}}}: D = {D:.4f}, d ~ {d:.4f} ({depth} signs), G(n)/n^d in [{lo:.2f}, {hi:.2f}] for 64 <= n <= {top}, "
          f"J_4, J_8, J_12 = {Js[4]:.3f}, {Js[8]:.3f}, {Js[12]:.3f}")
    print(f"    beta_{qdepth}(-{up}) = {Q(up):.3f} < 1, so d < {up} and p(n) = O(n^{1 + up:.2f})")
    return d


print("A, B. every alphabet")
for a, b in ALPHABETS:
    part_AB(a, b)
print("C. odd letters, the positive recursion")
for a, b in ((1, 3), (1, 5), (1, 7), (3, 5)):
    part_C(a, b)
print("D. odd letters, numerical values (fp)")
for a, b in ((1, 3), (1, 5), (1, 7), (3, 5)):
    part_D(a, b, 17, 17)
print("all checks passed")
