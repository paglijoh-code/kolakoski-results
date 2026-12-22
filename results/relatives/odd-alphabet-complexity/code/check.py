"""Checks for NOTE.md (standard library only, exact integer arithmetic except where marked).

1. The length recursion (Lemma 1) on explicit words, for several odd alphabets.
2. A direct count of smooth words from the definition in section 1, compared with
     - the lower bound (1) taken from Cassaigne and Henry, Proposition 3.12,
     - their exact formula (5) with five trees,
     - the bound of Theorem 1.
3. The first table of section 8: exact p(n) over {1,3} from formula (5).
4. The numerical constants of the proof.
"""
from math import log, sqrt


# ---------- definitions ----------
def runs(w):
    out = []
    for x in w:
        if out and out[-1][0] == x:
            out[-1][1] += 1
        else:
            out.append([x, 1])
    return out


def smooth(w, a, b):
    """Section 1: derive down to the empty word."""
    while w:
        r = [n for _, n in runs(w)]
        if max(r) > b or any(n not in (a, b) for n in r[1:-1]):
            return False
        ends = [r[0]] if len(r) == 1 else [r[0], r[-1]]
        cut = [(b,) if n > a else () for n in ends]
        w = cut[0] + tuple(r[1:-1]) + (cut[1] if len(r) > 1 else ())
    return True


def P(q, w, a, b):
    """Run lengths a, w_1, ..., w_n, a; the last run has letter q."""
    lengths = (a,) + tuple(w) + (a,)
    out, letter = [], q
    for n in reversed(lengths):
        out += [letter] * n
        letter = a + b - letter
    return tuple(reversed(out))


# ---------- 1. the length recursion ----------
def recursion(a, b, depth):
    m, d = (a + b) // 2, (b - a) // 2
    sign = {a: -1, b: 1}
    cases = 0
    level = [((), ((),))]                      # (bits v_1..v_k, words w_0..w_k)
    for _ in range(depth):
        new = []
        for bits, ws in level:
            for q in (a, b):
                new.append((bits + (q,), ws + (P(q, ws[-1], a, b),)))
        level = new
        for bits, ws in level:
            k = len(bits) - 1                  # test the step k -> k+1
            if k >= 2:
                e = sign[bits[k - 1]] * sign[bits[k - 2]]      # eps_k * eps_{k-1}
                assert len(ws[k + 1]) == m * len(ws[k]) + 2 * a - e * d * d * (len(ws[k - 2]) + 2)
                cases += 1
    print(f"recursion {{{a},{b}}}: {cases} words of level 3..{depth}, all agree")


# ---------- trees, words stored as letter counts at odd/even places from the right ----------
def child(q, w, a, b):
    """Same encoding of P_q(w); w = (a_odd, a_even, b_odd, b_even); a and b odd."""
    ao, ae, bo, be = w
    ha, hb = a // 2, b // 2
    # tail q^a starts at place 1; the run of the i-th letter from the right starts at a place = i+1 mod 2
    qo = ha + 1 + ae * (ha + 1) + be * (hb + 1)
    qe = ha + ae * ha + be * hb
    oo = ao * ha + bo * hb
    oe = ao * (ha + 1) + bo * (hb + 1)
    if (ao + ae + bo + be) % 2 == 0:           # leftmost block: a letters from an even place
        oo, oe = oo + ha, oe + ha + 1
    else:
        qo, qe = qo + ha + 1, qe + ha
    return (qo, qe, oo, oe) if q == a else (oo, oe, qo, qe)


def block(x, n, a):
    o, e = (n + 1) // 2, n // 2
    return (o, e, 0, 0) if x == a else (0, 0, o, e)


def lengths(root, M, a, b):
    """h[l] = number of vertices of length l < M in the tree with this root."""
    h = [0] * M
    if sum(root) < M:
        h[sum(root)] += 1
    stack = [root]
    while stack:
        w = stack.pop()
        L = 2 * a + a * (w[0] + w[1]) + b * (w[2] + w[3])      # length of both children
        if L < M:
            h[L] += 2
            stack.append(child(a, w, a, b))
            stack.append(child(b, w, a, b))
    return h


def summed_twice(h):
    """n -> sum over vertices of max(0, n - length - 1), for n = 0..len(h)."""
    out, s, p = [0], 0, 0
    for x in h:
        p += s
        s += x
        out.append(p)
    return out


def formulas(a, b, M):
    """(lower bound (1), exact formula (5)) for n = 0..M."""
    roots = [(0, 0, 0, 0)] + [block(x, n, a) for n in (a, b - 1) for x in (a, b)]
    T, T1, T2, T3, T4 = (summed_twice(lengths(r, M, a, b)) for r in roots)
    low = [1 + n + T[n] for n in range(M + 1)]
    return low, [low[n] + T1[n] + T2[n] - T3[n] - T4[n] for n in range(M + 1)]


# ---------- constants of the proof (floating point) ----------
def constants(a, b):
    m, d = (a + b) / 2, (b - a) / 2
    c = 2 * a / (m - 1)
    rho0 = d * d / (m * (b + 1) ** 2)
    if (a, b) == (1, 3):
        rho0 = 81 / 968
    theta = m * (1 + sqrt(1 - rho0 ** 2)) / 2
    t = log(2) / log(theta)
    return theta, t, log(2) / log(m), 0.25 / (8 * c * m * m) ** t


# ---------- 2. direct count ----------
def direct(a, b, M):
    low, exact = formulas(a, b, M)
    _, t, _, C = constants(a, b)
    words, p = [()], [1]
    for n in range(1, M + 1):
        words = [w + (x,) for w in words for x in (a, b) if smooth(w + (x,), a, b)]
        p.append(len(words))
    assert p == exact[:M + 1]
    assert all(x >= y for x, y in zip(p, low))
    assert all(p[n] >= C * n ** (1 + t) for n in range(1, M + 1))
    print(f"direct count {{{a},{b}}}, n <= {M}: p(0..12) = {p[:13]}")
    print(f"    p({M}) = {p[M]} >= {low[M]} = bound (1); formula (5) exact for every n <= {M}")
    return p


assert P(1, (3, 1), 1, 3) == (3, 1, 1, 1, 3, 1)
for a, b, K in ((1, 3, 10), (1, 5, 8), (3, 5, 6), (1, 7, 6), (3, 7, 5), (5, 9, 4)):
    recursion(a, b, K)
for a, b, M in ((1, 3, 110), (1, 5, 90), (3, 5, 90), (3, 7, 70)):
    direct(a, b, M)

E = 20
low, p = formulas(1, 3, 2 ** E)
assert all(p[n] >= low[n] for n in range(2 ** E + 1))
assert all(130 * p[n] >= n ** 2.0025 for n in range(1, 2 ** E + 1))
print("table {1,3}: n, p(n), p(n)/n^2, 1+n+Pi(n), p(n)/n^2.0292, exponent over the last factor 4")
for e in range(4, E + 1, 2):
    n = 2 ** e
    print(f"2^{e} {n} {p[n]} {p[n] / n ** 2:.3f} {low[n]} {p[n] / n ** 2.0292:.3f} {log(p[n] / p[n // 4]) / log(4):.4f}")
for a, b in ((1, 3), (1, 5), (3, 5), (1, 7)):
    theta, t, D, C = constants(a, b)
    assert 1 < theta < (a + b) / 2 and t > D
    print(f"constants {{{a},{b}}}: theta = {theta:.7f}, 1+t = {1 + t:.7f}, rho = {1 + D:.7f}")
assert constants(1, 3)[1] > 1.0025 and 2 * 64 ** 1.0025 < 130
print("all checks passed")
