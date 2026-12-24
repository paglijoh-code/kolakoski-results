#!/usr/bin/env python3
"""Appendix F. Part 1: the counts of Lemma N3, solved to 12 digits. Part 2: the two systems of
Proposition N5. Python 3 standard library, integers and fractions only. A few seconds.

A string of digits is stored as an integer, first digit = least bit. A type is (letter, string).
"""
from fractions import Fraction
from itertools import product


def crossing(k_max):
    """T[k][x][s] = T_x(s) on strings of k digits, formula (E.1)."""
    T = [[None, [0], [0]]]
    for k in range(1, k_max + 1):
        old = T[-1]
        new = [None, [], []]
        for s in range(1 << k):
            q = 1 + (s & 1)
            one = old[q][s >> 1]
            two = old[q][one]
            new[1].append((1 - (s & 1)) | one << 1)
            new[2].append((1 - (s & 1)) | two << 1)
        T.append(new)
    return T


D = 12
T = crossing(D)
INV = [[None] + [None if k == 0 else {v: i for i, v in enumerate(T[k][x])} for x in (1, 2)] for k in range(D + 1)]
INV[0] = [None, {0: 0}, {0: 0}]


def mirror(t, k):
    return t[0], ((1 << k) - 1) ^ T[k][t[0]][t[1]]


# Part 1
def loops(n, mirrored):
    """all (type, place) such that the n-th descendant at this place is the type (or its mirror image)"""
    out = []
    for b in product((0, 1), repeat=n):
        letters = [1 + b[i - 1] for i in range(n)]
        for a in product(*[(0, 1) if x == 2 else (0,) for x in letters]):
            c = list(b)
            for k in range(1, D):
                new = []
                for i in range(n):
                    goal = c[i + 1] if i < n - 1 else (mirror((letters[0], c[0]), k)[1] if mirrored else c[0])
                    if a[i]:
                        goal = INV[k][1 + b[i]][goal]
                    new.append(b[i] | goal << 1)
                c = new
            # put back: descend n times from (letters[0], c[0])
            x, s, k = letters[0], c[0], D
            for i in range(n):
                x, s, k = 1 + (s & 1), s >> 1, k - 1
                if a[i]:
                    s = T[k][x][s]
            start = (letters[0], c[0] & ((1 << k) - 1))
            assert (x, s) == (mirror(start, k) if mirrored else start)
            out.append(((letters[0], c[0]), a))
    assert len(set(out)) == len(out)
    return out


print("Part 1. Types that are their own n-th descendant, and that are the mirror image of one")
for n in range(1, 7):
    e, m = len(loops(n, False)), len(loops(n, True))
    assert e == m == 3 ** n
    print("  n = %d: %d and %d; fixed sequences %d and %d" % (n, e, m, e - 2 ** n, m + 2 ** n))
show = lambda s: "".join(str(s >> i & 1) for i in range(D))
print("  n = 1, own children:   ", ", ".join("(%d,%s)" % (t[0], show(t[1])) for t, a in loops(1, False)))
print("  n = 1, mirror children:", ", ".join("(%d,%s)" % (t[0], show(t[1])) for t, a in loops(1, True)))


# Part 2
def kolakoski(n):
    K = [1, 2, 2]
    i = 2
    while len(K) < n:
        K += [1 + i % 2] * K[i]
        i += 1
    return K[:n]


def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n) if A[i][k]) for j in range(n)] for i in range(n)]


def charpoly(A):
    """coefficients, highest first (Faddeev-LeVerrier)"""
    n = len(A)
    c = [1]
    M = [[0] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = matmul(A, M)
        for i in range(n):
            M[i][i] += c[-1]
        t = sum(A[i][j] * M[j][i] for i in range(n) for j in range(n))
        assert t % k == 0
        c.append(-t // k)
    return c


def strip(c):
    """divide by the largest power of x"""
    z = 0
    while c[-1] == 0:
        c = c[:-1]
        z += 1
    return c, z


def text(c):
    n = len(c) - 1
    out = ""
    for i, a in enumerate(c):
        if a:
            e = n - i
            mono = "x^%d" % e if e > 1 else "x" if e else ""
            coef = "" if abs(a) == 1 and e else str(abs(a))
            out += (" - " if a < 0 else " + " if out else "") + coef + mono
    return out


def product_poly(*ps):
    out = [1]
    for p in ps:
        new = [0] * (len(out) + len(p) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(p):
                new[i + j] += a * b
        out = new
    return out


N = 5
FULL = (1 << N) - 1
RULES = {
    "Sigma_1": ("00011111100100011101011100011101", "01111000001000100010100111001101"),
    "Sigma_2": ("00010000011100101010110100001011", "00010001010010110001000000100011"),
}
BAND = Fraction(1499975, 10 ** 6), Fraction(1500025, 10 ** 6)
K = kolakoski(200)

for name, rule in RULES.items():
    def children(t):
        x, s = t
        q = 1 + (s & 1)
        d = s >> 1 | int(rule[x - 1][s]) << N - 1
        return [(q, d), (q, T[N][q][d])][:x]

    t0, t1 = (1, 0), (2, FULL)
    ch = {}
    todo = [t1]
    while todo:
        t = todo.pop()
        if t not in ch:
            ch[t] = children(t)
            todo += ch[t]
    assert t0 in ch and ch[t0] == [t0]
    j = lambda t: mirror(t, N)
    assert all(j(t) in ch and j(j(t)) == t for t in ch)
    assert all(ch[j(t)] == [j(u) for u in reversed(ch[t])] for t in ch)
    t3 = j(t1)
    own = {t for t in ch if t in ch[t]}
    assert own == {t0, t1, t3} and [t for t in ch if j(t) == t] == [t0]
    types = sorted(t for t in ch if t != t0)
    M = [[ch[t].count(u) for u in types] for t in types]
    B = M
    k = 1
    while not all(all(r) for r in B):
        B = [[min(1, v) for v in r] for r in matmul(B, M)]
        k += 1
        assert k < 400
    print("Part 2. %s: %d types and t_0; closed under children and mirror images; own children t_0, t_1, t_3;" % (name, len(types)))
    print("  only t_0 is its own mirror image; t_0 descends from t_1; power %d of the matrix off t_0 is positive" % k)
    # growth factor
    v = [1] * len(types)
    for _ in range(1500):
        v = [sum(m * x for m, x in zip(r, v) if m) for r in M]
    w = [sum(m * x for m, x in zip(r, v) if m) for r in M]
    q = [Fraction(a, b) for a, b in zip(w, v)]
    lo, hi = min(q), max(q)
    assert BAND[0] <= lo and hi <= BAND[1] and hi - lo < Fraction(1, 10 ** 11)
    print("  growth factor %.10f" % float(lo))
    # sums and differences
    pairs = [(t, j(t)) for t in types if t < j(t)]
    P = [[ch[t].count(u) + ch[t].count(z) for u, z in pairs] for t, _ in pairs]
    Q = [[ch[t].count(u) - ch[t].count(z) for u, z in pairs] for t, _ in pairs]
    p, q = charpoly(P), charpoly(Q)
    (ps, a), (qs, b) = strip(p), strip(q)
    print("  p+ = x^%d (%s)" % (a, text(ps)))
    print("  p- = x^%d (%s)" % (b, text(qs)))
    assert all((x - y) % 2 == 0 for x, y in zip(p, q))
    odd = strip([x % 2 for x in p])[0]
    print("  p+ = p- mod 2, degree without powers of x: %d" % (len(odd) - 1))
    if name == "Sigma_2":
        assert qs == product_poly([1, -1], [1, 1], [1, 1, 1], [1, -2, 2, -1, -1, 1, 0, 0, 0, 0, 1, -1, 1])
    A, C = P, Q
    tr, trj = [], []
    for n in range(8):
        x, y = (sum(R[i][i] for i in range(len(R))) for R in (A, C))
        tr.append(x + y)
        trj.append(x - y)
        A, C = matmul(A, P), matmul(C, Q)
    print("  traces of the powers, n = 1..8:            ", *tr)
    print("  the same, followed by the mirror map:      ", *trj)
    # loops at a cut, seen from the right and from the left
    first = {t: t for t in ch}
    last = dict(first)
    bad = []
    for n in range(1, 61):
        first = {t: ch[u][0] for t, u in first.items()}
        last = {t: ch[u][-1] for t, u in last.items()}
        if {t[1] for t in ch if first[t] == t} != {T[N][t[0]][t[1]] for t in ch if last[t] == t}:
            bad.append(n)
    print("  loops at a cut agree on both sides, n <= 60:", "yes" if not bad else "no, first failure at n = %d" % bad[0])
    seq = [t1] + ch[t1][1:]
    i = 1
    while len(seq) < 200:
        seq += ch[seq[i]]
        i += 1
    seq = [t0] + seq
    print("  first letters that agree with K: %d; first digits alternate up to place %d" % (
        next(i for i in range(200) if seq[i][0] != K[i]),
        next(i for i in range(200) if seq[i][1] & 1 != i % 2) - 1))
print("Appendix F: all checks passed")
