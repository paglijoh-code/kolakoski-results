"""Finite checks for the note "free-levels". Python 3, standard library, exact arithmetic.
No proof in the note depends on this program.

Letters are 1, 2.  In columns the letter 1 is the bit 0 and the letter 2 the bit 1; a column of
height n is an integer below 2^n with its first (top) entry as the highest bit.
Permutations act on columns; mul(p, q) is "first q, then p".
"""
from fractions import Fraction as Fr
from itertools import product
from math import log, log2

HALF = Fr(1, 2)


# ---------------------------------------------------------------- cyclic words
def primitive(w):
    n = len(w)
    return not any(n % d == 0 and w == w[:d] * (n // d) for d in range(1, n))


def expand(w, c, a, b):
    """run lengths w (letters a, b), first letter c"""
    out = []
    for r in w:
        out.extend([c] * r)
        c = a + b - c
    return tuple(out)


def lifts(w, a=1, b=2):
    """cyclic words of the ergodic lifts of the periodic law of the primitive cyclic word w"""
    if len(w) % 2:
        return [expand(w + w, a, a, b)]
    return [expand(w, a, a, b), expand(w, b, a, b)]


def solvable(signs, step=1):
    """is there g = +-1 on the cycle with g(i + step) = signs[i] g(i)?  Solved by propagation."""
    n = len(signs)
    g = [0] * n
    for s in range(n):
        if g[s]:
            continue
        g[s] = 1
        i = s
        while True:
            j = (i + step) % n
            v = signs[i] * g[i]
            if g[j] == 0:
                g[j] = v
                i = j
            else:
                if g[j] != v:
                    return False
                break
    return True


def ctype(w, a=1):
    c1 = solvable([-1 if x == a else 1 for x in w])
    c2 = solvable([1 if x == a else -1 for x in w])
    m = solvable([-1] * len(w))
    return {(0, 0, 0): "0", (0, 0, 1): "P", (1, 0, 0): "A1", (0, 1, 0): "A2", (1, 1, 1): "T"}[(c1, c2, m)]


def table(a, b, length, depth):
    seen = {}
    words = 0
    for n in range(1, length + 1):
        for w in product((a, b), repeat=n):
            if not primitive(w) or w != min(w[i:] + w[:i] for i in range(n)):
                continue
            words += 1
            level = [w]
            for _ in range(depth):
                nxt = []
                for u in level:
                    t = ctype(u, a)
                    ls = lifts(u, a, b)
                    ts = [ctype(v, a) for v in ls]
                    assert all(primitive(v) for v in ls)
                    if t in ("A1", "A2"):       # criterion (Q)
                        q = solvable([-1 if x == a else 1 for x in u], 2)
                        assert (ts[0] == "T") == q
                    if t == "P":
                        assert sorted(ts) == ["A1", "A2"]
                    for s in ts:
                        seen[(t, s)] = seen.get((t, s), 0) + 1
                    nxt += ls
                level = nxt
    return words, seen


print("1. Types of the lifts of cyclic words (solved on the cycle, not by parity)")
for a, b, length, depth in ((1, 2, 9, 5), (1, 8, 5, 3)):
    words, seen = table(a, b, length, depth)
    allowed = {("P", "A1"), ("P", "A2"), ("A2", "P"), ("A1", "T"), ("T", "P"), ("T", "T")}
    print(f"   letters {a},{b}: {words} primitive cyclic words of length <= {length}, {depth} levels down;",
          "transitions", " ".join(f"{s}>{t}" for s, t in sorted(seen)), "| as in (1):", set(seen) == allowed)

print("2. Lemma 4 and the equations behind (6b)")


def runs(w):
    out = []
    for i, a in enumerate(w):
        if i and w[i - 1] == a:
            out[-1] += 1
        else:
            out.append(1)
    return out


worst, pieces = {}, 0
for n in range(1, 9):
    for u in product((1, 2), repeat=n):         # u is the fourth derivative
        for col in product((1, 2), repeat=4):
            rows = [u]
            for a in col:
                rows.append(expand(rows[-1], a, 1, 2))
            x = rows[-1]
            for s, t in ((0, len(x)), (len(x) // 3, len(x)), (len(x) // 5, len(x) - len(x) // 4)):
                piece = x[s:t]                  # its runs are counted with the cut runs at the ends
                if not piece:
                    continue
                y = runs(piece)
                v = runs(runs(y))
                pieces += 1
                worst[n] = max(worst.get(n, Fr(-99)), abs(Fr(2 * sum(piece) - 3 * len(piece))) - Fr(len(y), 2) + len(v))
print(f"   {pieces} pieces: largest value of |I| - |y|/2 + |v| for a fourth derivative of length 1, 2, ..., 8:",
      " ".join(str(worst[n]) for n in sorted(worst)))
f = lambda d: (1 - 8 / (3 + d) ** 2) / (3 - d)
print("   f(0.0468) < 0.0468, exactly:", f(Fr(117, 2500)) < Fr(117, 2500), " f(d) < d on a grid of [0.0468, 1/3]:",
      all(f(Fr(k, 10000)) < Fr(k, 10000) for k in range(468, 3334)))


def parity_type(w):
    a, b = w.count(1) % 2, w.count(2) % 2
    return {(0, 0): "T", (1, 1): "P", (0, 1): "A1", (1, 0): "A2"}[(a, b)]


def tree(V, depth):
    """levels of (word, type, mean letters of the word and of the rows above it, pi, sigma)"""
    q = Fr(3, 2)
    top = [V, tuple(3 - a for a in V)]
    level = [(w, parity_type(w), (Fr(sum(w), len(w)),), HALF, Fr(sum(w), len(w)) / q * HALF) for w in top]
    out = [level]
    for _ in range(depth):
        nxt = []
        for w, t, e, _, sig, *_ in level:
            ls = lifts(w)
            for z in ls:
                m = Fr(sum(z), len(z))
                nxt.append((z, parity_type(z), (m,) + e, sig / len(ls), sig / len(ls) * m / q, t))
        level = nxt
        out.append(level)
    return out


def J(e, k):
    """the function J^k 1 at a law whose rows have the mean letters e[0], e[1], ..."""
    r = Fr(1)
    for a in e[1:k + 1]:
        r /= a
    return r


q = Fr(3, 2)
for V in ((1, 2), (1, 1, 2), (1, 2, 2), (1, 1, 2, 1, 2, 2, 1), (2, 1, 1, 2, 1, 2, 2, 1, 2, 2)):
    lev = tree(V, 9)
    ok = True
    for i in range(4, 10):                      # level i has at least four rows above it
        L, L1, L2 = lev[i], lev[i - 1], lev[i - 2]
        bb = [J(r[2], 1) / 2 - J(r[2], 3) for r in L]
        ok &= sum(r[3] for r in L) == 1 == sum(r[4] for r in L)
        ok &= all(abs(2 * r[2][0] - 3) <= b for r, b in zip(L, bb))
        F = sum(r[3] * b for r, b in zip(L, bb) if r[1][0] == "A")
        first = sum(r[3] * J(r[2], 1) for r in L if r[1][0] == "A")
        third = sum(r[3] * J(r[2], 3) for r in L if r[1][0] == "A")
        ok &= first == sum(r[3] for r in L1 if r[1] == "P") / q
        ok &= third == sum(r[3] * J(r[2], 2) for r in L1 if r[1] == "P") / q
        UU = sum(r[3] * J(r[2], 2) for r in L1 if r[1] == "T" == r[5])
        ok &= third == sum(r[3] * J(r[2], 1) for r in L2 if r[1] in ("A2", "T")) / q ** 2 - UU / q
        ok &= F == first / 2 - third
        half = sum(r[3] * b for r, b in zip(L, bb) if r[1] == "A1")
        ok &= 2 * half == F
        T = sum(r[4] for r in L if r[1] == "T")
        ok &= T == sum(r[4] for r in L1 if r[1] == "A1") + sum(r[3] for r in L if r[1] == "T" == r[5])
        ok &= sum(r[4] for r in L if r[1] == "A1") == sum(r[3] * (1 + (2 * r[2][0] - 3) / 3) for r in L if r[1] == "A1")
    print(f"   word {''.join(map(str, V))}: |z| <= B and the equations hold on levels 4 to 9:", ok)
b, tau = Fr(2, 5), Fr(0)
print("   coefficient 5/2 - 1/162 =", Fr(5, 2) - Fr(1, 162), "; terms of (6b) for M(0), mean letters 3/2:",
      Fr(202, 81) * b, "+", b / 2 * (Fr(1, 3) - Fr(8, 27)) / 3, "+", tau)


# ---------------------------------------------------------------- the group
def mul(p, q):
    return tuple(p[i] for i in q)


def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def power(p, e):
    n = len(p)
    e %= n if n > 1 else 1          # orders divide 2^depth
    r = tuple(range(n))
    while e:
        if e & 1:
            r = mul(r, p)
        p = mul(p, p)
        e >>= 1
    return r


def join(u, v, flip=False):
    """(u, v), or s(u, v): keep (flip) the first bit, act by u after 0 and by v after 1"""
    h = len(u)
    if flip:
        return tuple(x + h for x in u) + v
    return u + tuple(x + h for x in v)


def split(p):
    """flip bit and the two sections"""
    h = len(p) // 2
    f = int(p[0] >= h)
    return f, tuple(x % h for x in p[:h]), tuple(x % h for x in p[h:])


GEN = [((0,), (0,))]                # crossing 1 and crossing 2, by depth
for _ in range(14):
    A, B = GEN[-1]
    GEN.append((join(A, B, True), join(mul(A, A), mul(B, B), True)))


def cross(w, n):
    p = tuple(range(2 ** n))
    for x in w:
        p = mul(GEN[n][x - 1], p)
    return p


def group(n):
    e = tuple(range(2 ** n))
    word = {e: ()}
    todo = [e]
    for p in todo:
        for x in (1, 2):
            q = mul(GEN[n][x - 1], p)
            if q not in word:
                word[q] = word[p] + (x,)
                todo.append(q)
    return word


TYPE2 = {cross((), 2): "T", cross((1, 2), 2): "P", cross((2,), 2): "A1", cross((1,), 2): "A2"}


def gtype(p):
    """type of an element of depth >= 2; for depth 1 only free (F) or locked (L)"""
    if len(p) == 2:
        return "F" if p[0] else "L"
    h = len(p) // 4
    return TYPE2[tuple(p[i * h] // h for i in range(4))]


def below(p):
    """the two elements one level below p: sections of p, or of p squared"""
    f, u, v = split(p)
    if f:
        _, u, v = split(mul(p, p))
    return u, v


def law(p, memo):
    """law of the sequence of types along a fair column below p"""
    if p in memo:
        return memo[p]
    t = gtype(p)
    if len(p) == 2:
        out = {(t,): Fr(1)}
    else:
        out = {}
        for q in below(p):
            for s, m in law(q, memo).items():
                out[(t,) + s] = out.get((t,) + s, 0) + m / 2
    memo[p] = out
    return out


def chain(start, r, n):
    """law of n successive types in the chain M(r); the last one only as F or L"""
    step = {"P": {"A1": HALF, "A2": HALF}, "A2": {"P": Fr(1)}, "A1": {"T": Fr(1)},
            "T": {"T": r, "P": 1 - r}}
    cur = {(t,): m for t, m in start.items()}
    for _ in range(n - 1):
        new = {}
        for s, m in cur.items():
            for t, q in step[s[-1]].items():
                if q:
                    new[s + (t,)] = m * q
        cur = new
    out = {}
    for s, m in cur.items():
        s = s[:-1] + ("F" if s[-1][0] == "A" else "L",)
        out[s] = out.get(s, 0) + m
    return out


def mean_free(d):
    return sum(m * sum(t[0] in "AF" for t in s) for s, m in d.items())


print("3. Theorem B(a): a uniform element of G_n, fair column; law of the types against the chain M(1/2)")
G = {}
quarter = {t: Fr(1, 4) for t in ("A1", "A2", "P", "T")}
for n in range(1, 7):
    G[n] = group(n)
    memo, tot = {}, {}
    for p in G[n]:
        for s, m in law(p, memo).items():
            tot[s] = tot.get(s, 0) + m
    tot = {s: m / len(G[n]) for s, m in tot.items()}
    ok = tot == chain(quarter, HALF, n)
    print(f"   n={n}: |G_n| = {len(G[n])}, mean number of free levels {mean_free(tot)}, equal laws: {ok}")


# ---------------------------------------------------------------- the ideal elements
def odd_power(k, m, n):
    """an element of depth n with pi = rho^k and omega = m (k = m mod 2): x^i (sxs)^j"""
    i, j = (m + k) // 2, (m - k) // 2
    if n == 0:
        return (0,)
    A, B = GEN[n - 1]
    return mul(power(join(A, B), i), power(join(B, A), j))


def flip(n):
    e = tuple(range(2 ** (n - 1)))
    return join(e, e, True)


def dagger(D, c):
    z = [x for x in (3 * c + D, 3 * c - D) if x % 4 == 0]
    return len(z) == 1 and z[0] % 8 == 4


def ideal(D, c, n):
    """depth n, d = D, omega = c, both odd with (9): ideal as far as the depth shows"""
    assert D % 2 and c % 2 and dagger(D, c)
    if n <= 1:
        return odd_power(D, c, n)
    e1, e2 = (3 * c - D) // 2, (3 * c + D) // 2
    m = e1
    return join(free_part(e1, m, n - 1), free_part(e2, 3 - m, n - 1))


def free_part(e, m, n):
    """u = s(a, b) of depth n with omega(u) = e, pi(u) = sigma rho^m"""
    if n == 0:
        return (0,)
    if e % 2:
        D = (3 * e - m - 3) % 4
        if not dagger(D, 3 * e):
            D += 4
        p = ideal(D, 3 * e, n - 1)
        k = (D + 3) // 2
        a = odd_power(k, (3 * e - m) // 2, n - 1)
        if n >= 2:
            a = mul(flip(n - 1), a)
        b = mul(p, inv(a))
    else:
        assert e % 4 == 2
        c = 9 * e // 2
        D = 1 if dagger(1, c) else 5
        if n >= 2:
            t = join(ideal(D, c, n - 2), ideal(-D, c, n - 2))
        else:
            t = (0,)
        j = (3 * e - m) // 2
        a = odd_power(j, j, n - 1)
        b = mul(t, inv(a))
    return join(a, b, True)


print("4. Theorem B(b): the elements of the proof, fair column; law of the types against the chain M(0)")
for D, c in ((1, 1), (5, 3), (-1, 1), (7, -1)):
    if not dagger(D, c):
        print("   pair", (D, c), "does not satisfy (9): skipped")
        continue
    res = []
    for n in range(1, 12):
        p = ideal(D, c, n)
        if n <= 6:
            assert p in G[n]
        d = law(p, {})
        assert d == chain({"P": Fr(1)}, Fr(0), n)
        res.append(str(mean_free(d)))
    print(f"   (D,c)=({D},{c}): equal laws for n = 1..11; mean number of free levels", " ".join(res))

print("5. Proposition C: the same with real expansions of one cyclic word")
n = 6
p = ideal(1, 1, n)
base = G[n][p]
order = 1
q = GEN[n][0]
while power(q, order) != tuple(range(2 ** n)):
    order *= 2
order2 = 1
while power(GEN[n][1], order2) != tuple(range(2 ** n)):
    order2 *= 2
V = base + (2,) * order2
V = V + (1,) * (order * (len(V) // order + 1))
assert primitive(V) and cross(V, n) == p


def wordlaw(w, n):
    t = ctype(w)
    if n == 1:
        return {("F" if t[0] == "A" else "L",): Fr(1)}
    out = {}
    ls = lifts(w)
    for v in ls:
        for s, m in wordlaw(v, n - 1).items():
            out[(t,) + s] = out.get((t,) + s, 0) + m / len(ls)
    return out


d = wordlaw(V, n)
print(f"   word of length {len(V)} ({len(base)} letters, then {order2} letters 2, then letters 1), {n} levels:",
      "types as in M(0):", d == chain({"P": Fr(1)}, Fr(0), n))

print("6. Lemma 2 in the finite group: pairs of elements of G_5 that keep the first bit")
H = [p for p in G[5] if p[0] < 16]


def orbit_types(gens, n):
    """for the group generated by gens on {0,1}^n: the F/L profiles of its orbits"""
    size = 2 ** n
    lab = [-1] * size
    prof = set()
    for s in range(size):
        if lab[s] >= 0:
            continue
        orb = [s]
        lab[s] = s
        for x in orb:
            for g in gens:
                y = g[x]
                if lab[y] < 0:
                    lab[y] = s
                    orb.append(y)
        sizes = [len({x >> (n - j) for x in orb}) for j in range(n + 1)]
        prof.add("".join("F" if sizes[j + 1] == 2 * sizes[j] else "L" for j in range(n)))
    return prof


tested = bad = both = 0
sec = [(split(h)[1], split(h)[2]) for h in H]
kind = [gtype(u) for u, v in sec]
for i in range(len(H)):
    for j in range(i, len(H)):
        ks = {kind[i], kind[j]}
        if not (ks <= {"T", "A1"} and "A1" in ks):   # first half of type A1
            continue
        tested += 1
        one = orbit_types([sec[i][0], sec[j][0]], 4)
        if not any(s.startswith("FLF") for s in one):
            continue                                  # its lift has type T
        two = orbit_types([sec[i][1], sec[j][1]], 4)
        both += 1
        if not any("FF" in s for s in one | two):
            bad += 1
print(f"   {tested} pairs with a first half of type A1; its lift has type P for {both}; of these without type 0 below: {bad}")

print("7. Constants")


def bound(e):
    return 1 / (2 + e / 3)


L = log2(1.5)
h2 = lambda t: -t * log2(t) - (1 - t) * log2(1 - t)
print("   bound 1/(2 + e/3) for the least mean letter e: e=4/3:", bound(Fr(4, 3)), " 13/9:", bound(Fr(13, 9)), " 1.4766:", f"{float(bound(Fr(14766, 10000))):.7f}",
      " 1.49995:", f"{float(bound(Fr(149995, 100000))):.7f}", " 3/2:", bound(Fr(3, 2)))
for name, b, lo in (("81/202 ", 81 / 202, 1.4766 / 3), ("27/67  ", 27 / 67, 13 / 27), ("0.40001", 0.40001, (1 + 0.49995) / 3)):
    print(f"   b = {name}: locked mass {1 - b:.6f}, h_back >= {(1 - b) * h2(lo):.6f} bits = {(1 - b) * h2(lo) * log(2):.6f} nats,"
          f" b/log2(3/2) = {b / L:.6f}, log2(3/2) - b = {L - b:.6f}")
print(f"   0.686*log2(3/2) = {0.686 * L:.6f} > 81/202 = {81 / 202:.6f}:", 0.686 * L > 81 / 202,
      f" 0.58496 - 0.1839 > 81/202:", 0.58496 - 0.1839 > 81 / 202)
for r in (Fr(0), HALF):
    b = 1 / (2 + 1 / (2 * (1 - r)))
    pi = {"A1": b / 2, "A2": b / 2, "P": b, "T": 1 - 2 * b}
    ok = pi["P"] == pi["A2"] + (1 - r) * pi["T"] and pi["T"] == pi["A1"] + r * pi["T"]
    print(f"   chain M({r}): stationary free mass {b}, balance equations: {ok}")

print("8. Proposition D: the six groups, the table of sections, the reset string, the types")


def system(n):
    """g, U, V, t, a of the proof, acting on strings of length n"""
    e = (0,)
    g = U = V = t = a = e
    for m in range(1, n + 1):
        s = flip(m - 1) if m > 1 else e
        con = lambda h: mul(s, mul(h, s))
        g, U, V, t, a = (join(U, V), join(a, mul(t, inv(a)), True), join(s, mul(power(g, 3), s), True),
                         join(power(g, 9), con(power(g, 9))), join(mul(s, power(g, 3)), mul(power(g, 6), s)))
    return g, U, V, t, a


def closed(h):
    """the group generated by h, as a set"""
    e = tuple(range(len(h)))
    out, q = {e}, h
    while q != e:
        out.add(q)
        q = mul(q, h)
    return frozenset(out)


NAMES = ("g", "g~", "U", "V", "t", "t~")
NEXT = {"g": "UV", "g~": "VU", "U": ("t", "t~"), "V": ("g", "g~"), "t": ("g", "g~"), "t~": ("g~", "g")}


def six(n):
    g, U, V, t, _ = system(n)
    s = flip(n)
    return dict(zip(NAMES, (g, mul(s, mul(g, s)), U, V, t, mul(s, mul(t, s)))))


for n in range(1, 7):
    assert all(h in G[n] for h in system(n))
DEPTH = 9
top, low = six(DEPTH), six(DEPTH - 1)
groups = {k: closed(h) for k, h in low.items()}
ok = all(closed(q) == groups[NEXT[k][c]] for k in NAMES for c, q in enumerate(below(top[k])))
print(f"   elements in G_n for n <= 6; table of sections as closed groups, depth {DEPTH}: {ok};",
      "types", " ".join(f"{k}:{gtype(top[k])}" for k in NAMES))


def run(k, bits):
    for c in bits:
        k = NEXT[k][c]
    return k


RESET = (0, 1, 0, 1, 0, 1, 1, 0, 0)
shorter = [w for m in range(1, len(RESET)) for w in product((0, 1), repeat=m) if len({run(k, w) for k in NAMES}) == 1]
print("   ends of the reset string 010101100 from the six groups:", sorted({run(k, RESET) for k in NAMES}),
      " shorter reset strings:", len(shorter))
d = law(system(11)[0], {})
print("   law of the types below g for 11 levels equal to the chain M(0):", d == chain({"P": Fr(1)}, Fr(0), 11))


def xelt(m):
    """x = (A, B) on strings of length m"""
    return join(GEN[m - 1][0], GEN[m - 1][1]) if m else (0,)


def general(r, n):
    """the element g of the remark with parameter r (called n there), acting on strings of length n"""
    e, o, D = 2 ** r, 3 - 2 ** r, 2 ** (r + 1) - 3
    M = 2 ** 20
    q = 3 * pow(D, -1, 2 * M)
    k, l = ((3 * o - q) // 2) % M, ((3 * e - 3 + q) // 2) % M
    g = [(0,)]                      # g on strings of length 0, 1, ...
    T = [[(0,)] for _ in range(r + 1)]
    for m in range(1, n + 1):
        s1 = flip(m - 1) if m > 1 else (0,)
        for j in range(1, r + 1):   # t_j on length m from t_{j-1} on length m - 1
            h = T[j - 1][m - 1]
            T[j].append(join(h, mul(s1, mul(h, s1))))
        if m == 1:
            g.append((0, 1))
        else:
            s2 = flip(m - 2) if m > 2 else (0,)
            a = power(xelt(m - 2), l)
            b = mul(s2, power(g[m - 2], k))
            U = join(a, mul(T[r][m - 2], inv(a)), True)
            V = join(b, mul(power(g[m - 2], 3 * o), inv(b)), True)
            g.append(join(U, V))
        T[0].append(power(g[m], 3 ** (r + 1)))
    return g[n]


def delayed(r, n):
    """law of n types for P -> A2 -> P or P -> A1 -> T (r times) -> P, the last type only as F or L"""
    def go(m):
        if m <= 0:
            return {(): Fr(1)}
        out = {}
        for path in (("P", "A2"), ("P", "A1") + ("T",) * r):
            for s, w in go(m - len(path)).items():
                z = (path + s)[:m]
                out[z] = out.get(z, 0) + w / 2
        return out
    out = {}
    for s, w in go(n).items():
        s = s[:-1] + ("F" if s[-1][0] == "A" else "L",)
        out[s] = out.get(s, 0) + w
    return out


for r in range(1, 5):
    ok = all(general(r, n) in G[n] for n in range(1, 7))
    print(f"   remark, n={r}: elements in G_m for m <= 6: {ok}; types for 11 levels as stated, share {Fr(2, 4 + r)}:",
          law(general(r, 11), {}) == delayed(r, 11))
