"""Small checks for the note "What a proof of even spreading must use".
Exact integer arithmetic, except the lines marked "sampled" (fixed seeds).
Colours 1, 2 are stored as bits 0, 1; in a string the top colour is the
highest bit."""
import random
from fractions import Fraction
from itertools import product
import numpy as np


def ok(name, cond):
    print(("ok     " if cond else "FAILED ") + name)
    if not cond:
        raise SystemExit(1)


# ---------- elements as lazy trees: fields p, s, a and child(c) ----------
class Word:
    """product of the maps A (letter 1) and B (letter 2), first letter first"""
    def __init__(self, w):
        self.w, self.p, self.s = w, len(w) % 2, sum(w)
        self.a = sum(self.exp(1)) - sum(self.exp(0))

    def exp(self, c):
        out = []
        for x in self.w:
            out += [c + 1] * x
            c ^= 1
        return tuple(out)

    def child(self, c):
        return Word(self.exp(c))


class Rev:
    """R(g) = J g^-1 J"""
    def __init__(self, g):
        self.g, self.p, self.s = g, g.p, g.s
        self.a = g.a if g.p else -g.a

    def child(self, c):
        return Rev(self.g.child(c if self.g.p else 1 - c))


def split(s, a):
    assert (3 * s - a) % 2 == 0
    return (3 * s - a) // 2, (3 * s + a) // 2


def first_T(s):
    """the difference T of the first child of an even state"""
    y, m = 3 * s // 2, 0
    while y >> m & 1 == 0:
        m += 1
    M = 1 << (m + 5)
    T = (3 * y + (1 << (m + 4))) % M
    if T > M // 2:
        T -= M
    assert abs(T) <= 15 << m
    return T if T * T <= y else (1 if m == 0 else 2 if m == 1 else 0)


class Rule:
    """a node completed by the rules of the first imitation"""
    def __init__(self, s, a, p, kind):
        assert s >= 1 and (s - a) % 2 == 0 and abs(a) <= s
        self.s, self.a, self.p, self.kind = s, a, p, kind

    def child(self, c):
        s, a, t, k = self.s, self.a, self.s % 2, self.kind
        ch = split(s, a)
        if k == 'fixed' and self.p == 0:
            assert a == 0 and t == 0
            g = Rule(ch[0], first_T(s), 0, 'mid')
            return g if c == 0 else Rev(g)
        if k == 'fixed' and t == 0:
            assert ch[0] % 2 == 0 and ch[1] % 2 == 0
            return Rule(ch[c], 0, 0, 'fixed')
        if k == 'fixed':
            e = ch[0] if ch[0] % 2 == 0 else ch[1]
            ae = 0 if e % 4 == 0 else 2
            return Rule(ch[c], ae if ch[c] == e else 3 - ae, 1, 'fixed')
        if k == 'free' and t == 0 and a == 0:
            T = first_T(s)
            return Rule(ch[c], T if c == 0 else -T, 0, 'mid')
        if t == 0:
            d = 0 if ch[0] % 2 == 0 else 1 - 2 * c
        else:
            o = ch[0] if ch[0] % 2 else ch[1]
            d = (1 if ch[c] == o else 2) if o == 3 else (3 if ch[c] == o else 0)
        return Rule(ch[c], d, t, 'free')


class K:
    """the data of B down to depth h, then the rules"""
    def __init__(self, h, g=None, kind='fixed'):
        self.h, self.g, self.kind = h, g or Word((2,)), kind
        self.p, self.s, self.a = self.g.p, self.g.s, self.g.a
        self.below = Rule(self.s, self.a, self.p, kind) if h == 0 else None

    def child(self, c):
        if self.h == 0:
            return self.below.child(c)
        if self.kind == 'fixed' and self.p == 0:
            g = K(self.h - 1, self.g.child(0), 'free')
            return g if c == 0 else Rev(g)
        return K(self.h - 1, self.g.child(c), self.kind)


class H:
    p = s = a = 1

    def __init__(self, k):
        self.k = k

    def child(self, c):
        return self.k if c else self


def levels(g, n):
    """lists of (p, s, a) on the levels 0..n"""
    row, out = [g], []
    for i in range(n + 1):
        out.append([(x.p, x.s, x.a) for x in row])
        if i < n:
            row = [x.child(c) for x in row for c in (0, 1)]
    return out


def perm_of(lv, n):
    """action on the strings of length n"""
    img = np.zeros(1, dtype=np.int64)
    for i in range(n):
        p = np.array([x[0] for x in lv[i]], dtype=np.int64)
        img = np.stack([2 * img + p, 2 * img + 1 - p], 1).ravel()
    return img


def rules_hold(lv, sizes=False):
    for i in range(len(lv) - 1):
        for j, (p, s, a) in enumerate(lv[i]):
            x, y = lv[i + 1][2 * j], lv[i + 1][2 * j + 1]
            if x[1] + y[1] != 3 * s or x[2] + y[2] != 3 * (s % 2):
                return False
            if y[1] - x[1] != a or x[0] != s % 2 or y[0] != s % 2:
                return False
            if sizes and not (1 <= s <= min(x[1], y[1]) and max(x[1], y[1]) <= 2 * s):
                return False
    return True


# ---------- 1. length trees ----------
print("1. Length trees")
LA, LB = levels(Word((1,)), 11), levels(Word((2,)), 11)
ok("sum rules and sizes for A and B, strings up to length 11",
   rules_hold(LA, True) and rules_hold(LB, True))


def order_log(m):
    return -(-(2 ** m + 3 * m) // 6)


def generated(m):
    gens = [perm_of(LA, m), perm_of(LB, m)]
    ident = np.arange(2 ** m)
    seen, todo = {ident.tobytes(): ident}, [ident]
    while todo:
        nxt = []
        for g in todo:
            for a in gens:
                h = a[g]
                if h.tobytes() not in seen:
                    seen[h.tobytes()] = h
                    nxt.append(h)
        todo = nxt
    return np.array(list(seen.values()))


def parity_trees(d):
    """parity patterns of families with (S1), (S2) down to depth d"""
    memo = {}
    M = 1 << (d + 1)

    def below(s, a, d):
        key = (s % M, a % M, d)
        if key in memo:
            return memo[key]
        s, a = key[:2]
        if d == 0:
            res = {((s % 2,),)}
        else:
            x, y = split(s, a)
            res = set()
            for a1 in range(x % 2, M, 2):
                for l in below(x, a1, d - 1):
                    for r in below(y, 3 * (s % 2) - a1, d - 1):
                        res.add(((s % 2,),) + tuple(u + v for u, v in zip(l, r)))
        memo[key] = res
        return res

    out = set()
    for s in range(M):
        for a in range(s % 2, M, 2):
            out |= below(s, a, d)
    return out


def flips(P, m, j):
    """element x string of length j: is the colour below it changed?"""
    pre = np.arange(2 ** j) << (m - j)
    return (P[:, pre] >> (m - j - 1)) & 1


groups = {}
for m in range(2, 7):
    groups[m] = generated(m)
    ok("|G_%d| = 2^%d" % (m, order_log(m)), len(groups[m]) == 2 ** order_log(m))
for m in range(2, 6):
    P = groups[m]
    f = [flips(P, m, j) for j in range(m)]
    consistent = all((f[j][:, 0::2] == f[j][:, 1::2]).all() for j in range(1, m))
    pats = {(int(f[0][i, 0]),) + tuple(tuple(map(int, f[j][i, 0::2])) for j in range(1, m))
            for i in range(len(P))}
    trees = {(p,) + t for p in (0, 1) for t in parity_trees(m - 2)}
    ok("G_%d = {first bit} x {parity trees of depth %d}" % (m, m - 2),
       consistent and pats == trees)

# ---------- 2. uniform elements ----------
print("2. Uniform elements of G_6")
P = groups[6]
good = True
for z in range(2 ** 4):
    bits = np.zeros(len(P), dtype=np.int64)
    for j in range(5):
        bits = 2 * bits + flips(P, 6, j)[:, z >> (4 - j)]
    good &= (np.bincount(bits, minlength=32) == len(P) // 32).all()
ok("first bit and the parities along every path of length 4: fair, independent", good)
cur, good = {n: perm_of(LA, n) ^ (1 << (n - 1)) for n in range(1, 9)}, True
for k in range(5):
    f = cur[8] ^ np.arange(2 ** 8)
    changed = [bool(((f >> (7 - j)) & 1).any()) for j in range(8)]
    j = changed.index(True)
    good &= j == k + 1 and bool(((f >> (7 - j)) & 1).all())
    cur = {1: np.arange(2)} | {n: np.concatenate([cur[n - 1], np.argsort(cur[n - 1])
                                                   + 2 ** (n - 1)]) for n in range(2, 9)}
ok("y_k fixes the first k + 1 colours and changes the next one, k <= 4", good)

# ---------- 3. real rows ----------
print("3. Real rows")
sub = [(1,), (2,), (1, 1), (1, 2), (2, 1), (2, 2), (1, 1, 2), (1, 2, 2), (2, 1, 1),
       (2, 2, 1), (1, 1, 2, 2), (2, 2, 1, 1)]
NM = 10
Dn = {}
for w in sub:
    lv = levels(Word(w), NM)
    for n in range(NM + 1):
        Dn[w, n] = Fraction(sum(x[0] == 0 and x[1] % 2 == 0 for x in lv[n]), 2 ** n)
ok("D_n(w) = D_n(w reversed), n <= 10",
   all(Dn[w, n] == Dn[w[::-1], n] for w in sub for n in range(NM + 1)))
rel = True
for n in range(1, NM + 1):
    g, h = (lambda *w: Dn[w, n]), (lambda *w: Dn[w, n - 1])
    rel &= 2 * g(1) == h(1) + h(2) and 2 * g(2) == h(1, 1) + h(2, 2)
    rel &= g(1, 1) == h(1, 2) and 2 * g(1, 2) == h(1, 2, 2) + h(2, 1, 1)
    rel &= g(2, 2) == h(1, 1, 2, 2)
ok("one-expansion relations, n <= 10", rel)
ok("five prefixes of 1122: mean number of coincidences >= 1, n <= 10",
   all(2 * Dn[(1,), n] + 2 * Dn[(2,), n] + Dn[(1, 1), n] + Dn[(1, 2), n] + Dn[(2, 2), n]
       + Dn[(1, 1, 2), n] + Dn[(1, 2, 2), n] + Dn[(1, 1, 2, 2), n] >= 1
       for n in range(NM + 1)))
# S(z) = s_z(A): S(1z) = S(z), S(2z) = S(z) + S(A_0 z)
A0, Ss, share, same = {0: np.zeros(1, dtype=np.int64), 1: np.arange(2)}, {0: np.array([1])}, [], True
for n in range(1, 21):
    Ss[n] = np.concatenate([Ss[n - 1], Ss[n - 1] + Ss[n - 1][A0[n - 1]]])
    if n >= 2:
        z = np.arange(2 ** n)
        A0[n] = 2 * A0[n - 1][z >> 1] + ((z & 1) ^ (Ss[n - 2][z >> 2] & 1))
    if n <= 11:
        same &= list(Ss[n]) == [x[1] for x in LA[n]]
    share.append(float((Ss[n] & 1).mean()))
ok("s_{2x}(A) = s_{A0 x}(A) + s_x(A), strings up to length 11", same)
print("       share of odd |W_n(1; v)|, n = 1..20 (exact, rounded):")
for i in (0, 10):
    print("       " + " ".join("%.4f" % x for x in share[i:i + 10]))
print("       mean %.4f; the bound 11/18 = %.4f" % (sum(share) / 20, 11 / 18))
a4, b4 = perm_of(LA, 4), perm_of(LB, 4)
ok("A^2 changes colour 2 or 3, B^2 colour 2, 3 or 4, of every string",
   ((a4[a4] >> 1) != (np.arange(16) >> 1)).all() and (b4[b4] != np.arange(16)).all())

# ---------- 4. first imitation ----------
print("4. First imitation, depth h = 5")
h1, n1 = 5, 14
kk = K(h1)
hh = H(kk)
LK, LH = levels(kk, n1), levels(hh, n1)
ok("K agrees with B, H with A, to depth 5 (lengths and differences)",
   LK[:h1 + 1] == LB[:h1 + 1] and LH[:h1 + 1] == LA[:h1 + 1])
ok("sum rules and s <= s_c <= 2s for H and K to depth 14",
   rules_hold(LK, True) and rules_hold(LH, True))
ok("R(H) = H and R(K) = K to depth 14", levels(Rev(kk), n1) == LK and levels(Rev(hh), n1) == LH)
ok("first rule H|1 = H, H|2 = K to depth 14",
   all((LH[i][:2 ** (i - 1)], LH[i][2 ** (i - 1):]) == (LH[i - 1], LK[i - 1])
       for i in range(1, n1 + 1)))
print("       share of odd lengths of K at depths 5..14 (exact):")
print("       " + " ".join("%.4f" % (sum(x[1] % 2 for x in LK[i]) / 2 ** i) for i in range(5, 15)))
r = [x[1] / 1.5 ** i for i in range(5, n1 + 1) for x in LK[i]]
print("       s_v(K)/(3/2)^|v|, 5 <= |v| <= 14: between %.3f and %.3f" % (min(r), max(r)))
rng = random.Random(1)
hits = {d: 0 for d in (20, 30, 40, 60, 80, 100)}
for _ in range(4000):
    g = kk
    for d in range(1, 101):
        g = g.child(rng.getrandbits(1))
        if d in hits:
            hits[d] += g.s % 2
print("       sampled, 4000 fair paths, odd share of K: "
      + ", ".join("%d: %.4f" % (d, x / 4000) for d, x in hits.items()))

# ---------- 5. second imitation ----------
print("5. Second imitation")


class DMap:
    """the map d: (s, a, active nodes above) at addresses w with w[0] = 0"""
    def __init__(self, R, seed):
        self.R, self.rng, self.memo = R, random.Random(seed), {b'\x00': (0, 0, 0)}

    def data(self, w):
        if bytes(w) in self.memo:
            return self.memo[bytes(w)]
        u = w[:-1]
        s, a, j = self.data(u)
        ch, t = split(s, a), s % 2
        run = 1
        while run < len(u) and u[run] == u[0]:
            run += 1
        if run == len(u) or len(u) - run - 1 < self.R:
            U, j2 = 0, j
        else:
            b, j2 = 3 + j // 4, j + 1
            U = self.rng.getrandbits(b)
            if t and self.rng.getrandbits(1):
                f, c = (ch[0], 0) if ch[0] % 2 == 0 else (ch[1], 1)
                want = (3 * f - 2) if c == 0 else 3 - (3 * f - 2)
                U = U - U % 4 + want % 4
            else:
                U = U - U % 2 + ch[0] % 2
        self.memo[bytes(u + (0,))] = (ch[0], U, j2)
        self.memo[bytes(u + (1,))] = (ch[1], 3 * t - U, j2)
        return self.memo[bytes(w)]

    def at(self, w):
        if not w:
            return 0, 0
        if w[0] == 0:
            return self.data(w)[:2]
        s, a = self.data(tuple(1 - x for x in w))[:2]
        return -s, a


def d_levels(dm, n):
    lv = [[(0, 0, 0)]]
    for i in range(1, n + 1):
        lv.append([((dm.at(v[1:-1])[0] % 2) if i >= 2 else 0,) + dm.at(v[1:])
                   for v in product((0, 1), repeat=i)])
    return lv


def second(R, n, seed):
    LD = d_levels(DMap(R, seed), n)
    ok("R = %d: D satisfies the sum rules to depth %d" % (R, n), rules_hold(LD))
    I = {i: np.arange(2 ** i) for i in range(n + 1)}
    D = {i: perm_of(LD, i) for i in range(1, n + 1)}
    Di = {i: np.argsort(D[i]) for i in D}
    H0 = {i: perm_of(LH, i) ^ (1 << (i - 1)) for i in D}
    J = {i: I[i][::-1].copy() for i in D}
    P0 = {i: D[i][H0[i][Di[i]]] for i in D}
    Pm = {i: P0[i] ^ (1 << (i - 1)) for i in D}
    Qm = {i: P0[i][P0[i]] ^ (1 << (i - 1)) for i in D}
    ok("D commutes with J; J P J = P^-1, J Q J = Q^-1",
       (J[n][D[n]] == D[n][J[n]]).all() and (J[n][Pm[n][J[n][Pm[n]]]] == I[n]).all()
       and (J[n][Qm[n][J[n][Qm[n]]]] == I[n]).all())
    sH = {i: np.array([x[1] for x in LH[i]]) for i in range(n + 1)}
    sD = {i: np.array([x[1] for x in LD[i]]) for i in range(n + 1)}
    sP, sQ = {0: np.array([1])}, {0: np.array([2])}
    for i in D:
        sP[i] = (sH[i] + sD[i][H0[i]] - sD[i])[Di[i]]
        sQ[i] = sP[i] + sP[i][P0[i]]
    good = True
    for s, pm in ((sP, Pm), (sQ, Qm)):
        for i in range(n - 1):
            good &= (s[i + 1][0::2] + s[i + 1][1::2] == 3 * s[i]).all()
            b = s[i + 2][1::2] - s[i + 2][0::2]
            good &= (b[0::2] + b[1::2] == 3 * (s[i] % 2)).all()
            fl = (pm[i + 2] ^ I[i + 2]) & 1
            good &= (fl == s[i][I[i + 2] >> 2] % 2).all()
    ok("P and Q: sum rules, and colour changes given by the parities", bool(good))
    return LD, P0, Pm, Qm, sP, sQ


LD, P0, Pm, Qm, sP, sQ = second(6, 14, 7)
ok("R = 6: positive lengths and s <= s_c <= 2s for P and Q, depth 14",
   all(s[i].min() >= 1 and (np.repeat(s[i], 2) <= s[i + 1]).all()
       and (s[i + 1] <= 2 * np.repeat(s[i], 2)).all() for s in (sP, sQ) for i in range(14)))
ok("R = 6: P, Q act as A, B on the strings of length 6",
   (Pm[6] == perm_of(LA, 6)).all() and (Qm[6] == perm_of(LB, 6)).all())
LD, P0, Pm, Qm, sP, sQ = second(1, 14, 7)
half = 2 ** 13
x = np.arange(half)
lhs = sP[14][half + x]
rhs = sP[14][:half][np.argsort(P0[14][:half])[P0[14][half:] - half]] + sP[14][:half]
print("       R = 1, |x| = 13: the lengths of the two sides of (12) differ for a share %.4f of x"
      % (lhs != rhs).mean())


def along(g, v):
    out = []
    for c in v:
        out.append(c ^ g.p)
        g = g.child(c)
    return tuple(out), g.s


rng, dm, tot = random.Random(2), DMap(1, 3), 6000
cP = cQ = cD = 0
for _ in range(tot):
    v = tuple(rng.getrandbits(1) for _ in range(60))
    w1, s1 = along(hh, v)
    w1 = (1 - w1[0],) + w1[1:]
    w2, s2 = along(hh, w1)
    w2 = (1 - w2[0],) + w2[1:]
    e0, e1, e2 = (dm.at(w[1:])[0] for w in (v, w1, w2))
    cP += (s1 + e1 - e0) % 2
    cQ += (s1 + s2 + e2 - e0) % 2
    cD += e0 % 2
print("       sampled, R = 1, depth 60, %d fair paths: odd share of P %.3f, of Q %.3f, of D %.3f"
      % (tot, cP / tot, cQ / tot, cD / tot))
print("       (bounds and means in the note: 24/49 = %.3f, 4/7 = %.3f)" % (24 / 49, 4 / 7))

# ---------- 6. Proposition 11 ----------
print("6. An odd length within depth 2|u| below u")


def odd_below(s, u, n):
    """least depth of an odd length below the string number u of length n"""
    d = 0
    while not (s[n + d][u << d:(u + 1) << d] & 1).any():
        d += 1
    return d


ok("real lengths, |u| <= 6",
   all(odd_below(Ss, u, n) <= 2 * n for n in range(7) for u in range(2 ** n)))
sH = {i: np.array([x[1] for x in LH[i]]) for i in range(n1 + 1)}
ok("first imitation, |u| <= 4",
   all(odd_below(sH, u, n) <= 2 * n for n in range(5) for u in range(2 ** n)))
print("all checks passed")
