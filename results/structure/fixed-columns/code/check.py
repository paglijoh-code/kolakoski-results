#!/usr/bin/env python3
"""Checks for NOTE.md. Python 3, standard library. Counts are exact; floating point is used only in part 5.
A column of n digits is the binary number with digit 1 -> 0, digit 2 -> 1, the first digit on top.
Words are tuples of letters. Part 7 is the finite search of Theorem E; no other proof uses the output."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import exp, log


# ---------- tools ----------
def then(p, q):                                  # first p, then q
    return [q[x] for x in p]


def inv(p):
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return r


def power(p, e):
    r = list(range(len(p)))
    while e:
        if e & 1:
            r = then(r, p)
        p = then(p, p)
        e >>= 1
    return r


def tables(n, letters=(1, 2)):                   # the two crossing maps on columns of 0..n digits
    T = [([0], [0])]
    for l in range(1, n + 1):
        h, (p, q) = 1 << (l - 1), T[-1]
        T.append(tuple([h + x for x in power(p, c)] + power(q, c) for c in letters))
    return T


def cross(w, t, letters=(1, 2)):                 # crossing the word w, read from left to right
    r = list(range(len(t[0])))
    for c in w:
        r = then(r, t[c == letters[1]])
    return r


def fixed(p):
    return sum(i == x for i, x in enumerate(p))


def expand(w, c, total=3):
    out = []
    for a in w:
        out += [c] * a
        c = total - c
    return out


def v2(m):
    return (m & -m).bit_length() - 1


def words(n, letters=(1, 2)):
    return product(letters, repeat=n)


def tree(w, cap, total=3):                       # Z_0, Z_1, ...: strings s_1..s_m with L_0, ..., L_m all even
    if len(w) % 2:
        return [0]
    Z, rows = [1], [list(w)]
    while rows and len(Z) <= cap:
        rows = [expand(r, c, total) for r in rows if sum(r) % 2 == 0 for c in (1, total - 1)]
        Z.append(len(rows))
    return Z


@lru_cache(maxsize=None)
def smooth(w):                                   # a finite word that is a factor of a two-sided smooth sequence
    if len(w) <= 1:
        return True
    r, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        r.append(j - i)
        i = j
    if max(r) > 2:
        return False
    if len(r) == 1:
        return True
    first = (1, 2) if r[0] == 1 else (2,)        # the runs at the two ends may be longer in the sequence
    last = (1, 2) if r[-1] == 1 else (2,)
    return any(smooth((a, *r[1:-1], b)) for a in first for b in last)


T = tables(13)

# ---------- 1. crossing rule, survival tree, rotation, reversal ----------
bad = 0
for k in range(1, 8):
    for w in words(k):
        fix = [fixed(cross(w, T[n])) for n in range(1, 9)]
        Z = tree(w, 8)
        Z += [0] * (8 - len(Z))
        bad += any(fix[n - 1] != 2 * Z[n - 1] for n in range(1, 9))
        t = cross(w, T[8])
        a = cross(w[:1], T[8])
        bad += cross(w[1:] + w[:1], T[8]) != then(then(inv(a), t), a)
        J = [255 - x for x in range(256)]
        bad += cross(w[::-1], T[8]) != then(then(J, inv(t)), J)
print("1. fixed columns = 2 Z_(n-1), rotation, reversal; 254 words, n <= 8; violations:", bad)

# ---------- 2. Lemma 3 ----------
bad = pairs = tight = 0
for k in range(1, 8):
    for w in words(k):
        rows = {(): list(w)}
        for m in range(1, 5):                    # rows[s_1..s_(m-1)] = W_(m-1); pair over s_m
            for h, r in rows.items():
                L = sum(r)
                if L % 2 == 0:
                    for c in (1, 2):
                        pairs += 1
                        bad += 2 * sum(sum(expand(expand(r, d), c)) for d in (1, 2)) != 9 * L
            rows = {h + (d,): expand(r, d) for h, r in rows.items() for d in (1, 2)}
for k in (2, 4, 6, 8):
    for w in words(k):
        e = v2(sum(w))
        if 1 <= e <= 5:
            share = Q(fixed(cross(w, T[2 * e + 2])), 4 ** (e + 1))
            bad += share > 1 - Q(1, 2 ** e)
            tight += share == 1 - Q(1, 2 ** e)
print("2. Lemma 3: pairs", pairs, "; words with equality at 2k+2 digits:", tight, "; violations:", bad)

# ---------- 3. the maps s, x, y, r, h ----------
n, N = 9, 512
A, B = T[n]
Ai, Bi = inv(A), inv(B)


def mul(*ps):                                    # product of maps, the rightmost first
    r = list(range(len(ps[0])))
    for p in reversed(ps):
        r = then(r, p)
    return r


s, x, y = mul(A, Bi, A), mul(Ai, B), mul(B, Ai)
U = mul(x, inv(y), x)
r = mul(U, U)
S = mul(r, r, r, s, s, s, s)
h = mul(x, y, inv(x), inv(y))
flip = [i ^ (N >> 1) for i in range(N)]
J = [N - 1 - i for i in range(N)]
first_change = lambda p: Counter(None if i == j else n + 1 - (i ^ j).bit_length() for i, j in enumerate(p))
print("3. s flips only the first digit:", s == flip, "; B = s x^2:", B == mul(s, x, x),
      "; J x J = s x^-1 s:", mul(J, x, J) == mul(s, inv(x), s))
print("   first changed digit under r:", dict(first_change(r)), "; under r^3 s^4:", dict(first_change(S)))
print("   first changed digit under h = [x,y]:", dict(first_change(h)))


# ---------- 4. the group G_n on n <= 6 digits: fixed sets, random words ----------
def group(n, T=T):
    a, b = (tuple(p) for p in T[n])
    e = tuple(range(1 << n))
    seen, todo = {e: 0}, [e]
    nxt = []
    for g in todo:                               # todo grows while it is read
        row = []
        for h in (a, b):
            k = tuple([h[i] for i in g])
            if k not in seen:
                seen[k] = len(todo)
                todo.append(k)
            row.append(seen[k])
        nxt.append(row)
    return todo, nxt


print("4. share of words of length N that fix a column of n digits, its limit for even N, violations of (5):")
for n in range(1, 7):
    G, nxt = group(n)
    fx = [fixed(g) for g in G]
    lim = Q(2 * sum(v > 0 for v in fx), len(G))
    cnt, bad, out = [1] + [0] * (len(G) - 1), 0, {}
    for k in range(1, 41):
        new = [0] * len(G)
        for i, c in enumerate(cnt):
            if c:
                new[nxt[i][0]] += c
                new[nxt[i][1]] += c
        cnt = new
        if k % 2 == 0:
            mean = sum(c * v for c, v in zip(cnt, fx)) / 2 ** (k + n)
            bad += mean > 2.0 ** (1 - n) + exp(-k * 4.0 ** -n / 8) + 1e-12
            if k in (10, 20, 40):
                out[k] = "%.4f" % (sum(c for c, v in zip(cnt, fx) if v) / 2 ** k)
    print("   n =", n, " |G_n| =", len(G), out, " limit", lim, "= %.4f" % lim, ";", bad)
moved = {tuple(sum(g[i] != i for i in range(16 * c, 16 * c + 16)) for c in range(4)) for g in G}
print("   unions of cylinders of 2 digits that are the moved set of an element of G_6:",
      sum(all(t in (0, 16) for t in m) for m in moved), "of 16")
T8 = tables(13, (1, 8))
print("   {1,8}: the numbers of fixed columns in G_5 have the same distribution as for {1,2}:",
      Counter(map(fixed, group(5)[0])) == Counter(map(fixed, group(5, T8)[0])))

# ---------- 5. constants in Theorem A(b) ----------
bad = 0
for N in range(2, 200001, 2):
    n = 0
    while 4 ** (n + 1) <= N / (4 * log(N)):
        n += 1
    if n:
        bad += 2.0 ** (1 - n) + exp(-N * 4.0 ** -n / 8) > 10 * (log(N) / N) ** .5
    else:
        bad += 10 * (log(N) / N) ** .5 < 1
print("5. bound 10 (log N/N)^(1/2), even N <= 200000; violations:", bad)

# ---------- 6. equal counts, powers, palindromes ----------
G, nxt = group(5)
fx4 = [Q(sum(g[i] >> 1 == i >> 1 for i in range(0, 32, 2)), 16) for g in G]
fx5 = [Q(fixed(g), 32) for g in G]
level = {(0, 0): {0}}
best = []
for tot in range(1, 45):                         # elements of G_5 given by words with a ones and b twos
    new = {}
    for (a, b), S_ in level.items():
        if a < 22:
            new.setdefault((a + 1, b), set()).update(nxt[i][0] for i in S_)
        if b < 22:
            new.setdefault((a, b + 1), set()).update(nxt[i][1] for i in S_)
    level = new
    if tot % 8 == 4:
        el = level[(tot // 2, tot // 2)]
        best.append((str(max(fx4[i] for i in el)), str(max(fx5[i] for i in el))))
print("6. largest share fixed at 4 and 5 digits, words with 4j+2 ones and 4j+2 twos, j = 0..5:", best)
bad = 0
for k in range(1, 7):
    bad += fixed(cross((1,) * 2 ** k, T[2 * k])) != 4 ** k
    bad += fixed(cross((1,) * 2 ** k, T[2 * k + 1])) == 2 ** (2 * k + 1)
print("   1^(2^k) fixes all columns of 2k digits, not all of 2k+1 digits, k <= 6; violations:", bad)
R = (1,) + (2,) * 15                             # acts as x^-1 = B^-1 A on 8 digits, where B^16 = 1
V = (R + (2,) + R[::-1]) * 2
print("   R = 1 2^15 acts as x^-1 on 8 digits:", cross(R, T[8]) == mul(inv(T[8][1]), T[8][0]),
      "; (R 2 rev R)^2 fixes", fixed(cross(V, T[8])), "of 256")

# ---------- 7. Theorem E: complete search ----------
print("7. length: words, number with no fixed column of the stated number of digits, that number")
for k in range(1, 9):
    Zs = [tree(w, 40) for w in words(k)]
    print("   all   ", k, len(Zs), sum(z[-1] == 0 for z in Zs), max(map(len, Zs)))
bad = sum(fixed(cross(w, T[13])) for k in range(1, 9) for w in words(k))
print("   second method, permutations of all columns of 13 digits, words of length <= 8: fixed columns", bad)
for k in range(1, 15):
    sm = [w for w in words(k) if smooth(w)]
    Zs = [tree(w, 40) for w in sm]
    print("   smooth", k, len(sm), sum(z[-1] == 0 for z in Zs), max(map(len, Zs)))
left = {w: z for w in words(10) for z in [tree(w, 20)] if z[-1]}
classes = {min(w[i:] + w[:i] for i in range(10)) for w in left}
print("   length 10: words that still fix a column of 21 digits:", len(left), "; up to rotation:",
      sorted("".join(map(str, c)) for c in classes))

# ---------- 8. controls ----------
T3 = tables(8, (1, 3))
bad = sum(fixed(cross(w, T3[8], (1, 3))) != 256 for k in (2, 4, 6) for w in words(k, (1, 3)))
z = sum(1 << (12 - i) for i in range(1, 13, 2))  # 1 8 1 8 ...
print("8. {1,3}: even words that move a column of 8 digits:", bad,
      "; {1,8}: 1^8 and 8^8 fix 1818...:", power(T8[13][0], 8)[z] == z, power(T8[13][1], 8)[z] == z)
