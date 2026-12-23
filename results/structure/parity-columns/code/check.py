#!/usr/bin/env python3
"""Fast checks for the note on parity columns.  Standard library, whole numbers only.

A string of digits b_0 b_1 ... b_{l-1} is stored as the number sum b_i 2^i, with its length known."""
from array import array
from fractions import Fraction
from math import log2, sqrt

print("1. columns of K: crossing a letter, and the two moves (Lemma 1)")
SIZE = 4 * 10 ** 6
K, i = [1, 2, 2], 2
while len(K) < SIZE:
    K += [1 + i % 2] * K[i]
    i += 1
P = [0]
for x in K:
    P.append(P[-1] + x)


def column(n, l):
    c = []
    for _ in range(l):
        c.append(n & 1)
        n = P[n]
    return tuple(c)


def g(a, u):                         # formula (2)
    if not u:
        return u
    t = u[1:]
    for _ in range(a):
        t = g(1 + u[0], t)
    return (1 - u[0],) + t


L = 16
for n in range(2000):
    v = column(n, L)
    assert column(n + 1, L) == g(K[n], v)
    assert column(P[n], L - 1) == v[1:]
    assert column(P[n] + 1, L - 1) == g(1 + v[0], v[1:])
print("   correct for the cuts 0 to 1999 and", L, "digits")

print("2. Lemma 2(a): from every string of 22 digits, 16 steps reach all 64 strings of 6 digits")
D, STEPS = 6, 16
g1, g2 = array("I", [0]), array("I", [0])        # crossings on strings of j digits


def longer(g1, g2, j):               # from j - 1 to j digits
    a, b = array("I", bytes(4 << j)), array("I", bytes(4 << j))
    for s in range(1 << j):
        h, t, f = (g2 if s & 1 else g1), s >> 1, 1 - (s & 1)
        t = h[t]
        a[s] = 2 * t + f
        b[s] = 2 * h[t] + f
    return a, b


for j in range(1, D + 1):
    g1, g2 = longer(g1, g2, j)
reach = [1 << s for s in range(1 << D)]           # reach[s]: set of the 6-digit strings reached, as a bit mask
least = []
for n in range(1, STEPS + 1):
    reach = [reach[s >> 1] | reach[(g2 if s & 1 else g1)[s >> 1]] for s in range(1 << (D + n))]
    least.append(min(bin(m).count("1") for m in set(reach)))
    if n < STEPS:
        g1, g2 = longer(g1, g2, D + n)
print("   least number reached after 1, 2, ..., 16 steps:", *least)
assert least[-1] == 64

print("3. number of different columns of k digits among the first 30000 cuts")
for k in (1, 4, 8, 11):
    print("   k =", k, ":", len({column(n, k) for n in range(30000)}))

print("4. constants: lambda = 24 + 16 sqrt 2 =", round(24 + 16 * sqrt(2), 3), "; 1/log2(lambda) =", round(1 / log2(24 + 16 * sqrt(2)), 4))

print("5. control {1,3}: columns of 5 digits among the first 3000 cuts of the word over {1,3}")
w, i = [1, 3, 3, 3], 2
while len(w) < 300000:
    w += [3 if i % 2 else 1] * w[i]
    i += 1
Q = [0]
for x in w:
    Q.append(Q[-1] + x)
cols = set()
for n in range(3000):
    c = []
    m = n
    for _ in range(5):
        c.append(m & 1)
        m = Q[m] if m < len(Q) else m
    cols.add(tuple(c))
print("  ", len(cols))

print("6. Lemma 6: the words R_j and L_j, and the word B at the cuts of K that come from twelve ones or zeros")


def grow(v, letter):                 # expansion that starts with the given letter, and one more letter
    o = []
    for a in v:
        o += [letter] * a
        letter = 3 - letter
    return o + [letter]


R, Lw, sizes = [2], [1], [(1, 1)]
for _ in range(11):
    R, Lw = grow(R, 2), grow(Lw, 1)
    sizes.append((len(Lw), len(R)))
assert Lw == K[:len(Lw)] and R == K[1:len(R) + 1] and sizes[-1] == (226, 339)
print("   lengths of L_j, R_j:", *sizes)
B = Lw[::-1] + R
one, zero = set(), set()             # cuts that come from twelve ones, twelve zeros
for n in range(3, len(K)):
    m, digits = n, set()
    for _ in range(12):
        digits.add(m & 1)
        m = P[m] if m < len(P) else len(K)
        if m >= len(K) - 400 or len(digits) == 2:
            break
    else:
        (one if digits == {1} else zero).add(m)
    if n > 60000:
        break
text = bytes(K)
for word, cuts, left in ((B, one, 226), (B[::-1], zero, 339)):
    found, at = set(), text.find(bytes(word))
    while at >= 0:
        found.add(at + left)
        at = text.find(bytes(word), at + 1)
    top = max(cuts)
    assert {m for m in found if 400 < m <= top} == {m for m in cuts if m > 400}
    print("   found exactly at these cuts, up to place", top, ":", len([m for m in cuts if m > 400]), "times")

print("7. Appendix B: the arithmetic")
al, be = Fraction(59, 40), Fraction(61, 40)
k = Fraction(1, 2) - 1 / be ** 2
slope, const = k / al, Fraction(11, 2) + 11 * (1 + be) / be ** 2 + 9 * k / al
assert k > 0 and slope == Fraction(10420, 219539) < Fraction(1, 20) and const == Fraction(7846409, 439078) < 18


def T(m):
    return min((5 * m + 8) // 3, (61 * m + 440) // 40)


def shortened(w, drop_all):          # D and D' of a smooth word, or None if a run is longer than 2
    runs, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        runs.append(j - i)
        i = j
    if max(runs, default=0) > 2:
        return None
    if runs and (drop_all or runs[0] == 1):
        runs = runs[1:]
    if runs and (drop_all or runs[-1] == 1):
        runs = runs[:-1]
    return tuple(runs)


known = {(): True}


def smooth(w):
    if w not in known:
        d = shortened(w, False)
        known[w] = d is not None and smooth(d)
    return known[w]


level, count = [()], 0
for n in range(1, 61):               # Lemma B1 for all smooth words of at most 60 letters
    level = [w + (a,) for w in level for a in (1, 2) if smooth(w + (a,))]
    count += len(level)
    for w in level:
        assert 20 * abs(2 * sum(w) - 3 * n) <= n + 360
        assert n <= T(len(shortened(w, False))) and n <= T(len(shortened(w, True))) + 2
rounds = [int(line.split()[2]) for line in open("expected/avoid_rounds.expected")]
assert len(rounds) == 21
length = 0
for x in reversed(rounds):
    length = T(length + 2 * x)
length += 2
for _ in range(12):
    length = T(length) + 2
print("   Lemma B1 holds for the", count, "smooth words of at most 60 letters; greatest length without B at most", length)
assert length == 256869294
