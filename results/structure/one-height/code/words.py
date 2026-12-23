"""Finite tests for NOTE.md with literal words. Exact arithmetic; standard library only. No proof rests on them."""
from fractions import Fraction as Fr
from itertools import product
import random

def E(c, w):                      # run-length expansion of w, first letter c
    o = []
    for x in w:
        o += [c] * x
        c = 3 - c
    return tuple(o)
def T(w, y):                      # expansion of w with first letters y
    for c in y: w = E(c, w)
    return w
def g(c, y):                      # first letters after crossing a letter c, (2.1) of structure/local-comparison
    if not y: return ()
    u = y[1:]
    for _ in range(c): u = g(y[0], u)
    return (3 - y[0],) + u
def cross(w, y):
    for c in w: y = g(c, y)
    return y
def disc(w): return sum(1 if c == 2 else -1 for c in w)
def D(w):                         # finite derivative: run lengths, end runs of length 1 deleted
    r, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]: j += 1
        r.append(j - i); i = j
    if r and r[0] == 1: r = r[1:]
    if r and r[-1] == 1: r = r[:-1]
    return tuple(r)
memo = {(): True}
def smooth(w):
    if w not in memo:
        memo[w] = all(not w[i] == w[i+1] == w[i+2] for i in range(len(w)-2)) and smooth(D(w))
    return memo[w]
def smooth_words(n):
    L = [()]
    for _ in range(n): L = [w + (c,) for w in L for c in (1, 2) if smooth(w + (c,))]
    return L
def strings(n): return product((1, 2), repeat=n)
def show(w): return "".join(map(str, w))

# 1. the words W_k
W = {k: {T((2,), y) for y in strings(k)} for k in (2, 3)}
for k in (2, 3): print("W_%d:" % k, *sorted(map(show, W[k])))

# 2. delta_m from literal words
delta = {m: max(Fr(abs(disc(t)), len(t)) for t in (T((2,), y) for y in strings(m))) for m in range(1, 13)}
print("delta_m, m = 1..12:", *delta.values())
print("an m-fold expansion of a 2 of odd length exists, m = 3..12:",
      all(any(len(T((2,), y)) % 2 for y in strings(m)) for m in range(3, 13)))

# 3. cuts, reflection, Lemma 1
ok = True; cases = 0; words3 = [w for w in strings(3) if w != (1, 1, 1)]
for n in range(8):
    for y in strings(n):
        L, S = len(T((2,), y)), len(T((1,), y)); ok &= S <= L
        for w in words3:
            ok &= L <= len(T(w, y)); cases += 1
            z = cross(w, y); ok &= T(w + (2,), y) == T(w, y) + T((2,), z)
            ok &= T(w, y)[::-1] == T(w[::-1], tuple(3 - c for c in z))
print("Lemma 1, concatenation, reflection: %d cases, all true: %s" % (cases, ok))

# 4. Lemma 2 (single triples), all smooth contexts of 13 letters, middle triple, all first letters
A, B = (1, 2, 1), (2, 1, 2); ok = True; cases = 0
for n in range(5):
    dl = delta[n + 3]
    for r in smooth_words(13):
        for y in strings(n):
            z = cross(r[:5], y); t = r[5:8]; m0 = len(T(t, z)); a = abs(disc(T(t, z))); cases += 1
            if t in (A, B):
                right = len(T(r[8:13 if t == A else 11], cross(t, z)))
                left = len(T(r[0 if t == A else 2:5], cross(r[:0 if t == A else 2], y)))
                assert r[8] == t[0] or r[4] == t[0]
                if r[8] == t[0] and (t == A or r[8:11] == B): ok &= a <= dl * (m0 + 2 * right)
                if r[4] == t[0] and (t == A or r[2:5] == B): ok &= a <= dl * (m0 + 2 * left)
            else: ok &= a <= dl * m0
print("Lemma 2: %d cases, all true: %s" % (cases, ok))

# 5. Lemma 3 (squares) and the largest weights, all smooth words of 24 letters
P, Q = A + A, B + B; gap = {P: set(), Q: set()}; w1 = w3 = 0; words = smooth_words(24)
for r in words:
    occ = {s: [i for i in range(19) if r[i:i+6] == s] for s in (P, Q)}
    for s in (P, Q): gap[s] |= {b - a for a in occ[s] for b in occ[s] if a < b}
    e = 11                        # every square that can charge letter e lies inside the word
    c = [i for i in occ[P] if i - 2 <= e <= i + 7] + [i for i in occ[Q] if i <= e <= i + 5]
    w3 = max(w3, 3 + 2 * len(c)); w1 = max(w1, 1 + 2 * max(sum(i % 3 == o for i in c) for o in range(3)))
print("smooth words of 24 letters: %d; least distances of 121121 and of 212212: %d %d" % (len(words), min(gap[P]), min(gap[Q])))
print("largest weight, three cuttings together: %d; one cutting: %d" % (w3, w1))

# 6. Theorems 1 and 2: every smooth word with at most 40 letters, and all windows of random long smooth words
def worst(x, w):
    s = [0]
    for c in x: s.append(s[-1] + (1 if c == 2 else -1))
    for N in range(1, len(x) + 1):
        w[N] = max(w.get(N, 0), max(abs(s[i+N] - s[i]) for i in range(len(x) - N + 1)))
w = {}
for x in smooth_words(40): worst(x, w)
random.seed(5)
for _ in range(12): worst(T((2,), [random.choice((1, 2)) for _ in range(16)]), w)
bad = 0
for N, a in w.items():
    for m in range(2, 12):
        bad += a > max(delta[m], delta[m+1]) * N + 2 ** m
        if m > 2: bad += a > Fr(7, 3) * delta[m] * N + 3 * 2 ** m
print("Theorems 1 and 2, lengths up to %d: violations %d" % (max(w), bad))
