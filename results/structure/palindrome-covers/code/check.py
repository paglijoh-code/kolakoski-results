#!/usr/bin/env python3
"""Lemma 2 (finite computation, part of the proof), the constants, and small tests on K."""
from fractions import Fraction as Q
from itertools import groupby
import sys

MAXLEN, DEPTH = 101, 20

# ---- Lemma 2. All smooth words of length 1..101, each built from its derivative.
# derivative(w): run lengths, without the first and the last one if equal to 1.
def derivative(w):
    r = [len(list(g)) for _, g in groupby(w)]
    if r and r[0] == 1: r = r[1:]
    if r and r[-1] == 1: r = r[:-1]
    return ''.join(map(str, r))
RUN = {'1': {'1': '1', '2': '11'}, '2': {'1': '2', '2': '22'}}
OTHER = {'1': '2', '2': '1'}
def expand(v, c):                       # run lengths v, first run of colour c
    o = OTHER[c]; A, B = RUN[c], RUN[o]
    return ''.join([(B if i & 1 else A)[x] for i, x in enumerate(v)])

by_len = [set() for _ in range(MAXLEN + 1)]
by_len[1] |= {'1', '2'}; by_len[2] |= {'12', '21'}      # the nonempty words with empty derivative
for n in range(1, MAXLEN + 1):                            # longer words come only from shorter ones
    for v in by_len[n]:
        s = n + v.count('2')
        if s > MAXLEN: continue
        left = ('',) if v[0] == '2' else ()
        for c in '12':
            o = OTHER[c]; body = expand(v, c)
            after = o if n % 2 else c
            for a in left + (o,):
                for b in (('',) if v[-1] == '2' else ()) + (after,):
                    w = a + body + b
                    if len(w) <= MAXLEN: by_len[len(w)].add(w)
words = [w for S in by_len for w in S]
# control for short lengths: brute force over all words, and factors of K
def smooth(w):
    while w:
        if '111' in w or '222' in w: return False
        w = derivative(w)
    return True
for n in range(1, 15):
    assert by_len[n] == {w for w in (bin(i)[3:].replace('0', '2') for i in range(2**n, 2**(n+1))) if smooth(w)}

# From a column that starts with ones, every row below is the expansion with first colour 2.
# The column after w starts with j ones exactly if the first j rows have even length.
PAIR = {'11': '21', '12': '211', '21': '221', '22': '2211'}
last, alive = 0, words
hist = []
for j in range(DEPTH + 5):
    alive = [w for w in alive if len(w) % 2 == 0]
    hist.append(len(alive))
    if not alive: last = j + 1; break
    alive = [''.join([PAIR[w[i:i+2]] for i in range(0, len(w), 2)]) for w in alive]
assert last and last <= DEPTH
print("smooth words of length 1 to %d: %d" % (MAXLEN, len(words)))
print("words with the first j rows of even length, j = 1, 2, ...:", *hist)
print("no smooth word of length <= %d leads from a column with %d ones to a column with %d ones" % (MAXLEN, DEPTH, DEPTH))

# ---- constants
g4 = Q(13, 9)**4
assert 10*g4 > 41 and Q(71, 102)*g4 > 3
assert Q(14, 9)**4 < 6 and 6**3 < 3**5
print("constants: 10(13/9)^4 > 41, (71/102)(13/9)^4 > 3, exponent > 3/5")

# ---- K
K = [0, 1, 2, 2]; i = 3
while len(K) < 1200000:
    K += [3 - K[-1]]*K[i]; i += 1
P = [0]
for x in K[1:400000]: P.append(P[-1] + x)
k = [2]
while k[-1] < 200000: k.append(P[k[-1]])
assert k[8:10] == [50, 75] and P[1] == 1
print("k_0, ..., k_10 =", *k[:11])
# (2.1) on all intervals with at most 300 letters that start below 3000
for a in range(3000):
    for g in range(1, 301):
        H = P[a+g] - P[a]
        assert 13*g - 14 <= 9*H <= 14*g + 14
print("(2.1): no violation on the tested intervals")

def maximal(x):                          # maximal palindrome centred at the letter x, as cuts
    r = 0
    while x - r - 1 >= 1 and K[x-r-1] == K[x+r+1]: r += 1
    return x - r - 1, x + r
for u in range(103, 40000):              # Lemma 3, expansion rule, for all centres u with K_u = 1
    if K[u] == 1:
        l, r = maximal(u)
        if l >= 2: assert maximal(P[u]) == (P[l] - 1, P[r] + 1), u
print("Lemma 3: expansion rule holds for the tested centres")

# ---- fewest palindromes that cover K(k_n, k_{n+1}] (they may overlap and stick out)
def reach(s):                            # for each letter, the last letter of a palindrome that contains it
    n = len(s); t = [-1]*(2*n + 1); t[1::2] = s
    R = [0]*(2*n + 1); c = r = 0
    for i in range(2*n + 1):
        h = min(R[2*c - i], r - i) if i < r else 0
        while i - h - 1 >= 0 and i + h + 1 <= 2*n and t[i-h-1] == t[i+h+1]: h += 1
        R[i] = h
        if i + h > r: c, r = i, i + h
    best = [0]*n
    for i in range(2*n + 1):
        if R[i]:
            a, b = (i - R[i])//2, (i + R[i])//2 - 1
            if b > best[a]: best[a] = b
    m = 0
    for i in range(n):
        m = max(m, best[i]); best[i] = m
    return best
best = reach(K[1:300000])
def fewest(a, b):                        # cover the letters a+1, ..., b
    x, c = a, 0
    while x < b: x = best[x] + 1; c += 1
    return c
print("  n  letters  fewest")
for n in range(0, 26, 5): print("%3d %8d %7d" % (n, k[n+1] - k[n], fewest(k[n], k[n+1])))
for n in range(0, 26): assert fewest(k[n], k[n+1]) >= 3**(n/4)/5

# ---- control: the word over {1,3} that starts with 1 and equals its list of run lengths
T = [1, 3, 3, 3]; i = 2
while len(T) < 400000: T += [4 - T[-1]]*T[i]; i += 1
best = reach(T[:400000])
print("alphabet {1,3}: fewest palindromes that cover the first 1000, 10000, 100000 letters:",
      *[fewest(0, n) for n in (1000, 10000, 100000)])
