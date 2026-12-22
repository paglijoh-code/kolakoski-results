# Tests for Sections 2.3 and 3.3 of NOTE.md. Standard library, a few seconds. No proof uses them.
# Part 1 looks at repeated words of K chosen by a seeded generator; the statement tested is about every pair of places.
import random
from fractions import Fraction as F
random.seed(1)
K = [1, 2, 2]; i = 2
while len(K) < 60000: K += [3-K[-1]]*K[i]; i += 1
P = [0]
for x in K: P.append(P[-1]+x)
n = max(j for j in range(len(P)) if P[j] <= len(K))

# 1. One step of Lemma 2.3: the expansions of a word at two places are equal or complementary, and longer than the word
tot = eq = 0
for l in (3, 5, 9, 17, 33, 65):
    pos = {}
    for s in range(n-l): pos.setdefault(tuple(K[s:s+l]), []).append(s)
    rep = [q for q in pos.values() if len(q) > 1]
    for q in random.sample(rep, min(200, len(rep))):
        s, t = random.sample(q, 2)
        a, b = K[P[s]:P[s+l]], K[P[t]:P[t+l]]
        assert a == b or a == [3-x for x in b]
        assert len(a) >= l+l//3
        assert (a == b) == ((s-t) % 2 == 0)
        tot += 1; eq += a == b
print("1. repeated words: %d pairs, %d equal and %d complementary expansions" % (tot, eq, tot-eq))

# 2. Theorem 8: 2^f (3/2)^p is not an integer for f < p
bad = [(p, f) for p in range(1, 61) for f in range(p) if (F(2)**f*F(3, 2)**p).denominator == 1]
print("2. integers 2^f (3/2)^p with 0 <= f < p <= 60: %d" % len(bad))
