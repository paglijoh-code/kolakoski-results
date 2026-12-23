"""Finite checks for the note "A rule modulo 8 ...". Python 3, standard library, one core.
No proof depends on this program; the constant 1/88 is computed by tiles.py.
"""
import random
from fractions import Fraction as F
from itertools import product

random.seed(8)


def expand(c, w):
    """the word with run lengths w and first letter c"""
    out = []
    for r in w:
        out += [c] * r
        c = 3 - c
    return out


def alt(w):
    return sum(x if i % 2 == 0 else -x for i, x in enumerate(w))


def v2(n):
    return 60 if n == 0 else (n & -n).bit_length() - 1


# A. Section 2: omega(g(V)) = letter sum, d(g(V)) = alternating sum for even length; the rules (2) on words
bad = count = 0
for n in (2, 4, 6, 8, 10):
    for w in product((1, 2), repeat=n):
        u, v = expand(1, w), expand(2, w)
        count += 1
        bad += alt(w) != sum(v) - sum(u) or 3 * sum(w) != sum(u) + sum(v) or len(u) != sum(w)
        if len(u) % 2 == 0:
            bad += alt(v) != -alt(u)
print(f"A. identities for the sections of words of even length: {count} words, failures {bad}")

# B. Proposition 2 on periodic sequences: period w of even length n with an odd sum. The two halves are the even
# and the odd places. The A1 lift has the letter 1 over the half with an even sum.
seen = {True: 0, False: 0}
bad = 0
for _ in range(50000):
    w = [random.randint(1, 2) for _ in range(2 * random.randint(1, 9))]
    if sum(w) % 2 == 0:
        continue
    half = [sum(w[::2]) % 2, sum(w[1::2]) % 2].index(0)
    other = [sum(3 - x for x in w[::2]) % 2, sum(3 - x for x in w[1::2]) % 2].index(0)
    eigen = len(w) % 4 == 0
    seen[eigen] += 1
    bad += (half == other) != eigen
print(f"B. periodic sequences of type P: with eigenvalue i {seen[True]}, without {seen[False]}, failures {bad}")


# C. Theorem 1 on finite groups. Elements act on strings of K bits and carry (alpha, omega, D).
class El:
    __slots__ = ("p", "a", "o", "d")

    def __init__(self, p, a, o, d):
        self.p, self.a, self.o, self.d = p, a, o, d

    def __mul__(self, h):
        """first h, then self; f^a rho^D f^b rho^E = f^(a+b) rho^(+-D+E)"""
        return El([self.p[i] for i in h.p], self.a ^ h.a, self.o + h.o, (-self.d if h.a else self.d) + h.d)

    def inv(self):
        q = [0] * len(self.p)
        for i, j in enumerate(self.p):
            q[j] = i
        return El(q, self.a, -self.o, self.d if self.a else -self.d)


def letters(K):
    A, B = [0], [0]
    for _ in range(K):
        n = len(A)
        AA, BB = [A[i] for i in A], [B[i] for i in B]
        A, B = [n + i for i in A] + B, [n + i for i in AA] + BB
    return El(A, 1, 1, 1), El(B, 1, 2, 2)


def act(w, gen):
    g = gen[w[0] - 1]
    for x in w[1:]:
        g = gen[x - 1] * g
    return g


def two_free_levels(gens, K):
    """does some string of K bits have two free levels in succession?"""
    old, free = [1], [False]
    for j in range(1, K + 1):
        n, sh = 1 << j, K - j
        size, todo = [0] * n, [False] * n
        for i in range(n):
            if not todo[i]:
                orbit, stack = [i], [i]
                todo[i] = True
                while stack:
                    k = stack.pop()
                    for g in gens:
                        m = g.p[k << sh] >> sh
                        if not todo[m]:
                            todo[m] = True
                            orbit.append(m)
                            stack.append(m)
                for k in orbit:
                    size[k] = len(orbit)
        new = [size[i] > old[i >> 1] for i in range(n)]
        if any(new[i] and free[i >> 1] for i in range(n)):
            return True
        old, free = size, new
    return False


def word(a, b):
    return [random.randint(1, 2) for _ in range(random.randint(a, b))]


for K in (3, 4, 5, 6, 7):
    gen, good, res = letters(K), [], {}
    while len(good) < 60:
        w = word(2, 40)
        if len(w) % 2 and sum(w) % 2:
            g = act(w, gen)
            if not two_free_levels([g], K):
                good.append(g)
    tested = 0
    for _ in range(4000):
        g, h = random.choice(good), act(word(2, 40), gen)
        for _ in range(random.randint(0, 3)):
            h = h * h
        if random.random() < .5:
            u = act(word(2, 30), gen)
            h = h * u * h.inv() * u.inv()
        if h.a:
            h = h * g.inv()
        if h.o % 2 or two_free_levels([g, h], K):
            continue
        tested += 1
        k = min(4, v2(h.d), v2((g * h * g.inv()).d), v2((g * g).d))
        res[k] = res.get(k, 0) + 1
    names = {k: ("16 | d" if k == 4 else f"2^{k}") for k in range(5)}
    print(f"C. depth {K}: {tested} groups of type A2 with two generators; exact power of 2 in d on the part that",
          "keeps the first bit:", ", ".join(f"{names[k]}: {res[k]}" for k in sorted(res)))

# D. Proposition 4: the prefixes of K
N = 60000
Kol, i = [1, 2, 2], 2
while len(Kol) < N:
    Kol += [1 + i % 2] * Kol[i]
    i += 1
D = [0]
for j in range(N // 2 - 1):
    D.append(D[-1] + Kol[2 * j] - Kol[2 * j + 1])
pos = height = 0
ok = True
for j in range(5000):
    step = Kol[2 * j] + Kol[2 * j + 1]
    height += sum(1 if x == 2 else -1 for x in Kol[pos:pos + step])
    pos += step
    ok &= step <= 4 and height == -D[j + 1]
print("D. after 2j runs K has -D_j more letters 2 than 1 (j <= 5000):", ok)
print("   expansions of a prefix with first letter 1 are prefixes:",
      all(expand(1, Kol[:m]) == Kol[:sum(Kol[:m])] for m in range(1, 500)))
row = []
for k in range(1, 7):
    lo = hi = L = 0
    while hi - lo + 1 < 2 ** (k - 1):
        L += 1
        lo, hi = min(lo, D[L]), max(hi, D[L])
    row.append(f"{2 ** k}: {L}")
print("   least L for the modulus 2^k:", ", ".join(row))

# E. Section 6 on the examples with free share 2/(4 + n) from [FL, remark to Proposition D]. A law between two returns
# is a word whose length is given; it has the eigenvalue exp(2 pi i/q) if q divides the length.
bad = 0
for n in range(1, 11):
    e = 2 ** n
    m = F(1, 4 + n)
    T = [2 * e] + [2 ** j * 3 ** (n + 1 - j) for j in range(n, 1, -1)]
    P = [2 * (3 - e), 2 * 3 ** n]
    b, tau = 2 * m, (n - 1) * m
    p, a = m * sum(x % 4 == 0 for x in P), m * sum(x % 8 == 0 for x in P)
    g, u = m * sum(x % 8 == 0 for x in T), m * sum(x % 4 != 0 for x in T)
    B2, B3 = b + m * sum(x % 4 != 0 for x in T + P), b + m * sum(x % 8 != 0 for x in T + P)
    b2, b3 = B2 / 2, B2 / 4 + B3 / 2
    bad += not (2 * b2 == 2 * b - p + u and 1 + b2 - 2 * b3 == g + a and -tau <= g - p <= 2 * tau - u and p == 0)
print("E. relations of Proposition 5 on ten examples, all with p = 0: failures", bad)
