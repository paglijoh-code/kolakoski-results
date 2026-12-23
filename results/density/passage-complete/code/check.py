"""Small cases of every statement of NOTE.md.  Python 3, standard library, exact arithmetic (except where marked)."""
import random
from fractions import Fraction as F
from itertools import product
from machine import table, cycle_ratio, passage, push, smooth

random.seed(1)
ALPHABETS = [(1, 2), (2, 3), (1, 4), (1, 6), (1, 8), (1, 3), (2, 4)]


def expand(c, x, a, b):
    out = []
    for n in x:
        out += [c] * n
        c = a + b - c
    return out


def D(w, b):
    return sum(1 if x == b else -1 for x in w)


def random_smooth(n, a, b):
    """some smooth word of length n (last letters are taken back when no letter fits)"""
    w, st = [], [()]
    while len(w) < n:
        c = random.choice((a, b))
        for x in (c, a + b - c):
            z = push(st[-1], x, a, b)
            if z is not None:
                w.append(x)
                st.append(z)
                break
        else:
            k = random.randint(1, len(w))
            del w[-k:], st[-k:]
    return w


# 1. the incremental test for smoothness, and Lemma 1
for a, b in ALPHABETS:
    n = 12
    for w in product((a, b), repeat=n):
        st = ()
        for i, x in enumerate(w):
            st = push(st, x, a, b)
            if st is None:
                assert not smooth(w[:i + 1], a, b) and not smooth(w, a, b)
                break
        else:
            assert smooth(w, a, b) and smooth(w[1:], a, b)
            assert smooth(expand(a, w, a, b), a, b) and smooth(expand(b, w, a, b), a, b)
print("Lemma 1: all words of length 12 agree, 7 alphabets")

# 2. the machine against rows written out letter by letter
for a, b in ALPHABETS:
    d, r = 4, 2
    arcs = table(a, b, d, r)
    for _ in range(20):
        s, x = random.randrange(1 << d), [random.choice((a, b)) for _ in range(5)]
        t, L, G, row, Ls, Gs = s, 0, 0, x, 0, 0
        for y in x:
            t, l, g = arcs[t][y == b]
            L, G = L + l, G + g
        for j in range(d, 0, -1):
            row = expand(b if s >> (j - 1) & 1 else a, row, a, b)
            if j <= r:
                Ls, Gs = Ls + len(row), Gs + D(row, b)
        assert (L, G) == (Ls, Gs)
print("machine: 140 random towers agree")

# 3. factors of length n of the bottom row over an arbitrary input, n levels: smooth (proof of Theorem 1(c))
for a, b in ALPHABETS:
    for n in range(1, 8 if b < 6 else 6):
        for _ in range(10):
            row = [random.choice((a, b)) for _ in range(6)]
            for _ in range(n):
                row = expand(random.choice((a, b)), row, a, b)
            i = random.randrange(max(1, len(row) - 3000))
            assert all(smooth(tuple(row[k:k + n]), a, b) for k in range(i, min(i + 3000, len(row) - n + 1)))
print("proof of Theorem 1(c): short factors of deep rows are smooth")

# 4. cycle ratios, one row
rho = {}
for a, b in ALPHABETS:
    top = 12 if b <= 4 else 10
    for d in range(1, top + 1):
        rho[a, b, d] = cycle_ratio(table(a, b, d, 1))
        assert d == 1 or rho[a, b, d] <= rho[a, b, d - 1]
for (a, b, d), u in {(1, 2, 3): F(5, 9), (1, 2, 7): F(64, 123), (1, 2, 11): F(624, 1234), (1, 2, 5): F(12, 23),
                     (2, 3, 5): F(53, 105), (1, 4, 5): F(592, 1085), (1, 6, 5): F(1478, 2821)}.items():
    assert (1 + rho[a, b, d]) / 2 == u
print("cycle ratios: decreasing; 7 values printed by Chvatal and Sing agree")

# 5. the test on a grid of values of beta: the smallest one that closes, for 1, 2, 3, 4 levels
KNOWN = {(1, 3): "(3−√5)/2 = 0.38196…", (2, 4): "0", (1, 8): "at least 0.0700"}
UP = lambda q: "0" if q == 0 else f"{-(-q.numerator * 10**5 // q.denominator) / 10**5:.5f}"
print("| alphabet | ρ, d = 1 | d = 3 | d = 5 | d = 7 | d = 10 | closes at β, d = 1, 2, 3, 4 | longest live word, d = 1, 2, 3, 4 | open at β, d = 1, 2, 3, 4 (length) | β\\* |")
print("|---|---:|---:|---:|---:|---:|---|---|---|---|")
for (a, b), good, bad in (((1, 2), F(2, 100), None), ((2, 3), F(2, 100), None), ((1, 3), F(385, 1000), F(380, 1000)),
                          ((1, 8), F(80, 1000), F(70, 1000)), ((2, 4), F(0), None)):
    longest = []
    for d in (1, 2, 3, 4):
        arcs = table(a, b, d, 1)
        for sign in (1, -1):
            ok, live, long_ = passage(arcs, a, b, good, sign, 2000)
            assert ok
        longest.append(str(long_))
        if bad is not None:
            assert passage(arcs, a, b, bad, 1, 200)[0] is False
    print(f"| {{{a},{b}}} | " + " | ".join(UP(rho[a, b, d]) for d in (1, 3, 5, 7, 10)) + f" | {float(good):g} | " + ", ".join(longest)
          + " | " + (f"{float(bad):g} (200)" if bad else "–") + f" | {KNOWN.get((a, b), 'unknown')} |")

# 6. {1,3}: Fibonacci quotients, two rows, formula (2)
fib = [0, 1]
while len(fib) < 20:
    fib.append(fib[-1] + fib[-2])
assert all(rho[1, 3, d] == F(fib[(d - 1) | 1], fib[((d - 1) | 1) + 2]) for d in range(3, 13))
print("{1,3}: rho_d = F_k/F_(k+2), k = d or d-1 odd, for d = 3, ..., 12")
two = {s: cycle_ratio(table(1, 3, 10, 2), s) for s in (1, -1)}
assert (9 - F(2) / two[1])**2 > 5 and two[1] < F(296, 1000) and two[-1] > F(381, 1000)
arcs = table(1, 3, 2, 2)
plus, minus = passage(arcs, 1, 3, F(33, 100), 1, 100), passage(arcs, 1, 3, F(33, 100), -1, 100)
assert plus[0] and not minus[0]
print(f"{{1,3}}, two rows, d = 10: {two[1]} for sign +, {two[-1]} for sign -")
print(f"{{1,3}}, two rows, d = 2, beta = 0.33: sign + closes, {plus[1]} live words, longest {plus[2]}; sign - open at length 100")
worst = 0
for _ in range(60):
    z = random_smooth(random.randint(5, 200), 1, 3)
    for c1, c2 in product((1, 3), repeat=2):
        w = expand(c1, expand(c2, z, 1, 3), 1, 3)
        worst = max(worst, abs(D(w, 3) - (1 if c1 == c2 else -1) * len(z)))
print("{1,3}, formula (2): largest error", worst)
row, c = [3], 1
for _ in range(20):
    row, c = expand(c, row, 1, 3), 4 - c
print(f"{{1,3}}, 20 levels over 3 with alternating initial letters: |D|/length = {abs(D(row, 3)) / len(row):.5f} (rounded)")
