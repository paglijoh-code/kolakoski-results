"""Exact values of the counts F(n,d) and Z(n,d) of NOTE.md, with rational numbers only.

Three rules for the expansion of a word w with first letter a:
  true   run lengths are the letters of w                    (letters 1, 2)
  odd    the same rule for the letters 1, 3
  model  one run for each letter of w; a run of 1s has length 1, a run of 2s length 2
Letters are stored as 0, 1.  A column of height n is a number with n binary digits, highest digit = first row below.
"""
from fractions import Fraction as Q
from itertools import product


def length(rule, above, own):
    if rule == "true":
        return 1 + above
    if rule == "odd":
        return 1 + 2 * above
    return 1 + own


def expand(rule, w, a):
    out = []
    for i, x in enumerate(w):
        c = a ^ (i & 1)
        out += [c] * length(rule, x, c)
    return out


def cross(rule, n):
    """tables g[a][x]: the column after one letter a, if x is the column before it"""
    g = [[0], [0]]
    for k in range(1, n + 1):
        h = 1 << (k - 1)
        new = [[0] * (2 * h), [0] * (2 * h)]
        for a in (0, 1):
            for top in (0, 1):
                for rest in range(h):
                    r = rest
                    for _ in range(length(rule, a, top)):
                        r = g[top][r]
                    new[a][top * h + rest] = (1 - top) * h + r
        g = new
    return g


def tiles(rule, d):
    level = [[0], [1]]
    for _ in range(d):
        level = [expand(rule, w, a) for w in level for a in (0, 1)]
    return level


def counts(rule, n, d):
    """(F(n,d), Z(n,d)), n >= 1, from the numbers of copies of each type in each tile"""
    g = cross(rule, n)
    same, odd = {}, {}
    for t in tiles(rule, d):
        s = o = 0
        for y in range(0, 1 << n, 2):          # the last digit of y only exchanges the two twins
            num = {}
            x = y
            for a in t:
                k = 2 * x + a                  # (column, letter)
                num[k] = num.get(k, 0) + 1
                x = g[a][x]
            for k, v in num.items():
                s += v * v
                w = num.get(k ^ 2, 0)          # the twin: last entry of the column changed
                o += v * (v - w)
        same[len(t)] = same.get(len(t), 0) + s
        odd[len(t)] = odd.get(len(t), 0) + o
    total = 2 * (4 if rule == "odd" else 3) ** d
    f = 2 * sum(Q(v, l) for l, v in same.items()) / (total * 2 ** n)
    z = 2 * sum(Q(v, l) for l, v in odd.items()) / total
    return f, z


def even(rule, w, n):
    """Even_n(w) from the definition: all 2^(n-1) choices of first letters"""
    if n == 0:
        return Q(1)
    good = 0
    for s in product((0, 1), repeat=n - 1):
        v, ok = w, len(w) % 2 == 0
        for a in s:
            v = expand(rule, v, a)
            ok = ok and len(v) % 2 == 0
        good += ok
    return Q(good, 2 ** (n - 1))


def by_stretches(rule, n, d):
    """(F, Z) from the definition with stretches"""
    f = z = Q(0)
    for t in tiles(rule, d):
        for i in range(len(t)):
            for j in range(len(t)):
                if t[i] == t[j]:
                    w = t[min(i, j):max(i, j)]
                    e = even(rule, w, n)
                    f += e / len(t)
                    z += (2 * e - even(rule, w, n - 1)) / len(t)
    total = 2 * (4 if rule == "odd" else 3) ** d
    return f / total, z * 2 ** n / total


if __name__ == "__main__":
    for rule in ("true", "odd", "model"):
        for n, d in ((1, 2), (2, 3), (3, 3), (4, 2), (3, 4)):
            assert counts(rule, n, d) == by_stretches(rule, n, d)
    print("definition with stretches = count of types: 15 cases")

    tab = {(n, d): counts("true", n, d) for n in range(1, 7) for d in range(0, 9)}
    for (n, d), (f, z) in tab.items():
        assert z >= 0
        if d:
            assert f <= tab[n, d - 1][0] and z <= tab[n, d - 1][1]
        if n > 1:
            assert 2 * f == tab[n - 1, d][0] + z / 2 ** n
    print("n <= 6, d <= 8: Z >= 0, F and Z do not increase in d, 2^(n+1)F(n,d) = 2^n F(n-1,d) + Z(n,d)")

    print("d = n, letters 1 and 2, exact")
    for n in range(1, 10):
        f, z = tab[n, n] if n < 7 else counts("true", n, n)
        diag = Q(4, 3) ** n
        print(f"n {n:2d}  Z {float(z):10.6f}  (4/3)^n {float(diag):10.6f}  "
              f"2^(n+1)F {float(2**(n+1)*f):10.6f}  pairs i<>j in it {float(2**(n+1)*f - 2*diag):9.6f}")
    print("fixed n, growing d: 2^(n+1)F and Z")
    for n in (1, 2, 3):
        print(f"n {n}  " + "  ".join(f"{float(2**(n+1)*tab[n,d][0]):.4f} {float(tab[n,d][1]):.4f}" for d in range(0, 9, 2)))

    for n in range(2, 6):
        for d in range(0, 6):
            f, z = counts("odd", n, d)
            assert f >= Q(1, 4) and z == 2 ** n * f
    print("letters 1 and 3, 2 <= n <= 5, d <= 5: F >= 1/4 and Z = 2^n F")

    for n in range(1, 9):
        f, z = counts("model", n, n)
        assert f == Q(2, 3) ** n
        assert n < 4 or z == Q(4, 3) ** n
    print("model, n <= 8, d = n: F = (2/3)^n, and Z = (4/3)^n for n >= 4")

    for s in product((0, 1), repeat=3):
        w, ls = [1, 1], [2]
        for a in s:
            w = expand("true", w, a)
            ls.append(len(w))
        assert ls == [2, 4, 6, 9]
    print("22 and its expansions: lengths 2, 4, 6, 9 for all first letters")
    print("all assertions hold")
