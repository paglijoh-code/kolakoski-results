"""Tests of Section 8 on number sequences. For a sequence x and k >= 1

  A(k) = sum over b >= 1 of (sum of x_t over bk <= t < (b+1)k)^2,   F(k) = k * sum_{t>=k} x_t^2,   D(k) = sum_{k<=t<2k} x_t.

Part 1 is exact (random finite sequences). Part 2 prints values for the examples in floating point; all sums are cut off,
so a value that belongs to a divergent series is only a lower bound. The statements are proved in the note.
"""
import random
from fractions import Fraction as Fr

rnd = random.Random(7)
count = 0
for trial in range(300):
    n = 80
    x = [Fr(0)] + [Fr(rnd.randint(0, 12), rnd.randint(1, 12)) if rnd.random() < rnd.choice((0.1, 0.5, 1)) else Fr(0) for _ in range(n)]
    if trial % 3 == 0:
        x = [Fr(0)] + sorted(x[1:], reverse=True)
    for k in (1, 2, 3, 5, 7, 11, 20):
        blocks = [sum(x[b * k:(b + 1) * k], Fr(0)) for b in range(1, n // k + 1)]
        A = sum((z * z for z in blocks), Fr(0))
        V = sum((y * y for y in x[k:]), Fr(0))
        assert V <= A <= k * V and blocks[0] ** 2 <= A <= sum(x[k:], Fr(0)) ** 2
        if trial % 3 == 0:
            assert k * x[2 * k - 1] <= blocks[0]
        shift = [sum(x[b * k - 1:(b + 1) * k - 1], Fr(0)) for b in range(1, n // k + 2)]
        assert sum((z * z for z in shift), Fr(0)) <= 2 * x[k - 1] ** 2 + 4 * A
        count += 1
print("exact inequalities of Section 8:", count, "cases")


def values(support, k):
    """support: list of (t, x_t) with increasing t."""
    blocks, V, first = {}, 0.0, 0.0
    for t, y in support:
        if t >= k:
            blocks[t // k] = blocks.get(t // k, 0.0) + y
            V += y * y
            if t < 2 * k:
                first += y
    return sum(z * z for z in blocks.values()), k * V, first


ex = {
    "j^(-2/3) at 2^j": ([(2 ** j, j ** (-2 / 3)) for j in range(1, 3000)], [2 ** 8, 2 ** 64, 2 ** 512]),
    "1/j^2 at 2^j": ([(2 ** j, j ** -2.0) for j in range(1, 900)], [2 ** 8, 2 ** 64, 2 ** 512]),
    "1/m": ([(m, 1 / m) for m in range(1, 400000)], [10, 100, 1000]),
    "n^(-1/2) at 4^n": ([(4 ** n, n ** -0.5) for n in range(1, 2000)], [4 ** 4, 4 ** 32, 4 ** 256]),
    "n^2 times n^(-5/2) from 4^n on": ([(4 ** n + i, n ** -2.5) for n in range(5, 100) for i in range(n * n)], [4 ** 6, 4 ** 8, 4 ** 10]),
}
for name, (support, ks) in ex.items():
    print(name)
    for k in ks:
        A, F, D = values(support, k)
        print("    k = 2^%-6.1f A = %-10.4g F = %-10.4g first block = %.4g" % (__import__("math").log2(k), A, F, D))
