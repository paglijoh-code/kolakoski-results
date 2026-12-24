"""Tests of Sections 3 and 4: Lemma 3 (three inequalities), Lemma 5 (one path for many tests), the choice of tests.

Exact rational arithmetic, except where a line of the output says "floating point". No proof rests on this program.
"""
import math
import random
from fractions import Fraction as Fr
from itertools import combinations

rnd = random.Random(20261224)


# --- Lemma 3 and the bound for U_r ---------------------------------------------------------------------------------
def test_costs():
    checked = 0
    worst = [0.0, 0.0, 0.0]
    for kind in range(5):
        for _ in range(6):
            n = 90
            a = [Fr(0)] * (n + 1)
            for t in range(1, n + 1):
                if kind == 0:
                    a[t] = Fr(rnd.randint(0, 9), 10)
                elif kind == 1:
                    a[t] = Fr(1, t)
                elif kind == 2:
                    a[t] = Fr(rnd.randint(1, 9), 10) if rnd.random() < 0.15 else Fr(0)
                elif kind == 3:
                    a[t] = Fr(1, 2 ** rnd.randint(0, 9))
                else:
                    a[t] = Fr(rnd.randint(1, 5), 5) if t in (1, 2, 4, 5, 8, 9, 16, 18, 32, 36, 64, 72) else Fr(1, 200)
            pre = [Fr(0)]
            for t in range(1, n + 1):
                pre.append(pre[-1] + a[t])

            def B(h, t):                                   # a_{t-h} + ... + a_t
                return pre[t] - pre[t - h - 1]

            W = [Fr(0)] * (n + 1)
            for r in range(1, n + 1):
                W[r] = sum((a[r + j] * (a[r + j] / B(j, r + j)) ** 2 for j in range(1, r + 1) if r + j <= n and a[r + j]), Fr(0))
            for h in (1, 2, 3, 5, 8, 13, 20):
                A = sum(((pre[min(n, (b + 1) * h - 1)] - pre[b * h - 1]) ** 2 for b in range(1, n // h + 1)), Fr(0))
                s1 = sum((a[t] * B(h, t) for t in range(2 * h, n + 1)), Fr(0))
                s2 = sum((a[r + h] * W[r] for r in range(h, n - h + 1)), Fr(0))
                assert s1 <= 2 * A and s2 <= 3 * A
                classes = {}
                for t in range(2 * h, n + 1):
                    if a[t]:
                        c = 0
                        while B(h, t) >= 2 ** (c + 1) * a[t]:
                            c += 1
                        classes[c] = classes.get(c, 0) + a[t] ** 2
                assert all(v * 2 ** c <= 2 * A for c, v in classes.items())
                if A:
                    worst[0] = max(worst[0], float(s1 / A) / 2)
                    worst[1] = max(worst[1], float(s2 / A) / 3)
                    worst[2] = max([worst[2]] + [float(v * 2 ** c / A) / 2 for c, v in classes.items()])
                checked += 1
    print("Lemma 3: %d pairs (sequence, h); largest left side / right side: (3.2) %.3f, (3.3) %.3f, (3.4) %.3f" % (checked, worst[0], worst[2], worst[1]))


# --- Lemma 5 -------------------------------------------------------------------------------------------------------
def poly(S, z, w):
    """Q_S(z) by the recursion (4.1). S is a tuple of vertices, z a dict, w[i][k] the pair weights."""
    if not S:
        return Fr(1)
    i, T = S[0], S[1:]
    if z[i] == 0:
        return poly(T, z, w)
    zi = {k: z[k] * w[i][k] for k in T}
    return poly(T, z, w) - z[i] * poly(T, zi, w)


def all_positive(S, z, w):
    return all(poly(c, z, w) > 0 for m in range(1, len(S) + 1) for c in combinations(S, m))


def test_path():
    alpha = Fr(1, 4)
    systems = nodes = 0
    largest = -9.0
    for _ in range(60):
        nt, nl = rnd.randint(1, 3), rnd.randint(1, 3)
        labels, tests = [("r", r) for r in range(1, nl + 1)], [("i", i) for i in range(nt)]
        v = {(r, i): Fr(rnd.randint(0, 8), 8) for r in labels for i in tests}
        rho = {i: Fr(1, rnd.randint(8, 40)) for i in tests}
        top = max(sum(rho[i] * v[r, i] for i in tests) for r in labels)
        if top > Fr(1, 100):
            rho = {i: rho[i] / (100 * top) for i in tests}
        U = {r: sum(rho[i] * v[r, i] for i in tests) for r in labels}
        w = {x: {y: Fr(1) for y in labels + tests} for x in labels + tests}
        for r in labels:
            for i in tests:
                w[r][i] = w[i][r] = 1 - v[r, i]
        z = {r: Fr(1, 5) for r in labels}
        for i in tests:
            q = rho[i]
            for r in labels:
                q /= 1 + alpha * v[r, i]
            # a rational number below exp(-4 sum v U), by exp(-t) >= 1 - t
            z[i] = q * (1 - 4 * sum(v[r, i] * U[r] for r in labels))
        start = dict(z)
        rest = labels + tests
        assert all_positive(tuple(rest), z, w)
        total = {i: 0.0 for i in tests}
        for r in reversed(labels):                          # labels decrease along the path
            rest = [x for x in rest if x != r]
            skip = rnd.random() < 0.2
            for i in tests:
                z[i] *= 1 + alpha * v[r, i]
            if not skip:
                # The opponent sees the past. It picks p and increments of full size, with the signs that make the two
                # children as equally bad as it can. Ordered pair: left child first.
                old = {k: z[k] / (1 + alpha * v[r, k]) if k in tests else z[k] for k in rest}
                R1 = {i: old[i] * poly(tuple(k for k in rest if k != i), {k: old[k] * w[i][k] for k in rest}, w) for i in tests}
                p = Fr(rnd.randint(1, 9), 10)
                u, c = {}, Fr(0)
                for i in tests:
                    size = v[r, i] / 16
                    u[i] = -size if c > 0 else size
                    if rnd.random() < 0.2:
                        u[i] = -u[i]
                    c += R1[i] * (1 + alpha * v[r, i]) * u[i]
                X = 1 - p if c <= 0 else -p                 # the choice of the child in the proof
                for i in tests:
                    z[i] *= 1 + u[i] * X
                    total[i] += float(u[i] * X)
                nodes += 1
            z = {k: z[k] for k in rest}
            assert all_positive(tuple(rest), z, w)
        for i in tests:
            assert z[i] < 1
            bound = -math.log(rho[i]) + 4 * float(sum(v[r, i] * U[r] for r in labels)) + float(sum((v[r, i] / 16) ** 2 for r in labels))
            assert total[i] <= bound
            largest = max(largest, total[i] / bound)
        systems += 1
    print("Lemma 5: %d random systems, %d nodes; every polynomial positive at every node; (4.2) holds, largest sum/bound %.3f (floating point)" % (systems, nodes, largest))


# --- Theorem 2, constants ------------------------------------------------------------------------------------------
def test_constants():
    s0 = sum(2 ** (-n / 2) for n in range(400))
    s1 = sum(n * 2 ** (-n / 2) for n in range(400))
    const = 64 * math.log(2) * (10 * s0 + 3 * s1) + 3 / 8 + s0 / 32
    print("Theorem 2 (floating point): constant %.2f <= 2620, factor of the logarithm %.2f <= 110" % (const, 32 * s0))
    assert const <= 2620 and 32 * s0 <= 110


test_costs()
test_path()
test_constants()
