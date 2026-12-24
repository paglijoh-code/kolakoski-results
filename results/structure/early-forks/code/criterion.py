"""Finite tests of the lemmas behind Theorem 4 (exact integers and fractions)."""
from fractions import Fraction as Q

K, i, c = [1, 2, 2], 2, 1
while len(K) < 1_200_000:
    K += [c] * K[i]
    c = 3 - c
    i += 1
P, S = [0], [0]                        # P = letter sums, S = #2 - #1
for a in K:
    P.append(P[-1] + a)
    S.append(S[-1] + 2 * a - 3)


def image(p, h):
    for _ in range(h):
        p = P[p]
    return p


def column(p, t):
    r = []
    for _ in range(t):
        r.append(1 + p % 2)
        p = P[p]
    return tuple(r)


D, N = [1], [2]
while P[D[-1]] + 1 < 600_000:
    D.append(P[D[-1]] + 1)
while N[-1] < 600_000:
    N.append(P[N[-1]])
assert all(D[j] + 3 <= N[j + 1] for j in range(1, len(N) - 1) if j < len(D))
print("D_j + 3 <= N_{j+1} for 1 <= j <=", min(len(D), len(N) - 1) - 1)

# Lemma 7: two cuts that agree in exactly t digits give complementary words
pairs = 0
for t in range(1, 11):
    first = {}
    for x in range(0, 400):
        u = column(x, t + 1)
        for y in first.get(u[:t], []):
            if column(y, t + 1) == u:
                continue
            w = []
            for z in (x, y):
                p = q = z
                for _ in range(t + 1):
                    p, q = P[p], P[q] + 1
                w.append(K[p:q])
            assert len(w[0]) == len(w[1]) >= (4 / 3) ** (t + 1) - 1
            assert all(a + b == 3 for a, b in zip(*w))
            pairs += 1
        first.setdefault(u[:t], []).append(x)
print("complementary words: %d pairs of cuts below 400, t <= 10" % pairs)


def children(p, q):
    a, b = P[p], P[q]
    cut = {(2, 2): 1, (1, 2, 2): 2, (2, 1, 1): 1, (2, 2, 1): 1, (1, 1, 2): 2}.get(tuple(K[a:b]))
    return [(a, b)] if cut is None else [(a, a + cut), (a + cut, b)]


depth = [[(1, 2)]]
for _ in range(16):
    depth.append([c for v in depth[-1] for c in children(*v)])
for j, level in enumerate(depth):
    assert level[0][0] == 1 and level[-1][1] == N[j]
    assert all(u[1] == v[0] for u, v in zip(level, level[1:]))
    assert all(tuple(K[p:q]) in {(2,), (1, 1), (1, 2), (2, 1)} for p, q in level)
print("tree: levels 0..%d spell K_2...K_{N_j}" % (len(depth) - 1))


def beta(p, q):
    return Q(S[q] - S[p], q - p)


# Lemma 8 at level s, with the largest gaps of the splits above this level
tests = 0
for s in range(6, 17):
    M = beta(1, N[s])
    gap = {}
    for j in range(s):
        r = s - 1 - j                  # expansions left after the split
        x = Q(0)
        for v in depth[j]:
            c = children(*v)
            if len(c) == 2:
                a, b, e = (image(z, r) for z in (c[0][0], c[0][1], c[1][1]))
                x = max(x, abs(beta(a, b) - beta(b, e)))
        gap[r] = x
    for k in range(1, 5):
        sigma = sum(gap[i] for i in range(k, s))
        for p, q in depth[s - k]:
            a, b = image(p, k), image(q, k)
            assert b - a <= 2 ** (k + 1) and abs(beta(a, b) - M) <= sigma
            tests += 1
        for a in range(0, N[s], max(1, N[s] // 40)):
            for b in range(a + 1, N[s] + 1, max(1, N[s] // 40)):
                assert abs(S[b] - S[a] - M * (b - a)) <= sigma * (b - a) + 10 * 2 ** k
                tests += 1
print("Lemma 8: %d blocks and intervals at levels 6..16" % tests)
