"""Tests of Section 5 (letters 1 and 3) and of the worked example in Section 1. Exact integers."""
N = 300000


def self_reading(a, b):
    x, i = [a] * a + [b] * (b if a == 1 else 0), 2 if a == 1 else 1
    while len(x) < N:
        x += [a if i % 2 == 0 else b] * x[i]
        i += 1
    return x[:N]


def tables(x):
    P, S = [0], [0]
    for v in x:
        P.append(P[-1] + v)
        S.append(S[-1] + (-1 if v == 1 else 1))
    parent, m = [], 0
    for p in range(N + 1):
        while m < N and P[m + 1] <= p:
            m += 1
        parent.append(m)
    return P, S, parent


def d(S, p):
    return next((j - p for j in range(p + 1, N + 1) if S[j] == S[p]), None)


# Worked example: K, cut 7.
P, S, parent = tables(self_reading(1, 2))
for k in range(4):
    q = 7
    for _ in range(k):
        q = parent[q]
    end = q + d(S, q)
    for _ in range(k):
        end = P[end]
    print("K, cut 7, k=%d: ancestor %d, d there %d, e = %d" % (k, q, d(S, q), end - 7))

# Letters 1 and 3.
z = self_reading(1, 3)
P, S, parent = tables(z)
low, m = [0] * (N + 1), 10 ** 9          # low[p] = least S after p inside the window
for p in range(N, -1, -1):
    low[p] = m
    m = min(m, S[p])
r, tested = 0, 0
while P[r + 2] <= N and P[P[r + 2]] <= N:
    assert S[P[P[r]]] == r - 2 * (r % 2)
    if r % 2 == 1:
        p = P[P[r]] + (6 if z[r] == 3 else 0)
        assert p % 2 == 1 and parent[parent[p]] == r and S[p] == r - 2 and low[p] > S[p]
        tested += 1
    r += 1
print("{1,3}: S(P(P(r))) and the cuts p(r) agree with Lemma 3 and Proposition 4 for r <", r, "; odd r tested:", tested)
r, chain = 7, [7]
while P[r] <= N and P[P[r]] + 6 <= N:
    r = P[P[r]] + (6 if z[r] == 3 else 0)
    chain.append(r)
print("{1,3}: chain of cuts without balanced blocks:", chain)
