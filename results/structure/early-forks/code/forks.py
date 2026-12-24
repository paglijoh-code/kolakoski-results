"""First forks among the columns of the Kolakoski sequence K (exact integers, numpy).

A cut p >= 0 is the place after p letters. The column of p is the list of the
letters after the cuts P(p), P(P(p)), ...: digit number i is 1 if P^(i-1)(p) is
even and 2 if it is odd; here digits are bits 0, 1. A fork at t is a pair of
cuts whose columns agree in exactly t digits. Columns are computed without the
rows below: crossing a letter a changes the column b v into b' g_b^a(v). A table
holds this map for strings of W digits.
"""
from math import ceil, log
import numpy as np

W, M, TMAX = 21, 70000, 30


def kolakoski(n):
    k, i, c = [1, 2, 2], 2, 1
    while len(k) < n:
        k += [c] * k[i]
        c = 3 - c
        i += 1
    return k[:n]


K = kolakoski(3 * M)                   # K[p] is the letter after the cut p
P = [0]
for a in K:
    P.append(P[-1] + a)
assert K[:12] == [1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2]

# table[a] maps strings of w digits (first digit = lowest bit) to strings
table = {1: np.zeros(1, np.int64), 2: np.zeros(1, np.int64)}
for w in range(1, W + 1):
    s = np.arange(1 << w, dtype=np.int64)
    b, v = s & 1, s >> 1
    one = np.where(b == 1, table[2][v], table[1][v])            # g_b(v)
    two = np.where(b == 1, table[2][one], table[1][one])        # g_b(g_b(v))
    table = {1: (1 - b) | (one << 1), 2: (1 - b) | (two << 1)}
T = [None, table[1].tolist(), table[2].tolist()]
L = TMAX + 1 - W                       # single digits in front of the block


def g(i, a, d):
    """apply g_a to the digits d[i:]; d[L] is a block of W digits"""
    if i == L:
        d[L] = T[a][d[L]]
        return
    b = d[i]
    d[i] = 1 - b
    for _ in range(a):
        g(i + 1, b + 1, d)


d = [0] * (L + 1)                      # the column of cut 0 is 1 1 1 ...
col = np.empty(M + 1, np.int64)
for p in range(M + 1):
    c = d[L] << L
    for i in range(L):
        c |= d[i] << i
    col[p] = c
    g(0, K[p], d)
print("columns of the cuts 0..%d to %d digits" % (M, TMAX + 1))
for p in list(range(400)) + [1000, 9999, 69999]:
    q, c = p, int(col[p])
    for i in range(TMAX + 1):
        assert (c >> i & 1) == q % 2
        if q >= len(P):
            break
        q = P[q]
        if q >= len(P):
            break
print("digits agree with the parities of P^i(p) where these are in reach")

D = [1]
while P[D[-1]] + 1 <= M:
    D.append(P[D[-1]] + 1)
print("D_j:", *D)
assert all((4 / 3) ** j <= x <= 2 ** (j + 1) - 1 for j, x in enumerate(D))

print("f_t = least cut of a fork at t with a smaller cut; J_t = least j with f_t <= D_j;")
print("strings = number of strings of t digits at the cuts 1..D_{J_t-1}; r_t, B_t as in Theorem 3")
print("  t        f_t  partner  J_t  J_t/t   f_t/2^(t/2)    strings    r_t   B_t")
data, runs, branch = {}, [], []
for t in range(1, TMAX + 1):
    mask = (1 << t) - 1
    low, nxt = (col & mask).tolist(), (col >> t & 1).tolist()
    seen, f = {}, None
    for p in range(M + 1):
        u = low[p]
        if u in seen:
            if nxt[seen[u]] != nxt[p]:
                f = p
                break
        else:
            seen[u] = p
    if f is None:
        print("%3d  no fork among these cuts" % t)
        break
    partner = seen[low[f]]
    J = next(j for j, x in enumerate(D) if x >= f)
    n = len(set(low[1:D[J - 1] + 1]))
    first, marked, follow = set(), [], {}
    for p in range(1, f):
        u = low[p]
        if u not in first:
            first.add(u)
            marked.append(p)
        follow.setdefault(u, set()).add(K[p])
    ends = [p for i, p in enumerate(marked) if i + 1 == len(marked) or marked[i + 1] != p + 1]
    starts = [p for i, p in enumerate(marked) if i == 0 or marked[i - 1] != p - 1]
    B = sum(len(s) == 2 for s in follow.values())
    assert all(s <= P[e] + 1 for e, s in zip(ends, starts[1:])) and f <= P[ends[-1]] + 1
    assert len(ends) <= B + 1 and J <= n <= 2 ** t
    if 2 ** t <= D[-1]:                # L_t is in reach
        assert J <= len(ends) + next(j for j, x in enumerate(D) if x >= 2 ** t)
    assert J <= len(ends) + ceil(t * log(2) / log(4 / 3))
    runs.append(len(ends))
    branch.append(B)
    print("%3d %10d %8d %4d   %.2f %10.2f %13d %6d %5d"
          % (t, f, partner, J, J / t, f / 2 ** (t / 2), n, len(ends), B))
    data[t] = J
print("J_t <= t+1 for all these t:", all(J <= t + 1 for t, J in data.items()))
print("checked for each t: J_t <= strings <= 2^t, r_t <= B_t+1, the bounds of Theorem 3")
print("means: r_t %.2f, B_t %.2f; largest: %d, %d"
      % (sum(runs) / len(runs), sum(branch) / len(branch), max(runs), max(branch)))

print("number of strings of k digits at the cuts 0..D_k / number of these cuts, k = 1..20:")
row = []
for k in range(1, 21):
    row.append("%d/%d" % (len(np.unique(col[:D[k] + 1] & ((1 << k) - 1))), D[k] + 1))
print(" ", *row)
for H in range(1, 15):
    for k in range(1, 25):
        assert len(np.unique(col[:D[H] + 1] & ((1 << k) - 1))) >= min(k + 1, H + 1)
print("inequality (3) holds for H <= 14, k <= 24")

# the closure step of Lemma 6: no fork at t among the cuts 0..F(m), F(m) = P(m)+1
pairs = edges = 0
for t in range(1, 15):
    C, bit = (col & ((1 << t) - 1)).tolist(), (col >> t & 1).tolist()
    nxt, rep, E, top, m = {}, set(), set(), -1, 0
    while True:
        m += 1
        fork = False
        for p in range(top + 1, P[m] + 2):
            fork |= nxt.setdefault(C[p], bit[p]) != bit[p]
            if p:
                E.add((C[p - 1], K[p - 1], C[p]))
        top = P[m] + 1
        if fork:
            break
        rep.add(C[m])
        pairs += 1
        for p in range(1, top):
            if C[p] in rep:                       # first child
                x = P[p]
                assert (C[x], K[x], C[x + 1]) in E
                edges += 1
            if C[p + 1] in rep:                   # last child
                x = P[p + 1]
                assert (C[x - 1], K[x - 1], C[x]) in E
                edges += 1
print("closure step: %d pairs (t, m) without a fork, %d child edges, all present" % (pairs, edges))
