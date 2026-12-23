# Section 8: tests of the counting steps on small cases, in exact integers. No proof depends on them.
# A string v_1...v_n over {1,2} is stored as the number with binary digits v_1-1, ..., v_n-1; v_n is the last digit.
# So v* (last colour changed) is v ^ 1. Python 3, standard library only.
def perms(n):
    a, b = [0], [0]
    for _ in range(n):
        h = len(a)                              # (1.2): the new colour is put in front
        a, b = ([h + a[v] for v in range(h)] + [b[v] for v in range(h)],
                [h + a[a[v]] for v in range(h)] + [b[b[v]] for v in range(h)])
    return a, b

seed = 12345
def rnd(m):                                     # small fixed generator, so that the output is reproducible
    global seed
    seed = (1103515245 * seed + 12345) % 2**31
    return (seed >> 8) % m

def R(c, w):
    out = []
    for x in w:
        out += [c] * x
        c = 3 - c
    return out
def E(n, v, w):
    for j in range(n - 1, -1, -1): w = R(1 + (v >> j & 1), w)
    return w

N = 10
P = {n: perms(n) for n in range(N + 1)}

# (8.2) for one letter, and the symmetry v -> v*
for n in range(1, 8):
    for v in range(2**n):
        for c in (1, 2):
            for w in ([1, 2, 2, 1], [2, 1, 1, 2, 1], [2, 2, 1]):
                assert E(n, v, [c] + w) == E(n, v, [c]) + E(n, P[n][c-1][v], w)
for n in range(1, N + 1):
    assert all(g[v ^ 1] == g[v] ^ 1 for g in P[n] for v in range(2**n))
print("(8.2) for n <= 7 and the symmetry v -> v* for n <= 10: ok")

# (8.3) and the energy of f, for artificial sets S in place of the set with sign +:
# S and S* are disjoint and no A or B step joins them. The next level is the set forced by Lemma 17(b).
def free(n, S):
    T = {v ^ 1 for v in S}
    return not S & T and all(g[v] not in T for g in P[n] for v in S) and all(g[v] not in S for g in P[n] for v in T)
tests = 0
for n in range(2, N):
    for _ in range(40):
        size, S = 1 + rnd(2**(n - 2)), set()
        for _ in range(3 * size):
            v = rnd(2**n)
            if len(S) < size and free(n, S | {v}): S.add(v)
        if not S: continue
        T = {v ^ 1 for v in S}
        d = sum(len({g[v] for v in S} - S) for g in P[n])
        f = [(v in S) - (v in T) for v in range(2**n)]
        assert sum((f[v] - f[g[v]])**2 for g in P[n] for v in range(2**n)) == 4 * d
        up = {(c - 1) * 2**n + v for c in (1, 2) for v in range(2**n) if v in S or P[n][c-1][v] in S}
        assert not up & {v ^ 1 for v in up}
        assert 2**(n + 1) - 2 * len(up) == 2 * (2**n - 2 * len(S)) - 2 * d
        tests += 1
print("(8.3), with equality for the forced sets, and P(f) = 4*boundary: ok for", tests, "sets, 2 <= n <= 9")

# the step kappa_{n+1} >= kappa_n/4 : P(u_1) + P(u_2) <= 4 P(u)
def energy(n, u): return sum((u[v] - u[g[v]])**2 for g in P[n] for v in range(2**n))
for n in range(1, N):
    for _ in range(20):
        u = []
        for _ in range(2**n):
            x = rnd(41) - 20
            u += [x, -x]
        assert energy(n, u[:2**n]) + energy(n, u[2**n:]) <= 4 * energy(n + 1, u)
print("P(u_1) + P(u_2) <= 4 P(u) for random odd u, n <= 9: ok")

# psi_n = 1 for n <= 10: a factor of the Kolakoski sequence leads from every v to v*
K, i = [1, 2, 2], 2
while len(K) < 151:
    K += [1 + i % 2] * K[i]
    i += 1
for n in range(1, N + 1):
    good = set()
    for start in range(2**n):
        v, seen = start, {start}
        for c in K[:151]:
            v = P[n][c-1][v]
            if v ^ 1 in seen: good.add(v ^ 1)
            seen.add(v)
    assert len(good) == 2**n
print("psi_n = 1 for n <= 10, by factors of K among its first 151 letters: ok")
