"""Exact checks for NOTE.md. Integers and rational numbers, except for the decimals that are printed."""
from fractions import Fraction as Q
from itertools import accumulate


def kolakoski(small, big, size):
    """first letters of the sequence over {small, big} that starts with small = 1 and is its own run-length sequence"""
    k = [1] + [big] * big
    i, c = 2, 1
    while len(k) < size:
        k += [c] * k[i]
        c = small + big - c
        i += 1
    return k


def orbit(p, start, steps):
    """P^steps(start), p the table of partial sums"""
    for _ in range(steps):
        start = p[start]
    return start


# --- a finite system with the first r digits of the columns; the missing digit is always filled with 1 -------------

def cross(a, u):
    """the column after a letter a, if u is the column before it (a tuple of digits)"""
    if not u:
        return u
    rest = u[1:]
    for _ in range(a):
        rest = cross(1 + u[0], rest)
    return (1 - u[0],) + rest


def children(key):
    a, u = key
    c, v = 1 + u[0], u[1:]
    out = [(c, v + (1,))]
    if a == 2:
        out.append((c, cross(c, v) + (1,)))
    return out


def grow(row, kids):
    nxt = {}
    for t, m in row.items():
        for v in kids(t):
            nxt[v] = nxt.get(v, 0) + m
    return nxt


def renewal(kids, s, depth):
    """U_n, F_n, B_n, N_n for 0 <= n <= depth, each counted from its own definition"""
    U, F, B, N = [1], [0], [1], [1]
    every, avoid = {s: 1}, {s: 1}
    for _ in range(depth):
        every = grow(every, kids)
        U.append(every.get(s, 0))
        N.append(sum(every.values()))
        avoid = grow(avoid, kids)
        F.append(avoid.pop(s, 0))
        B.append(sum(avoid.values()))
    for n in range(1, depth + 1):
        assert U[n] == sum(F[k] * U[n - k] for k in range(1, n + 1))
        assert N[n] == sum(U[n - m] * B[m] for m in range(n + 1))
    return U, F, B, N, every


def root(F):
    """the number x with sum F_k x^-k = 1 (up to the last computed k), by bisection"""
    lo, hi = Q(1), Q(4)
    for _ in range(50):
        x, t = (lo + hi) / 2, Q(0)
        for f in reversed(F[1:]):
            t = Q(int((t + f) / x * 2**200), 2**200)
        lo, hi = (x, hi) if t > 1 else (lo, x)
    return lo


K = kolakoski(1, 2, 300000)
P = [0] + list(accumulate(K))

# 1. the substitution on keys describes K
r = 8
row = [(2, (1,) * r)]
for n in range(1, r + 1):
    row = [v for t in row for v in children(t)]
    assert [t[0] for t in row] == K[1:orbit(P, 2, n)]
print(f"truncated system with {r} digits: tau^n(s) = K_2 ... K_(P^n(2)) for n <= {r}")

# 2. renewal identities in the truncated systems
for r in (3, 5, 7):
    U, F, B, N, last = renewal(children, (2, (1,) * r), 150)
    lam = root(F)
    p = 1 / sum(k * float(F[k] / lam**k) for k in range(1, 151))
    print(f"r = {r}: U = F*U + 1 and N = U*B hold for n <= 150; F_1, ..., F_12 = {F[1:13]}")
    print(f"       lambda {float(lam):.7f}, N_n/lambda^n at 75 and 150: {float(N[75]/lam**75):.5f} {float(N[150]/lam**150):.5f}, "
          f"U_150/lambda^150 {float(U[150]/lam**150):.5f}, 1/sum k f_k {p:.5f}, "
          f"share of 2s {sum(m for t, m in last.items() if t[0] == 2)/N[150]:.7f}")

# 3. Step 1 of Section 3: a cut with letter 2 and column 1^E 0... gives the exchanged prefix of length P^(E+1)(2)
found = {}
for m in range(2, 20000):
    if K[m] == 2 and m % 2:
        q, e = m, 0
        while q % 2 and q < len(P) - 1:
            q, e = P[q], e + 1
        if q < len(P) - 1:
            size, a = orbit(P, 2, e + 1), P[q] - 1
            if a + size <= len(K):
                assert [3 - z for z in K[:size]] == K[a:a + size]
                found[e] = found.get(e, 0) + 1
print(f"isolation step: {sum(found.values())} cuts, E from {min(found)} to {max(found)}")

# 4. numbers for tight ages: N_n for n <= 40
size = 21717702
k = bytearray(size + 2)
k[0], k[1], k[2] = 1, 2, 2
i, n, c = 2, 3, 1
while n < size:
    k[n] = c
    if k[i] == 2:
        k[n + 1] = c
    n += k[i]
    c = 3 - c
    i += 1
N, pos, total, at = [1], 2, 0, 0
for _ in range(40):
    total += sum(memoryview(k)[at:pos])
    at, pos = pos, total
    N.append(pos - 1)
assert N[40] == size - 1
print("N_10, N_20, N_30, N_40 =", N[10], N[20], N[30], N[40])
# lower bounds for P^m(2), 41 <= m <= 59, from P(t) >= (7499/5000) t - 184, rounded down
low = [N[40] + 1]
for _ in range(19):
    low.append(low[-1] * 7499 // 5000 - 184)
assert low[-1] < 72214051912
for lam in (Q(1499975, 10**6), Q(3, 2), Q(1500025, 10**6)):
    mean = 1 / lam + 60 * (1 - 1 / lam)
    b = 1 + sum(Q(N[j] - N[j - 1]) / lam**j for j in range(1, 41))
    c = b + sum((Q(2499, 5000) * low[j - 1] - 184) / lam**(40 + j) for j in range(1, 20))
    assert 1 / mean < Q(484, 10**4) and c > Q(397, 10) and 1 / c < Q(252, 10**4)
    print(f"lambda {float(lam):.6f}: N_40/lambda^40 = {float(N[40]/lam**40):.4f}, p <= {float(1/mean):.5f}, "
          f"sum of b_m >= {float(b):.3f} (m <= 40), {float(c):.3f} (m <= 59), frequency of the seed <= {float(1/c):.5f}")

# the lengths that the proof of the main theorem cannot use
H, at, total = [2], 0, 0
while len(H) < 39:
    total += sum(memoryview(k)[at:H[-1]])
    at = H[-1]
    H.append(total + 1)
assert all(y <= 2 * x for x, y in zip(H, H[1:])) and H[38] == 19400955
assert cross(1, (0,) * 39 + (1,)) == (1,) * 39 + (0,)
print("bands: H_1, ..., H_8 =", H[1:9], " H_38 =", H[38])

# 5. the letters 1 and 3: keys are (letter, parity of the cut)
K13 = kolakoski(1, 3, 200000)


def children13(key):
    a, b = key
    return [(3 if b else 1, (b + j) % 2) for j in range(a)]


row = [(3, 1)]
for n in range(1, 12):
    row = [v for t in row for v in children13(t)]
    assert row == [(K13[m], m % 2) for m in range(1, len(row) + 1)]
U, F, B, N, last = renewal(children13, (3, 1), 60)
assert F[1:] == [2, 0, 1] + [0] * 57
lam = root(F)
print(f"letters 1 and 3: F_1 = 2, F_3 = 1, all others 0; lambda {float(lam):.6f}, "
      f"N_n/lambda^n {float(N[60]/lam**60):.6f}; frequencies: seed {U[60]/N[60]:.6f}, "
      f"letter 3 {sum(m for t, m in last.items() if t[0] == 3)/N[60]:.6f}, (lambda - 1)/2 = {float((lam-1)/2):.6f}, "
      f"key (1, even) {last[1, 0]/N[60]:.6f}")
assert children13((1, 0)) == [(1, 0)]
print("all assertions hold")
