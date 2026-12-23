#!/usr/bin/env python3
"""Checks for Appendix C (linear relations between the iterated sums P^i(n)).
Exact integer arithmetic, standard library only.  Cuts are counted from 0:
P(n) = sum of the first n letters."""
from array import array


def selfreader(first, second, size):
    """Word over {first, second} that starts with `first` and equals its run-length word."""
    w = array('B', [first] * first)
    i, letter = 1, second
    if first == 1:                      # run 1 is described by its own first letter
        w.extend([second] * second)
        i, letter = 2, first
    while len(w) < size:
        w.extend([letter] * w[i])
        i, letter = i + 1, first + second - letter
    return w


def sums(w):
    P, s = array('L', [0]), 0
    for x in w:
        s += x
        P.append(s)
    return P


def charpoly(M):
    """Coefficients c_0..c_d (c_d = 1) of det(X - M), Faddeev-LeVerrier, exact."""
    d = len(M)
    c = [0] * d + [1]
    A = [[0] * d for _ in range(d)]
    for k in range(1, d + 1):
        for i in range(d):
            A[i][i] += c[d - k + 1]
        A = [[sum(M[i][l] * A[l][j] for l in range(d)) for j in range(d)] for i in range(d)]
        t = sum(A[i][i] for i in range(d))
        assert t % k == 0
        c[d - k] = -t // k
    return c


def defects(P, f):
    """Z_f(n) for all n for which every iterate lies in the computed prefix."""
    n = 0
    while True:
        x, z = n, 0
        for i, c in enumerate(f):
            if i:
                if x >= len(P):
                    return
                x = P[x]
            z += c * x
        yield z
        n += 1


print("1. Self-reading words over {a,b}, a+b even: states (letter, parity of the place),")
print("   f = characteristic polynomial of the substitution on states (coefficients from X^0 up)")
for a, b in ((1, 3), (3, 1), (1, 5), (3, 5), (2, 4), (4, 2)):
    w = selfreader(a, b, 200000)
    P = sums(w)
    states = sorted({(w[n], n % 2) for n in range(len(w))})
    M = [[0] * len(states) for _ in states]
    for j, (x, p) in enumerate(states):
        letter, start = (a, b)[p], p if a % 2 else 0
        for k in range(x):
            M[states.index((letter, (start + k) % 2))][j] += 1
    f = charpoly(M)
    Z = list(defects(P, f))
    print(f"   {{{a},{b}}}: f = {f}, relation exact on the first {len(Z)} cuts: {not any(Z)}")
    assert not any(Z)
w = selfreader(1, 3, 2000000)
P = sums(w)
Z = list(defects(P, [-1, 0, -2, 1]))
print(f"   {{1,3}}, f = X^3-2X^2-1: Z_f(n) = 0 for even n, -2 for odd n, on {len(Z)} cuts: {all(z == -2 * (n & 1) for n, z in enumerate(Z))}")
y = [2]
while y[-1] < len(P):
    y.append(P[y[-1]])
print(f"   {{1,3}}: last ratio P^(j+1)(2)/P^j(2) = {y[-1] / y[-2]:.4f} (root of f: 2.2056)")

print("2. The word 1212...: values of 2P(n)-3n:", sorted({2 * (n + n // 2) - 3 * n for n in range(1000)}))

print("3. K: rank over F_2 of the functions 1, n, P(n), ..., P^t(n) on the cuts 0..n_max")
SIZE = 1 << 24
P = sums(selfreader(1, 2, SIZE))
assert P[:8].tolist() == [0, 1, 3, 5, 6, 7, 9, 10]
best = None
for t in range(1, 40):
    basis, n, x_ok = {}, 0, True
    while len(basis) < t + 2:
        x, row = n, 1 | (n & 1) << 1
        for i in range(1, t + 1):
            if x > SIZE:
                x_ok = False
                break
            x = P[x]
            row |= (x & 1) << (i + 1)
        if not x_ok:
            break
        while row:
            h = row.bit_length()
            if h not in basis:
                basis[h] = row
                break
            row ^= basis[h]
        n += 1
    if not x_ok:
        break
    best = (t, n - 1)
    if t % 5 == 0:
        print(f"   t = {t}: rank {t + 2} (full) with n_max = {n - 1}")
print(f"   largest t reached: {best[0]}, n_max = {best[1]}")
print(f"   so no nontrivial relation a_0 n + ... + a_t P^t(n) = c with t <= {best[0]} holds for all n >= 0")

print("4. Column counts of Section 6: 116051921 > 2^26:", 116051921 > 2 ** 26, "; difference", 116051921 - 2 ** 26)


def rank(rows, p=2 ** 61 - 1):
    """Rank mod the prime p; a full rank mod p is a full rank over the rationals and the reals."""
    rows, r = [[x % p for x in row] for row in rows], 0
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        q = pow(rows[r][c], -1, p)
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                t = rows[i][c] * q % p
                rows[i] = [(a - t * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def iterates(Ps, n, m):
    """n, Ps[0](n), Ps[1](Ps[0](n)), ... (m sums, the words taken in turn), or None outside the prefix."""
    out = [n]
    for i in range(m):
        P = Ps[i % len(Ps)]
        if out[-1] >= len(P):
            return None
        out.append(P[out[-1]])
    return out


print("5. Least degrees (the constant is included in the rank)")
P13 = sums(selfreader(1, 3, 200000))
print("   {1,3}: rank of 1, n, ..., P^3(n):", rank([[1] + iterates([P13], n, 3) for n in range(200)]), "of 5, so no relation of degree <= 3")

# The word x over {1,8} that starts with 8, whose run-length word y starts with 1, and whose second
# run-length word is x.  x and y are written by reading each other.
SIZE8 = 1 << 20
x, y = array('B', [8]), array('B', [1] * 8)        # y starts with a run of x_0 = 8 letters 1
i = j = 0
x.pop()
while len(x) < SIZE8 or len(y) < SIZE8:
    if i < len(y) and len(x) < SIZE8 + 8:          # run i of x: letter 8, 1, 8, ..., length y_i
        x.extend([(8, 1)[i % 2]] * y[i])
        i += 1
    if j == 0:
        j = 1                                      # run 0 of y is already written
    elif j < len(x) and len(y) < SIZE8 + 8:        # run j of y: letter 1, 8, 1, ..., length x_j
        y.extend([(1, 8)[j % 2]] * x[j])
        j += 1
Ps = [sums(x), sums(y)]
f = [0, 0, 0, 0, 0, -448, 16, 132, -1, -2, -2, -4, 1]
# The 24-symbol table of the note on {1,8} (capitals stand for 8, small letters for 1).
TABLE = dict(t.split(":") for t in """A:abcdabcd B:fghijkle C:CACACACA D:BGBGBGBG E:HIHIHIHI F:JDJDJDJD G:ACACACAC
 H:GBGBGBGB I:efghijkl J:bcdabcda a:A b:e c:B d:a e:C f:d g:D h:m i:E j:n k:F l:f m:b n:c""".split())
length = {s: [1] for s in TABLE}                   # length[s][m]: length of the m-fold image of s
for m in range(12):
    new = {s: sum(length[t][m] for t in TABLE[s]) for s in TABLE}
    for s in TABLE:
        length[s].append(new[s])
print("   {1,8}: degree 12 relation exact on all", len(TABLE), "symbols of the table:",
      all(sum(c * t for c, t in zip(f, length[s])) == 0 for s in TABLE), "; fifth lengths even:", all(length[s][5] % 2 == 0 for s in TABLE))
u = "A"                                            # u = tau(sigma(u)), tau = sigma read backwards
while len(u) < 3000:
    u = "".join(TABLE[t][::-1] for t in "".join(TABLE[t] for t in u))
u = u[:3000]
assert all((8 if t.isupper() else 1) == x[n] for n, t in enumerate(u))
rows, total, compared = [], [0] * 13, 0
for n in range(len(u)):                            # total[m] = m-th iterated sum at the cut n
    assert sum(c * t for c, t in zip(f, total)) == 0
    for m in range(1, 13):                         # compare with the sums of x and y themselves
        it = iterates(Ps, n, m)
        if it is None:
            break
        assert it == total[:m + 1]
        compared += 1
    if n % 7 == 0:
        rows.append([1] + total[:12])
    total = [a + b for a, b in zip(total, length[u[n]])]
print("   {1,8}: exact on the cuts 0 to", len(u) - 1, "; iterated sums compared with direct summation:", compared)
rank13 = rank(rows)
assert rank13 == 13
print("   {1,8}: rank of the constant and the first 12 iterated sums:", rank13, "of 13, so no relation of degree <= 11")
