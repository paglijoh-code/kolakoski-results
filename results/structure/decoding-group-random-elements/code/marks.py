# Checks for Section 9 (split depths of k marked fixed leaves).  Exact arithmetic except where floats are printed.
# Part 1: full lists of G_n, n <= 6.  Part 2: level 7 from G_6 and Lemma 1.  Part 3: controls and constants.
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product
import numpy as np
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "ok" if c else "FAIL"

def letters(n):
    A, B = np.array([0]), np.array([0])
    for m in range(1, n + 1):          # A(bt) = (1-b) A_b(t), B(bt) = (1-b) A_b^2(t), with A_0 = A, A_1 = B
        h = 1 << (m - 1)
        A, B = np.concatenate([h + A, B]), np.concatenate([h + A[A], B[B]])
    return A, B

# labels: pi(g) = rho^i sigma^e as (i, e), i mod M, and chi mod M.  A = sx, B = sx^2, sigma rho sigma = rho^-1
def mul(p, q, M): return ((p[0] + (q[0] if p[1] == 0 else -q[0])) % M, p[1] ^ q[1], (p[2] + q[2]) % M)

def group(n, M, use_chi=True):
    """elements of G_n with labels mod M; None if the labels are not well defined on G_n"""
    A, B = letters(n)
    c = 1 if use_chi else 0
    gens = ((A, (-1 % M, 1, c % M)), (B, (-2 % M, 1, 2 * c % M)))
    e = bytes(range(1 << n)); lab = {e: (0, 0, 0)}; todo = [e]
    while todo:
        g = todo.pop(); ga = np.frombuffer(g, dtype=np.uint8); lg = lab[g]
        for a, l in gens:
            h = ga[a].tobytes(); L = mul(lg, l, M)
            if h not in lab: lab[h] = L; todo.append(h)
            elif lab[h] != L: return None
    return lab

def fixed(g): return tuple(i for i, x in enumerate(g) if i == x)

def counts(S, n, kmax):
    """Counter: depth vector -> number of tuples x_1 < ... < x_k in S with this vector, k <= kmax"""
    def rec(S, depth):
        if not S: return Counter()
        if depth == n: return Counter({(): 1})
        half = 1 << (n - depth - 1)
        c0 = rec([x for x in S if not x & half], depth + 1)
        c1 = rec([x for x in S if x & half], depth + 1)
        out = Counter(c0); out.update(c1)
        for a, x in c0.items():
            for b, y in c1.items():
                if len(a) + len(b) + 2 <= kmax: out[a + (depth,) + b] += x * y
        return out
    return rec(list(S), 0)

def admissible(e):
    if not e: return True
    m = min(e); i = e.index(m)
    return e.count(m) == 1 and admissible(e[:i]) and admissible(e[i + 1:])

def doubled(e):
    if not e: return False
    m = min(e); i = e.index(m); l, r = e[:i], e[i + 1:]
    return bool(l and r and min(l) == min(r) == m + 1) or doubled(l) or doubled(r)

def report(n, E, kmax):
    r = n - 3; bad = reg = 0; dbl = Counter()
    for k in range(1, kmax + 1):
        for e in product(range(r), repeat=k - 1):
            x = E.get(e, 0)
            if not admissible(e): bad += x != 0
            elif doubled(e):
                dbl[k, str(x)] += 1; bad += (k == 4 and x != 16) or x > 2 ** (4 * k - 3)
            else: reg += 1; bad += x != 2 ** (k - 1)
    c4 = sum(x for e, x in E.items() if len(e) == 3)
    f = Fr(192 * r**3 + 528 * r**2 + 732 * r + 18, 24) if r else Fr(210, 24)
    print(f"n={n}: depths <= {n-4}, k <= {kmax}: {reg} vectors not doubled with mean 2^(k-1), exceptions {bad} {check(bad == 0)};",
          f"doubled (k, mean): {dict(dbl)}; E C(F,4) = {c4} {check(c4 == f)}")
    if n >= 5:
        deep = [x for e, x in E.items() if len(e) == 3 and max(e) == n - 3 and e != (n-3, n-4, n-3)]
        low = max(x for e, x in E.items() if len(e) == 3 and max(e) >= n - 2)
        d = E[(n-3, n-4, n-3)]
        print(f"     largest depth n-3: means {sorted(set(map(str, deep)))}, triple (n-3,n-4,n-3): {d} {check(set(deep) == {8} and d == 8)};",
              f"some depth n-2 or n-1: largest mean {low}")
    s = sum(x for e, x in E.items() if len(e) == 3 and e[1] < min(e[0], e[2])) / Fr(c4)
    print(f"     4-tilted law: Pr(first split two against two) = {s} = {float(s):.4f} (limit 1/3)")

print("PART 1")
for n in range(3, 7):
    lab = None; M = 1
    while (new := group(n, 2 * M)) is not None: lab = new; M *= 2
    sets = Counter(fixed(g) for g in lab); tot = Counter()
    for S, m in sets.items():
        for e, x in counts(S, n, 5).items(): tot[e] += m * x
    report(n, {e: Fr(x, len(lab)) for e, x in tot.items()}, 5)
    if M >= 4:                                      # Lemma 10: [F_n] = 8 on chi = d mod 4, else 0
        num, den = Counter(), Counter()
        for g, (i, e, c) in lab.items():
            if e == 0 and i % 2 == 0: den[c % 4, i % 4] += 1; num[c % 4, i % 4] += len(fixed(g))
        good = len(den) == 4 and all(Fr(num[z], den[z]) == (8 if z[0] == z[1] else 0) for z in den)
        print(f"     Lemma 10 by classes of (chi, d) mod 4: {check(good)}")

print("PART 2")
M = 1; D = None
while (new := group(6, 2 * M, False)) is not None: D = new; M *= 2
by = defaultdict(Counter); size = Counter()
for g, l in D.items():
    size[l] += 1; S = fixed(g)
    if S: by[l][S] += 1
cnt = {l: Counter() for l in by}
for l, c in by.items():
    for S, m in c.items():
        for e, x in counts(S, 6, 4).items(): cnt[l][e] += m * x
theta = lambda l: ((-l[0] - 3 * l[1]) % M, l[1], 0)      # rho -> rho^-1, sigma -> sigma rho^3
N = len(D); E7 = defaultdict(Fr)
for l, c in cnt.items():
    for e, x in c.items(): E7[tuple(y + 1 for y in e)] += Fr(x, N)
    for e, x in c.items():
        for f, y in cnt.get(theta(l), {}).items():
            if len(e) + len(f) <= 2:
                E7[tuple(z + 1 for z in e) + (0,) + tuple(z + 1 for z in f)] += Fr(size[l], 2 * N) * Fr(x, size[l]) * Fr(y, size[theta(l)])
print(f"dihedral quotient of G_6 of order {2 * M}")
report(7, E7, 4)

print("PART 3")
def fulltree(n):
    G = [(0,)]
    for m in range(1, n + 1):
        h = 1 << (m - 1)
        G = [tuple(x + (h if f else 0) for x in u) + tuple(x + (0 if f else h) for x in v) for u in G for v in G for f in (0, 1)]
    return G
for n in (3, 4):
    G = fulltree(n); tot = Counter()
    for S, m in Counter(fixed(g) for g in G).items():
        for e, x in counts(S, n, 4).items(): tot[e] += m * x
    v = {Fr(tot[e], len(G)) for e in product(range(n), repeat=3) if admissible(e)}
    print(f"all tree automorphisms, n={n}: means of admissible triples {sorted(map(str, v))} {check(v == {Fr(1, 8)})}")
for n in (20, 80, 320):             # Theorem M, k = 4, from Theorem L and the corollary
    r = n - 3; c = Fr(192 * r**3 + 528 * r**2 + 732 * r + 18, 24); u = Fr(1, n**3)
    dbl = r - 1; reg = r * (r-1) * (r-2) + r * (r-1) // 2 - dbl
    inside = reg * abs(8 / c - u) + dbl * abs(16 / c - u) + (r**3 - reg - dbl) * u
    a, b = 1 - (8 * reg + 16 * dbl) / c, 1 - r**3 * u
    print(f"n={n}: n * total variation distance (k=4) lies between {float(n * (inside + abs(a - b)) / 2):.2f} and {float(n * (inside + a + b) / 2):.2f}")
x, w = np.polynomial.legendre.leggauss(400); z = (x + 1) / 2; m = z / (1 - z); wm = w / 2 / (1 - z)**2
for k in (2, 3, 4, 6):              # Theorem O with m = 2u: k m^(k-1) (1+m)^-2 prod (1+m(1-t_i))^-2
    I = 1 / (1 + m)
    mass = np.dot(wm, k * m**(k-1) * (1 + m)**-2.0 * I**(k-1))
    zero = np.dot(wm, k * m**(k-1) * (1 + m)**-4.0 * I**(k-2))
    print(f"Theorem O, k={k}: total mass {mass:.6f} {check(abs(mass - 1) < 1e-9)}, density of one depth at t=0: {zero:.6f}")
print("ALL CHECKS PASSED" if ok else "FAILURE")
