# Checks for Section 10 (all macroscopic splits of a survivor).  Exact arithmetic; full lists of G_n for n <= 6.
# Part 1: Lemma 11 and the exact means behind Lemma 12.  Part 2: the counting identity behind (19).
# Part 3: matching of splits and marks (Section 10.3).  Part 4: control, the binary odometer.
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb
import random
ok = True
def check(c):
    global ok
    ok = ok and bool(c)
    return "ok" if c else "FAIL"

def letters(n):
    A, B = [0], [0]
    for m in range(1, n + 1):          # A flips the first bit, sections A, B; B flips it, sections A^2, B^2
        h = 1 << (m - 1)
        A, B = [h + x for x in A] + B, [h + A[x] for x in A] + [B[x] for x in B]
    return A, B

def group(n):
    gens = letters(n); e = tuple(range(1 << n)); seen = {e}; todo = [e]
    while todo:
        g = todo.pop()
        for a in gens:
            h = tuple(a[x] for x in g)
            if h not in seen: seen.add(h); todo.append(h)
    return sorted(seen)

def fixed(g): return [i for i, x in enumerate(g) if i == x]
def prefix(n, x, y): return n - (x ^ y).bit_length()
def section(g, l, v): return tuple(g[(v << l) | i] & ((1 << l) - 1) for i in range(1 << l))

rng = random.Random(5)
G = {n: group(n) for n in range(1, 7)}
size = {n: {g: len(fixed(g)) for g in G[n]} for n in G}
surv = {n: Fr(sum(f > 0 for f in size[n].values()), len(G[n])) for n in G}
print("orders of G_1, ..., G_6:", [len(G[n]) for n in G])

print("PART 1")
R = {l: {g: rng.randrange(1000) for g in G[l]} for l in G}
pairs = bad = 0
for n in range(2, 7):
    for m in range(1, n):
        l = n - m; total = 0; fam = Counter()
        for g in G[n]:
            for v in range(1 << m):
                if g[v << l] >> l == v:
                    h = section(g, l, v); total += R[l][h]; fam[size[l][h]] += 1
        N, M = len(G[n]), len(G[l]); law = Counter(size[l].values()); pairs += 1
        bad += Fr(total, N) != Fr(sum(R[l].values()), M)                                    # Lemma 11
        for a in range(1, (1 << l) + 1):                                                    # families of size <= a
            x = Fr(sum(c for f, c in fam.items() if 1 <= f <= a), N) / surv[n]
            bad += x != Fr(sum(c for f, c in law.items() if 1 <= f <= a), M) / surv[n]
print(f"Lemma 11 for a random R, and the exact means of families: {pairs} pairs of levels, exceptions {bad} {check(bad == 0)}")
print("n=6, exact mean number of splits under the survivor law, l=1..5 levels below the families:",
      [str(surv[l] / surv[6] - 1) for l in range(1, 6)])

print("PART 2")
cases = bad = 0
for n in (4, 5):
    lists = [F for F in map(fixed, G[n]) if 0 < len(F) <= 16]      # the identity holds for each g; larger lists are skipped
    for k in (2, 3):
        psi = {d: rng.randrange(100) for d in product(range(n), repeat=k - 1)}
        for comp in product(range(3), repeat=k + 1):
            m = sum(comp)
            if m > 2 or k + m > 4: continue
            pos = [sum(comp[:i + 1]) + i for i in range(k)]; cases += 1
            for F in lists:
                f = len(F); e = [prefix(n, F[i], F[i + 1]) for i in range(f - 1)]; left = right = 0
                for r in combinations(range(f), k):
                    zeta = [r[0]] + [r[i + 1] - r[i] - 1 for i in range(k - 1)] + [f - 1 - r[-1]]; c = 1
                    for a, b in zip(zeta, comp): c *= comb(a, b)
                    if c: left += c * psi[tuple(min(e[r[i]:r[i + 1]]) for i in range(k - 1))]
                for q in combinations(range(f), k + m):
                    d = [prefix(n, F[q[i]], F[q[i + 1]]) for i in range(k + m - 1)]
                    right += psi[tuple(min(d[pos[i]:pos[i + 1]]) for i in range(k - 1))]
                bad += left != right
print(f"counting identity behind (19), for every g with at most 16 fixed leaves: {cases} compositions, exceptions {bad} {check(bad == 0)}")

print("PART 3")
n = 6; tried = hit = bad = 0
for g in G[n]:
    F = fixed(g); f = len(F)
    if not f: continue
    e = [prefix(n, F[i], F[i + 1]) for i in range(f - 1)]
    for k in (4, 8):
        r = sorted(rng.sample(range(1, f + 1), k)); D = [min(e[r[i] - 1:r[i + 1] - 1]) for i in range(k - 1)]
        gap = max(r[i + 1] - r[i] for i in range(k - 1))
        for j in range(1, n + 1):
            fam = [x >> (n - j) for x in F]; tried += 1
            if len({fam[x - 1] for x in r}) < len(set(fam)): continue
            hit += 1
            a = [(i, e[i - 1]) for i in range(1, f) if e[i - 1] < j]; b = [(r[i], D[i]) for i in range(k - 1) if D[i] < j]
            bad += len(a) != len(b) or len(a) != len(set(fam)) - 1
            bad += any(x[1] != y[1] or not 0 <= x[0] - y[0] < gap for x, y in zip(a, b))
print(f"matching for all survivors in G_6, k=4,8: every family has a mark in {hit} of {tried} cases, exceptions {bad} {check(bad == 0)}")

print("PART 4")
for n in (10, 20, 40):                 # height of split i is (1 + v)/n >= 3/10, v the exponent of 2 in i
    box = sum(10 * (i & -i).bit_length() >= 3 * n for i in range(1, 5 * n + 1) if i < 1 << n)
    print(f"odometer, n={n}: splits of height >= 0.3: {2 ** (7 * n // 10 + 1) - 1} in all, {box} with abscissa <= 5")
check(box == 0)
print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
