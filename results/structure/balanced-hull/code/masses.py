# Tests for NOTE.md, exact fractions, standard library, a few seconds. No proof uses them.
# Cyclic words stand in for the sets A_j: one orbit, one invariant law, mean letter not 3/2 in general.
# A cyclic word of even length has two lifts, exchanged by 1 <-> 2: we keep one (locked step).
# A cyclic word of odd length has one lift, of double length: both letters are allowed (free step).
from fractions import Fraction as F
from itertools import product
from random import Random
rng = Random(1)

def lift(y, c):
    free = len(y) % 2 == 1
    z, start = [], []
    for x in (y+y if free else y):
        start.append(len(z)); z += [c]*x; c = 3-c
    return z, free, start

def T(phi, y, free, start):               # the operator T_j of Section 2
    L = len(y)
    return [sum(phi[start[t]+i] for t in ((k, k+L) if free else (k,)) for i in range(y[k])) for k in range(L)]

def histories(rows, frees, starts, k, n): # N_n(y, c) for all histories read from the first child
    out = []
    for choice in product((0, 1), repeat=n):
        if any(e and not f for e, f in zip(choice, frees)): continue
        lo, length = k, 1                 # the descendants fill a block of a cyclic row
        for j in range(n):
            L = len(rows[j]); y = rows[j]
            new = starts[j][lo % L + (L if choice[j] else 0)]
            length = sum(y[(lo+i) % L] for i in range(length)); lo = new
        out.append(length)
    return out

cases = mixed = 0
for _ in range(1500):
    rows = [[rng.choice((1, 2)) for _ in range(rng.randint(1, 7))]]; frees = []; starts = []
    while len(rows) < 6:
        z, f, s = lift(rows[-1], rng.choice((1, 2)))
        if len(z) > 300: break
        rows.append(z); frees.append(f); starts.append(s)
    mean = [F(sum(r), len(r)) for r in rows]
    for n in range(1, len(rows)):
        phi = [1]*len(rows[n])
        for j in reversed(range(n)): phi = T(phi, rows[j], frees[j], starts[j])
        want = F(2)**sum(frees[:n])
        for j in range(n): want *= mean[j]
        assert F(sum(phi), len(phi)) == want                                                     # (2.2)
        assert all(phi[k] == sum(histories(rows, frees, starts, k, n)) for k in range(len(phi))) # (3.1)
        S = set(range(len(rows[0])))
        for j in range(n):
            L = len(rows[j]); S = {starts[j][t] for k in S for t in ((k, k+L) if frees[j] else (k,))}
        w = F(1)
        for j in range(n): w /= mean[j]
        assert F(len(S), len(rows[n])) == w                                                      # n-starts
        cases += 1; mixed += 0 < sum(frees[:n]) < n
print("1. (2.2), (3.1) and n-starts: exact in %d cases, %d with free and locked steps" % (cases, mixed))

for n in range(1, 41):
    for l in range(1, n+1):
        u = pow(3**n, -1, 2**l); assert (F(1, 2**l)-u*F(3**n, 2**l)).denominator == 1
    u = pow(2**n, -1, 3**n); assert (F(1, 3**n)-u*F(2**n, 3**n)).denominator == 1
print("2. 1/2^l from 3^n/2^l and 1, and 1/3^n from 2^n/3^n and 1: n <= 40")

w = [0]                                   # period-doubling sequence: letter 1 has frequency 1/3
while len(w) < 1 << 17: w = [x for a in w for x in ((0, 1) if a == 0 else (0, 0))]
f = [3*a*a - (1-a) for a in w]            # integer values 3, -1; mean 1 - 2/3 = 1/3
key = w[:32]; U = [i for i in range(len(w)-32) if w[i:i+32] == key]
cnt = [0, 0, 0]; types = set(); d = 3
for a, b in zip(U, U[1:]):
    s = sum(f[a:b]); assert 0 <= (d-1)*s <= b-a; types.add((b-a, s))
    for m in range(d-1): cnt[m] += s
    cnt[d-1] += b-a-(d-1)*s
N = U[-1]-U[0]
print("3. d = 3, towers (height, sum): %s; masses of the pieces: %s" % (sorted(types), " ".join("%.5f" % (c/N) for c in cnt)))

for _ in range(3000):                     # two sequences with one common block: the letter at the centre fixes the block
    u = [rng.choice((1, 2)) for _ in range(31)]; c = rng.choice((1, 2))
    y = [rng.choice((1, 2)) for _ in range(9)]+u+[1, 2]; z = [rng.choice((1, 2)) for _ in range(4)]+u+[2, 2]
    def block(v, o):                      # letters of the children of u if the child of place o+15 is c
        r, e = [], c if (o+15) % 2 == 0 else 3-c
        for k, x in enumerate(v):
            if o <= k < o+31: r += [e]*x
            e = 3-e
        return r
    assert block(y, 9) == block(z, 4)
print("4. one letter at the centre fixes the expansion of the common block: True")
