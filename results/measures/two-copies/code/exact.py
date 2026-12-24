"""Exact finite checks for the note. Python 3, standard library, one core."""
from fractions import Fraction as F
from itertools import product, combinations
from functools import lru_cache
from math import lcm


def runs(w):
    out = []
    for i, a in enumerate(w):
        if i and w[i - 1] == a:
            out[-1] += 1
        else:
            out.append(1)
    return out


def derive(w):
    """run lengths of w; the first and the last one are deleted if they are 1"""
    r = runs(w)
    if r and r[0] == 1:
        r = r[1:]
    if r and r[-1] == 1:
        r = r[:-1]
    return tuple(r)


@lru_cache(None)
def mass(w):
    """mass of a word under Dekking's law; 0 if the word is not smooth"""
    if not w:
        return F(1)
    if len(w) == 1:
        return F(1, 2)
    if max(runs(w)) > 2:
        return F(0)
    return mass(derive(w)) / 3


def smooth(n):
    level = [()]
    for _ in range(n):
        level = [w + (a,) for w in level for a in (1, 2) if mass(w + (a,)) > 0]
    return level


def labels(x):
    z = [(0, 0)]
    for a in x:
        z.append((z[-1][0] ^ 1, z[-1][1] ^ (a & 1)))
    return z


def gap(p, q):
    return (p[0] ^ q[0], p[1] ^ q[1])


# 1. lists of labels -----------------------------------------------------------
bad = n1 = n2 = n3 = 0
for L in range(1, 7):
    for z in product(range(4), repeat=L):
        p = [F(z.count(v), L) for v in range(4)]
        e3 = 6 * sum(p[i] * p[j] * p[k] for i, j, k in combinations(range(4), 3))
        minority = []
        for l in (1, 2, 3):
            s = sum(p[v] for v in range(4) if bin(v & l).count("1") & 1)
            minority.append(min(s, 1 - s))
        bad += e3 > 3 * min(minority)
        n1 += 1
        if L <= 4:
            s = sum(len({z[i], z[(i + k) % L], z[(i + l) % L]}) == 3
                    for i in range(L) for k in range(L) for l in range(L))
            bad += F(s, L ** 3) != e3
            n2 += 1

        def mean(f, ks):
            ks = list(ks)
            return sum(F(sum(f(i, k) for i in range(L)), L) for k in ks) / len(ks)

        T = lcm(L, 2)
        a = {j: mean(lambda i, k: z[i] == z[(i + j * k) % L], range(1, 2 * T + 1)) for j in (1, 2, 4)}
        odd = range(1, 2 * T, 2)
        t = mean(lambda i, k: z[i] == z[(i + k) % L] == z[(i + 2 * k) % L], odd)
        b = mean(lambda i, k: len({z[i], z[(i + k) % L], z[(i + 2 * k) % L]}) == 3, odd)
        bad += b != 1 - 4 * a[1] + a[4] + 2 * t or a[4] < a[1]
        n3 += 1
print(f"1. lists of labels: bound by three times the minority {n1}, random places {n2}, odd ranks {n3}; failures {bad}")

# 2. occurrences and the row of run lengths ------------------------------------
bad = blocks = pairs = 0
uppers = smooth(14)
for V0 in uppers:
    for r in (1, 2, 3, 4):
        v = V0[:r]
        for c in (1, 2):
            low, cuts, col = [], [0], c
            for a in V0:
                low += [col] * a
                cuts.append(len(low))
                col = 3 - col
            pad = [3 - c] + low + [col]       # one letter on each side, opposite to its neighbour
            z = labels(pad)
            for al in (0, 1):
                for be in (0, 1):
                    if (al == 0 and v[0] != 2) or (be == 0 and v[-1] != 2):
                        continue
                    n = sum(v) + al + be
                    s0 = 1 - al
                    w = pad[s0:s0 + n]
                    bad += derive(tuple(w)) != v
                    # occurrences of w that end inside the known part
                    occ = [s for s in range(s0, len(pad) - n + 1) if pad[s:s + n] == w]
                    up = [j for j in range(0, len(V0) - r + 1, 2) if V0[j:j + r] == v]
                    bad += [s + al - 1 for s in occ] != [cuts[j] for j in up]
                    d = []
                    for (j, j2), (s, s2) in zip(zip(up, up[1:]), zip(occ, occ[1:])):
                        W = V0[j:j2]
                        A = sum(x == 1 for x in W[0::2]) & 1
                        B = sum(x == 1 for x in W[1::2]) & 1
                        g = gap(z[s], z[s2])
                        bad += g != ((A ^ B, A) if c == 1 else (A ^ B, B))
                        d.append(((A, B), g))
                        blocks += 1
                    for (P, g), (Q, h) in zip(d, d[1:]):
                        det = (P[0] * Q[1] + P[1] * Q[0]) & 1
                        ok = g != (0, 0) and h != (0, 0) and g != h
                        bad += ok != (det == 1)
                        pairs += 1
print(f"2. row of run lengths: {len(uppers)} upper words of length 14, {blocks} blocks, {pairs} pairs; failures {bad}")
bad = sum(derive(w) == () and w not in ((1,), (2,), (1, 2), (2, 1)) for n in range(1, 13) for w in smooth(n))
print(f"   words up to length 12 with empty derivative other than 1, 2, 12, 21: {bad}")

# 3. three consecutive copies, exact masses ------------------------------------
M = 20
words = smooth(M)
print(f"3. three consecutive copies, from the {len(words)} words of length {M} (total mass {sum(map(mass, words))})")
for n in (1, 2, 3):
    good = miss = F(0)
    gaps = {}
    for x in words:
        z = labels(x)
        occ = [s for s in range(M - n + 1) if x[s:s + n] == x[:n]][:3]
        if len(occ) > 1:
            g = gap(z[0], z[occ[1]])
            gaps[g] = gaps.get(g, 0) + mass(x)
        if len(occ) < 3:
            miss += mass(x)
        elif len({z[s] for s in occ}) == 3:
            good += mass(x)
    print(f"   n={n}: success {good}, not decided {miss}; first gap (1,0) {gaps[(1, 0)]}, (1,1) {gaps[(1, 1)]}, no later copy {1 - sum(gaps.values())}")

# 4. stopping at the j-th fork -------------------------------------------------
print("4. stopping at the j-th fork")


def to_fork(w):
    while True:
        nxt = [w + (a,) for a in (1, 2) if mass(w + (a,)) > 0]
        if len(nxt) == 2:
            return w
        w = nxt[0]


code = [to_fork((1,)), to_fork((2,))]
u = F(1)
for j in range(1, 9):
    unfair = lim = F(0)
    for w in code:
        p = mass(w + (1,)) / mass(w)
        assert p in (F(1, 2), F(1, 3), F(2, 3))
        unfair += mass(w) * (p != F(1, 2))
        lim += mass(w) * F(3, 8) * 2 * p * (1 - p)
    formula = F(3, 5) + F(2, 5) * F(-2, 3) ** (j - 1)
    assert sum(map(mass, code)) == 1 and unfair == u == formula and lim == F(3, 8) * (F(1, 2) - u / 18)
    print(f"   j={j}: words {len(code)}, share of forks 1/3, 2/3: {unfair}, limit {lim} = {float(lim):.5f}")
    u = 1 - F(2, 3) * u
    code = [to_fork(w + (a,)) for w in code for a in (1, 2)]

# 5. the two controls ----------------------------------------------------------
x = [1, 2, 2] * 60
z = labels(x)
res = []
for n in (1, 2, 3, 5, 8):
    good = tot = 0
    gs = set()
    for s in range(3):
        occ = [q for q in range(s, len(x) - n + 1) if x[q:q + n] == x[s:s + n]]
        gs.add(gap(z[s], z[occ[1]]))
        for k in range(1, 13):
            for l in range(k + 1, 13):
                tot += 1
                good += len({z[s], z[occ[k]], z[occ[l]]}) == 3
    res.append(f"n={n}: {F(good, tot)} {sorted(gs)}")
print("5. (122) repeated, share of successes over ranks k < l <= 12, and first gaps:")
for r in res:
    print("   " + r)
row = [3]
for a in (1, 3, 1, 1, 3, 1, 3, 3):
    c, out = a, []
    for m in row:
        out += [c] * m
        c = 4 - c
    row = out
z = labels(row)
bad = sum(p[0] != p[1] for p in z)
res = []
for n in (1, 2, 3, 4, 5, 8):
    last, gs = {}, set()
    for s in range(len(row) - n + 1):
        w = tuple(row[s:s + n])
        if w in last:
            gs.add(gap(z[last[w]], z[s]))
        last[w] = s
    res.append(f"n={n} {sorted(gs)}")
print(f"   letters 1 and 3, one row of {len(row)}: places with index and sum of different parity {bad}; gaps " + ", ".join(res))

# 6. copies with equal labels, and two rows down ---------------------------------
def expand(w, c):
    out, cuts = [], [0]
    for a in w:
        out += [c] * a
        cuts.append(len(out))
        c = 3 - c
    return out, cuts


def half(U):
    """half the length, half the letter sum, half the alternating sum, modulo 2"""
    alt = sum(U[0::2]) - sum(U[1::2])
    assert len(U) % 2 == 0 and sum(U) % 2 == 0 and alt % 2 == 0
    return len(U) // 2 % 2, sum(U) // 2 % 2, alt // 2 % 2


bad = triples = 0
uppers = smooth(26)
for V0 in uppers:
    z = labels(V0)
    for r in (1, 2, 3):
        v = V0[:r]
        up = [j for j in range(len(V0) - r + 1) if V0[j:j + r] == v and z[j] == (0, 0)][:5]
        for c in (1, 2):
            low, cuts = expand(V0, c)
            low = [3 - c] + low
            for d in (1, 2):
                low2, cuts2 = expand(low, d)
                z2 = labels([3 - d] + low2)
                at = [cuts2[cuts[j]] for j in up]          # start of the copy two rows down
                for i in range(1, len(up)):
                    U = V0[up[0]:up[i]]
                    L, Q, E = half(U)
                    A = sum(a == 1 for a in U[0::2]) & 1
                    I = [expand(U, e)[0] for e in (1, 2)]
                    Ce = [sum(a == 1 for a in x[0::2]) & 1 for x in I]
                    bad += E != Q ^ A or Ce[0] ^ Ce[1] != Q
                    for m in range(i + 1, len(up)):
                        W = V0[up[i]:up[m]]
                        A2 = sum(a == 1 for a in W[0::2]) & 1
                        C2 = sum(a == 1 for a in expand(W, c)[0][0::2]) & 1
                        ok = len({z2[at[0]], z2[at[i]], z2[at[m]]}) == 3
                        bad += ok != ((A * C2 + A2 * Ce[c - 1]) % 2 == 1)
                        triples += 1
print(f"6. copies with equal labels: {len(uppers)} upper words of length 26, {triples} triples two rows down; failures {bad}")

# 7. Section 4, Lemma D: steering the free letters to an odd length ----------------
def v2(m):
    return (m & -m).bit_length() - 1


def first_odd(V, cs):
    """first j with an odd length l_j along the letters cs, or None"""
    w = list(V)
    if len(w) % 2:
        return 0
    for j, c in enumerate(cs, 1):
        if sum(w) % 2:
            return j
        w, _ = expand(w, c)
    return None


bad = nw = halv = 0
for m in range(1, 13):
    for V in smooth(m):
        k = v2(sum(V))
        if k > 3:
            continue
        s = F(0)
        for cs in product((1, 2), repeat=2 * k + 1):
            j = first_odd(V, cs)
            if j is not None:
                bad += j > 2 * k + 1
                s += F(2 ** (j // 2), 2 ** (2 * k + 1))
            # halving: changing the letter at an odd level i with even lengths so far
            w = list(V)
            for i, c in enumerate(cs, 1):
                if len(w) % 2 or sum(w) % 2:
                    break
                if i % 2 == 1 and i + 1 <= len(cs):
                    l2 = [sum(expand(expand(w, a)[0], cs[i])[0]) for a in (1, 2)]
                    bad += sum(l2) * 2 != 9 * sum(w)
                    halv += 1
                w, _ = expand(w, c)
        bad += s < 1
        nw += 1
print(f"7. Lemma D on {nw} smooth words of length <= 12 with v2(letter sum) <= 3, all letter strings; halving identity {halv} times; failures {bad}")
