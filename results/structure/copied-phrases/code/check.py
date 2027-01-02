#!/usr/bin/env python3
"""Tables of Sections 5 and 6, and tests of a few statements on the first letters of K."""
from itertools import product

def expand(w, q):
    out = []
    for c in w:
        out += [q] * c
        q = 3 - q
    return out

def allowed(w):
    t = ''.join(map(str, w))
    return not any(f in t for f in ('111', '222', '12121', '21212'))

def s(w): return ''.join(map(str, w))

# --- Section 5: the table, and the claims of Lemma 5.1 made from it
print("Section 5: words with exactly two 2s, trimmed expansions for first colour 1 and 2")
trim = {}
for n in (3, 4, 5, 6, 7):
    for w in product((1, 2), repeat=n):
        if allowed(w) and w.count(2) == 2:
            trim[w] = [tuple(expand(w, q)[1:-1]) for q in (1, 2)]
            if n <= 5: print(s(w), *(s(v) for v in trim[w]))
two = lambda v: v.count(2) == 2
assert len([w for w in trim if len(w) <= 5]) == 15
# lengths 6, 7: never two 2s again
assert all(not two(v) for w in trim if len(w) >= 6 for v in trim[w])
# lengths 3, 5: at most one colour keeps two 2s
assert all(sum(map(two, trim[w])) <= 1 for w in trim if len(w) in (3, 5))
# length 4: words that can be continued for three more steps, and their steps
live = {w for w in trim if len(w) == 4}
for _ in range(3):
    live = {w for w in live if any(v in live for v in trim[w])}
steps = sorted((s(w), q + 1, s(trim[w][q])) for w in live for q in (0, 1) if trim[w][q] in live)
print("length 4, steps that remain:", steps)
assert steps == [('1122', 2, '1221'), ('1221', 1, '2211'), ('1221', 2, '1122'), ('2211', 1, '1221')]
# 11211 is the only word of length 5 with fewer than two 2s, and it is not a trimmed expansion
assert [s(w) for w in product((1, 2), repeat=5) if allowed(w) and w.count(2) < 2] == ['11211']
assert all(tuple(expand(w, q)[1:-1]) != (1, 1, 2, 1, 1)
           for n in range(1, 8) for w in product((1, 2), repeat=n) if allowed(w) for q in (1, 2))
print("Section 6: offsets s = 1, 2, 3 go to")
for w in ((1, 2, 2, 1), (2, 2, 1, 1), (1, 1, 2, 2)):
    print(s(w), [sum(w[:k]) - 2 for k in (1, 2, 3)])

# --- K and its columns
LEN = 400000
K = [1, 2, 2]
i = 2
while len(K) < LEN:
    K += [3 - K[-1]] * K[i]
    i += 1
K = K[:LEN]
P = [0]
for c in K: P.append(P[-1] + c)
DIG = 9
def column(x, n):
    c = []
    for _ in range(n):
        c.append(x & 1)
        x = P[x]
    return tuple(c)
def g(a, c):
    if not c: return c
    t = c[1:]
    for _ in range(a): t = g(1 + c[0], t)
    return (1 - c[0],) + t
def ginv(a, c):
    if not c: return c
    i = 1 - c[0]
    t = c[1:]
    for _ in range(a): t = ginv(1 + i, t)
    return (i,) + t
for x in range(1, 3000):
    c = column(x, DIG)
    assert column(x + 1, DIG) == g(K[x], c) and ginv(K[x], g(K[x], c)) == c
    assert column(P[x] + 1, DIG - 1) == g(1 + c[0], c[1:])
    assert column(P[x] - 1, DIG - 1) == ginv(2 - c[0], c[1:])
print("rules (2.2) and (2.3): cuts below 3000, 9 digits, agree")

# --- Lemma 4.1, one level at a time, on copies found in K: loss at most 3 letters per end and level
W = 40
seen, tested = {}, 0
text = s(K)
par = [0] * (LEN + 1)          # largest y with P(y) <= x
y = 0
for x in range(LEN + 1):
    while y + 1 <= LEN and P[y + 1] <= x: y += 1
    par[x] = y
for x in range(0, 60000):
    f = text[x:x + W]
    if f not in seen:
        seen[f] = x
        continue
    y = seen[f]
    a, b, u = x, x + W, y           # target [a,b], source start u
    A, B2 = a, b                    # the full parent interval
    for depth in range(1, 6):
        A = par[A - 1] + 1 if A else 0   # first cut whose image is >= A
        B2 = par[B2]
        if B2 - A < 7: break
        # inner complete runs of the match
        pa, pb = par[a] + 1, par[b]
        if P[pb] == b: pb -= 1
        pu = par[u] + 1
        assert K[pa:pb] == K[pu:pu + pb - pa] and pu < pa
        assert all(column(pa + t, depth) == column(pu + t, depth) for t in (0, (pb - pa) // 2, pb - pa))
        assert pa - A <= 3 and B2 - pb <= 3
        a, b, u = pa, pb, pu
        tested += 1
print("Lemma 4.1: readings tested on copies of length 40:", tested)

# --- least number of phrases of G_h (the greedy parse is optimal), and (1.1)
N = [2]
while P[N[-1]] < LEN // 2 and len(N) < 26: N.append(P[N[-1]])
def phrases(lo, hi):
    """longest allowed phrases from the left; str.find gives the earliest occurrence"""
    x, z = lo, 0
    while x < hi:
        l = 1
        step = 1
        ok = lambda m: x + m <= hi and text.find(text[x:x + m], 0, x + m - 1) != -1
        if ok(1):
            while ok(l + step): l += step; step *= 2
            while step:
                if ok(l + step): l += step
                step //= 2
        x += l
        z += 1
    return z
H = len(N) - 2
z = [phrases(N[h], N[h + 1]) for h in range(H + 1)]
print("z_h for h = 0 ..", H, ":", z)
worst = 0
for n in range(1, 11):
    old = set()
    for x in range(2): old.add((K[x],) + column(x, n))
    for d in range(0, H - n + 1):
        new = 0
        for x in range(N[d], N[d + 1]):
            t = (K[x],) + column(x, n)
            if t not in old: old.add(t); new += 1
        assert new <= 7 * z[d + n] - 1
        worst = max(worst, new / (7 * z[d + n] - 1))
print("(1.1): d + j <=", H, ", j <= 10, no violation; largest quotient %.3f" % worst)
