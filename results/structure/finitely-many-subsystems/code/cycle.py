# Finite checks for Section 5 of NOTE.md. Standard library only. No proof uses them.
# All checks are exact except the printed quotients in 5 and 6, which are in double precision.
# Test words are chosen by a seeded generator; every statement tested is about all words (worst case).
# No mixed cycle is known, so none can be tested. Check 5 is a tree with an invented colour rule.
import math, random
random.seed(7)

def J(e, w):                         # padded expansion, right pad e
    out = [e]; col = 3-e
    for x in reversed(w):
        out += [col]*x; col = 3-col
    out.append(col)
    return tuple(reversed(out))
def undo(v):                         # from J_e(w) back to (w, e)
    out = []; i = 1
    while i < len(v)-1:
        j = i
        while j < len(v)-1 and v[j] == v[i]: j += 1
        out.append(j-i); i = j
    return (() if len(v) == 2 else tuple(out)), v[-1]

K = [1, 2, 2]; i = 2
while len(K) < 400000:
    K += [3-K[-1]]*K[i]; i += 1
P = [0]
for x in K: P.append(P[-1]+x)
def word(lo, hi, m):
    s = random.randrange(lo, hi); w = tuple(K[s:s+random.randrange(m)])
    return w if random.random() < .5 else tuple(3-x for x in w)

# 1. (F2) for a block with any word: the image is J_e(u), and e is a bijective function of the pad
n = 0
for _ in range(4000):
    w = word(2, 3000, 40); a = random.randint(0, len(w)); b = random.randint(a, len(w)); pads = set()
    for c in (1, 2):
        v = J(c, w); assert undo(v) == (w, c)
        blk = v[sum(w[:a]):sum(w[:b])+2]; e = blk[-1]
        assert blk == J(e, w[a:b]); pads.add(e); n += 1
    assert pads == {1, 2}
print("1  image of a block with any word u is J_e(u), e bijective in the pad:", n, "cases")

# 2. Section 5.3, step 4: pasts that end in 1w and 2w have lifts that end in 1J_e(w) and 2J_e(w)
n = 0
for _ in range(3000):
    w = word(50, 3000, 40)
    if not w: continue
    for e in (1, 2):
        before = set()
        for x in (1, 2):
            u = J(e, (1, 2, 1, 1, 2)[:random.randint(1, 5)]+(x,)+w); t = J(e, w)
            assert u[-len(t):] == t; before.add(u[-len(t)-1])
        assert before == {1, 2}; n += 1
print("2  the lift of a split has both letters before it:", n, "cases")

# 3. Section 5.3, step 2: different histories of one word give different words, all lengths together
for w in ((), (1,), (2, 1), tuple(K[5:16])):
    seen = set(); lev = [w]; tot = 0
    for h in range(13):
        seen.update(lev); tot += len(lev); lev = [J(e, v) for v in lev for e in (1, 2)]
    assert len(seen) == tot
print("3  histories of length <= 12, four starting words: all", tot, "final words different for each")

# 4. Section 5.4: K carries J_e(w) on (P(s)-1, P(s')+1], P(s)-1 >= s; and Lemma 5.1
for _ in range(4000):
    s = random.randrange(2, 90000); t = s+random.randrange(60)
    v = tuple(K[P[s]-1:P[t]+1]); assert v == J(v[-1], tuple(K[s:t])) and P[s]-1 >= s
G = 3000; out = []
for k in range(1, 9):
    rec = {}; cols = set()
    for g in range(G+1):
        x = g; col = []
        for _ in range(k): col.append(x % 2); x = P[x]
        col = tuple(col); cols.add(col)
        a = b = g; r = []; ok = g >= 1
        for _ in range(k):
            if ok and a < 1: ok = False
            if ok: a, b = P[a]-1, P[b]+1; r.append(K[b-1])
        if ok: assert rec.setdefault(tuple(r), col) == col     # the record gives the column
    assert len(set(rec.values())) == len(rec)                  # and conversely
    assert len(rec) <= len(cols) <= len(rec)+2
    out.append("%d/%d" % (len(rec), len(cols)))
print("4  records/columns of depth 1..8 at the cuts 0..%d of K:" % G, " ".join(out))

# 5. Counting on a tree with the pattern free, locked, locked. The locked colour is an invented rule.
#    This is not a subsystem. All histories of one word with size below n, by depth mod 3.
D = math.log(2)/math.log(1.5)
def step(lev, free):
    for v in lev:
        if free: yield J(1, v); yield J(2, v)
        else:
            u = J(1, v); c = 1+sum((i+1)*x for i, x in enumerate(v[:6])) % 2
            yield u if u[1] == c else tuple(3-x for x in u)
lev = [tuple(K[20:32])]; size = []; h = 0
while lev:
    lev = [v for v in step(lev, h % 3 == 0) if len(v) < 60000]; h += 1
    size += [(len(v), h % 3) for v in lev]
for n in (300, 3000, 30000):
    c = [sum(1 for l, r in size if l < n and r == q) for q in range(3)]
    print("5  invented tree, n = %5d: histories by depth mod 3 %s, total/n^(D/3) = %.2f" % (n, c, sum(c)/n**(D/3)))

# (G) is the growth bound for blocks in Section 4.6 of [CE], with 1.499975 and 1.500025.
# 6. Constants
A = lambda x: math.log(2)/math.log(x)
assert A(5/3) > 1 and A(4/3)/2 < 1.205 < D
assert 1.70944 < A(1.500025) and A(1.499975) < 1.70959 and 1.70959/2 < 0.8548
assert 1/(12000*1.70944) < 1/20513
print("6  d_K/max(f/p) between %.4f and %.4f; with (G) between %.6f and %.6f" % (A(5/3), A(4/3), A(1.500025), A(1.499975)))
