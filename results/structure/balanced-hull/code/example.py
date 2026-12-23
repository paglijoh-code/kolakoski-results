# Tests for Example 5 and for Proposition 6(c) of NOTE.md. Exact integers, standard library. No proof uses them.
from itertools import product, groupby

def expand(w, c):
    out = []
    for r in w: out += [c]*r; c = 3-c
    return out

def rows(w, letters):                      # w and its successive expansions
    R = [w]
    for c in letters: R.append(expand(R[-1], c))
    return R

def runs(w): return [len(list(g)) for _, g in groupby(w)]
def diff(w): return sum(2*x-3 for x in w)  # number of 2s minus number of 1s

def blocks(n):
    u, v = [1], [2]
    for _ in range(n): u, v = u+v, v+u
    return u, v

def current(w, letters):                   # the current letters at each place of w, and after w
    st = list(letters); out = []
    for x in w:
        out.append((x, tuple(st)))
        r = [x]
        for j in range(len(st)):
            odd = len(r) % 2; r = expand(r, st[j])
            if odd: st[j] = 3-st[j]
    return out, tuple(st)

# Claims 1 and 2, all letters
for n in range(7):
    U, V = blocks(n)
    for c in product((1, 2), repeat=n):
        RU, RV = rows(U, c), rows(V, c)
        for j in range(n+1):
            assert len(RU[j]) == len(RV[j]) == 3**j*2**(n-j)
            assert (diff(RU[j]) == diff(RV[j]) == 0) if j < n else (diff(RU[j]) == -diff(RV[j]) != 0)
        a, ea = current(U, c); b, eb = current(V, c)
        assert ea == eb == c and len(set(a+b)) == len(a+b) == 2**(n+1)
print("Claims 1 and 2: n <= 6, all letters")

# The chain: a word of A_n is a word of B with 1 -> P_n, 2 -> Q_n
T = blocks(7)[0]
assert not any(T[i:i+5] in ([1,2,1,2,1], [2,1,2,1,2]) for i in range(len(T)))
for n in range(1, 5):
    U, V = blocks(n); radii = []
    for c in product((1, 2), repeat=n):
        P, Q = rows(U, c)[-1], rows(V, c)[-1]
        W = [x for t in T for x in (P if t == 1 else Q)]
        assert W == rows([x for t in T for x in (U if t == 1 else V)], c)[-1]
        D = W                              # (a); the two end runs are dropped
        for k in range(1, n+3):
            D = runs(D)[1:-1]
            assert max(D) == (3 if k == n+2 else 2)
        s = lo = hi = 0                    # (c)
        for x in W: s += 2*x-3; lo = min(lo, s); hi = max(hi, s)
        assert hi-lo <= 2*3**n
        have = {tuple(X[i:i+l]) for X in (P, Q) for l in {len(rows([2], g)[-1]) for g in product((1, 2), repeat=n)}
                for i in range(len(X)-l+1)}
        assert all(tuple(rows([2], g)[-1]) in have for g in product((1, 2), repeat=n))      # (e)
        if n <= 3:                         # (b): the selector at place i is c_{n+1} for even i, the other letter for odd i
            r = 0
            while True:
                seen = {}
                if all(seen.setdefault(tuple(W[i-r:i+r+1]), i % 2) == i % 2 for i in range(r, len(W)-r)): break
                r += 1
            assert r >= (3**n+1)//2
            radii.append(r)
    print(f"n = {n}: (a), (c), (e) for all letters" + (f"; radius seen {min(radii)} to {max(radii)}, bound {(3**n+1)//2}" if radii else ""))

# Proposition 6(c): least periods in the two periodic families
def least(w): return next(p for p in range(1, len(w)+1) if len(w) % p == 0 and w[p:]+w[:p] == w)
for J in range(4):
    N = next(n for n in range(99) if 2**(n+1) > 2*3**J); per = []
    for n in (J, N):
        U, V = blocks(n); ps = set()
        for c in product((1, 2), repeat=J):
            for R in rows(U+V, c):
                assert diff(R) == 0
                ps.add(least(R))
        per.append(sorted(ps))
    assert per[0][-1] <= 2*3**J < per[1][0] and per[1][-1]*2**J <= 4*9**J
    print(f"J = {J}: least periods {per[0]} and {per[1]}")
