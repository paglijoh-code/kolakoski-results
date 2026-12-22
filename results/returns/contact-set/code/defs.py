"""Finite checks of the conventions in NOTE.md, Section 1, from literal rows (standard library only).
(a) the recursion g_s(i x) = bar(i) g_i^s(x) agrees with literal crossing of a letter s and with the parity rule
    "g_s flips letter j exactly when L_j(s,x) is odd", for every word of length <= 12;
(b) row n of (s,v) is the concatenation of rows n-1 of its children (i, sigma v) and, if s = 2, (i, g_i sigma v);
(c) rho = C g reverses every row of (2,v), and rho maps [1121] onto [1211];
(d) the length identity L_n(2,112u) = L_{n-3}(2,u) + L_{n-2}(2,1gu);
(e) Phi(112u) = rho(1gu) maps the 40-letter prefix of v_f to its 38-letter prefix (Phi v_f = v_f on 38 letters).
usage: python3 -I defs.py U_F_DIGITS"""
import sys
import random
from itertools import product


def rows(s, v, n):
    """literal rows W_0..W_n of the expansion of s along the colour word v (len(v) >= n)"""
    R = [[s]]
    for j in range(n):
        c, new = v[j], []
        for x in R[-1]:
            new += [c] * x
            c = 3 - c
        R.append(new)
    return R


def g_rec(s, x):
    if not x:
        return ()
    i, rest = x[0], x[1:]
    for _ in range(s):
        rest = g_rec(i, rest)
    return (3 - i,) + rest


def g_lit(s, x):
    """literal crossing: the colour word seen by the next letter after a letter s with colour word x"""
    d, block = list(x), [s]
    for k in range(len(d)):
        nxt = []
        for y in block:
            nxt += [d[k]] * y
            d[k] = 3 - d[k]
        block = nxt
    return tuple(d)


def g_par(s, x):
    R = rows(s, x, len(x))
    return tuple(3 - x[j] if len(R[j]) % 2 else x[j] for j in range(len(x)))


def children(s, v):
    i, rest = v[0], v[1:]
    return [(i, rest)] + ([(i, g_rec(i, rest))] if s == 2 else [])


def C(x):
    return tuple(3 - a for a in x)


def rho(x):
    return C(g_par(2, x))


def main():
    uf = tuple(int(c) for c in sys.argv[1])
    # (a)
    cnt = 0
    for k in range(1, 13):
        for x in product((1, 2), repeat=k):
            for s in (1, 2):
                a = g_rec(s, x)
                assert a == g_lit(s, x) == g_par(s, x), (s, x)
                cnt += 1
    print('(a) g_s: recursion = literal crossing = parity rule on', cnt, 'words: ok')
    # (b)
    cnt = 0
    for v in product((1, 2), repeat=10):
        for s in (1, 2):
            R = rows(s, v, 9)
            for n in range(1, 10):
                cat = []
                for (i, w) in children(s, v):
                    cat += rows(i, w, n - 1)[n - 1]
                assert cat == R[n], (s, v, n)
                cnt += 1
    print('(b) children reproduce literal rows:', cnt, 'cases: ok')
    # (c)
    for v in product((1, 2), repeat=12):
        A, B = rows(2, v, 12), rows(2, rho(v), 12)
        assert all(B[n] == A[n][::-1] for n in range(13)), v
        assert rho(rho(v)) == v
    assert rho((1, 1, 2, 1)) == (1, 2, 1, 1) and rho((1, 2, 1, 1)) == (1, 1, 2, 1)
    print('(c) rho reverses rows 0..12 for all 4096 words of length 12; rho swaps [1121] and [1211]: ok')
    # (d)
    random.seed(1)
    for _ in range(200):
        u = tuple(random.choice((1, 2)) for _ in range(16))
        v = (1, 1, 2) + u
        y = (1,) + g_rec(2, u)
        for n in range(3, 16):
            assert len(rows(2, v, n)[n]) == len(rows(2, u, n - 3)[n - 3]) + len(rows(2, y, n - 2)[n - 2])
    print('(d) L_n(2,112u) = L_{n-3}(2,u) + L_{n-2}(2,1gu) on 200 random u, 3 <= n <= 15: ok')
    # (e)
    vf = (1, 1, 2) + uf[:37]
    u = vf[3:]
    phi = rho((1,) + g_par(2, u))
    assert phi[:38] == vf[:38]
    print('(e) Phi(v_f) = v_f on its first 38 letters; v_f begins', ''.join(map(str, vf[:30])))


main()
