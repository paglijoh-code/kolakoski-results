#!/usr/bin/env python3
"""Checks for NOTE.md. Python 3, standard library, exact integer arithmetic (decimals are only printed).
The table is read from NOTE.md itself. Upper case = letter b, lower case = letter 1, b = 8k. Parts 8 to 11: version 1.4."""
import os, re, sys
from fractions import Fraction as Fr
note = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'NOTE.md'), encoding='utf-8').read()

# 1. The table: entries  t : word : h : successors
word, h, N = {}, {}, {}
for t, w, c, n in re.findall(r'\b([A-Ja-n]) : ([A-Ja-n]+) : ([1b]) : ([A-Ja-n](?: [A-Ja-n])?)(?=  |$)', note, re.M):
    assert t not in word
    word[t], h[t], N[t] = w, c, n.split()
S = 'ABCDEFGHIJabcdefghijklmn'
assert set(word) == set(S)
let = lambda t: 'b' if t.isupper() else '1'
for t in S:
    assert len(word[t]) == (8 if t.isupper() else 1)
    assert {let(s) for s in word[t]} == {h[t]}
sig = lambda t, k: word[t]*k if t.isupper() else word[t]
print('table: 24 symbols, images of 8k or 1 symbols, one letter h(t) in each image')

# 2. Lemma 1: properties (i), (ii), (iii); then the pairs that occur in a long prefix of u
for t in S:
    w = word[t]*2 if t.isupper() else word[t]       # w w contains every 2-factor of w^k
    assert all(y in N[z] for y, z in zip(w, w[1:]))                       # (i)
    for s in N[t]:
        assert word[t][-1] in N[word[s][0]]                               # (ii)
        assert h[t] != h[s]                                               # (iii)
print('Lemma 1: (i), (ii), (iii) hold;', sum(map(len, N.values())), 'pairs')
def sub(w, k, rev):
    return ''.join(sig(t, k)[::-1] if rev else sig(t, k) for t in w)
for k in (1, 2):
    u = 'A'
    while len(u) < 300000: u = sub(sub(u, k, 0), k, 1)
    P = {(t, s) for t, s in zip(u, u[1:])}
    assert u[0] == 'A' and P <= {(t, s) for t in S for s in N[t]}
    print('k', k, 'pairs seen in the first', len(u), 'symbols of u:', len(P))

# 3. The matrix M is primitive
for k in (1, 2):
    M = [[sig(t, k).count(s) for s in S] for t in S]
    A = [[int(x > 0) for x in r] for r in M]; B, e = A, 1
    while not all(map(all, B)):
        B = [[int(any(B[i][j] and A[j][l] for j in range(24))) for l in range(24)] for i in range(24)]; e += 1
        assert e < 600
    print('k', k, 'first positive power of M:', e)

# 4. M r <= l r for all k, l = 4k + 1/2: polynomials in s, k = 1 + s, multiplied by 2 l^4 (all coefficients >= 0)
def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): r[i+j] += x*y
    return r
def add(p, q, c=1):
    n = max(len(p), len(q)); p = p+[0]*(n-len(p)); q = q+[0]*(n-len(q))
    return [x+c*y for x, y in zip(p, q)]
K, L2 = [1, 1], [9, 8]                               # k and 2l = 8k + 1
R = dict(A=[1], J=[1], B=[3], I=[3], C=[8, 8], G=[8, 8], D=[11, 8], H=[11, 8], E=[14, 8], F=[12, 8])
def num(t):                                          # r(t) = p * 2^d / (2l)^d ; returns p*2^d, d
    d = 0
    while t.islower(): t = word[t]; d += 1
    return [x*2**d for x in R[t]], d
def scaled(t):                                       # (2l)^4 r(t)
    p, d = num(t)
    for _ in range(4-d): p = mul(p, L2)
    return p
strict = ''
for t in 'ABCDEFGHIJ':
    s = [0]
    for c in word[t]: s = add(s, scaled(c))
    gap = add(mul(L2, scaled(t)), [2*x for x in mul(K, s)], -1)
    assert min(gap) >= 0
    if max(gap) > 0: assert gap[0] > 0; strict += t
print('M r <= l r for every k >= 1; strict in the rows', strict)

# 5. Enclosure of lambda and f = (lambda-1)/(b-1): min and max of (M q)(t)/q(t) for a positive integer vector q
def enclose(k, digits):
    M = [[sig(t, k).count(s) for s in S] for t in S]
    q = [1]*24
    for _ in range(400): q = [sum(x*y for x, y in zip(r, q)) for r in M]
    p = [sum(x*y for x, y in zip(r, q)) for r in M]
    lo, hi = min(Fr(x, y) for x, y in zip(p, q)), max(Fr(x, y) for x, y in zip(p, q))
    T = 10**digits
    def dec(z, up):
        n = z*T; n = -((-n.numerator)//n.denominator) if up else n.numerator//n.denominator
        return '%d.%0*d' % (n//T, digits, n % T)
    f = lambda z: (z-1)/(8*k-1)
    assert f(hi) < Fr(1, 2)
    return dec(lo, 0), dec(hi, 1), dec(f(lo), 0), dec(f(hi), 1)
for k in (1, 2, 3, 4):
    print('b %d: lambda in [%s, %s], f in [%s, %s]' % ((8*k,)+enclose(k, 15)))

# 6. Control: x and Dx from the definition alone (run lengths and first letters), then compared with the table
def direct(b, n):
    x, y = [b], [1]
    def runs(d, first):
        out, c = [], first
        for r in d:
            out += [c]*r; c = b+1-c
            if len(out) >= n: break
        return out
    while len(x) < n or len(y) < n:
        y2 = runs(x, 1); x2 = runs(y2, b)
        assert x2[:len(x)] == x[:len(x2)] and y2[:len(y)] == y[:len(y2)]
        x, y = x2, y2
    return x[:n], y[:n]
def rle(w):                                          # complete runs only
    out, c = [], 1
    for p, q in zip(w, w[1:]):
        if p == q: c += 1
        else: out.append(c); c = 1
    return out
for k, n in ((1, 1000000), (2, 300000), (3, 300000)):
    b = 8*k; x, y = direct(b, n)
    r, s = rle(x), rle(y)
    assert r == y[:len(r)] and s == x[:len(s)]
    u = 'A'
    while len(u) < n: u = sub(sub(u, k, 0), k, 1)
    v = sub(u[:n], k, 0)
    pi = lambda w: [b if t.isupper() else 1 for t in w]
    assert pi(u[:n]) == x and pi(v[:n]) == y
    print('b %d: D(x) = y, D(y) = x and x = pi(u), y = pi(v) on %d letters; share of b in x: %.5f, in y: %.5f'
          % (b, n, x.count(b)/n, y.count(b)/n))
    if k == 1: print('x =', ''.join(map(str, x[:60]))); print('y =', ''.join(map(str, y[:60])))

# 7. b = 8: all factors of x of length n, exactly, and their mirror images
def factors(n):
    im = {t: t for t in S}
    while min(map(len, im.values())) < n: im = {t: sub(sub(w, 1, 0), 1, 1) for t, w in im.items()}
    W = {t: ''.join('8' if c.isupper() else '1' for c in w) for t, w in im.items()}
    out = set()
    for t in S:
        for s in N[t]:
            w = W[t][-(n-1):]+W[s][:n-1]; out |= {w[i:i+n] for i in range(len(w)-n+1)}
        out |= {W[t][i:i+n] for i in range(len(W[t])-n+1)}
    return out
X = factors(30); bad = sorted(w for w in X if w[::-1] not in X)
print('b 8:', len(X), 'factors of length 30; mirror image not a factor:', *bad)
wd = '11'+'8'+'1'*8+'81'*4+'8'*8+'181'
assert wd in bad and wd in ''.join(map(str, direct(8, 200000)[0]))

# 8. Phases at height 4 from the table: h(t0) h(t1) h(t2) h(t3); t1, t3 = first symbol of sigma, t2 = first symbol of tau
def phase(t):
    p = ''
    for j in range(4): p += h[t]; t = word[t][-1] if j % 2 else word[t][0]
    return p
ph = {}
for t in S: ph.setdefault(phase(t), []).append(t)
print(len(ph), 'phases at height 4:', *(p+':'+','.join(ph[p]) for p in sorted(ph)))
assert ph['bbbb'] == ['H'] and '1111' not in ph

# 9. The words L_j, R_j; B_4 at the cuts I|H of x, for b = 8, 16, 24; b = 8: first places in x and D(x), built from run lengths alone
def grow(w, c, b):                                   # run lengths w, first letter c, one more letter at the end
    out = bytearray()
    for r in w: out += bytes([c])*r; c = b+1-c
    out.append(c)
    return bytes(out)
def LR(D, b):
    L, R = b'\x01', bytes([b])
    for _ in range(D-1): L, R = grow(L, 1, b), grow(R, b, b)
    return L, R
for k in (1, 2, 3):
    b = 8*k; L, R = LR(4, b)
    P, Q = (bytes(b if c.isupper() else 1 for c in sub(sub(sub(sub(t, k, 0), k, 1), k, 0), k, 1)) for t in 'IH')
    assert P.endswith(L[::-1]) and Q.startswith(R) and N['H'] == ['I', 'b'] and N['I'] == ['H']
    assert len(L) == b*b+3 and len(R) == (b**3+b*b)//2+b+2 and phase('H') == 'bbbb'
    print('b %d: B_4 has %d letters and stands in x at the cuts I|H' % (b, len(L)+len(R)))
L, R = LR(4, 8); B = L[::-1]+R; x, y = (bytes(w) for w in direct(8, 2500000))
print('b 8, first 2500000 letters: B_4 in x from letter %d, in D(x) %d; its mirror image in x %d, in D(x) from letter %d'
      % (x.find(B), y.find(B), x.find(B[::-1]), y.find(B[::-1])))

# 10. Control of force.c for small heights: the rows below a state are written down letter by letter, no crossing maps
def not_good(b, D, l):
    bad = 0
    for c in (1, b):
        for p in range(2**l):
            digit = [b if p >> (l-1-i) & 1 else 1 for i in range(l)]
            rows, start = [[c]], []                  # rows[i] is the row of height l-i; start[i][n] = place of its letter n one row down
            for d in digit:
                row, at, e = [], [], d
                for r in rows[-1]: at.append(len(row)); row += [e]*r; e = b+1-e
                row.append(e); rows.append(row); start.append(at)
            ok = False
            for n in range(len(rows[l-D])):
                for i in range(l-D, l):
                    n = start[i][n]
                    if rows[i+1][n] != b: break
                else: ok = True; break
            bad += not ok
    return bad
here = os.path.dirname(os.path.abspath(__file__))
force = open(os.path.join(here, '..', 'expected', 'force.expected')).read()      # check.sh compares this file with force.c
for b, l in ((2, 7), (4, 7), (6, 6), (8, 6)):
    c = [not_good(b, 3, j) for j in range(3, l+1)]
    assert c == [int(re.search(r'^b %d D 3 height %d: (\d+) ' % (b, j), force, re.M).group(1)) for j in range(3, l+1)]
    print('b %d D 3: states not good at the heights 3 to %d, letter by letter:' % (b, l), *c, '(as force.c)')

# 11. b = 6: the words of depth 13 and the sequence K with D(K) = K, K_0 = 1
L, R = LR(13, 6)
K = bytearray([1]+[6]*6); i, c = 2, 1
while len(K) <= len(R): K += bytes([c])*K[i]; c = 7-c; i += 1
assert K.startswith(L) and K.startswith(b'\x01'+R)
print('b 6: L_13, R_13, B_13 have %d, %d, %d letters; 1R_13 is the beginning of K, %d letters' % (len(L), len(R), len(L)+len(R), len(R)+1))
