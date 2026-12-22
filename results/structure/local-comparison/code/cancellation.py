# Section 9 of NOTE.md: literal words, the splitting used in Step 2 of Theorem 9, and Proposition 11. Standard library only. A few seconds. No proof uses this program.
from fractions import Fraction as F
import itertools

def expand(w, i, s):                           # runs of lengths w[0], w[1], ... in alternating letters i, s-i, ...
    out = []
    for c in w: out += [i]*c; i = s-i
    return out
def rows(c, y, s=3):                           # all rows from the letter c with first letters y
    R = [[c]]
    for i in y: R.append(expand(R[-1], i, s))
    return R
def alt(w): return F(sum((-1)**k*l for k, l in enumerate(w)), sum(w))
def excess(w): return 2*w.count(2)-len(w)

e = []
for m in range(9):
    r = {w: alt(rows(2, w)[-1]) for w in itertools.product((1, 2), repeat=m)}
    for w in r:
        for j in (1, 2):                       # the bias of the next row
            v = rows(2, w+(j,))[-1]; assert F(excess(v), len(v)) == (r[w] if j == 2 else -r[w])
    e.append(max(abs(r[w]+r[tuple(3-t for t in w)]) for w in r))
print('e_m from literal words, m = 0,...,8:', *['%.5f' % x for x in e])

# Every factor u of every row at most 7 expansions below one letter: split u as in Step 2.
most = [0, 0]; count = 0
for c in (1, 2):
    for h in range(1, 8):
        for y in itertools.product((1, 2), repeat=h):
            R = rows(c, y); span = [None]*(h+1); span[0] = [(k, k+1) for k in range(len(R[h]))]
            for i in range(1, h+1):            # span[i]: the places in the last row below the letters i levels above
                P = [0]
                for l in R[h-i]: P.append(P[-1]+l)
                span[i] = [(span[i-1][P[k]][0], span[i-1][P[k+1]-1][1]) for k in range(len(R[h-i]))]
            n = len(R[h])
            for s in range(n):
                for t in range(s+1, n+1):
                    if 2 not in R[h][s:t] or (s, t) == (0, n): continue
                    whole = [[k for k, (p, q) in enumerate(span[i]) if s <= p and q <= t] for i in range(h+1)]
                    j = max(i for i in range(h+1) if any(R[h-i][k] == 2 for k in whole[i])); assert j < h
                    assert sum(p < t and q > s for p, q in span[j+1]) <= 4
                    done = []; total = 0
                    for i in range(j+1, -1, -1):
                        new = [k for k in whole[i] if not any(p <= span[i][k][0] and span[i][k][1] <= q for p, q in done)]
                        done += [span[i][k] for k in new]; total += sum(q-p for p, q in (span[i][k] for k in new))
                        most[i == j+1] = max(most[i == j+1], len(new))
                    assert total == t-s; count += 1
assert most[0] <= 2 and most[1] <= 4
print('splitting of %d factors: at most %d pieces from each level up to j and at most %d from level j+1' % (count, most[0], most[1]))

# Proposition 11: the six inequalities as linear forms in (x, y, X, Y), exact.
def f(*c): return tuple(map(F, c))
def lin(*t): return tuple(sum(k*v[i] for k, v in t) for i in range(4))
m = dict(a=f(-5, 5, 0, 0), b=f(5, 0, 5, 0), c=f(7, 0, 3, 3), d=f(3, 3, 7, 0), e=f(-1, 8, -1, 8), f=f(0, 0, -5, 5))
one = [f(1, 0, 0, 0), f(2, 0, 1, 0), f(0, 0, 0, 1), f(0, 1, 0, 2)]                 # new letter 1: x, 2x+X, Y, 2Y+y
rule = dict(a=dict(b=1), b=dict(c=1), c=dict(c=2, a=1), d=dict(c=2, f=1), e=dict(c=4, a=2, f=2, d=1), f=dict(e=1))
p1, p2, p3, le = f(3, -1, 0, 3), f(5, -1, 3, 0), f(3, 0, 5, -1), f(0, 0, -1, 1)     # 3x+3Y-y, 5x+3X-y, 5X+3x-Y, Y-X are >= 0
mult = dict(a=[], b=[(3, le)], c=[(F(11, 40), p1), (6, le)], d=[], e=[(F(2, 5), p1)], f=[(F(1, 8), p2), (F(1, 8), p3)])
for k in m:
    new = lin(*zip(m[k], one)); rest = lin((F(63, 40), new), *[(-c, m[q]) for q, c in rule[k].items()], *[(-c, v) for c, v in mult[k]])
    assert min(rest) >= 0
print('Proposition 11: the six inequalities hold for all x <= y, X <= Y with (5.1) and (9.3)')

def step1(s): x, y, X, Y = s; return (x, 2*x+X, Y, 2*Y+y)
def swap(s): x, y, X, Y = s; return (X, Y, x, y)
def step3(s): return swap(step1(swap(s)))
phi = (1+5**.5)/2; level = [((1, 3, 1, 3), (1, 3, 3, 9))]
for n in range(15):                            # pairs (s, s1) for all strings of n letters
    top = F(0)
    for s, t in level:
        w = lambda i, k: s[i]*t[k]-s[k]*t[i]
        minors = dict(a=w(0, 1), b=w(0, 2), c=w(0, 3), d=w(1, 2), e=w(1, 3), f=w(2, 3))
        for k in m: assert 5*40**n*abs(minors[k]) <= 2*63**n*sum(c*z for c, z in zip(m[k], s))
        assert s[1]+s[3] >= 2*phi**(n+1)*(1-1e-12)
        top = max(top, F(abs(minors['e']), s[1]*s[3]))
    assert top <= 20*F(9735, 10000)**n
    if n < 5: assert top == max(abs(alt(rows(3, v, 4)[-1])+alt(rows(3, tuple(4-t for t in v), 4)[-1])) for v in itertools.product((1, 3), repeat=n))
    if n % 7 == 0: print('{1,3}: m = %2d, largest |d(w)+d(Cw)| = %.6f, d(3^m) = %.4f' % (n, top, alt(rows(3, (3,)*n, 4)[-1])))
    level = [(g(s), g(t)) for s, t in level for g in (step1, step3)]
print('minors, growth and the bound 20*0.9735^m: ok for m <= 14')
