# Certified bounds of Theorems 2 and 3 from the exact output of lengths.cpp (read from standard input). Standard library only.
# Every logarithm lies between two integers divided by U. They come from decimal's ln, which is correctly rounded;
# one unit of the last digit is added on each side. All later arithmetic is exact and rounded outward.
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as Q
getcontext().prec = 50
U = 10**40
def ln(n, d=1):                                   # integers lo <= U*log(n/d) <= hi, for integers n, d >= 1
    def one(k):
        x = int(Decimal(k).ln().scaleb(40)); return (x-1, x+2) if k > 1 else (0, 0)
    (a, b), (c, e) = one(n), one(d)
    return a-e, b-c
memo = {}
def lg(v):
    if v not in memo: memo[v] = ln(v)
    return memo[v]
def add(*t): return sum(x[0] for x in t), sum(x[1] for x in t)
def mul(k, x): return (k*x[0], k*x[1]) if k >= 0 else (k*x[1], k*x[0])
def ent(h): return add((0, 0), *(mul(c*v, lg(v)) for v, c in h.items()))        # sum of v log v
def over(x, k): return Q(x[0], k), Q(x[1], k)
LOG2, LOG3 = lg(2), lg(3)
DELTA = add(over(mul(5, LOG2), 3), mul(-1, LOG3))                                # log 2 - h(1/3)
rows, imb = {}, {}
for line in sys.stdin:
    t = line.split()
    if t[0] == 'm':
        m = int(t[1])
        rows[m] = dict(sumS=int(t[3]), sumL=int(t[5]), u=Q(int(t[7]), int(t[8])), a=Q(int(t[10]), int(t[11])),
                       rho=Q(int(t[13]), int(t[14])), r221=Q(int(t[16]), int(t[17])), bad=int(t[19]))
        assert rows[m]['sumS'] == 3**m and rows[m]['sumL'] == 2*3**m
    elif t[0] == 'e': imb[int(t[1])] = Q(int(t[2]), int(t[3]))                      # e_m of section 8
    else:
        rows[int(t[1])][t[0]] = {int(x): int(y) for x, y in (p.split(':') for p in t[2:])}
M = max(rows)
for m, r in rows.items():
    eS, eL = ent(r['S']), ent(r['L'])
    if m:
        r['J1'] = add(LOG2, over(add(eS, mul(-1, ent(r['PS']))), 3**m))
        r['J2'] = add(LOG2, over(add(eL, mul(-1, ent(r['PL']))), 2*3**m))
    else: r['J1'] = r['J2'] = (0, 0)
    r['B'] = add(mul(Q(9, 2), DELTA), mul(-1, r['J1']), mul(-2, r['J2']))
    r['D'] = add(mul(m, LOG2), mul(-m, LOG3), over(eS, 3**m))                    # relative entropy of sigma to the fair law
def up(x, k=3):                                   # a decimal with k digits that is larger than the rational x
    e = 0
    while x*10**e < 10**(k-1): e += 1
    n = x*10**e; n = n.numerator//n.denominator+1
    assert Q(n, 10**e) > x
    s = str(n); return '%s.%se-%02d' % (s[0], s[1:], e-k+1)
print(' m   B_m          u_m      a_m      rho_m    rho221_m  nu_s <     order fails <')
for m in range(2, M):
    r, s = rows[m], rows[m+1]
    B = r['B'][1]
    lu = ln(r['u'].denominator, r['u'].numerator)[0]; la = ln(r['a'].denominator, r['a'].numerator)[0]
    r['nus'] = B/(2*lu+Q(2, 3)*la)
    x, y = r['rho'].numerator, r['rho'].denominator
    B1 = B-2*(s['J2'][0]-r['J2'][1])
    r['fail'] = 3*B1/ln((x+y)**2, 4*x*y)[0]
    print('%2d   %.5e  %.5f  %.5f  %.5f  %.5f   %s   %s' % (m, float(r['B'][0]/U), r['u'], r['a'], r['rho'], r['r221'], up(r['nus']), up(r['fail'])))
for m in range(1, M):                             # identity (2.3), up to the width of the intervals
    d = add(rows[m+1]['D'], mul(-1, rows[m]['D']), mul(-Q(2, 9), rows[m-1]['B']))
    assert d[0] <= 0 <= d[1] and d[1]-d[0] < U*Q(1, 10**25)
print('D_(m+1) - D_m = (2/9) B_(m-1) within 1e-25 for 1 <= m <', M)
assert all(r['bad'] == 0 for r in rows.values())
print('S(w) <= L(Cw) + L(g2 Cw) for every string w of at most', M, 'letters')
if M >= 25:
    assert rows[24]['nus'] < Q(3, 10**7) and rows[24]['fail'] < Q(4, 10**6)
    print('m = 24: nu_s < 3e-7 and sigma(order fails) < 4e-6')
print('e_m (data):', *('%d:%.4f' % (m, x) for m, x in imb.items()))
# the bounds by hand, m = 2
B2 = (Q(5, 2)*DELTA[0]-Q(ln(2, 5)[1]+4*ln(8, 5)[1], 9), Q(5, 2)*DELTA[1]-Q(ln(2, 5)[0]+4*ln(8, 5)[0], 9))
assert B2[0] <= rows[2]['B'][1] and rows[2]['B'][0] <= B2[1] and B2[1] < U*Q(3451, 10**5)
assert B2[1]/(2*ln(3, 2)[0]+Q(2, 3)*ln(5, 4)[0]) < Q(36, 1000)
d = Q(12, 25); assert d*ln(49, 40)[0]/3+U*d*d/81 > B2[1]
print('by hand, m = 2: B_2 < 0.03451, nu_s < 0.036, sigma(order fails) < 12/25')
