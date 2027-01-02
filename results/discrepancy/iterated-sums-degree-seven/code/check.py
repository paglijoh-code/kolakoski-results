#!/usr/bin/env python3
"""Exact check of the numbers in Sections 6 and 7, and small tests of Sections 2 and 4 on K."""
from fractions import Fraction as Q
from itertools import product

count = 0
def ok(x, what=''):
    global count
    assert x, what
    count += 1

a, b, eps, rho = Q(1499975, 10**6), Q(1500025, 10**6), Q(1, 40000), Q(3, 2)
D2 = Q(14142136, 10**7)                    # upper bound for sqrt 2
ok(D2**2 > 2)

# ---- Section 6
ok(rho <= (2*b - 1)*a and rho + b <= 2*b)
ok(2**7*D2*eps*(2*b)**4 < Q(37, 100))      # e = 5, 2^(15/2) = 2^7 sqrt 2
for e in range(1, 5): ok(2*D2*(2*b) > 1)   # the bound grows with e
for k in (2, 3, 6):
    ok(rho**k <= (2*b**k - 1)*a**k)
    ok(512*eps*k*b**(k-1)*(2*b**k)**(6//k - 1) < Q(79, 100))
ok(12**2 > 2**7 and 17 < a**7 and b**7 < 17 + Q(1, 11))
ok(64*eps*(2*b)**5 < Q(39, 100))
print("Section 6: all inequalities hold")

# ---- Section 7
ok(1/(128*eps) == Q(625, 2))
ok((Q(9, 4) + b*b + (3 + b)/2)**3 < 308)
ok(128*eps*(2*b)**6 < 3)
up = lambda k: 6*(1 + b*b) - 2*(k + a)     # right side of (7.2)
def left_ge(pm, x):                        # 6 (pm/(1+b))^(1/3) >= x
    return 216*Q(pm)/(1 + b) >= Q(x)**3
ok(left_ge(1, Q(4416, 1000)) and up(7) < Q(251, 100))
ok(b**7 < 18 and b**14/289 - 1 < Q(11, 1000))
ok((1 - Q(11, 1000))*a*a > Q(147, 100)**2 and 17*Q(11, 1000)/Q(147, 100) < Q(13, 100))
for k, v in ((4, Q(3022, 100)), (5, Q(3778, 100)), (6, Q(4533, 100))):
    ok(abs(17*k/a**2 - v) < Q(1, 100) and abs(17*k/b**2 - v) < Q(1, 100))
    ok(min(v - int(v), int(v) + 1 - v) > Q(13, 100) + Q(1, 100))
ok(a**14*(1 - Q(15, 100)/a**2) > 256)
def cases():
    out = []
    for k in range(4, 7):
        for s in (1, -1):
            if (3 + 2*k - s) % 4: continue
            for v in range(-30, 31):
                if v and (3*v - s) % 5 == 0 and left_ge(abs(v), 0) and not left_ge(abs(v), up(k)):
                    small = left_ge(abs(v), up(k) - Q(15, 100))     # slack below 0.15
                    out.append((k, v, s, 'excluded by (7.3)' if small else 'remains'))
    return out
for c in cases(): print("k = %d, p(-1) = %d, sigma = %d: %s" % c)
ok([c[:2] for c in cases() if c[3] == 'remains'] == [(4, -2), (4, 3), (5, 2)])
ok(left_ge(1, up(6) - Q(85, 1000)))
ok(left_ge(3, up(5) - Q(13, 100)) and left_ge(7, up(4) - Q(5, 100)))
ok(left_ge(2, up(5) - Q(94, 100)) and a*a - Q(94, 100) > Q(114, 100)**2)
ok(Q(36, 100)*(2*b)**5 < 90 and b - Q(114, 100) < Q(37, 100) and rho - Q(114, 100) == Q(36, 100))
ok(left_ge(3, up(4) - Q(215, 100)) and a*a - Q(215, 100) > Q(3, 10)**2)
ok(Q(12, 10)*(2*b)**5 < 292 and up(4) - (a*a - 1) < Q(7252, 1000))
ok(Q(7, 10)*Q(501, 1000)*(Q(7252, 4000))**2 < Q(116, 100) and 3/(1 + b) > Q(119, 100))
ok((Q(2, 3)*(4 + b)**2 + 6*b*b)/2 + eps*(4 + b + rho) < Q(1325, 100) + 4)

# polynomials as coefficient lists; V as an affine function of (n, r, h, j)
def mul(x, y):
    z = [Q(0)]*(len(x) + len(y) - 1)
    for i, c in enumerate(x):
        for k, d in enumerate(y): z[i+k] += c*d
    return z
def power(x, n):
    z = [Q(1)]
    for _ in range(n): z = mul(z, x)
    return z
def toV(q):     # (1-t)^6 q(1 - rho (1+t)/(1-t)), q given by coefficients of Y^i
    z = [Q(0)]*7
    for i, c in enumerate(q):   # Y = ((1-t) - rho(1+t))/(1-t)
        w = mul(power([1 - rho, -1 - rho], i), power([Q(1), Q(-1)], 6 - i))
        for m in range(7): z[m] += c*w[m]
    return z
base = [Q(51, 64), Q(23, 32), Q(11, 16), Q(-1, 8), Q(3, 4), Q(-1, 2), Q(1)]
def Qpol(n, r, h, j):
    return [base[0], base[1] + 2*j, base[2] + 2*h, base[3] + 2*r, base[4] + 2*n, base[5], base[6]]
pY = mul(base, [-Q(5, 2), Q(1)]); pY[0] -= Q(1, 128)
ok(all(c.denominator == 1 for c in pY)); ok(pY[0] == -2)
for n, r, h, j in product((-2, 0, 3), repeat=4):
    S = n + r + h + j
    q = Qpol(n, r, h, j); v = toV(q)
    pp = mul(q, [-Q(5, 2), Q(1)]); pp[0] -= Q(1, 128)
    ok(sum(pp) == -5 - 3*S)                                 # p_0 = p(Y=1)
    ok(v[1] == Q(-15, 8) + Q(9, 4)*n - 3*r + 3*h)
    ok(v[2] == Q(30890625, 10**6) + 15*S - Q(9, 8)*n - Q(93, 4)*r - Q(39, 2)*h)
    ok(v[6] == Q(229546875, 10**6) + 5*S + Q(73125, 1000)*n + Q(105, 4)*r + Q(15, 2)*h)
    # coefficient of X^4 in Q(X+1)
    ok(15 + 5*q[5] + q[4] == Q(53, 4) + 2*n)
def vf(r, S, G):
    return [Q(1828125, 10**6) - S + Q(9, 4)*r + Q(3, 2)*G, Q(3, 8) + 3*G,
            Q(29765625, 10**6) + 15*S - Q(171, 4)*r - Q(39, 2)*G, Q(375, 4) - 40*S + 72*r + 18*G,
            Q(136734375, 10**6) + 45*S + Q(27, 4)*r + Q(21, 2)*G, Q(163875, 1000) - 24*S - 72*r - 21*G,
            Q(302671875, 10**6) + 5*S + Q(135, 4)*r + Q(15, 2)*G]
for r, S, G in product(range(-2, 3), range(-2, 5), range(0, 4)):
    ok(toV(Qpol(1, r, r + G, S - 1 - r - (r + G))) == vf(r, S, G))

# (7.6)
u = eps/(2*a)
ok(u < Q(834, 10**8) and (2*b)**6 < 730)
ch = 730*((b/rho)*((1 + 2*u)**7 - 1) + eps/rho)
ok(ch < Q(1, 10) and ch + Q(35, 384) < Q(20, 100) and ch + Q(1, 384) < Q(11, 100))
ok(6*eps*(2*b)**5 < Q(4, 100) and Q(625, 2) - Q(4, 100) - Q(20, 100) > Q(3122, 10))
t, t0, v6 = Q(20, 100), Q(11, 100), Q(3122, 10)

# n <= 0
ok(Q(15, 8) - t > 3*Q(55, 100) and Q(30890625, 10**6) + 45 + t < Q(761, 10))
ok(Q(761, 10) - Q(39, 2)*Q(55, 100) < Q(654, 10) and Q(39, 2)*Q(3, 4) - Q(9, 8) == Q(27, 2) and Q(654, 10)/Q(171, 4) < 2)
c = Q(15, 2)/Q(39, 2)
ok(Q(229546875, 10**6) + 15 < Q(24455, 100) and Q(105, 4) - c*Q(93, 4) > 0 and Q(73125, 1000) - c*Q(9, 8) > 0)
ok(Q(24455, 100) + Q(105, 4) + c*(Q(761, 10) - Q(93, 4)) < 292)

# n = 1: which (r, S, G) pass the linear conditions, and what excludes them
w = vf(0, 0, 0)
ok(Q(3, 8) - 3 < -t)                                         # G >= 0
ok(w[2] + 45 + t < 2*Q(171, 4))                              # r <= 1
ok(w[2] + Q(26, 10)*w[6] + Q(53, 10) < -t + Q(26, 10)*v6 + Q(53, 10) + Q(53, 10))
ok(-t + Q(26, 10)*v6 - w[2] - Q(26, 10)*w[6] > -Q(53, 10))   # 28 S + 45 r > -5.3
left = []
for r in (-1, 0, 1):
    for S in range(-20, 4):
        if not 28*S + 45*r > -Q(53, 10): continue
        for G in range(0, 60):
            v = vf(r, S, G)
            if v[0] > -t0 and all(x > -t for x in v[1:6]) and v[6] > v6: left.append((r, S, G))
bad = []
for r, S, G in left:
    v = vf(r, S, G)
    hi = [v[0] + t0] + [x + t for x in v[1:]]
    lo = [max(v[0] - t0, Q(0))] + [max(x - t, Q(0)) for x in v[1:]]
    why = [name for name, test in (('w2^2 >= 3 w0 w4', hi[2]**2 < 3*lo[0]*lo[4]),
                                   ('w3^2 >= 4 w1 w5', hi[3]**2 < 4*lo[1]*lo[5]),
                                   ('w1 w2 >= w0 w3', hi[1]*hi[2] < lo[0]*lo[3])) if test]
    print("r, S, G =", (r, S, G), "violates", why[0] if why else None)
    if not why: bad.append((r, S, G))
ok(not bad)
# the bounds printed in the text and in the table
def up_(r, S, G, i): return vf(r, S, G)[i] + (t0 if i == 0 else t)
def dn_(r, S, G, i): return vf(r, S, G)[i] - (t0 if i == 0 else t)
ok(up_(1, 1, 0, 1) < Q(576, 1000) and all(up_(1, S, 0, 2) < 33 and dn_(1, S, 0, 0) > Q(96, 100) and dn_(1, S, 0, 3) > 45 for S in (1, 2, 3)))
ok(Q(576, 1000)*33 < Q(96, 100)*45)
ok(up_(0, 2, 1, 3) < 32 and dn_(0, 2, 1, 1) > Q(317, 100) and dn_(0, 2, 1, 5) > 94 and 32**2 < 4*Q(317, 100)*94)
rows = [((1, (3,), 1), 13, Q(24, 10), 270), ((-1, (2, 3), 4), 40, Q(246, 100), 260), ((0, (1,), 1), 26, Q(22, 10), 190),
        ((0, (2,), 2), 21, Q(27, 10), 240), ((0, (3,), 2), 36, Q(171, 100), 290)]
for (r, SS, G), w2, w0, w4 in rows:
    for S in SS: ok(up_(r, S, G, 2) < w2 and dn_(r, S, G, 0) > w0 and dn_(r, S, G, 4) > w4)
    ok(w2**2 < 3*w0*w4)
print("Section 7: all inequalities, expansions and cases hold;", count, "exact checks in all")

# ---- small tests on K
K = [1, 2, 2]; i = 2
while len(K) < 300000:
    K += [3 - K[-1]]*K[i]; i += 1
P = [0]
for c in K: P.append(P[-1] + c)
Dd = lambda n: 2*P[n] - 3*n
ok(all((Dd(n) - n) % 2 == 0 and abs(Dd(n+1) - Dd(n)) == 1 for n in range(5000)))
seen, pairs = {}, 0
for x in range(3000):          # equal words of 30 letters at cuts of different parity: lengths add to 3 times
    key = tuple(K[x:x+30])
    y = seen.setdefault((key, 1 - x % 2), None)
    if y is not None:
        L = [P[x+30] - P[x]]
        ok(P[P[x+30]] - P[P[x]] + P[P[y+30]] - P[P[y]] == 3*L[0]); pairs += 1
    seen[(key, x % 2)] = x
print("tests on K: parity of D below 5000;", pairs, "pairs of equal words at cuts of both parities")
