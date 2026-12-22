# Checks for section 7 of NOTE.md. Standard library, about 10 seconds. Only part 1 is used in a proof (Theorem 7.1(a)).
import random
from decimal import Decimal as D, getcontext
from itertools import product
getcontext().prec = 60
sigma = D(2).ln()/(D(3)/2).ln()
def pw(x): return (-sigma*x.ln()).exp()                     # x^(-sigma)
def value(h, J, delta):                                     # (G(eta)-1)*T of Proposition 7.6, eta0 = eta1 = 2*delta/3
    eta = 2*delta/3; A, B = pw(1+eta), pw(1-eta); G = (A+B)/2
    e = 1-B/2; p = A/2/G
    return (G-1)*(2+J*D(2)**(J-h))/(D(2)**J*e*p**(h-1))
print("1. sigma = %.6f, rho = %.6f" % (sigma, 1+sigma))
for J in (0, 5, 6, 7):
    ok = [h for h in range(max(J, 1), 80) if value(h, J, D("0.00008")) < 1]
    H = max(ok); assert ok == list(range(max(J, 1), H+1))
    print("   J=%d: the criterion holds for h <= %d (value %.4f) and fails at %d (value %.4f)" % (J, H, value(H, J, D("0.00008")), H+1, value(H+1, J, D("0.00008"))))
assert all(value(h, h-26, D("0.00008")) < 1 for h in range(27, 1001))
print("   J=h-26: the criterion holds for every h from 27 to 1000")

def E(first, w):
    out = []; c = first
    for x in w: out += [c]*x; c = 3-c
    return out
def pad(q, w):                                              # J_q(w)
    if not w: return (3-q, q)
    first = 3-q if len(w) % 2 else q
    return tuple([3-first]+E(first, w)+[q])
# 2. Lemma 7.5(b) for all records of length <= 11
lev = [()]
for k in range(12):
    new = []
    for w in lev:
        a, b = pad(1, w), pad(2, w); N = sum(w)+6; Na, Nb = sum(a)+6, sum(b)+6
        assert len(a) == len(b) == N-4 and all(x+y == 3 for x, y in zip(a, b))
        assert Na+Nb == 3*N and 3*min(Na, Nb) >= 4*N and 16*min(a.count(2), b.count(2)) >= min(Na, Nb)
        new += [a, b]
    lev = new
print("2. Lemma 7.5(b) and the bound s >= N/16: ok for all records of length <= 11")
# 3. Lemma 7.4 on a prefix of K
K = [1, 2, 2]; i = 2
while len(K) < 400000: K += [3-K[-1]]*K[i]; i += 1
K = K[:400000]; n0 = 24
F = [{tuple(K[i:i+n]) for i in range(len(K)-n+1)} for n in range(n0+2)]
rec = {(): ()}; layer = {(): ()}
while layer:
    layer = {(q,)+p: pad(q, w) for p, w in layer.items() for q in (1, 2) if len(pad(q, w)) <= n0 and pad(q, w) in F[len(pad(q, w))]}
    rec.update(layer)
assert all(p[1:] in rec and p[:-1] in rec for p in rec if p)
assert all(len(F[n+1])-len(F[n]) <= 4*sum(len(w) < n for w in rec.values()) for n in range(1, n0+1))
print("3. Lemma 7.4(a),(b): ok for n <= %d on the first %d letters of K (%d records)" % (n0, len(K), len(rec)))
# 4. Lemma 7.5(a) in the form used with J > 0: for every tile word u = W_h(2;b), every record p and every choice a of the
#    first J new letters, some choice of the other h-J letters puts u into the padded word
def M(p):                                                   # p in the order in which letters are added
    w = ()
    for q in p: w = pad(q, w)
    return w
r = random.Random(7); st = lambda w: ''.join(map(str, w)); n = 0
for J, h, L in ((1, 4, 8), (2, 5, 9), (3, 6, 12)):
    tiles = []
    for b in product((1, 2), repeat=h):
        w = [2]
        for c in b: w = E(c, w)
        tiles.append(st(w))
    for _ in range(3):
        p = tuple(r.choice((1, 2)) for _ in range(L))
        ext = {b: st(M(p+b)) for b in product((1, 2), repeat=h)}
        for u in tiles:
            for a in product((1, 2), repeat=J):
                assert any(u in ext[a+c] for c in product((1, 2), repeat=h-J)); n += 1
print("4. exclusion with a prescribed beginning: ok for %d triples (p, u, a)" % n)
# 5. the exit time bound (7.4) of Proposition 7.6 in random models with 2^J forbidden words of length h
S = float(sigma)
def model(h, J, e, seed):
    r = random.Random(seed)
    bad = {tuple(a >> i & 1 for i in range(J))+tuple(r.randrange(2) for _ in range(h-J)) for a in range(1 << J)}
    idx = {(): 0}; states = [()]; tr = []
    for s in states:
        row = []
        for c in (0, 1):
            t = s+(c,)
            if t in bad: row.append(None); continue
            t = t[-(h-1):] if len(t) >= h else t
            if t not in idx: idx[t] = len(states); states.append(t)
            row.append(idx[t])
        tr.append(row)
    pr = []
    for row in tr:
        eta = r.choice((-1, 1))*e*r.random()**.2; w = [.5*(1-eta)**-S, .5*(1+eta)**-S]
        pr.append([w[c] if row[c] is not None else 0 for c in (0, 1)] if None in row else [w[0]/sum(w), w[1]/sum(w)])
    x = [0.]*len(states)
    while True:
        y = [1+sum(pr[i][c]*x[tr[i][c]] for c in (0, 1) if tr[i][c] is not None) for i in range(len(states))]
        if max(abs(a-b) for a, b in zip(x, y)) < 1e-10*max(y): break
        x = y
    G = ((1+e)**-S+(1-e)**-S)/2; e1 = 1-.5*(1-e)**-S; p0 = .5*(1+e)**-S/G
    return max(y)/((2+J*2.**(J-h))/(2**J*e1*p0**(h-1)))
worst = max(model(2+k//4 % 5+k % 4, k % 4, (0, .03, .11)[k//20 % 3], k) for k in range(120))
print("5. largest (expected exit time)/T in 120 random models: %.3f (must be at most 1)" % worst)
assert worst <= 1
