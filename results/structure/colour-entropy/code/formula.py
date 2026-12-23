# Tests for Sections 7 to 9 of NOTE.md. Standard library, under a minute, one core. No proof uses them.
from collections import defaultdict
from itertools import product
from math import exp, log2
import random
random.seed(7)

# 1. Section 9: lengths and biases of all expansions of a 2, height <= H. A string is a tuple of first letters.
H = 13
C = lambda z: tuple(3-a for a in z)
G = {1: {(): ()}, 2: {(): ()}}                    # g_1, g_2 of [LC, (2.1)]: g_c(iu) = i' g_i^c(u)
for n in range(1, H+1):
    for z in product((1, 2), repeat=n):
        for c in (1, 2):
            u = z[1:]
            for _ in range(c): u = G[z[0]][u]
            G[c][z] = (3-z[0],)+u
V = {(1, ()): (1, -1), (2, ()): (1, 1)}           # (letter, string) -> (length, number of 2s minus number of 1s)
for n in range(1, H+1):
    for z in product((1, 2), repeat=n):
        i, u = z[0], z[1:]; one = V[i, u]; two = V[i, G[i][u]]
        V[1, z] = one; V[2, z] = (one[0]+two[0], one[1]+two[1])
st = lambda n: product((1, 2), repeat=n)
L = lambda z: V[2, z][0]
psi = lambda z: V[2, z][1]/V[2, z][0]
e = [max(abs(psi(z)-psi(C(z))) for z in st(m+1)) for m in range(H)]
R = [max(L(z)/L(C(z)) for z in st(n)) for n in range(H+1)]
Rb = [exp(sum(e[:n+1])/2) for n in range(H)]      # the bound R̄_n of (9.3)
print("1. e_m for m <= 12:", " ".join("%.4f" % x for x in e))
print("   largest ratio R_n of the two sides at a cut, below its bound:", all(R[n] <= Rb[n]+1e-12 for n in range(H)), " R_12 = %.3f" % R[12])
u1 = u2 = 0; ok = True
for j in range(3, H+1):
    for z in st(j):
        if z[0] == 2: continue
        l = next((i+1 for i, a in enumerate(z) if a == 2), j+1)
        w, s = V[1, z], V[1, C(z)]                # the waiting letter and its sibling, both read from the cut between them
        q = 1.0
        for n in range(max(1, j-l+1), j-1): q /= 1+1/R[n]
        if l <= j: q *= R[j-l+1]
        ok &= w[0]/s[0] <= q+1e-12 and q <= Rb[j-1]*exp(-(l-3)/(2*Rb[j-1]))+1e-12; u1 = max(u1, w[0]/s[0]/q)
        if l <= j-1: d = abs(w[1]/w[0]-s[1]/s[0])/(3*sum(e[j-l-1:j-1])); u2 = max(u2, d)
print("   mass of a waiting letter against its sibling, (9.5):", ok, " largest used share %.3f" % u1)
print("   difference of the two biases, (9.4): largest used share %.3f" % u2)

# 2. Closed words (periodic laws)
def prim(w):
    n = len(w); return next(w[:d] for d in range(1, n+1) if n % d == 0 and w == w[:d]*(n//d))
def canon(w):
    w = prim(w); return min(w[i:]+w[:i] for i in range(len(w)))
def runs(w):
    s = [i for i in range(len(w)) if w[i-1] != w[i]]
    return s, tuple((s[(i+1) % len(s)]-s[i]) % len(w) for i in range(len(s)))
memo = {}
def D(w):
    if w not in memo: memo[w] = canon(runs(w)[1])
    return memo[w]
mean = lambda w: sum(w)/len(w)
def expand(y, c):
    y = y*(1+len(y) % 2); o = ()
    for x in y: o += (c,)*x; c = 3-c
    return o
comp = lambda w: canon(C(w))
def expand1(y, c):                                # one-sided: a word
    o = ()
    for x in y: o += (c,)*x; c = 3-c
    return o

# 2a. nested means on whole expansions of a 2 (uniform site of the expansion): orthogonal increments, and (9.6) level by level
good = True; use = 0
for _ in range(60):
    k = H; rows = [(2,)]; own = []                # rows[t] is t levels below the top; own[t][i] = index of the parent of its i-th letter
    for _ in range(k):
        w = rows[-1]; rows.append(expand1(w, random.choice((1, 2)))); own.append([i for i, x in enumerate(w) for _ in range(x)])
    N = len(rows[-1]); v = [(1, 2*x-3) for x in rows[-1]]; tot = 0; bound = 0; last = sum(x[1] for x in v)/N
    for j in range(k):                            # from height j to height j+1; v = (length, bias) of the letters of the row at height j
        row = rows[k-j]; ch = defaultdict(list)
        for i, q in enumerate(own[k-j-1]): ch[q].append(i)
        nv = []; en = 0; bd = 0
        for q in range(len(rows[k-j-1])):
            c = ch[q]; m = sum(v[i][0] for i in c); b = sum(v[i][0]*v[i][1] for i in c)/m; nv.append((m, b)); en += sum(v[i][0]*(v[i][1]-b)**2 for i in c)
            if len(c) == 2:
                if row[c[0]] == 2: bd += m*(e[j-1]/2)**2 if j else m
                else:                             # follow both 1s down to their first 2
                    z = []; t = k-j; a = c[1]
                    while t < k: a = own[t].index(a); z.append(rows[t+1][a]); t += 1
                    if z and z[0] == 2: z = C(z); w = v[c[0]][0]
                    else: w = v[c[1]][0]
                    l = next((i+1 for i, x in enumerate(z) if x == 2), j+1)
                    bd += w*min(4, 9*sum(e[j-l-1:j-1])**2) if l <= j-1 else 4*w
        good &= en <= bd+1e-9; use = max(use, en/bd if bd else 0); tot += en/N; v = nv
    good &= abs(tot-(1-last**2)) < 1e-9
print("2. nested means on 60 expansions of a 2, height 13: the energies of the levels add up to 1 - M^2 and obey (9.6):", good, " largest used share %.3f" % use)

# 2b. finite formula: U of a law on laws as F + G, the inequality (7.4) and its case of equality
def U(al):                                        # H(I | C^I xi), directly
    out = defaultdict(lambda: [0.0, 0.0])
    for w, q in al.items(): out[w][0] += q/2; out[comp(w)][1] += q/2
    return -sum(q*log2(q/sum(p)) for p in out.values() for q in p if q > 0)
def FG(al):
    t = defaultdict(float); f = 0
    for w, q in al.items(): t[D(w)] += q; f += q*(comp(w) == w)
    return f-sum(q*log2(q/t[D(w)]) for w, q in al.items() if q > 0)
def push(al):
    o = defaultdict(float)
    for w, q in al.items(): o[D(w)] += q
    return dict(o)
def path(w, k):                                   # N_k and Pi_k
    n = 0; p = 1.0
    for _ in range(k): n += comp(w) == w; w = D(w); p *= mean(w)
    return n, p
def norm(d): s = sum(d.values()); return {w: q/s for w, q in d.items()}
good = eq = True; k = 5; mx = 0
Zk = lambda s: sum((4+m)**-s for m in recs)
def J(w, c):                                      # padded words of Section 1.3, built from the left pad
    o = (3-c,)
    for x in w: o += (c,)*x; c = 3-c
    return o+(c,)
lay = [()]
for _ in range(k): lay = [J(w, c) for w in lay for c in (1, 2)]
recs = [len(w) for w in lay]
for base in ((1, 2, 2), (1, 1, 2, 2, 1, 2), (1, 2, 1, 2, 2), (1, 2)):
    layer = {canon(base)}
    for _ in range(k): layer = {canon(expand(y, c)) for y in layer for c in (1, 2)}
    pt = {w: path(w, k) for w in layer}
    for s in (0.0, 0.7, 1.7):
        wt = {w: 2**n*p**-s for w, (n, p) in pt.items()}; A = sum(wt.values()); mx = max(mx, A/(10**s*Zk(s)))
        if s == 0: eq &= A == 2**k
        for t in range(6):
            al = norm(wt) if t == 0 else norm({w: random.random()**3 for w in sorted(layer)})
            left = -s*sum(q*log2(pt[w][1]) for w, q in al.items()); a = al
            for _ in range(k): good &= abs(U(a)-FG(a)) < 1e-9; left += U(a); a = push(a)
            good &= left <= log2(A)+1e-9
            if t == 0: eq &= abs(left-log2(A)) < 1e-9
print("   U = F + G and (7.4), depth 5:", good, " equality for the weights, and 32 strings for s = 0:", eq, " A_k/(10^s Z_k) <= %.3f" % mx)

# 3. The kernel Q_k on mixtures of closed words
def dmix(mu): return norm({v: sum(q/mean(D(w)) for w, q in mu.items() if D(w) == v) for v in {D(w) for w in mu}})
def Q(mu, k): return norm({w: q/path(w, k)[1] for w, q in mu.items()})
pool = sorted(set().union(*[{canon(expand(canon(expand(canon(expand(b, c)), d)), f)) for c in (1, 2) for d in (1, 2) for f in (1, 2)} for b in ((1, 2, 2), (1, 2), (1, 1, 2, 2, 1, 2))]))
err = 0; dp = True
for _ in range(20):
    mu = norm({w: random.random() for w in random.sample(pool, 5)})
    for k in (1, 2, 3):
        a = push(Q(mu, k)); b = Q(dmix(mu), k-1); err = max([err]+[abs(a[w]-b[w]) for w in a])
    ms = [norm({w: random.random() for w in random.sample(pool, 3)}) for _ in range(3)]
    ms += [{comp(w): q for w, q in ms[0].items()}]; r = norm({i: random.random() for i in range(4)})
    key = lambda m: tuple(sorted((w, round(q, 12)) for w, q in m.items())); o = defaultdict(lambda: [0.0, 0.0])
    for i, q in r.items(): o[key(ms[i])][0] += q/2; o[key({comp(w): x for w, x in ms[i].items()})][1] += q/2
    Ur = -sum(q*log2(q/sum(p)) for p in o.values() for q in p if q > 0)
    for k in (0, 1, 3):
        al = defaultdict(float)
        for i, q in r.items():
            for w, x in Q(ms[i], k).items(): al[w] += q*x
        dp &= U(al) >= Ur-1e-9
print("3. kernel Q_k on mixtures of closed words: largest error in (7.6) below 1e-12:", err < 1e-12, " U does not decrease:", dp)

# 4. A stationary law on mixtures: p labels that D permutes in a cycle, with random means; rho = uniform on the orbit of a mixture
p = 5; b = [random.uniform(4/3, 5/3) for _ in range(p)]
T = lambda m: (lambda w: [w[i-1]/sum(w) for i in range(p)])([m[i]/b[(i+1) % p] for i in range(p)])
orb = [norm(dict(enumerate(random.random() for _ in range(p))))]; orb = [[orb[0][i] for i in range(p)]]
for _ in range(p-1): orb.append(T(orb[-1]))
err = max(abs(x-y) for x, y in zip(T(orb[-1]), orb[0])); lam = sum(log2(sum(x*y for x, y in zip(m, b))) for m in orb)/p; old = [sum(m[i] for m in orb)/p for i in range(p)]; dl = []
for k in range(1, 13):
    Pi = [1.0]*p
    for i in range(p):
        for j in range(1, k+1): Pi[i] *= b[(i+j) % p]
    q = []
    for m in orb: w = [x/y for x, y in zip(m, Pi)]; q.append([x/sum(w) for x in w])
    al = [sum(m[i] for m in q)/p for i in range(p)]
    dl.append(sum(x*log2(x/y) for m, n in zip(q, orb) for x, y in zip(m, n))/p)
    err = max([err, abs(sum(a*log2(x) for a, x in zip(al, Pi))-k*lam+dl[-1])]+[abs(al[i-1]-old[i]) for i in range(p)]); old = al
print("4. stationary law on mixtures of 5 labels: largest error in (7.6) and (7.7) below 1e-12:", err < 1e-12, " Delta_1..Delta_5 = "+" ".join("%.5f" % abs(x) for x in dl[:5]))
