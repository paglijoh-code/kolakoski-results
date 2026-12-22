"""Checks for Part III of NOTE.md (window masses). Standard library only, one core, a few seconds.
Parts 1-3 are exact (integers). Part 4 is floating point with an outward margin 1e-9;
printed intervals are rounded outward. No proof rests on this program."""
import itertools, math, random

def expand(row, v, A):
    a, b = A; o = {a: b, b: a}; out = []
    for r in row:
        out += [v]*r; v = o[v]
    return out

def runs(w):
    out = []; i = 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]: j += 1
        out.append((w[i], i, j)); i = j
    return out

# 1. Length recursion L_{j+1} = m L_j + s_j d (m + s_{j-1} d L_{j-2}), j >= 2 (Lemma 20)
def part1():
    for A, depth in (((1,3),9), ((1,5),6), ((3,5),5), ((3,7),4), ((5,7),4)):
        a, b = A; m = (a+b)//2; d = (b-a)//2; cnt = 0
        for c in A:
            for vs in itertools.product(A, repeat=depth-1):
                u = [c]; L = [1]
                for v in vs:
                    u = expand(u, v, A); L.append(len(u))
                L.append(sum(u)); s = [None]+[1 if v == b else -1 for v in vs]
                for j in range(2, depth):
                    assert L[j+1] == m*L[j] + s[j]*d*(m + s[j-1]*d*L[j-2]); cnt += 1
        print("1. recursion", A, "identities checked:", cnt)

# 2. Number of h-tile types inside one row (Lemma 14), same parity against {1,2}
def part2():
    random.seed(1)
    for A in ((1,3), (1,5), (3,5), (2,4), (1,2)):
        H = 6; best = 0
        for trial in range(60):
            top = [random.choice(A)]
            while len(top) < 40: top = expand(top, random.choice(A), A)
            top = top[1:41]
            vs = [random.choice(A) for _ in range(H)]
            types = [(c,) for c in top]          # type of tile number i, built downwards
            blocks = [[i] for i in range(len(top))]  # level-j indices belonging to top tile i
            row = top
            for v in vs:
                new = expand(row, v, A); st = [0]
                for r in row: st.append(st[-1]+r)
                blocks = [range(st[B[0]], st[B[-1]+1]) for B in blocks]
                types = [t+(new[B[0]],) for t, B in zip(types, blocks)]
                row = new
            best = max(best, len(set(types)))
        print("2. max number of 6-tile types in a stretch of 40 tiles", A, best)

# 3. Decoding with b+1 = 4 tiles on each side over {1,3} (Lemma 17), brute force
def part3():
    A = (1,3); H = 5; seen = {}; n = 60; tot = bad = 0
    for top in ([1,3,1,1,1,3], [3,3,3,1,3,1], [3,1,3,3,3,1], [1,1,1,3,1,3]):
        for vs in itertools.product(A, repeat=H):
            rows = [top]
            for v in vs: rows.append(expand(rows[-1], v, A))
            rows = rows[::-1]; w = rows[0]
            par = []
            for j in range(H):
                p = []
                for i, r in enumerate(rows[j+1]): p += [(i, k) for k in range(r)]
                par.append(p)
            for h in (1, 2, 3):
                idx = []; adr = []
                for s in range(len(w)):
                    q = s; ad = [w[s]]
                    for j in range(h):
                        q, k = par[j][q]; ad += [rows[j+1][q], k]
                    idx.append(q); adr.append(tuple(ad))
                for p in range(0, len(w)-n):
                    s = p+n//2
                    if idx[s]-idx[p] >= 5 and idx[p+n-1]-idx[s] >= 5:
                        key = (h, bytes(w[p:p+n])); tot += 1
                        if seen.setdefault(key, adr[s]) != adr[s]: bad += 1
    print("3. decoded windows of length 60:", tot, "ambiguous:", bad)

# 4. Enclosure of gamma for {1,3} (Section 11), floating point
g = lambda q: ((1+q)*math.log1p(q)+(1-q)*math.log1p(-q))/2
def Tn(n, r, s):
    """interval of T^n g over states r=[r0,r1] (last ratio), s=[s0,s1] (ratio before)"""
    q0, q1 = .5/(r[1]*s[1]), .5/(r[0]*s[0])
    if n == 0: return g(q0), g(q1)
    U = Tn(n-1, (2+2*q0, 2+2*q1), r); D = Tn(n-1, (2-2*q1, 2-2*q0), r)
    P = ((1+q0)/2, (1+q1)/2)
    return (min(p*U[0]+(1-p)*D[0] for p in P), max(p*U[1]+(1-p)*D[1] for p in P))
dn = lambda x, k: math.floor(x*10**k)/10**k
up = lambda x, k: math.ceil(x*10**k)/10**k
def part4():
    phi = (1+5**.5)/2; lo, hi = phi, 4-phi
    qm, qp = 1/(2*hi*hi), 1/(2*lo*lo); l4 = math.log(4)
    G0, G1 = math.log(2)+g(qm), math.log(2)+g(qp)
    print("4. hand bounds: q- = %.6f q+ = %.6f gamma in [%.6f, %.6f] alpha in [%.5f, %.5f]" % (qm, qp, dn(G0,6), up(G1,6), dn(l4/G1,5), up(l4/G0,5)))
    n = 15; K = 6; e = [lo+(hi-lo)*i/K for i in range(K+1)]
    R = [Tn(n, (e[i], e[i+1]), (e[j], e[j+1])) for i in range(K) for j in range(K)]
    a, b = min(x[0] for x in R)-1e-9, max(x[1] for x in R)+1e-9
    G0, G1 = math.log(2)+a, math.log(2)+b
    print("   depth %d: gamma in [%.7f, %.7f] alpha in [%.6f, %.6f]" % (n, dn(G0,7), up(G1,7), dn(l4/G1,6), up(l4/G0,6)))
    # finite levels: increments E log L_{h+1} - E log L_h = log 2 + E_Q g(rho_h), exact tree
    # law Q of (c, v_1): L_2(c,v_1)/(2m)^2 = c v_1/16; state (L_{h-2}, L_{h-1}, L_h, s_{h-1})
    st = {(1, c, c*v, 1 if v == 3 else -1): c*v/16 for c in (1,3) for v in (1,3)}
    out = []
    for h in range(2, 19):
        E = sum(float(p)*g(abs(2+k[3]*k[0])/(2*k[2])) for k, p in st.items()); out.append(math.log(2)+E)
        ns = {}
        for (x, y, z, s), p in st.items():     # x=L_{h-2}, y=L_{h-1}, z=L_h, s=s_{h-1}
            for t in (1, -1):
                nz = 2*z+t*(2+s*x); k = (y, z, nz, t)
                ns[k] = ns.get(k, 0)+float(p)*nz/(4*z)
        st = ns
    print("   increments of E log L_h, h = 3, 6, 10, 14, 19:", *("%.6f" % out[i-3] for i in (3, 6, 10, 14, 19)))
part1(); part2(); part3(); part4()
