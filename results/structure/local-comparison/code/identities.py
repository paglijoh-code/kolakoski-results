# In the comments: column = ray of first letters; colour = first letter.
# The identities of NOTE.md, Section 6, on all colour strings of length n <= 11. Standard library only. No proof uses this program.
# A map is a list: string number -> string number. A string is an integer, first colour = top bit, bit 0 = colour 1, bit 1 = colour 2.
import random
NM = 11
def inv(p):
    q = [0]*len(p)
    for i, j in enumerate(p): q[j] = i
    return q
def comp(*ps):                                 # composition, applied from right to left
    out = list(range(len(ps[0])))
    for p in reversed(ps): out = [p[i] for i in out]
    return out
G = [([0], [0])]
for n in range(NM):                            # (2.1)
    a, b = G[-1]; h = 1 << n
    G.append(([h+i for i in a]+b, [h+a[i] for i in a]+[b[i] for i in b]))
class Level:
    def __init__(s, n):
        s.n = n; N = s.N = 1 << n; g1, g2 = s.g1, s.g2 = G[n]; i1, i2 = inv(g1), inv(g2)
        C = s.C = [N-1-i for i in range(N)]; s.id = list(range(N))
        s.a = comp(i1, g2); s.ai = inv(s.a); b = comp(g2, i1); bi = inv(b)
        s.iota = comp(C, g1); s.rho = comp(s.a, bi, s.a); s.r = comp(s.rho, s.rho); s.t = comp(b, s.ai, b, b, s.ai, b)
        s.d = comp(i2, g1, g1); s.bia = comp(bi, s.a); s.i1, s.i2 = i1, i2
V = [Level(n) for n in range(NM+1)]
def M(f, v): return [f[i]+f[v.a[i]] for i in v.id]
def T(f, v): return f+M(f, v)                  # from functions of n colours to functions of n+1 colours
def P(f, v): return [f[i]-f[v.d[i]]+f[v.bia[i]] for i in v.id]
def sides(f, v):                               # the two sides of (6.4)
    p = P(f, v); q = [p[i]+p[v.rho[i]] for i in v.id]
    return q, [q[v.t[i]] for i in v.id]

for v, w in zip(V, V[1:]):                     # w = one colour more
    h = v.N
    assert w.a == v.g1+[h+i for i in v.g2] and w.iota == v.iota+[h+v.C[i] for i in v.g2]
    assert comp(w.iota, w.iota) == w.id and comp(w.iota, w.a, w.iota) == w.ai
    assert comp(w.iota, w.i1) == w.C and comp(w.iota, w.a, w.C) == w.i2
print('(6.1) and the rules for letters that end at a cut: ok')

rnd = random.Random(1); S = [1]                # S = S_{n+1} as a function of n colours
bad = 0
for v in V:
    f = [rnd.randrange(1, 1000) for _ in v.id]; f = [f[i]+f[v.iota[i]] for i in v.id]     # a random mass function
    if v.n < NM:
        w = V[v.n+1]; Tf = T(f, v)
        assert all(Tf[w.iota[i]] == Tf[i] for i in w.id)
        x, y = sides(Tf, w); assert x == y
    e = [rnd.randrange(1000) for _ in v.id]
    assert all(e[i]-e[v.r[i]]-e[v.t[i]]+e[v.r[v.t[i]]] == 0 for i in v.id)
    x, y = sides(f, v); bad += x != y
    x, y = sides(S, v); assert x == y
    if v.n < NM: S = T(S, v)
assert sum(S) == 3**NM                         # the mean of S_{n+1} over all strings is (3/2)^n
print('T preserves mass functions; (6.3) for random functions; (6.4) for S_n and for T f, f random: ok, n <= %d' % NM)
print('(6.4) fails for the random mass function f itself at %d of %d lengths' % (bad, NM+1))
v = V[6]; f = [2 if i >> 2 == 0 else 1 for i in v.id]
assert all(f[v.iota[i]] == f[i] for i in v.id)
x, y = sides(f, v); print('example of Proposition 6.2 at 111111: sides', x[0], y[0])
