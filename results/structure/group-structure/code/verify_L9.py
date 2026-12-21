from fractions import Fraction as Q
from math import gcd

# First bit is least significant. Return (image, section character).
def letter(c, x, d):
    if d == 0:
        return 0, c
    b, y, m = x % 2, x // 2, 0
    for _ in range(c):
        y, k = letter(1 + b, y, d - 1)
        m += k
    return 2*y + 1 - b, m

X = tuple(range(512))
V = tuple(range(128))
def action(word):
    p, b = [], []
    for x in X:
        m = 0
        for c in reversed(word):
            x, k = letter(c, x, 9)
            m += k
        p.append(x)
        b.append(m)
    return tuple(p), tuple(b)

def prod(g,h):
    p,a = g
    q,b = h
    return tuple(p[j] for j in q), tuple(a[j]+b[i] for i,j in enumerate(q))

def inv(g):
    p,b = g
    q = [0]*512
    for i,j in enumerate(p):
        q[j] = i
    return tuple(q), tuple(-b[i] for i in q)

# Schreier transversal indexed by the permutation of level seven.
gens = [action((2,2,2,2)), action((1,2,2,2,1))]
todo, trans, rows = [V], {V: (X,(0,)*512)}, []
for p in todo:
    for g in gens:
        z = prod(g,trans[p])
        t = tuple(z[0][i]%128 for i in V)
        if t not in trans:
            todo.append(t)
            trans[t] = z
        else:
            rows.append(prod(inv(trans[t]),z))
assert len(todo) == 16 and len(rows) == 17

# Recover depth-seven characters from those two levels down.
def down(b):
    y = [sum(b[i::128]) for i in V]
    assert all(z%9 == 0 for z in y)
    return tuple(z//9 for z in y)

def rank(vecs):
    basis = {}
    for c in vecs:
        v = list(map(Q,c))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = [z/v[j] for z in v]
                break
            v = [x-v[j]*y for x,y in zip(v,basis[j])]
    return len(basis)

cols = list(zip(*(down(b) for p,b in rows)))
def primitive(c):
    u = gcd(*c)
    assert u
    if next(v for v in c if v) < 0:
        u = -u
    return tuple(v//u for v in c)

for i in V:
    pairs = {((a+b)%2, a%2) for a,b in zip(cols[i], cols[i^64])}
    assert len(pairs - {(0,0)}) >= 2
assert rank(cols) == 15
left = {primitive(c) for c in cols[::2]}
right = {primitive(c) for c in cols[1::2]}
assert (len(left), len(right), len(left & right)) == (52, 52, 0)

# Evaluations on squares and commutators in the Frattini subgroup.
B = [prod(g,g)[1] for g in rows]
for i,g in enumerate(rows):
    for h in rows[:i]:
        B.append(prod(prod(g,h),inv(prod(h,g)))[1])
C = list(zip(*B))
for i in V:
    for j in range(i):
        if primitive(cols[i]) == primitive(cols[j]):
            assert rank(C[i::128]+C[j::128]) > 3
print("OK: index 16, 128 surjections, rank 15, 128 distinct kernels")
