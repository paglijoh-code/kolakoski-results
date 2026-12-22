# In the comments: column = ray of first letters; colour = first letter.
# Finite certificates for Theorem 4 of NOTE.md. Standard library only, exact (no floating point).
# Without arguments: the lines of the table in Section 1.2 except (S1), (Q) and (B), by a search over prefixes. About 15 s.
# With names from leaves.txt as arguments: these lines, at the prefixes and radii listed there. S1_22 S1_21: about 2 s;
# S1_1: about 4 minutes; B: about 20 minutes. sections.py does all of this in a second calculus.
#
# Vertices of the tree are reduced words in steps +1, +2 (cross a letter 1, 2 to the right) and -1, -2 (to the left), starting at a root
# cut with column x. The edge crossed by +c from v has mass S (c = 1) or L (c = 2) at the column of v; the edge crossed by -c from v is
# the edge +c that ends at v. One expansion: if the first colour at v is j, a step +c becomes c steps +j and a step -c becomes c steps
# -(3-j). The first colour at v is the first colour at the root, changed once for each step of v.
# Two exact identities are built in: L(y) = S(y) + S(g1^-1 g2 y), and d^2 = 1 for d = g2^-1 g1^2 (NOTE.md, Lemmas 4 and 5).
#
# For a prefix p of x of length D every instance of the hypothesis, at depths 0..D near the root, is pushed to depth D. There it says:
# "if all masses in A are bounded, so are all masses in B". We start from the edges of the 2 on the right of the root and close up.
# The prefix is closed if all edges of the 2 on the left are reached. This proves L_n(Cx) <= const L_n(x) for all x with prefix p, n > D.

import os, sys

def mul(w, s): return w[:-1] if w and w[-1] == -s else w+(s,)

def append(w, t):                              # reduced words in a = g1 and d (d^2 = 1); an integer k stands for a^k
    if t == 'd': return w[:-1] if w and w[-1] == 'd' else w+('d',)
    if w and w[-1] != 'd':
        k = w[-1]+t
        return w[:-1]+((k,) if k else ())
    return w+(t,)
memo = {(): ()}
def key(v):                                    # normal form of the group element of v, using g2 = g1^2 d
    if v not in memo:
        w = key(v[:-1])
        for t in {1: (1,), -1: (-1,), 2: ('d', 2), -2: (-2, 'd')}[v[-1]]: w = append(w, t)
        memo[v] = w
    return memo[v]

def edges(v, steps):                           # the 1-edges below a path, 2-edges split by the first identity
    E = set()
    for s in steps:
        t = v if s > 0 else mul(v, s)
        E.add(key(t))
        if abs(s) == 2: E.add(key(mul(mul(t, 2), -1)))
        v = mul(v, s)
    return frozenset(E)

def image(col, steps):
    out = []
    for s in steps:
        out += [col if s > 0 else col-3]*abs(s)
        col = 3-col
    return out
def down(v, steps, colours):                   # push a path down through the given colours of the root
    for c in colours:
        steps = image(c if len(v) % 2 == 0 else 3-c, steps)
        w = ()
        for s in image(c, v): w = mul(w, s)
        v = w
    return v, steps

def g(c, y):                                   # the crossing maps on finite colour strings
    if not y: return y
    u = y[1:]
    for _ in range(c): u = g(y[0], u)
    return (3-y[0],)+u
def ginv(c, y):
    if not y: return y
    u = y[1:]
    for _ in range(c): u = ginv(3-y[0], u)
    return (3-y[0],)+u
def column(v, y):
    for s in v: y = g(s, y) if s > 0 else ginv(-s, y)
    return y

def ball(v, r):
    B = {v}
    for _ in range(r): B |= {mul(w, s) for w in B for s in (1, 2, -1, -2)}
    return B

# hypothesis: (paths on the larger side, path on the smaller side, required first colours); a path is (start vertex, steps)
H = {
 'SC   S(z) <= c L(Cz)':                        ([((), (-2,))], ((), (1,)), ()),
 'FC   L(2v) <= M L(1v)':                       ([((), (1, 1))], ((), (2, 2)), ()),
 'FC   for v = 1... only':                      ([((), (1, 1))], ((), (2, 2)), (1,)),
 'FC   for v = 2... only':                      ([((), (1, 1))], ((), (2, 2)), (2,)),
 'CH   L(z) <= c(S(z)+L(Cz))':                  ([((), (1,)), ((), (-2,))], ((), (2,)), ()),
 'CH   for z = 21... only':                     ([((), (1,)), ((), (-2,))], ((), (2,)), (2, 1)),
 'OP   L(1x) <= E L(2Cx)':                      ([((), (2, 2))], ((), (-1, -1)), ()),
 'P1   L(1x) <= K L(1Cx)':                      ([((), (-1, -1))], ((), (1, 1)), ()),
 'P2   L(2x) <= K L(2Cx)':                      ([((), (-2, -2))], ((), (2, 2)), ()),
 'P3   L_n(z) <= K L_{n+1}(2Cz)':               ([((), (-2, -2))], ((), (2,)), ()),
 'N1   L_{n+1}(2g1^2u) <= K(S_n(u)+L_n(g1u))':  ([((), (1, 2))], ((1, 1), (2, 2)), ()),
 'N2   S(g2y) <= K(S(y)+L(Cy))':                ([((), (1,)), ((), (-2,))], ((2,), (1,)), ()),
}
KNOWN = [([((), (2, 2))], ((), (1, 1)), ()), ([((), (2,))], ((), (1,)), ())]      # Theorem 2, and S <= L

LISTED = {                                     # (SC) for z = 22..., 21..., 1... only; and a 1 against the block 221 across its cut
 'S1_22': ([((), (-2,))], ((), (1,)), (2, 2)),
 'S1_21': ([((), (-2,))], ((), (1,)), (2, 1)),
 'S1_1':  ([((), (-2,))], ((), (1,)), (1,)),
 'B':     ([((), (-2, -2, -1))], ((), (1,)), ()),
}

def closed(x, hyp, rad):
    D = len(x); clauses = set()
    for k in range(D+1):
        near = set()
        for s0 in ((-2,), (2,)):
            v, st = down((), s0, x[:k]); near.add(v)
            for s in st: v = mul(v, s); near.add(v)
        for v in set().union(*[ball(w, rad) for w in near]):
            col = column(v, x[k:])
            for q in (1, -1):                  # q = -1: the same statement at the ray C(column), read to the left
                y = col if q == 1 else tuple(3-c for c in col)
                for big, small, pre in [hyp]+KNOWN:
                    if y[:len(pre)] != pre: continue        # also skips vertices whose colours are not all known
                    P = []
                    for off, st in big+[small]:
                        h = v
                        for s in off: h = mul(h, q*s)
                        P.append(edges(*down(h, tuple(q*s for s in st), x[k:])))
                    clauses.add((frozenset().union(*P[:-1]), P[-1]))
    Z = set(edges(*down((), (2,), x))); T = edges(*down((), (-2,), x)); go = True
    while go and not T <= Z:
        go = False
        for A, B in clauses:
            if A <= Z and not B <= Z: Z |= B; go = True
    return T <= Z

RADIUS = {'SC': 1, 'FC': 1, 'FC1': 2, 'FC2': 2, 'CH': 1, 'CH2': 2, 'OP': 2, 'P1': 2, 'P2': 1, 'P3': 1, 'N1': 2, 'N2': 2}
def listed(name):
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'leaves.txt')) as f: w = [l.split() for l in f if l[0] != '#']
    leaves = [(tuple(map(int, p)), int(r)) for p, r in (e.split(':') for l in w if l[0] == name for e in l[1:])]
    P = [p for p, r in leaves]                 # a complete prefix code: no prefix of another, and the cylinders have total weight 1
    assert all(p == q or q[:len(p)] != p for p in P for q in P) and sum(2**(20-len(p)) for p in P) == 2**20
    bad = [''.join(map(str, p)) for p, r in leaves if not closed(p, LISTED[name], r)]
    print('%-5s %d prefixes  %s' % (name, len(P), 'PROVED' if not bad else 'NOT CLOSED '+' '.join(bad)), flush=True)

if __name__ == '__main__':
    if sys.argv[1:]:
        for name in sys.argv[1:]: listed(name)
        sys.exit()
    print('open prefixes after depth 1, 2, 3, ...  (0 = every ray is covered)')
    for (name, hyp), rad in zip(H.items(), RADIUS.values()):
        surv, trace = [()], []
        while surv and len(trace) < 8:
            surv = [p+(c,) for p in surv for c in (1, 2) if not closed(p+(c,), hyp, rad)]
            trace.append(len(surv))
        print('%-46s %s  %s' % (name, trace, 'PROVED' if not surv else 'NOT CLOSED'), flush=True)
