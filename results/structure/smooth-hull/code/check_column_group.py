# Checks for Section 4: the column group G_k, the identities used, the five characters, the character
# identity on L, and the finite subgroup facts (F1)-(F3), and a periodic-base sanity check of the Dictionary. Standard library only.
# Run: python3 -I check_column_group.py
from collections import deque
from itertools import product

def act(g, w):
    """a_1 = sigma(a_1, a_2), a_2 = sigma(a_1^2, a_2^2): flip the top digit d, then apply a_d (g times) below."""
    if not w: return ()
    d, r = w[0], w[1:]
    for _ in range(g): r = act(d, r)
    return (3 - d,) + r

WS = {k: list(product((1, 2), repeat=k)) for k in range(1, 11)}
IDX = {k: {w: i for i, w in enumerate(WS[k])} for k in WS}
def gen(g, k): return tuple(IDX[k][act(g, w)] for w in WS[k])
def mul(p, q): return tuple(p[i] for i in q)            # p*q = apply q first, then p
def inv(p):
    r = [0] * len(p)
    for i, j in enumerate(p): r[j] = i
    return tuple(r)
def ident(k): return tuple(range(2 ** k))
def closure(gens, k):
    e = ident(k); seen = {e}; dq = deque([e])
    while dq:
        g = dq.popleft()
        for a in gens:
            h = mul(a, g)
            if h not in seen: seen.add(h); dq.append(h)
    return frozenset(seen)
def down(p, k, j):
    """image of a level-k element at level j (first j digits)."""
    return tuple(IDX[j][WS[k][p[IDX[k][w + (1,) * (k - j)]]][:j]] for w in WS[j])
def proj(p, k, i):
    """section at the top vertex i of an element fixing the top digit (level k -> level k-1)."""
    out = []
    for w in WS[k - 1]:
        img = WS[k][p[IDX[k][(i,) + w]]]
        assert img[0] == i
        out.append(IDX[k - 1][img[1:]])
    return tuple(out)
def fixes_top(p, k): return all(WS[k][p[IDX[k][w]]][0] == w[0] for w in WS[k])

def labelling(gens, vals, k, add, zero):
    """BFS labelling of <gens> with f(x g) = f(x) + f(g); returns dict, asserting consistency on every edge."""
    e = ident(k); f = {e: zero}; dq = deque([e])
    while dq:
        g = dq.popleft()
        for a, va in zip(gens, vals):
            h = mul(a, g); val = add(va, f[g])
            if h in f: assert f[h] == val, "not a homomorphism"
            else: f[h] = val; dq.append(h)
    return f
z4 = lambda a, b: (a + b) % 4
z2 = lambda a, b: (a + b) % 2
v2 = lambda a, b: ((a[0] + b[0]) % 2, (a[1] + b[1]) % 2)

# ---- orders (these are the groups K_n^{1,2} of MacAulay) ----
G = {}
for k in range(1, 7):
    G[k] = closure([gen(1, k), gen(2, k)], k)
print("|G_k|, k = 1..6:", [len(G[k]) for k in range(1, 7)])

# ---- wreath identities, levels 2..10 ----
for k in range(2, 11):
    a1, a2 = gen(1, k), gen(2, k); b1, b2 = gen(1, k - 1), gen(2, k - 1)
    u = mul(inv(a1), a2); v = mul(a2, inv(a1))
    assert fixes_top(u, k) and fixes_top(v, k)
    assert (proj(u, k, 1), proj(u, k, 2)) == (b1, b2) and (proj(v, k, 1), proj(v, k, 2)) == (b2, b1)
    assert mul(v, u) == mul(a1, a1)
    x = mul(inv(a2), mul(a1, a1)); assert mul(x, x) == ident(k)
print("u = (a1,a2), v = (a2,a1), vu = a1^2, (a2^-1 a1^2)^2 = 1: ok at levels 2..10")

# ---- level-2 labels: G_k -> G_2 = C2 x C2, a1 -> (1,0), a2 -> (0,1) ----
LAB = {k: labelling([gen(1, k), gen(2, k)], [(1, 0), (0, 1)], k, v2, (0, 0)) for k in range(2, 7)}
for k in range(2, 7): assert set(LAB[k]) == G[k]
MP = {k: frozenset(g for g in G[k] if LAB[k][g][0] == LAB[k][g][1]) for k in range(2, 7)}     # a1,a2 -> -1
MA1 = {k: frozenset(g for g in G[k] if LAB[k][g][0] == 0) for k in range(2, 7)}              # a1 -> -1, a2 -> +1
MA2 = {k: frozenset(g for g in G[k] if LAB[k][g][1] == 0) for k in range(2, 7)}              # a1 -> +1, a2 -> -1
PHI = {k: frozenset(g for g in G[k] if LAB[k][g] == (0, 0)) for k in range(2, 7)}
for k in range(2, 7): assert MP[k] == frozenset(g for g in G[k] if fixes_top(g, k))
# Prop 4.2 inputs
m3 = list(MP[3]); assert len(m3) == 4 and all(mul(g, g) == ident(3) for g in m3) and all(mul(g, h) == mul(h, g) for g in m3 for h in m3)
for k in range(3, 7):
    a1, a2 = gen(1, k), gen(2, k); u = mul(inv(a1), a2); v = mul(a2, inv(a1))
    assert closure([u, v], k) == MP[k]
    assert {proj(g, k, 1) for g in MP[k]} == G[k - 1]
print("M_P = stabiliser of the top digit = <u,v> at levels 3..6; M_P cap G_3 = C2 x C2; proj_1(M_P cap G_k) = G_(k-1)")

# ---- the five characters ----
k = 5
a1, a2 = gen(1, k), gen(2, k)
kap = labelling([a1, a2], [1, 2], k, z4, 0)                          # kappa_1: a1 -> i, a2 -> -1 (exponents of i)
r = a1; s = mul(a2, mul(a1, inv(a2)))
assert closure([r, s], k) == MA2[k]
nur = labelling([r, s], [0, 1], k, z2, 0)                           # nu_r: r -> +1, s -> -1
nus = labelling([r, s], [1, 0], k, z2, 0)                           # nu_s: r -> -1, s -> +1
g1, g2, g3 = a2, mul(a1, a1), mul(a1, mul(a2, inv(a1)))
assert closure([g1, g2, g3], k) == MA1[k]
tau2 = labelling([g1, g2, g3], [1, 1, 0], k, z2, 0)                 # tau^(2): (a2, a1^2, a1a2a1^-1) -> (-,-,+)
tau1 = labelling([g1, g2, g3], [0, 1, 1], k, z2, 0)                 # tau^(1): -> (+,-,-)
def factors(f, j):
    seen = {}
    for g, val in f.items():
        d = down(g, k, j)
        if seen.setdefault(d, val) != val: return False
    return True
assert factors(kap, 4) and not factors(kap, 3)
assert factors(nur, 4) and factors(nus, 4) and not factors(nur, 3)
assert factors(tau1, 3) and factors(tau2, 3)
assert all(kap[g] % 2 == 0 for g in MA1[k])                          # kappa_1 is +-1 on M_A1
assert {nur[mul(inv(a2), mul(g, a2))] for g in MA2[k] if nus[g] == 0} == {0}   # N_s = a2 N_r a2^-1
print("characters: kappa_1 on G_5 (factors through G_4, not G_3); nu_r, nu_s on M_A2 (through G_4, not G_3); "
      "tau^(1), tau^(2) on M_A1 (through G_3): homomorphisms, ok")

# ---- the identity on L = proj_1^{-1}(M_A1) cap M_P, checked on every element at level 6 ----
sgn = lambda e: 1 if e == 0 else -1
L6 = [h for h in MP[6] if proj(h, 6, 1) in MA1[5]]
for h in L6:
    p1, p2 = proj(h, 6, 1), proj(h, 6, 2)
    assert p2 in MA2[5]
    K1 = 1 if kap[p1] == 0 else -1
    assert K1 * sgn(nur[p2]) == sgn(tau2[p1]) and K1 * sgn(nus[p2]) == sgn(tau1[p1])
print("identity (4.1) on all %d elements of L cap G_6 (proj_2 lands in M_A2): ok" % len(L6))
A1, A2 = gen(1, 6), gen(2, 6); U = mul(inv(A1), A2); V = mul(A2, inv(A1))
rows = [("v", V), ("u^2", mul(U, U)), ("u v u^-1", mul(U, mul(V, inv(U))))]
expect = {"v": (a2, r), "u^2": (mul(a1, a1), mul(s, mul(s, mul(r, r)))), "u v u^-1": (g3, s)}
print("generator   kappa1(p1) nu_r(p2) nu_s(p2) tau2(p1) tau1(p1)")
for name, h in rows:
    p1, p2 = proj(h, 6, 1), proj(h, 6, 2)
    assert (p1, p2) == expect[name] and h in L6
    print("%-11s %+d         %+d       %+d       %+d       %+d" % (name, 1 if kap[p1] == 0 else -1, sgn(nur[p2]),
          sgn(nus[p2]), sgn(tau2[p1]), sgn(tau1[p1])))

# ---- subgroups and profiles ----
def subgroups(M, k):
    e = frozenset([ident(k)]); subs = {e}; dq = deque([e])
    while dq:
        H = dq.popleft()
        for g in M:
            if g not in H:
                NH = closure(list(H) + [g], k)
                if NH not in subs: subs.add(NH); dq.append(NH)
    return subs
def profiles(H, k):
    rem = set(range(2 ** k)); out = set()
    while rem:
        x = min(rem); orb = {g[x] for g in H}; rem -= orb
        sz = [len({WS[k][i][:j] for i in orb}) for j in range(1, k + 1)]
        p, pat = 1, ""
        for t in sz: pat += "F" if t == 2 * p else "L"; p = t
        out.add(pat)
    return out
def restrict(f, j):             # a character of level 5 that factors through level j, as a function on level j
    return {down(g, 5, j): val for g, val in f.items()}
kap4, nur4, nus4 = restrict(kap, 4), restrict(nur, 4), restrict(nus, 4)
tau1_3, tau2_3 = restrict(tau1, 3), restrict(tau2, 3)
tau1_4, tau2_4 = restrict(tau1, 4), restrict(tau2, 4)

S1 = [H for H in subgroups(MA1[4], 4) if not H <= PHI[4]]           # type-A1 subgroups at level 4
S2 = [H for H in subgroups(MA2[4], 4) if not H <= PHI[4]]           # type-A2 subgroups at level 4
summ = sorted({(len(H), tuple(sorted(profiles(H, 4)))) for H in S1})
print("level 4, type A1 subgroups:", len(S1), "; (order, profile set) classes:", summ)
f1 = [H for H in S1 if profiles(H, 4) == {"FLFL"}]
assert all(all(kap4[g] == 0 for g in H) for H in f1)
print("(F1) %d A1 subgroups with all profiles FLFL; all lie in ker kappa_1" % len(f1))
f2 = [H for H in S2 if profiles(H, 4) == {"FLFL"}]
assert all(all(nur4[g] == 0 for g in H) or all(nus4[g] == 0 for g in H) for H in f2)
print("(F2) %d A2 subgroups with all profiles FLFL; each lies in N_r or N_s" % len(f2))
S13 = [H for H in subgroups(MA1[3], 3) if not H <= PHI[3]]
f3 = [H for H in S13 if all(tau1_3[g] == 0 for g in H) or all(tau2_3[g] == 0 for g in H)]
assert f3 and all(profiles(H, 3) == {"FLL"} for H in f3)
f3b = [H for H in S1 if all(tau1_4[g] == 0 for g in H) or all(tau2_4[g] == 0 for g in H)]
assert f3b and all(all(p.startswith("FLL") for p in profiles(H, 4)) for H in f3b)
print("(F3) %d A1 subgroups at level 3 (%d at level 4) lie in ker tau^(1) or ker tau^(2); all have profiles FLL..."
      % (len(f3), len(f3b)))

# ---- sanity check of the Dictionary (Appendix A, Theorem A.6) on periodic base laws ----
# Not a proof. For a periodic y of minimal period p the Mackey group at level k is generated by the holonomy
# h = a_{y_{p-1}} ... a_{y_0} acting on {1,2}^k (the skew product is V_k(y, w) = (Sy, a_{y_0} w)).
# Orbit profiles (F iff |pi_j(O)| = 2|pi_{j-1}(O)|) are compared, as multisets, with the free/locked
# profiles of the actual lift tree; a periodic law is locked iff its minimal period is even.
import random
random.seed(20261219)

def primitive(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w[d:] + w[:d] == w: return w[:d]

def integrate(y, c, reps):
    out = []
    for _ in range(reps):
        for r in y: out += [c] * r; c = 3 - c
    return out

def lifts(y):                       # y primitive; ergodic lifts of the uniform law on its orbit
    if len(y) % 2: return [primitive(integrate(y, 1, 2))]                    # free: the fair lift
    return [primitive(integrate(y, 1, 1)), primitive(integrate(y, 2, 1))]   # locked: two graph lifts

def tree_profiles(y, k):
    paths = [("", y)]
    for _ in range(k):
        paths = [(pr + ("L" if len(z) % 2 == 0 else "F"), l) for pr, z in paths for l in lifts(z)]
    return sorted(pr for pr, _ in paths)

def orbit_profiles(y, k):
    def hol(w):
        for g in y: w = act(g, w)
        return w
    seen, profs = set(), []
    for w in WS[k]:
        if w in seen: continue
        O = [w]; seen.add(w); x = hol(w)
        while x != w: O.append(x); seen.add(x); x = hol(x)
        sizes = [len({o[:j] for o in O}) for j in range(k + 1)]
        profs.append("".join("F" if sizes[j] == 2 * sizes[j - 1] else "L" for j in range(1, k + 1)))
    return sorted(profs)

nb, ncomp, kinds = 0, 0, set()
for _ in range(3000):
    y = primitive([random.choice((1, 2)) for _ in range(random.randint(1, 12))])
    for k in range(1, 7):
        a, b = orbit_profiles(y, k), tree_profiles(y, k)
        assert a == b, (y, k, a, b)
        ncomp += len(a); kinds.update(a)
    nb += 1
print("Dictionary sanity check: %d random periodic bases, k = 1..6, %d components: orbit profiles = lift-tree "
      "profiles, 0 mismatches; %d distinct profiles seen" % (nb, ncomp, len(kinds)))
