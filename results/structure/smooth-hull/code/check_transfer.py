# Checks for Section 2 (exact discrepancy transfer), in exact rational arithmetic.
# Standard library only. Run: python3 -I check_transfer.py
from fractions import Fraction
from functools import lru_cache

def lo(s): return s + max(1, s // 3)                 # l(s)
def up(s): return s + -(-2 * s // 3) + 2              # u(s) = s + ceil(2s/3) + 2

def cellword(a, e, W):
    """Cylinder word of the cell (a, e, W): W is read as run lengths from site 0 (e=1) or site 1 (e=0)."""
    out = [] if e == 1 else [a]
    c = a if e == 1 else 3 - a
    for r in W:
        out += [c] * r; c = 3 - c
    if W[-1] == 1: out.append(c)                     # certify a final run of length 1
    return tuple(out)

def cells(Ws):
    return [(cellword(a, e, W), W) for W in Ws for a in (1, 2) for e in (0, 1) if e == 0 or W[0] == 2]

# ---- exact word table of nu = nu_sym from the cell recursion nu[cell(a,e,w)] = nu[w]/3 ----
@lru_cache(None)
def nu_table(L):
    if L == 1: return {(1,): Fraction(1, 2), (2,): Fraction(1, 2)}
    s = 1
    while lo(s) < L: s += 1
    t = {}
    for w, m in nu_table(s).items():
        for c, _ in cells([w]):
            assert len(c) >= L
            t[c[:L]] = t.get(c[:L], 0) + m / 3
    return t
def nu(word):
    return nu_table(len(word)).get(tuple(word), Fraction(0))

# ---- periodic laws ----
def periodic(words):
    """Uniform mixture of the orbit measures of the given cyclic words (equal lengths)."""
    def mass(x):
        x = tuple(x); tot = Fraction(0)
        for w in words:
            n = len(w)
            tot += Fraction(sum(1 for k in range(n) if all(w[(k + j) % n] == x[j] for j in range(len(x)))), n)
        return tot / len(words)
    return lru_cache(None)(mass)

def expand(p, c):
    out = []
    for r in p:
        out += [c] * r; c = 3 - c
    return out

def has_triple_cyclic(p):
    n = len(p); return any(p[k] == p[(k + 1) % n] == p[(k + 2) % n] for k in range(n))

def words_of(L):
    out = [()]
    for _ in range(L): out = [w + (a,) for w in out for a in (1, 2)]
    return out

def v(mu, s, ref=nu):
    return sum(abs(mu(w) - ref(w)) for w in words_of(s)) / 2

def T(mu, n):
    Ws = [(1,), (2,)]
    for _ in range(n): Ws = [c for c, _ in cells(Ws)]
    return sum(abs(mu(W) - nu(W)) for W in Ws) / 2, Ws

# nu sanity: depth-n cell masses are 1/(2*3^n), and the depth-n cells partition (total 1)
for n in range(4):
    _, Ws = T(lambda w: Fraction(0), n)
    assert len(Ws) == 2 * 3 ** n and all(nu(W) == Fraction(1, 2 * 3 ** n) for W in Ws)
print("nu: all depth-n cells have mass 1/(2*3^n) for n <= 3; nu[11] = %s, nu[121] = %s, nu[1212] = %s, nu[2121] = %s"
      % (nu((1, 1)), nu((1, 2, 1)), nu((1, 2, 1, 2)), nu((2, 1, 2, 1))))
for L in range(1, 9):
    tb = nu_table(L)
    assert sum(tb.values()) == 1
    assert all(m == nu(tuple(3 - a for a in w)) == nu(w[::-1]) for w, m in tb.items())   # C- and R-invariant
print("nu: word tables sum to 1 and are complement- and reversal-invariant for lengths 1..8")

# nu_sym against Dekking's formula mu[w] = 1/((1+|w^(n)|) 3^n), n the degree of w (w^(n) nonempty, w^(n+1) empty),
# with the finite derivative = run-length word with a first and a last entry equal to 1 deleted (convention as
# reconstructed here; mu[w] = 0 if some derivative has a run longer than 2).
def runs(w):
    r, c = [], 1
    for a, b in zip(w, w[1:]):
        if a == b: c += 1
        else: r.append(c); c = 1
    r.append(c); return r
def fin_der(w):
    r = runs(w)
    if max(r) > 2: return None
    if r[0] == 1: r = r[1:]
    if r and r[-1] == 1: r = r[:-1]
    return tuple(r)
def dekking(w):
    n, cur = 0, tuple(w)
    while True:
        nxt = fin_der(cur)
        if nxt is None: return Fraction(0)
        if not nxt: return Fraction(1, (1 + len(cur)) * 3 ** n)
        cur, n = nxt, n + 1
tot = 0
for L in range(1, 13):
    for w in words_of(L):
        assert dekking(w) == nu(w); tot += 1
print("nu agrees with Dekking's formula on all %d words of length 1..12" % tot)

ys = [(1, 2), (1, 2, 2), (1, 1, 2, 1), (1, 2, 2, 1, 2), (1, 1, 2, 1, 2, 2), (2, 1, 1, 2, 1, 2, 2), (1, 2, 1, 1, 2, 2, 1, 2)]
cases = 0
for y in ys:
    p = list(y) + [3 - a for a in y]                  # rho = orbit of y.ybar: complement invariant
    if has_triple_cyclic(p): continue
    rho = periodic([p])
    pp = p + p
    eta = periodic([expand(pp, 1), expand(pp, 2)])   # fair lift of rho
    assert rho((2,)) == Fraction(1, 2) and eta((2,)) == Fraction(1, 2)
    for s in range(1, 6):
        ws = [w for w in words_of(s)]
        for c, w in cells(ws):                        # cell mass = rho[w]/3
            assert eta(c) == rho(w) / 3, (y, c, w)
        assert lo(s) <= min(len(c) for c, w in cells(ws) if rho(w) > 0)
        assert max(len(c) for c, w in cells(ws) if rho(w) > 0) <= up(s)
        cellTV = sum(abs(eta(c) - nu(c)) for c, w in cells(ws)) / 2
        assert cellTV == v(rho, s)                   # exact: cell TV = v_s(rho)
        assert v(eta, lo(s)) <= v(rho, s) <= v(eta, up(s))
    for n in range(3):
        assert T(eta, n + 1)[0] == T(rho, n)[0]
    assert T(eta, 0)[0] == 0
    cases += 1
    print("rho = orbit of %-18s v_1..v_5(rho) = %s ; T_0..T_3(eta) = %s" % (
        "".join(map(str, p)), [str(v(rho, s)) for s in range(1, 6)], [str(T(eta, n)[0]) for n in range(4)]))
print("%d symmetric periodic rows (algebraic test; periodic laws are not on X): cell masses rho[w]/3, exact cell TV = v_s(rho), (2.1), T_{n+1}(eta) = T_n(rho): ok" % cases)

# symmetry of rho is needed: rho = orbit of 122 is not complement invariant
p = [1, 2, 2]; rho = periodic([p]); pp = p + p
eta = periodic([expand(pp, 1), expand(pp, 2)])
print("non-symmetric rho = orbit of 122: T_1(eta) = %s vs T_0(rho) = %s; v_2(eta) = %s vs v_1(rho) = %s"
      % (T(eta, 1)[0], T(rho, 0)[0], v(eta, 2), v(rho, 1)))

# growth of the iterates used in Corollary 2.3
x = 1; ls = [1]
for t in range(1, 41): x = lo(x); ls.append(x)
assert ls[2] == 3 and all(ls[t] >= 2 + (Fraction(4, 3)) ** (t - 2) for t in range(2, 41))
print("l^t(1), t = 0..12:", ls[:13], "; l^t(1) >= 2 + (4/3)^(t-2) for 2 <= t <= 40")
