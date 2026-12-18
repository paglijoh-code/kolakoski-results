#!/usr/bin/env python3
"""Independent exact rerun of the boundary-graph NULL certificates for the PC tier-3 rules.

Written from scratch.
Everything that decides the verdict is exact:
  * arithmetic in Q(sqrt d) with Fraction coefficients, exact sign test;
  * real hulls of the GIFS attractor solved EXACTLY (policy iteration for the
    max/min Bellman system, then the fixed point is verified exactly; the
    Bellman map is a |kappa|-contraction, so the verified fixed point is the
    true hull);
  * 3-adic residue sets mod pi^R by monotone outer iteration (valid supersets);
  * spectral criterion certified by an exact positive vector u with
    theta*A*u < u (Collatz-Wielandt), theta = |kappa|_inf * mod_v(kappa).
Edge multiplicities count distinct maps f_i (not 0/1 adjacency).

usage: wcert.py RULE [RULE ...]   RULE like 11,111/12,211  (b = 2)
       wcert.py -f listfile        lines "Tname w00 w01 w10 w11 ..."
options: R=<int> (3-adic depth, default 6), b=<1|2>, -v (print graph)
"""
import sys, math
from fractions import Fraction as Fr
from itertools import product

# ---------------- Q(sqrt d) ----------------
class QF:
    __slots__ = ("a", "b")
    d = None
    def __init__(s, a, b=0):
        s.a = Fr(a); s.b = Fr(b)
    def __add__(s, o):
        o = o if isinstance(o, QF) else QF(o); return QF(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return QF(-s.a, -s.b)
    def __sub__(s, o):
        o = o if isinstance(o, QF) else QF(o); return QF(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return QF(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, QF) else QF(o)
        return QF(s.a * o.a + QF.d * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def norm(s): return s.a * s.a - QF.d * s.b * s.b
    def inv(s):
        n = s.norm(); assert n != 0
        return QF(s.a / n, -s.b / n)
    def __truediv__(s, o):
        o = o if isinstance(o, QF) else QF(o); return s * o.inv()
    def sign(s):
        a, b = s.a, s.b
        if b == 0: return (a > 0) - (a < 0)
        if a == 0: return (b > 0) - (b < 0)
        if (a > 0) == (b > 0): return 1 if a > 0 else -1
        return (1 if a > 0 else -1) if a * a > QF.d * b * b else (1 if b > 0 else -1)
    def __lt__(s, o): return (s - o).sign() < 0
    def __le__(s, o): return (s - o).sign() <= 0
    def __gt__(s, o): return (s - o).sign() > 0
    def __ge__(s, o): return (s - o).sign() >= 0
    def __eq__(s, o):
        o = o if isinstance(o, QF) else QF(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b))
    def __abs__(s): return s if s.sign() >= 0 else -s
    def f(s): return float(s.a) + float(s.b) * math.sqrt(QF.d)
    def conj(s): return QF(s.a, -s.b)
    def __repr__(s):
        if s.b == 0: return str(s.a)
        return "(%s%s%s*sqrt%d)" % (s.a, '+' if s.b > 0 else '-', abs(s.b), QF.d)

def qmax(xs):
    m = xs[0]
    for x in xs[1:]:
        if x > m: m = x
    return m
def qmin(xs):
    m = xs[0]
    for x in xs[1:]:
        if x < m: m = x
    return m

def squarefree_part(n):
    """n positive rational -> (f, d) with n = f^2 d, d squarefree int, f rational."""
    n = Fr(n); num, den = n.numerator * n.denominator, n.denominator  # n = num/den^2
    d, f = 1, 1
    m = num; p = 2
    while p * p <= m:
        while m % (p * p) == 0:
            m //= p * p; f *= p
        p += 1
    d = m
    return Fr(f, den), d

# ---------------- rule data ----------------
def parse(rule):
    A, B = rule.split('/'); w01, w02 = A.split(','); w11, w12 = B.split(',')
    return {(0, 1): w01, (0, 2): w02, (1, 1): w11, (1, 2): w12}

def setup(rule, b=2):
    w = parse(rule)
    L = {a: len(w[(0, a)]) for a in (1, 2)}
    assert all(len(w[(1, a)]) == L[a] for a in (1, 2)), "not phase-blind"
    bp = 3 - b
    ell = L[bp]; dl = L[b] - L[bp]
    N = {k: w[k].count(str(b)) for k in w}
    a0 = N[(0, bp)]; a1 = N[(0, b)] - a0; a2 = N[(1, bp)] - a0
    eps = N[(1, b)] - a0 - a1 - a2
    # rho: root in (0,1) of dl r^2 + (ell-a1-eps/2) r - (a0+a2/2) = 0
    B_ = Fr(ell - a1) - Fr(eps, 2); C_ = -(Fr(a0) + Fr(a2, 2))
    disc = B_ * B_ - 4 * dl * C_
    assert disc > 0
    f, d = squarefree_part(disc)
    if d == 1:
        rr = [r for r in ((-B_ + f) / (2 * dl), (-B_ - f) / (2 * dl)) if 0 < r < 1]
        return dict(rational=True, eps=eps, al=(a0, a1, a2), rho=rr, L=L)
    QF.d = d
    roots = [QF(-B_ / (2 * dl), sg * f / (2 * dl)) for sg in (1, -1)]
    rr = [r for r in roots if QF(0) < r < QF(1)]
    assert len(rr) == 1, roots
    rho = rr[0]
    assert (dl * rho * rho + B_ * rho + C_) == QF(0)
    kappa = QF(a1) + QF(Fr(eps, 2)) - dl * rho
    maps = []  # (target c, source a, t, label)
    for q in (0, 1):
        for a in (1, 2):
            ww = w[(q, a)]
            for r in range(len(ww)):
                t = QF(Fr(-a2 * q, 2)) + ww[:r].count(str(b)) - rho * r
                maps.append((int(ww[r]), a, t, (q, a, r)))
    return dict(rational=False, w=w, b=b, L=L, ell=ell, dl=dl, al=(a0, a1, a2), eps=eps,
                d=d, rho=rho, kappa=kappa, maps=maps)

# ---------------- exact hulls ----------------
def exact_hulls(S):
    kap, maps = S['kappa'], S['maps']
    neg = kap.sign() < 0
    # value iteration in floats to get a policy, then exact solve + verify
    kf = kap.f()
    lo = {1: -50.0, 2: -50.0}; hi = {1: 50.0, 2: 50.0}
    for _ in range(300):
        nlo, nhi = {}, {}
        for c in (1, 2):
            ims = [(kf * (hi[a] if neg else lo[a]) + t.f(), kf * (lo[a] if neg else hi[a]) + t.f())
                   for (cc, a, t, _) in maps if cc == c]
            nlo[c] = min(x for x, _ in ims); nhi[c] = max(y for _, y in ims)
        lo, hi = nlo, nhi
    # policy: for each c pick argmin/argmax map
    def pol(c, which):
        best, arg = None, None
        for idx, (cc, a, t, _) in enumerate(maps):
            if cc != c: continue
            if which == 'lo': v = kf * (hi[a] if neg else lo[a]) + t.f()
            else: v = kf * (lo[a] if neg else hi[a]) + t.f()
            if best is None or (v < best - 1e-12 if which == 'lo' else v > best + 1e-12):
                best, arg = v, idx
        return arg
    for attempt in range(20):
        P = {(c, wh): pol(c, wh) for c in (1, 2) for wh in ('lo', 'hi')}
        # unknowns: lo1, hi1, lo2, hi2 ; equations x = kap * y + t  (y chosen by sign)
        var = [(1, 'lo'), (1, 'hi'), (2, 'lo'), (2, 'hi')]
        idx = {v: i for i, v in enumerate(var)}
        M = [[QF(0)] * 4 for _ in range(4)]; rhs = [QF(0)] * 4
        for (c, wh) in var:
            i = idx[(c, wh)]; (_, a, t, _) = maps[P[(c, wh)]]
            src = (a, ('hi' if wh == 'lo' else 'lo') if neg else wh)
            M[i][i] = M[i][i] + 1; M[i][idx[src]] = M[i][idx[src]] - kap; rhs[i] = t
        X = solve_qf(M, rhs)
        sol = {v: X[idx[v]] for v in var}
        # verify Bellman equations exactly
        ok = True
        for c in (1, 2):
            los = [kap * (sol[(a, 'hi')] if neg else sol[(a, 'lo')]) + t for (cc, a, t, _) in maps if cc == c]
            his = [kap * (sol[(a, 'lo')] if neg else sol[(a, 'hi')]) + t for (cc, a, t, _) in maps if cc == c]
            if not (qmin(los) == sol[(c, 'lo')] and qmax(his) == sol[(c, 'hi')]): ok = False
        if ok:
            return {c: (sol[(c, 'lo')], sol[(c, 'hi')]) for c in (1, 2)}
        lo = {c: sol[(c, 'lo')].f() for c in (1, 2)}; hi = {c: sol[(c, 'hi')].f() for c in (1, 2)}
    raise RuntimeError("hull policy iteration failed")

def solve_qf(M, rhs):
    n = len(M); A = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(r for r in range(col, n) if not (A[r][col] == QF(0)))
        A[col], A[piv] = A[piv], A[col]
        inv = A[col][col].inv()
        A[col] = [x * inv for x in A[col]]
        for r in range(n):
            if r != col and not (A[r][col] == QF(0)):
                fac = A[r][col]; A[r] = [x - fac * y for x, y in zip(A[r], A[col])]
    return [A[i][n] for i in range(n)]

# ---------------- 3-adic place ----------------
def v3(fr):
    fr = Fr(fr)
    if fr == 0: return 10**9
    n, dd, v = fr.numerator, fr.denominator, 0
    while n % 3 == 0: n //= 3; v += 1
    while dd % 3 == 0: dd //= 3; v -= 1
    return v

class Place3:
    """place v above 3 of Q(sqrt d) at which kappa contracts."""
    PREC = 80
    def __init__(s, kappa, R):
        d = QF.d; s.R = R
        if d % 3 == 0:
            assert d == 3 or True
            s.kind = 'ram'
            # uniformizer pi = sqrt d (d=3k, k coprime to 3 since squarefree)
            s.mod_a = 3 ** ((R + 1) // 2); s.mod_b = 3 ** (R // 2)
        elif d % 3 == 1:
            s.kind = 'split'; P = 3 ** s.PREC
            # Hensel sqrt of d mod 3^PREC
            r = 1 if 1 * 1 % 3 == d % 3 else None
            r = 1
            for k in range(1, s.PREC):
                m = 3 ** (k + 1)
                # newton: r <- r - (r^2-d)/(2r)
                r = (r - (r * r - d) * pow(2 * r, -1, m)) % m
            assert (r * r - d) % P == 0
            cands = [r, (-r) % P]
            good = [c for c in cands if s._val_split(kappa, c) >= 1]
            assert len(good) == 1, [s._val_split(kappa, c) for c in cands]
            s.s = good[0]; s.P = P
        else:
            s.kind = 'inert'
        s.kappa_mod = s.module(kappa)

    def _val_split(s, z, root):
        P = 3 ** s.PREC
        e = max(0, -v3(z.a), -v3(z.b))
        A = z.a * 3 ** e; B = z.b * 3 ** e
        val = (A.numerator * pow(A.denominator, -1, P) + B.numerator * pow(B.denominator, -1, P) * root) % P
        if val == 0: return 10**9
        k = 0
        while val % 3 == 0: val //= 3; k += 1
        return k - e

    def module(s, z):
        """normalized module of multiplication by z on K_v (Haar scaling)."""
        if s.kind == 'split': return Fr(1, 3 ** s._val_split(z, s.s))
        if s.kind == 'ram': return Fr(1, 3) ** v3(z.norm())
        return Fr(1, 9) ** min(v3(z.a), v3(z.b))

    def residue(s, z):
        """residue of z mod pi^R if z in O_v, else None."""
        if s.kind == 'split':
            P = s.P; e = max(0, -v3(z.a), -v3(z.b))
            A = z.a * 3 ** e; B = z.b * 3 ** e
            val = (A.numerator * pow(A.denominator, -1, P) + B.numerator * pow(B.denominator, -1, P) * s.s) % P
            if e > 0:
                if val % 3 ** e != 0: return None
                val //= 3 ** e
            assert e < s.PREC - s.R - 5
            return val % 3 ** s.R
        if s.kind == 'ram':
            if v3(z.a) < 0 or v3(z.b) < 0: return None
            ra = z.a.numerator * pow(z.a.denominator, -1, s.mod_a) % s.mod_a
            rb = z.b.numerator * pow(z.b.denominator, -1, s.mod_b) % s.mod_b if s.mod_b > 1 else 0
            return (ra, rb)
        raise NotImplementedError

    def lift(s, r):
        return QF(r) if s.kind == 'split' else QF(r[0], r[1])

    def all_res(s):
        if s.kind == 'split': return set(range(3 ** s.R))
        return set(product(range(s.mod_a), range(s.mod_b)))

    def sub(s, r1, r2):
        if s.kind == 'split': return (r1 - r2) % 3 ** s.R
        return ((r1[0] - r2[0]) % s.mod_a, (r1[1] - r2[1]) % s.mod_b)

def residue_sets(S, pl):
    maps, kap = S['maps'], S['kappa']
    full = pl.all_res()
    Sres = {1: set(full), 2: set(full)}
    for it in range(200):
        new = {1: set(), 2: set()}
        for (c, a, t, _) in maps:
            for r in Sres[a]:
                new[c].add(pl.residue(kap * pl.lift(r) + t))
        if new == Sres: break
        Sres = new
    else:
        raise RuntimeError("residue iteration did not stabilise")
    return Sres

# ---------------- boundary graph ----------------
VCAP = 5000
def certify(rule, b=2, R=6, verbose=False, want_padic=None):
    S = setup(rule, b)
    if S['rational']: return dict(rule=rule, verdict='N/A rational rho', eps=S['eps'])
    if S['eps'] != 0: return dict(rule=rule, verdict='N/A eps!=0', eps=S['eps'])
    kap, maps = S['kappa'], S['maps']
    absk = abs(kap)
    if absk >= QF(1): return dict(rule=rule, verdict='no contraction', kappa=kap)
    nk = kap.norm()
    # incidence matrix and PF
    Minc = [[sum(1 for (cc, a, _, _) in maps if cc == c and a == s) for s in (1, 2)] for c in (1, 2)]
    tr = Minc[0][0] + Minc[1][1]; det = Minc[0][0] * Minc[1][1] - Minc[0][1] * Minc[1][0]
    pf = (tr + math.sqrt(tr * tr - 4 * det)) / 2
    mult_real = pf * absk.f()
    use_p = abs(round(mult_real) - mult_real) < 1e-9 and round(mult_real) > 1
    if want_padic is not None: use_p = want_padic
    pl = None; theta = absk
    if use_p:
        pl = Place3(kap, R)
        theta_mod = pl.module(kap)
        theta = absk * QF(theta_mod)
        if pl.kind == 'split':
            assert pl._val_split(kap, pl.s) == 1
        # all translations must be v-integral
        assert all(pl.residue(t) is not None for (_, _, t, _) in maps)
        Sres = residue_sets(S, pl)
        diff = {(a, ap): {pl.sub(r1, r2) for r1 in Sres[a] for r2 in Sres[ap]} for a in (1, 2) for ap in (1, 2)}
    H = exact_hulls(S)
    def alive_test(a, ap, z):
        lo = H[a][0] - H[ap][1]; hi = H[a][1] - H[ap][0]
        if z < lo or z > hi: return False
        if pl is not None:
            r = pl.residue(z)
            if r is None or r not in diff[(a, ap)]: return False
        return True
    # start vertices
    starts = []
    kmax = int(math.ceil(max(H[1][1].f(), H[2][1].f()) - min(H[1][0].f(), H[2][0].f()))) + 2
    for a in (1, 2):
        for ap in (1, 2):
            for k in range(-kmax, kmax + 1):
                if a == ap and k == 0: continue
                if alive_test(a, ap, QF(k)): starts.append((a, ap, QF(k)))
    into = {c: [m for m in maps if m[0] == c] for c in (1, 2)}
    V = {}; order = []; edges = {}
    stack = list(starts)
    for v in starts:
        if v not in V: V[v] = len(order); order.append(v)
    selfhit = False
    while stack:
        v = stack.pop(); (a, ap, z) = v
        succ = {}
        for (_, si, ti, _) in into[a]:
            for (_, sj, tj, _) in into[ap]:
                zp = (tj + z - ti) / kap
                if not alive_test(si, sj, zp): continue
                vp = (si, sj, zp)
                if si == sj and zp == QF(0): selfhit = True
                succ.setdefault(vp, set()).add(ti)   # distinct maps f_i (source si fixed by vp)
                if vp not in V:
                    V[vp] = len(order); order.append(vp); stack.append(vp)
        edges[v] = {vp: len(ts) for vp, ts in succ.items()}
        if len(V) > VCAP: return dict(rule=rule, verdict='too many vertices')
    nV = len(order)
    # prune dead vertices
    alive = set(order)
    changed = True
    while changed:
        changed = False
        for v in list(alive):
            if not any(vp in alive for vp in edges[v]):
                alive.remove(v); changed = True
    # restrict to vertices reachable from alive starts
    reach = set(); st = [v for v in starts if v in alive]
    while st:
        v = st.pop()
        if v in reach: continue
        reach.add(v)
        st.extend(vp for vp in edges[v] if vp in alive and vp not in reach)
    R_ = sorted(reach, key=lambda v: V[v]); ix = {v: i for i, v in enumerate(R_)}
    n = len(R_)
    A = [[0] * n for _ in range(n)]
    A01 = [[0] * n for _ in range(n)]
    for v in R_:
        for vp, m in edges[v].items():
            if vp in reach:
                A[ix[v]][ix[vp]] += m; A01[ix[v]][ix[vp]] = 1
    import numpy as np
    sr = max(abs(np.linalg.eigvals(np.array(A, dtype=float)))) if n else 0.0
    sr01 = max(abs(np.linalg.eigvals(np.array(A01, dtype=float)))) if n else 0.0
    crit = theta.f() * sr
    # exact certificate
    cert = False
    if n == 0:
        cert = True
    elif crit < 1:
        # rational c with theta < c and c*sr < 1
        cf = theta.f() * (1 + (1 / crit - 1) / 2)
        c = Fr(cf).limit_denominator(10**6)
        if QF(c) > theta and float(c) * sr < 1:
            # solve (I - cA) u = 1 exactly
            Mx = [[(Fr(1) if i == j else Fr(0)) - c * A[i][j] for j in range(n)] for i in range(n)]
            u = solve_fr(Mx, [Fr(1)] * n)
            if u is not None and all(x > 0 for x in u):
                # theta*A u < u : check exactly in Q(sqrt d)
                ok = True
                for i in range(n):
                    Au = sum(A[i][j] * u[j] for j in range(n))
                    if not (theta * QF(Au) < QF(u[i])): ok = False; break
                cert = ok
    verdict = 'NULL' if (cert and not selfhit) else ('OVERLAP(selfhit)' if selfhit else 'OVERLAP/undecided')
    res = dict(rule=rule, b=b, al=S['al'], d=S['d'], rho=S['rho'], kappa=kap, Nk=nk,
               place=(pl.kind if pl else 'real'), theta=theta, mult_real=mult_real,
               hulls=H, starts=len(starts), V=nV, alive=len(alive), reach=n, sr=sr, sr01=sr01,
               crit=crit, selfhit=selfhit, cert=cert, verdict=verdict,
               multi_edges=sum(1 for i in range(n) for j in range(n) if A[i][j] > 1))
    if pl is not None:
        res['Sres'] = (len(Sres[1]), len(Sres[2]))
        # generation of O_v by {1, rho_v}
        if pl.kind == 'ram': res['gen_ok'] = v3(S['rho'].b) == 0 and v3(S['rho'].a) >= 0
        else: res['gen_ok'] = True
        res['mod_kappa'] = pl.module(kap)
    if verbose:
        res['graph'] = (R_, A)
    return res

def solve_fr(M, rhs):
    n = len(M); A = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        if piv is None: return None
        A[col], A[piv] = A[piv], A[col]
        inv = 1 / A[col][col]; A[col] = [x * inv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]; A[r] = [x - fac * y for x, y in zip(A[r], A[col])]
    return [A[i][n] for i in range(n)]

def fmt(r):
    if 'crit' not in r: return "%s %s" % (r['rule'], r['verdict'])
    s = ("%s b=%d al=%s d=%d rho=%r kappa=%r=%.4f N(k)=%s place=%s theta=%.4f multR=%.4f "
         "hull1=[%.6f,%.6f] hull2=[%.6f,%.6f] starts=%d V=%d alive=%d reach=%d sr=%.6f sr01=%.6f "
         "multiedges=%d crit=%.6f selfhit=%d exactcert=%s"
         % (r['rule'], r['b'], r['al'], r['d'], r['rho'], r['kappa'], r['kappa'].f(), r['Nk'], r['place'],
            r['theta'].f(), r['mult_real'], r['hulls'][1][0].f(), r['hulls'][1][1].f(),
            r['hulls'][2][0].f(), r['hulls'][2][1].f(), r['starts'], r['V'], r['alive'], r['reach'],
            r['sr'], r['sr01'], r['multi_edges'], r['crit'], r['selfhit'], r['cert']))
    if 'Sres' in r: s += " |S|=%s gen_ok=%s mod(kappa)=%s" % (r['Sres'], r['gen_ok'], r['mod_kappa'])
    return s + " => " + r['verdict']

if __name__ == '__main__':
    args = sys.argv[1:]; R = 6; b = 2; verbose = False; rules = []
    i = 0
    while i < len(args):
        x = args[i]
        if x.startswith('R='): R = int(x[2:])
        elif x.startswith('b='): b = int(x[2:])
        elif x == '-v': verbose = True
        elif x == '-f':
            i += 1
            for line in open(args[i]):
                p = line.split()
                if len(p) >= 5: rules.append((p[0], "%s,%s/%s,%s" % tuple(p[1:5])))
        else: rules.append(('', x))
        i += 1
    for name, rule in rules:
        r = certify(rule, b=b, R=R, verbose=verbose)
        print(name, fmt(r), flush=True)
        if verbose and 'graph' in r:
            R_, A = r['graph']
            for k, v in enumerate(R_): print("   v%d (%d,%d,%r) ~ %.6f" % (k, v[0], v[1], v[2], v[2].f()))
            for k, row in enumerate(A):
                print("   v%d ->" % k, ", ".join(("v%d" % j) + ("x%d" % m if m > 1 else "") for j, m in enumerate(row) if m))
