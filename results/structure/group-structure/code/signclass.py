# Python 3 and NumPy only. Checks the computations stated in Section 5 of NOTE.md.
# Run: OPENBLAS_NUM_THREADS=1 python3 -I signclass.py   (about a minute)
#
# A tower level is (S, X, tau, u): the matrices of s, x and of the involution tau on the
# last-bit-odd space H_n = V_{n+1}, and the raw induced sign vector u (before harmonic
# projection). Level 0 is S = -1, X = tau = 1, u = 1. The lift is (6) of the note:
#   S' = swap, X' = diag(SX, SX^2), tau' = diag(S tau, S tau), u' = (S u, S(I + X) u).
import numpy as np
from fractions import Fraction as F
from math import pi, cos, sin

I = np.eye


def diag(a, b):
    z = np.zeros_like(a)
    return np.block([[a, z], [z, b]])


def lift(tower):
    s, x, t, v = tower
    n = len(s)
    a = s @ x
    b = a @ x
    q = I(n, dtype=s.dtype)
    z = 0 * q
    j = s @ t
    return np.block([[z, q], [q, z]]), diag(a, b), diag(j, j), np.r_[s @ v, s @ v + a @ v]


def bottom(dtype=float):
    return (-I(1, dtype=dtype), I(1, dtype=dtype), I(1, dtype=dtype), np.ones(1, dtype=dtype))


# ---- affine maps g = (linear part, translation); the cocycle with beta(s)=0, beta(x)=u ----
def mul(g, h):
    a, b = g
    c, d = h
    return (a @ c, b + a @ d)


def inv(g):
    a, b = g
    return (a.T, -a.T @ b)


def comm(g, h):
    return mul(mul(g, h), mul(inv(g), inv(h)))


def relations(s, x, u, number):
    """Translation parts of theta^i [r, t], i = 0..number-1, for the cocycle beta(x) = u.
    theta(x) = x^-1 y, theta(y) = y x^-1, with y = s x s. u may be a matrix of columns."""
    a = (x, u)
    b = (s @ x @ s, s @ u)
    for _ in range(number):
        U = mul(mul(a, inv(b)), a)
        V = mul(mul(b, inv(a)), b)
        c = comm(mul(U, U), mul(V, V))
        yield c[1]
        a, b = mul(inv(a), b), mul(b, inv(a))


# ---- exact rank modulo a prime, incremental ----
PRIME = 1000003


class Echelon:
    def __init__(self, ncols):
        self.rows = []      # (pivot column, row normalised to 1 at the pivot)
        self.ncols = ncols

    def add(self, block):
        a = np.asarray(block, dtype=np.int64) % PRIME
        for c, r in self.rows:
            col = a[:, c:c + 1]
            if col.any():
                a = (a - col * r) % PRIME
        while a.shape[0]:
            nz = np.flatnonzero(a.any(axis=0))
            if len(nz) == 0:
                break
            c = nz[0]
            i = np.flatnonzero(a[:, c])[0]
            r = (a[i] * pow(int(a[i, c]), -1, PRIME)) % PRIME
            self.rows.append((c, r))
            a = np.delete(a, i, axis=0)
            a = (a - a[:, c:c + 1] * r) % PRIME

    def nullity(self):
        return self.ncols - len(self.rows)


def dimension_law(nmax=9):
    print("[1] Theorem 5.2, (11): dim K_{n,d} for d = 0..n-2, exact rank modulo", PRIME)
    row = bottom(np.int64)
    for n in range(1, nmax + 1):
        row = lift(row)
        if n < 2:
            continue
        s, x, t, u = row
        N = len(s)
        e = I(N, dtype=np.int64)
        ech = Echelon(N)
        ech.add(np.vstack([e - x @ t, (e + s) @ (e - x.T)]))   # Theta-fixed, harmonic
        dims = [ech.nullity()]
        for r in relations(s, x, e, n - 2):
            assert np.all(r @ u == 0)                          # the sign class satisfies them
            assert np.abs(r).max() <= 2
            ech.add(r)
            dims.append(ech.nullity())
        assert dims == [2 ** (n - 2 - d) for d in range(n - 1)]
        print("  n =", n, "dims", dims)


# ---- Theorem 5.3: the two-reflection plane ----
def metrics(row):
    s, x, t, u = row
    n = len(u)
    # harmonic projection: remove gradients of S-even, tau-odd primitives (enough for Theta-fixed u)
    c = (I(n) - x) @ (I(n) + s) @ (I(n) - t) / 4
    h = u - c @ np.linalg.lstsq(c, u, rcond=1e-11)[0]
    assert np.linalg.norm((I(n) + s) @ (h - x.T @ h)) < 1e-8
    assert np.linalg.norm(h - x @ t @ h) < 1e-8
    return h @ h / n, (h - s @ h) @ (h - s @ h) / (4 * (h @ h))


def window(z, d):
    out = []
    for i in range(d + 1):
        out.append(metrics(z))
        if i < d:
            z = lift(z)
    a = np.array(out)
    return np.stack([a[1:, 0] / a[:-1, 0], a[:-1, 1]], axis=1)   # (rho, p) per step


def plane(m):
    eta = pi / 2 ** m
    return (np.diag([1., -1.]),
            np.array([[cos(2 * eta), sin(2 * eta)], [sin(2 * eta), -cos(2 * eta)]]),
            I(2), np.array([cos(eta), sin(eta)]))


def obstruction():
    print("[2] Theorem 5.3: two-reflection plane")
    control = window((I(1), I(1), I(1), np.ones(1)), 8)
    vals = window(plane(11), 8)
    print("  control, 8 steps: min rho %.6f  max p %.6f" % (control[:, 0].min(), control[:, 1].max()))
    print("  eta = pi/2^11, 8 steps: min rho %.6f  max p %.6f  (rho > 9/4: %s, p < 1/5: %s)"
          % (vals[:, 0].min(), vals[:, 1].max(), vals[:, 0].min() > 2.25, vals[:, 1].max() < .2))
    assert vals[:, 0].min() > 2.25 and vals[:, 1].max() < .2
    m = 7
    eta = pi / 2 ** m
    w = np.exp(4j * eta)
    c = np.exp(3j * eta) - np.exp(1j * eta)
    target = abs(2 * (1 - w ** -6) * (1 + w ** 3) * (1 - w + w ** 2) * c)
    z = plane(m)
    for j in range(6):
        s, x, t, u = z
        rs = list(relations(s, x, u, j + 2))
        err = max(np.linalg.norm(r) for r in rs[:-1])
        first = np.linalg.norm(rs[-1][:2])
        assert err < 2e-10 and abs(first - target) < 2e-10
        print("  eta = pi/2^7, %d lifts: theta^i[r,t] vanish for i <= %d (residual %s 1e-10); |slot 0 of theta^%d[r,t]| = %.10f"
              % (j, j, "<", j + 1, first))
        z = lift(z)
    print("  |(13)| =", "%.10f" % target)


# ---- Theorem 5.6: rational constants ----
def constants():
    print("[3] Theorem 5.6: rational constants")
    c = F(0)
    assert F(1582, 1000) ** 2 > F(5, 2) and F(1458, 1000) ** 2 > F(17, 8)
    for j in range(5):
        c = F(2, 3) * (F(1582, 1000) * c + F(1458, 1000) * 2 ** j)
    k = F(343, 2000)
    assert c < F(3157, 100) and F(2, 3) ** 5 + c / 800 < k
    e5, e6 = F(1, 25), F(2, 25)
    p = (k * k + e5 * e5 / 4) / (1 - e5 * e5)
    g = F(5, 3) * k + e6
    assert g == F(439, 1200)   # gamma_6 < (5/3) gamma_5 + 2 d_5 <= this
    rho = F(5, 2) - (F(439, 1200) ** 2 + e6 * e6 / 2) / (1 - F(5, 4) * e6 * e6)
    assert p == F(9173, 307200) and p < F(3, 100)
    assert rho == F(3373871, 1428480) and rho > F(236, 100)
    print("  c_5 =", c, "< 31.57;  gamma_5 bound 343/2000;  p bound", p, "< 3/100;  rho bound", rho, "> 2.36")


# ---- identities (17), (18) of Lemma 5.5 ----
def identities():
    rng = np.random.default_rng(1369)
    r = bottom()
    err = 0.
    for _ in range(1, 8):
        r = lift(r)
        s, x, t, _u = r

        def C(z): return (z - s @ x @ z, z - s @ x @ x @ z)
        def D(z): return z - x @ z
        def P(z): return (z + s @ z) / 2
        def ip(v, w): return v @ w / len(v)
        for _k in range(25):
            f, z = rng.normal(size=(2, len(s)))
            u0, u1 = C(f)
            a, b = s @ u0, s @ u1
            d = P(z)
            v0, v1 = C(d)
            lhs = ip(f, v0 + v1) / 2 - 1.5 * ip(P(f), D(d))
            rhs = ip(a + x.T @ (3 * a - b), D(d)) / 4
            err = max(err, abs(lhs - rhs))
            v0, v1 = C(z)
            h = P(f)
            lhs = ip(h - 5 * f / 3, v0) / 2 + ip(h + s @ x @ h - 5 * f / 3, v1) / 2
            r0 = 5 * a - x @ a + 4 * x.T @ a + b - 4 * x.T @ b
            r1 = 5 * a - 2 * x @ a + 3 * x.T @ a + 2 * b - 3 * x.T @ b
            rhs = -(ip(s @ r0, v0) + ip(s @ r1, v1)) / 12
            err = max(err, abs(lhs - rhs))
    assert err < 1e-12
    print("[4] identities (17) and (18) on levels 1-7, random vectors: max error < 1e-12:", err < 1e-12)


# ---- minimum angles, kappa, the matrix test ----
def directedmin(s, x):
    a = s @ x
    n = (a + a @ x) / 2
    g = np.linalg.inv(I(len(n)) - n)
    return 1 / np.linalg.eigvalsh(g + g.T)[-1]


def angles(nmax=12, nullmax=9):
    print("[5] Section 5.4: minimum angle a_n (directed walk), kappa_n, s_min(97I - 100 Psi) on H_{n-1}")
    r = bottom()
    for n in range(1, nmax + 1):
        s, x, t, u = r
        a = s @ x
        b = a @ x
        psi = (a + b) / 2
        e = I(len(s))
        an = directedmin(s, x)
        kappa = np.linalg.eigvalsh(e - (psi + psi.T) / 2)[0]
        smin = np.linalg.svd(97 * e - 100 * psi, compute_uv=False)[-1]
        assert an >= kappa / 2 - 1e-12
        assert (an >= .03) == (smin >= 3)
        assert abs(np.linalg.svd((1 - an) * e - psi, compute_uv=False)[-1] - an) < 1e-9
        r = lift(r)
        extra = ""
        if n <= nullmax:   # independent check: minimum of p over K_n from a null space
            s2, x2, t2, _ = r
            e2 = I(len(s2))
            _, w, v = np.linalg.svd(np.vstack((e2 - x2 @ t2, (e2 + s2) @ (e2 - x2.T))), full_matrices=False)
            h = v[w < 1e-9].T
            pmin = np.linalg.svd((h - s2 @ h) / 2, compute_uv=False)[-1] ** 2
            assert abs(pmin - an) < 1e-10
            extra = "  (null-space check agrees to 1e-10)"
        print("  n = %2d  a_n = %.6f  kappa_n = %.6f  s_min = %.5f%s" % (n, an, kappa, smin, extra))


# ---- Remark 5.10: the three-level dihedral example, exact ----
def dihedral():
    print("[6] Remark 5.10: dihedral pair, cos = 55/73: (97I-50(A+B))^T(97I-50(A+B)) - 9I, exact pivots")

    def eye(n):
        return np.array([[F(int(i == j)) for j in range(n)] for i in range(n)], dtype=object)
    s = np.array([[F(1), F(0)], [F(0), F(-1)]], dtype=object)
    x = np.array([[F(55, 73), F(-48, 73)], [F(48, 73), F(55, 73)]], dtype=object)
    for j in range(4):
        a = s @ x
        b = a @ x
        w = 97 * eye(len(a)) - 50 * (a + b)
        h = w.T @ w - 9 * eye(len(a))
        positive = True
        for r in range(len(a)):
            v = h[r, r]
            assert v != 0
            if v < 0:
                positive = False
                break
            c = h[r + 1:, r].copy()
            h[r + 1:, r + 1:] = h[r + 1:, r + 1:] - np.outer(c, c) / v
        assert positive == (j < 3)
        print("  depth", j, "positive definite:", positive,
              " minimum angle (directed walk) %.7f" % directedmin(s.astype(float), x.astype(float)))
        z = np.zeros_like(s)
        e = eye(len(a))
        s, x = np.block([[z, e], [e, z]]), np.block([[a, z], [z, b]])


if __name__ == "__main__":
    dimension_law()
    obstruction()
    constants()
    identities()
    angles()
    dihedral()
    print("signclass: all checks passed")
