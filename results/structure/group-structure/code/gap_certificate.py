"""Rigorous lower bounds on the odd gaps kappa_n of the walk by A^{+-1}, B^{+-1} on the
last-bit-odd functions on {0,1}^n   (NOTE.md, fact [E3] of §5.0).

Fact used: in the splitting by the first bit, A + A^-1 + B + B^-1 has zero diagonal blocks and the
off-diagonal blocks T, T^T, so 4 (1 - kappa_n) = largest singular value of
      T = rho(A) + rho(A^2) + rho(B)^T + rho(B^2)^T
on the last-bit-odd functions of level n-1.  For n >= 3 the group acts on the last two bits of level n-1 by
translations (asserted below), so this space splits into the functions even / odd in the second-to-last bit, and T
splits into two integer matrices T_+, T_- of size h = 2^(n-3) whose entries are signed permutation matrices on
level n-3.

Certificate for  T^T T <= (theta + eps) I:   an integer matrix Z (proposed by a floating Cholesky factor, which is
NOT trusted) and the exact integer identity
      2^64 (theta I - T^T T) = Z Z^T + E,      eps = max_i sum_j |E_ij| / 2^64      (Gershgorin).
Exactness: Z = 2^16 Z1 + Z0 with |Z0| <= 2^15; the three products Z1 Z1^T, Z1 Z0^T + Z0 Z1^T, Z0 Z0^T are computed by
BLAS in float64, which is exact because every partial sum is an integer of absolute value < 2^52 (asserted through
the row norms); the combination is done in int64 with asserted ranges.  For h <= 256 the same E is recomputed
with Python integers as a self-test.
"""
import sys
import time
from math import isqrt
import numpy as np
import scipy.sparse as sp
import scipy.linalg as sla
from scipy.sparse.linalg import eigsh

NMIN = int(sys.argv[1]) if len(sys.argv) > 1 else 2
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 14
SH = 20                      # theta = p / 2^SH
MARGIN = 2e-5                # relative margin above the floating estimate of sigma_max^2


def gens(n):
    """The permutations A = g_1 and B = g_2 of level n, where g_c(i, t) = (1 - i, g_{1+i}^c t).  Strings are coded as
    integers, first bit most significant; p[z] is the image of z."""
    A = np.array([0], dtype=np.int64)
    B = np.array([0], dtype=np.int64)
    for _ in range(n):
        h = len(A)
        A, B = np.r_[h + A, B], np.r_[h + A[A], B[B]]
    return A, B


def sector_perm(p, tau):
    """Signed permutation of level m-2 induced by the permutation p of level m on the functions
    (-1)^j F(u) (tau = 0) or (-1)^(i+j) F(u) (tau = 1), where (i, j) are the last two bits."""
    z = np.arange(0, len(p), 4)
    img = p[z]
    for k in range(1, 4):                       # the last two bits are translated
        assert np.array_equal(p[z + k], (img & ~3) | ((img & 3) ^ k))
    bit = (img ^ (img >> 1)) & 1 if tau else img & 1
    h = len(z)
    return sp.csr_matrix(((1 - 2 * bit).astype(np.int64), (img >> 2, np.arange(h))), shape=(h, h))


def T_matrix(n, tau):
    A, B = gens(n - 1)
    PA, PB = sector_perm(A, tau), sector_perm(B, tau)
    return (PA + PA @ PA + PB.T + (PB @ PB).T).tocsr()


def certify(n, tau):
    T = T_matrix(n, tau)
    h = T.shape[0]
    G = (T.T @ T).tocsr()                       # integer Gram matrix, |entries| <= 16
    G.sum_duplicates()
    assert G.dtype == np.int64 and abs(G - G.T).nnz == 0
    if G.nnz == 0:                              # T = 0 (n = 2): kappa_n = 1 exactly
        return dict(n=n, h=h, p=0, R=0, sroot=0, sig2=0.0, selftest=True)
    if h <= 1024:
        sig2 = float(np.linalg.eigvalsh(G.toarray().astype(float))[-1])
    else:
        sig2 = float(eigsh(G.astype(float), k=1, which='LA', tol=1e-11, v0=np.cos(np.arange(h) * 0.7 + 0.3),
                           return_eigenvectors=False)[0])
    p = int(np.ceil(sig2 * (1 + MARGIN) * 2 ** SH)) + 1          # theta = p / 2^SH
    theta = p / 2 ** SH
    C = -G.toarray().astype(np.float64)
    C[np.diag_indices(h)] += theta
    L = sla.cholesky(C, lower=True, overwrite_a=True, check_finite=False)   # proposal only
    del C
    L = np.tril(L)
    Z = np.rint(L * 2.0 ** 32)
    del L
    Z1 = np.rint(Z / 65536.0)
    Z0 = Z - 65536.0 * Z1
    del Z
    assert np.abs(Z0).max() <= 2 ** 15 and np.abs(Z1).max() < 2 ** 20
    n1 = float((Z1 * Z1).sum(axis=1).max())
    n0 = float((Z0 * Z0).sum(axis=1).max())
    assert max(n1, n0) < 2.0 ** 52            # => all partial sums in the products below are exact integers
    rowsum = np.zeros(h, dtype=np.int64)
    chunk = max(1, min(h, (1 << 25) // h))
    selftest = h <= 256
    if selftest:
        Zi = (Z1.astype(np.int64).astype(object) * 65536 + Z0.astype(np.int64).astype(object))
        Eo = (p * np.eye(h, dtype=np.int64).astype(object) - G.toarray().astype(object) * 2 ** SH) * 2 ** (64 - SH) - Zi @ Zi.T
        rs_exact = np.array([sum(abs(int(v)) for v in row) for row in Eo], dtype=object)
    for r0 in range(0, h, chunk):
        r1 = min(h, r0 + chunk)
        P11 = Z1[r0:r1] @ Z1[:r1].T
        P10 = Z1[r0:r1] @ Z0[:r1].T
        P10 += Z0[r0:r1] @ Z1[:r1].T
        P00 = Z0[r0:r1] @ Z0[:r1].T
        Cp = -(G[r0:r1, :r1].toarray()) * (1 << SH)
        Cp[np.arange(r1 - r0), np.arange(r0, r1)] += p
        U = Cp * (1 << (32 - SH)) - P11.astype(np.int64)
        V = P10.astype(np.int64)
        W = P00.astype(np.int64)
        assert np.abs(U).max() < 2 ** 28 and np.abs(V).max() < 2 ** 45 and np.abs(W).max() < 2 ** 46
        E = (U << 32) - (V << 16) - W          # = 2^64 C - Z Z^T on rows r0..r1-1, columns 0..r1-1
        Ea = np.abs(E)
        assert Ea.max() < 2 ** 46
        tri = np.triu_indices(r1 - r0, k=1)
        Ea[tri[0], r0 + tri[1]] = 0            # keep j <= i only
        rowsum[r0:r1] += Ea.sum(axis=1)
        col = Ea.sum(axis=0)
        col[r0:r1] -= Ea[np.arange(r1 - r0), np.arange(r0, r1)]
        rowsum[:r1] += col
    if selftest:
        assert all(int(a) == int(b) for a, b in zip(rowsum, rs_exact)), "self-test against Python integers failed"
    R = int(rowsum.max())
    num = p * 2 ** (64 - SH) + R               # sigma_max(T)^2 <= num / 2^64
    sroot = isqrt(num) + 1                     # sigma_max(T) <= sroot / 2^32,  lambda_n <= sroot / 2^34
    return dict(n=n, h=h, p=p, R=R, sroot=sroot, sig2=sig2, selftest=selftest)


print("# kappa_1 = 2 (V_1 is the sign character) and kappa_2 = 1 (T = 0 on V_1).  For n >= 3, two sectors tau = +, -.")
print("# Certified: kappa_n >= the printed bound (rounded down in the 6th decimal).  Exact self-test for h <= 256.")
print("#  n      h   theta*2^20 (+,-)       certified kappa_n >=   self-test")
for n in range(max(3, NMIN), NMAX + 1):
    t0 = time.time()
    cs = [certify(n, tau) for tau in (0, 1)]
    sroot = max(c['sroot'] for c in cs)
    lam_up = -((-sroot * 10 ** 6) // 2 ** 34)                               # ceil(lambda_n * 10^6)
    kap = 10 ** 6 - lam_up
    assert kap >= 94000                                                     # kappa_n >= 0.094
    print(f"{n:3d} {cs[0]['h']:6d}   {cs[0]['p']:9d} {cs[1]['p']:9d}   0.{kap:06d}"
          f"               {'ok' if cs[0]['selftest'] else '-'}", flush=True)
    print(f"#   n={n}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
print("ALL PASS")
