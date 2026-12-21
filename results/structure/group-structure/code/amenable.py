# Checks for Section 6 of NOTE.md (added in version 3). NumPy and the standard library only.
#  (a) the trial function of Proposition 6.4, in exact rational arithmetic;
#  (b) the constant of Remark 6.5;
#  (c) word identities of Section 6.2 on the actual action, at finite levels:
#      the hanging pair, the flip of f = [x, y], the power-flip identity (28) for k = 3..6;
#  (d) the identity (34) for the comparison group G' of Section 6.4.
import numpy as np
from fractions import Fraction as Fr

# ---------- (a) the trial function, exactly ----------
def trial():
    # coefficient vectors (on a, on c) of the values at positions -4..5
    F = [(Fr(1,25),0),(Fr(2,25),0),(Fr(1,5),0),(Fr(2,5),0),(1,0),
         (Fr(2,25),Fr(1,2)),(Fr(-2,25),Fr(1,2)),(Fr(-1,50),Fr(9,50)),(0,Fr(2,25)),(0,Fr(1,25))]
    F = [(Fr(a),Fr(c)) for a,c in F]
    M = [[Fr(1),Fr(1)],[Fr(1),Fr(3,2)]]          # summed parameter moments
    def form(u,v):                                 # sum over functions of (u.t)(v.t) = u^T M v
        return sum(u[i]*M[i][j]*v[j] for i in range(2) for j in range(2))
    D  = sum(form(f,f) for f in F)
    R1 = sum(form(F[i],F[i+1]) for i in range(len(F)-1))
    R2 = sum(form(F[i],F[i+2]) for i in range(len(F)-2))
    # v_0 = (f_0, f_1 + f_2) must equal t = (a, c)
    i0 = 4
    assert F[i0] == (1,0) and (F[i0+1][0]+F[i0+2][0], F[i0+1][1]+F[i0+2][1]) == (0,1)
    W = [[D-1, R1+R2-1],[R1+R2-1, 2*D+2*R1-Fr(3,2)]]
    detW = W[0][0]*W[1][1]-W[0][1]**2
    detM = M[0][0]*M[1][1]-M[0][1]**2
    J = [[0,1],[1,0]]
    def mm(X,Y): return [[sum(X[i][k]*Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    trWJMJ = sum(mm(mm(mm(W,J),M),J)[i][i] for i in range(2))
    print("D =", D, "=", float(D))
    print("R1 =", R1, " R2 =", R2)
    print("det W =", detW, "=", float(detW), " tr(WJMJ) =", float(trWJMJ))
    # Rayleigh quotient (N-1)/N * T/(2D), N = 2000 generations; T^2 = tr(WJMJ) + 2 sqrt(detW detM)
    N = 2000
    rho0 = Fr(8926,10000)
    T0 = rho0*2*D*N/(N-1)                         # need T >= T0
    lhs = (T0*T0 - trWJMJ)/2                       # need sqrt(detW detM) >= lhs
    assert lhs <= 0 or lhs*lhs <= detW*detM
    print("Rayleigh quotient >= 0.8926, so kappa_G <= 0.1074:", True)
    # floating value, for information
    T = (float(trWJMJ) + 2*(float(detW*detM))**0.5)**0.5
    print("Rayleigh quotient (float) = %.5f" % ((N-1)/N*T/(2*float(D))))

# ---------- (b) the conditional constant ----------
def conditional():
    c = 2*(1-3**0.5/2)/(29+3*65**0.5)
    print("conditional gap constant 2(1-sqrt3/2)/(29+3 sqrt65) = %.6f" % c)

# ---------- (c), (d): finite-level actions ----------
# index = first bit * 2^(n-1) + tail; composition right to left: (gh)(v) = g(h(v)).
def level(n):
    A = B = np.array([0])
    for _ in range(n):
        a = len(A)
        A, B = np.r_[a+A, B], np.r_[a+A[A], B[B]]
    return A, B
def level_prime(n):                    # A' = flip with sections (A', s)
    Ap = np.array([0]); S = np.array([0])
    for _ in range(n):
        a = len(Ap)
        Ap, S = np.r_[a+Ap, S], np.r_[a+np.arange(a), np.arange(a)]
    return Ap, S
def inv(g):
    r = np.empty_like(g); r[g] = np.arange(len(g)); return r
def W(*gs):
    r = np.arange(len(gs[0]))
    for g in gs: r = r[g]
    return r
def pw(g, k):
    if k < 0: g, k = inv(g), -k
    r = np.arange(len(g))
    while k:
        if k & 1: r = r[g]
        g = g[g]; k >>= 1
    return r
def comm(g, h): return W(g, h, inv(g), inv(h))
eq = np.array_equal
def sections(g):
    m = len(g)//2
    assert (g[:m] < m).all()
    return g[:m], g[m:]-m
def fixes_levels(g, j, n):             # g fixes every prefix of length j
    return eq(g >> (n-j), np.arange(2**n) >> (n-j))
def flip_at(g, j, n):                  # for g in St(j): F2 vector of flips of bit j over the length-j prefixes
    v = np.arange(0, 2**n, 2**(n-j))
    return ((g[v] >> (n-j-1)) & 1) != ((v >> (n-j-1)) & 1)

def words(n):
    A, B = level(n); Ai = inv(A)
    s = W(A, inv(B), A); x = W(Ai, B); y = W(s, x, s)
    return A, B, s, x, y

def hanging(nmax=14):
    for n in range(3, nmax+1):
        A, B, s, x, y = words(n)
        _, _, _, x1, y1 = words(n-1)
        X, Y = inv(x), inv(y); X1, Y1 = inv(x1), inv(y1)
        m1 = W(y, X, X, Y, Y, X, y, x); m2 = W(y, X, Y, Y, X, X, y, x)
        n1 = W(Y1, X1, X1, Y1, X1, Y1, x1, x1); n2 = W(Y1, X1, Y1, X1, X1, Y1, x1, x1)
        m1_1 = W(y1, X1, X1, Y1, Y1, X1, y1, x1); m2_1 = W(y1, X1, Y1, Y1, X1, X1, y1, x1)
        a, b = sections(m1); assert eq(a, m2_1) and eq(b, n1)
        a, b = sections(m2); assert eq(a, m1_1) and eq(b, n2)
        P = W(Y, X)
        if n >= 4:
            f = comm(x, y)
            assert fixes_levels(f, 3, n) and flip_at(f, 3, n).all()
            n1n = W(Y, X, X, Y, X, Y, x, x); n2n = W(Y, X, Y, X, X, Y, x, x)
            assert eq(W(n1n, inv(n2n)), W(P, comm(X, Y), inv(P)))
    print("hanging pair m1 = (m2, n1), m2 = (m1, n2); n1 n2^-1 = P[x^-1,y^-1]P^-1;"
          " f fixes 3 levels and flips bit 3 everywhere: levels 3..%d ok" % nmax)

def powerflip():
    for k in range(3, 7):
        n = 2*k+1
        A, B, s, x, y = words(n)
        for conv in (0, 1):
            g, h = pw(A, 2**k), pw(x, 2**(k-2))
            U = comm(g, h) if conv == 0 else W(inv(g), inv(h), g, h)
            assert fixes_levels(U, 2*k, n)
            fl = flip_at(U, 2*k, n)
            sup = np.nonzero(fl)[0]
            assert len(sup) == 16 and len(set(sup >> 4)) == 1
        print("k=%d: [A^(2^k), x^(2^(k-2))] fixes %d levels; its flip at bit %d is one cylinder"
              " of length %d with four free bits" % (k, 2*k, 2*k, 2*k-4))

def comparison():
    for k in range(3, 7):
        n = 2*k+2
        Ap, s = level_prime(n)
        xp = W(s, Ap)
        lhs = comm(pw(Ap, 2**k), pw(xp, 2**(k-2)))
        e = 2*k-4
        Ap1, s1 = level_prime(n-e); xp1 = W(s1, Ap1)
        c = comm(pw(Ap1, 4), xp1)
        rhs = np.arange(2**n); m = 2**(n-e)
        rhs[:m] = c                                  # insertion at the vertex 0^e
        assert eq(lhs, rhs) and not eq(c, np.arange(m))
    print("comparison group: [(A')^(2^k), (x')^(2^(k-2))] = insertion of [(A')^4, x'] at 0^(2k-4), k = 3..6")

trial()
conditional()
hanging()
powerflip()
comparison()
