"""Checks for Theorem A and for the control {2,4}.  Python 3 with NumPy; a few seconds.

Part 1 does not use the proof: X_0, ..., X_3 are built from lists of forbidden words, the site laws pi_h are
computed as Markov laws on words, pi_{h+1} is conditioned on a run start, run lengths are listed, and the relative
entropies of n-letter words are summed over all words.
Part 2 computes the entropies H_h for h <= 10 from the phase matrices and compares with Part 1.
Part 3 is the control {2,4}.  Everything is floating point (numerical), except lengths and phases."""
import itertools, math
import numpy as np

# forbidden words of X_1, X_2, X_3 (Fedou and Fici, Table 1)
F = [[], ['111', '222']]
F.append(F[1] + ['21212', '12121', '112211', '221122'])
F.append(F[2] + ['11211211', '22122122', '212212212', '121121121', '2121122121', '1212211212', '1122121122', '2211212211'])
ORDER = [1, 2, 5, 9]                              # the shift X_h is given by words of ORDER[h] + 1 letters

def markov(forb, N):
    """entropy and law of maximal entropy (as a function of words) of the shift avoiding the words in forb"""
    ok = lambda w: not any(f in w for f in forb)
    V = [w for w in map(''.join, itertools.product('12', repeat=N)) if ok(w)]
    while True:                                   # keep the words that lie on two-sided paths
        S = set(V)
        W = [w for w in V if any(ok(w + c) and w[1:] + c in S for c in '12') and any(ok(c + w) and c + w[:-1] in S for c in '12')]
        if len(W) == len(V): break
        V = W
    ix = {w: i for i, w in enumerate(V)}; M = np.zeros((len(V), len(V)))
    for w in V:
        for c in '12':
            if ok(w + c) and w[1:] + c in ix: M[ix[w], ix[w[1:] + c]] = 1
    reach = np.linalg.matrix_power(M + np.eye(len(V)), 2 * len(V)) > 0
    assert reach.all()                            # irreducible
    def vec(A):
        e, U = np.linalg.eig(A); k = np.argmax(e.real); return e[k].real, abs(U[:, k].real)
    lam, r = vec(M); l = vec(M.T)[1]; l /= l @ r
    def P(w):
        if not ok(w): return 0.0
        if len(w) < N: return sum(P(w + c) for c in '12')
        if any(w[i:i + N] not in ix for i in range(len(w) - N + 1)): return 0.0
        return l[ix[w[:N]]] * r[ix[w[-N:]]] * lam ** (-(len(w) - N))
    return math.log(lam), P

laws = [markov(F[h], ORDER[h]) for h in range(4)]

def run_start_law(P, w):
    """probability, under P conditioned on a run start at 0, that the run lengths from 0 on begin with w"""
    tot = 0.0
    for c in (0, 1):
        s = '12'[1 - c] + ''.join('12'[(c + j) % 2] * int(a) for j, a in enumerate(w)) + '12'[(c + len(w)) % 2]
        tot += P(s)
    return tot / (P('12') + P('21'))

print('1. direct test of Theorem A: increments of the relative entropy of n-letter words, and (3/2)H_{h+1} - H_h')
for h, nmax in ((0, 8), (1, 8), (2, 11)):
    (H, P), (H1, P1) = laws[h], laws[h + 1]; D = [0.0]
    m = sum(int(a) * run_start_law(P1, a) for a in '12'); rev = []
    for n in range(1, nmax + 1):
        d = tot = e = 0.0
        for w in map(''.join, itertools.product('12', repeat=n)):
            p = P(w); q = run_start_law(P1, w) if p > 1e-15 or n < 9 else 0.0; tot += q
            assert (p > 1e-15) == (q > 1e-15)     # same support
            if p > 1e-15: d += p * math.log(p / q); e += q * math.log(q / p)
        assert abs(tot - 1) < 1e-9
        D.append(d); rev.append(e)
    gap = 1.5 * H1 - H
    assert all(abs(D[n + 1] - D[n] - gap) < 1e-10 for n in range(ORDER[h], nmax))
    assert abs(rev[-1] - rev[-2] - (H - m * H1)) < 1e-10 and H - m * H1 > 0
    assert abs(sum(int(a) * P(a) for a in '12') - 1.5) < 1e-10 and abs(m * (P1('12') + P1('21')) - 1) < 1e-10
    print(f'h={h}: H_h={H:.8f}  H_h+1={H1:.8f}  gap={gap:.6e}, equal to the increments from n={ORDER[h]} on;'
          f'  mean letter: site law 1.5, run-start law {m:.8f}; reverse rate {H - m * H1:.6e}')

def tables(A, H):
    """T[h][a] = theta_a and L[h][a] = L_h(a; .) on Q_h.  A phase is an integer, t_1 = lowest bit, bits 0, 1 = letters A[0], A[1]."""
    T = [{a: np.zeros(1, int) for a in A}]; L = [{a: np.ones(1, int) for a in A}]
    for _ in range(H):
        n = len(T[-1][A[0]]); t, l = {}, {}
        for a in A:
            t[a] = np.zeros(2 * n, int); l[a] = np.zeros(2 * n, int)
            for c in (0, 1):
                s = np.arange(n); x = np.zeros(n, int)
                for _ in range(a): x = x + L[-1][A[c]][s]; s = T[-1][A[c]][s]
                t[a][2 * np.arange(n) + c] = 2 * s + 1 - c; l[a][2 * np.arange(n) + c] = x
        T.append(t); L.append(l)
    return T, L

def entropy(A, T, L, q):
    """the s with Perron root of B_s equal to 1"""
    h = int(math.log2(len(T[A[0]]))); lo, hi = 0.4 * q ** -h, 1.2 * q ** -h; v = np.ones(2 ** h)
    for _ in range(50):
        s = (lo + hi) / 2; w = {a: np.exp(-s * L[a]) for a in A}
        for _ in range(3000):                     # lazy power iteration
            u = (sum(w[a] * v[T[a]] for a in A) + v) / 2; lam = u.max(); u = u / lam
            done = abs(u - v).max() < 1e-14; v = u
            if done: break
        if lam > 1: lo = s
        else: hi = s
    return (lo + hi) / 2

T, L = tables((1, 2), 11); H = [entropy((1, 2), T[h], L[h], 1.5) for h in range(12)]
assert all(abs(H[h] - laws[h][0]) < 1e-9 for h in range(4))
A = [1.5 ** h * H[h] for h in range(12)]
print('2. entropies from the phase matrices (h <= 3 agree with part 1); A_h = (3/2)^h H_h, gap_h = (3/2)H_{h+1} - H_h')
for h in range(11):
    gap = 1.5 * H[h + 1] - H[h]; assert gap > 0
    print(f'h={h:2d}  H_h={H[h]:.8f}  A_h={A[h]:.6f}  gap_h={gap:.2e}' + (f'  -log(gap_h)/h={-math.log(gap) / h:.2f}' if h else ''))

def components(T, A):
    n = len(T[A[0]]); seen = np.zeros(n, bool); k = 0      # theta_a are bijections, so weak = strong components
    for s in range(n):
        if seen[s]: continue
        k += 1; st = [s]; seen[s] = True
        while st:
            x = st.pop()
            for a in A:
                y = T[a][x]
                if not seen[y]: seen[y] = True; st.append(y)
    return k
assert all(components(T[h], (1, 2)) == 1 for h in range(12))
print('   phase graph strongly connected for h <= 11')

B = (2, 4); T, L = tables(B, 7); H = [entropy(B, T[h], L[h], 3.0) for h in range(8)]; g = [3 * H[h + 1] - H[h] for h in range(7)]
assert all(abs(x) < 1e-12 for x in g[2:]) and g[0] > 1e-3 and g[1] > 1e-3
assert all((L[h][a] % 2 == 0).all() for h in range(1, 8) for a in B)
print(f'3. control {{2,4}}: gaps {g[0]:.3e}, {g[1]:.3e}, then 0 to rounding for h = 2..6; all lengths even for h >= 1;'
      f' components of the phase graph, h = 0..6: {[components(T[h], B) for h in range(7)]}')
