# Checks for Section 1 (the involution I and the four-letter current).
# Standard library only. Run: python3 -I check_involution.py
import random
from fractions import Fraction

# ---------- block data <-> words ----------
def build(q, u, s):
    """Concatenate blocks: block i is q_i runs of length u_i, alternating, first sign s_i (+1 = letter 2)."""
    w, starts = [], []
    for qi, ui, si in zip(q, u, s):
        starts.append(len(w)); g = si
        for _ in range(qi):
            w += [g] * ui; g = -g
    starts.append(len(w))
    return w, starts

def runs(w):
    r, c = [], 1
    for a, b in zip(w, w[1:]):
        if a == b: c += 1
        else: r.append(c); c = 1
    r.append(c)
    return r

def I(q, u, s):
    return [3 - a for a in q], list(u), [a * (2 * b - 3) for a, b in zip(s, u)]

def occ(w):
    """occurrences of 1212 (+1) and 2121 (-1) in a +-1 word: list of (index of first middle letter, sign)."""
    return [(k + 1, 1 if w[k] == -1 else -1) for k in range(len(w) - 3)
            if w[k] == w[k + 2] == -w[k + 1] == -w[k + 3]]

def data(n):
    q = [random.choice([1, 2]) for _ in range(n)]
    u0 = random.choice([1, 2]); u = [u0 if i % 2 == 0 else 3 - u0 for i in range(n)]
    s = [random.choice([-1, 1])]
    for i in range(n - 1): s.append(s[-1] * (-1) ** q[i])
    return q, u, s

random.seed(20261219)
trials, maxphys = 3000, 0
for _ in range(trials):
    n = random.randint(6, 30); q, u, s = data(n)
    w, st = build(q, u, s)
    y = runs(w)
    assert y == [ui for qi, ui in zip(q, u) for _ in range(qi)]      # runs of z are the u_i-runs
    assert runs(y) == q                                              # derivative of y is q
    Q, U, S = I(q, u, s)
    assert I(Q, U, S) == (q, u, s)                                   # I^2 = id
    for i in range(n - 1): assert S[i + 1] == S[i] * (-1) ** Q[i]    # image data admissible
    W, ST = build(Q, U, S)
    assert runs(runs(W)) == Q                                        # second derivative of Iz is Cq
    a, b = 1, n - 1                                                  # interior blocks a..b-1 (flanks exist)
    D = sum(w[st[a]:st[b]]); Jm = sum(sg for k, sg in occ(W) if ST[a] <= k < ST[b])
    assert D - Jm == s[a] - s[b]                                     # Prop 1.2, first identity
    DI = sum(W[ST[a]:ST[b]]); Jz = sum(sg for k, sg in occ(w) if st[a] <= k < st[b])
    assert DI - Jz == S[a] - S[b]                                    # Prop 1.2, second identity
    Jphys = sum(sg for k, sg in occ(W[ST[a]:ST[b]]))
    maxphys = max(maxphys, abs(Jphys - Jm))
    # reflection about the root cut, in data: (q_{1-i}, u_{1-i}, (-1)^(q-1) s_{1-i})
    rq, ru, rs = q[::-1], u[::-1], [(-1) ** (qq - 1) * ss for qq, ss in zip(q, s)][::-1]
    assert build(rq, ru, rs)[0] == w[::-1]
    A = build(*I(rq, ru, rs))[0]; B = [-c for c in W[::-1]]
    assert A == B                                                    # IR = CRI
    Cq, Cu, Cs = q, u, [-x for x in s]
    assert build(*I(Cq, Cu, Cs))[0] == [-c for c in W]               # IC = CI
print("random block data: %d strings; Prop 1.1, I^2=id, both identities, IR=CRI, IC=CI: ok; "
      "max |J_phys - J_m| = %d" % (trials, maxphys))

# ---------- the hierarchy K <- K <- K and Z = IK ----------
N = 1 << 21
K = [1, 2, 2]; i = 2
while len(K) < N:
    K += [1 if K[-1] == 2 else 2] * K[i]; i += 1
K = K[:N]
P = [0]
for k in K: P.append(P[-1] + k)              # P[n] = K_1 + ... + K_n
M = 40000
q = K[:M]; u = [1 if i % 2 == 0 else 2 for i in range(M)]          # u_i = 1 for odd i (1-indexed)
s = [1 if K[P[P[i]]] == 2 else -1 for i in range(M)]               # first letter of block i+1
for i in range(M - 1): assert s[i + 1] == s[i] * (-1) ** q[i]
Q, U, S = I(q, u, s)
Zs, ZST = build(Q, U, S)
Z = [2 if x > 0 else 1 for x in Zs]
# derivatives of Z: first derivative = prod u_i^(3-q_i), second = CK on complete blocks
dZ = runs(Z)
assert dZ[:-1] == [ui for qi, ui in zip(Q, U) for _ in range(qi)][:len(dZ) - 1]
assert runs(dZ)[:M - 2] == [3 - k for k in K[:M - 2]]
# exact L_m and comparability
L = 0
for m in range(1, M + 1):
    L += (3 - K[m - 1]) * u[m - 1]
    assert L == 3 * (3 * m // 2) - P[P[m]] == ZST[m]
    assert m <= L <= 4 * m and m <= P[P[m]] <= 4 * m
# (9): |S(P^2 m) - J(Z[1, L_m])| <= 4
SK = [0]
for k in K: SK.append(SK[-1] + (2 * k - 3))
cur = [0] * (len(Z) + 1)                     # cur[L] = #1212 - #2121 lying inside Z[1..L]
for e in range(4, len(Z) + 1):
    a, b, c, d = Z[e - 4:e]
    cur[e] = cur[e - 1] + (1 if (a, b, c, d) == (1, 2, 1, 2) else -1 if (a, b, c, d) == (2, 1, 2, 1) else 0)
err = max(abs(SK[P[P[m]]] - cur[ZST[m]]) for m in range(1, M - 1))
err2 = max(abs(SK[P[P[m]]] + cur[ZST[m]]) for m in range(1, M - 1))
big = max(abs(SK[P[P[m]]]) for m in range(1, M - 1))
print("K <- K <- K: %d blocks, |Z| = %d; L_m = 3*floor(3m/2) - P^2(m) exact for m <= %d" % (M, len(Z), M))
print("(1.3) for m <= %d: max |S(P^2 m) - J(Z[1,L_m])| = %d (bound 4); with the opposite sign %d; max |S(P^2 m)| = %d"
      % (M - 2, err, err2, big))
print("first block of Z:", Z[:ZST[1]], " Z starts", "".join(map(str, Z[:20])))

# ---------- (11): J = (1/8) E[X0 X3 (X2 - X1)], exact on cyclic words ----------
def cyc_J(w):
    n = len(w); c = 0
    for k in range(n):
        t = tuple(w[(k + j) % n] for j in range(4))
        c += 1 if t == (1, 2, 1, 2) else -1 if t == (2, 1, 2, 1) else 0
    return Fraction(c, n)
def cyc_E(w):
    n = len(w); X = [2 * a - 3 for a in w]
    return Fraction(sum(X[k] * X[(k + 3) % n] * (X[(k + 2) % n] - X[(k + 1) % n]) for k in range(n)), 8 * n)
for _ in range(2000):
    w = [random.choice([1, 2]) for _ in range(random.randint(4, 40))]
    assert cyc_J(w) == cyc_E(w)
print("Lemma 1.5 exact on 2000 random cyclic words: ok")
for name, w in (("K", K[:len(Z)]), ("Z", Z)):
    n = len(w) - 3; X = [2 * a - 3 for a in w]
    J = sum(1 if tuple(w[k:k + 4]) == (1, 2, 1, 2) else -1 if tuple(w[k:k + 4]) == (2, 1, 2, 1) else 0 for k in range(n))
    E = sum(X[k] * X[k + 3] * (X[k + 2] - X[k + 1]) for k in range(n))
    print("Lemma 1.5 on the prefix of %s (non-cyclic: boundary terms), %d letters: #1212-#2121 = %d, (1/8) sum X0X3(X2-X1) = %s"
          % (name, len(w), J, Fraction(E, 8)))

# ---------- the non-smooth example (112122)^infinity ----------
w = [1, 1, 2, 1, 2, 2]
assert w.count(1) == w.count(2)
CR = [3 - a for a in w[::-1]]
rot = any(CR == w[k:] + w[:k] for k in range(6))
def cyc_runs(w):
    n = len(w); k = next(j for j in range(n) if w[j] != w[j - 1])   # rotate to a run boundary
    return runs(w[k:] + w[:k])
d1 = cyc_runs(w); d2 = cyc_runs(d1)
print("(112122)^inf: J =", cyc_J(w), "; balanced:", w.count(1) == w.count(2), "; CR maps the orbit to itself:", rot,
      "; cyclic derivative", "".join(map(str, d1)), "; next", "".join(map(str, d2)), "(constant 2: not smooth)")
