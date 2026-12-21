# Checks for Sections 11.2 and 11.8 (crossing parity and finite orbits), standard-library Python 3.
# Uses only the recursive crossing g_c(iu) = (A - i) g_i^c(u) on letter-excluding rays
# (A = 3 over {1,2}, A = 4 over {1,3}) and the map Upsilon of (10.1).
#   Lemma 11.1: crossing W flips letter k iff |W_k| is odd, formula (11.14) (exhaustive, small sizes)
#   the parity rule of Lemma 11.1 and the {1,3} formula g_W = C^{|W|}
#   the identities used in the proofs of Theorem 26(b) and (c)
#   Theorem 26(d) by brute force for orbits of at most 12 rays (independent of code/orbitbound.c)
#   Remark 11.2(b): the p for which [1.49992^p, 1.50008^p] contains an integer
# Usage: python3 -I code/crossing_parity.py      (a few seconds)
import itertools, random, math, sys
sys.setrecursionlimit(10000)

def g(c, r, A=3):                       # crossing of one letter c, letter-excluding ray r
    if not r: return r
    i = r[0]; u = r[1:]
    for _ in range(c): u = g(i, u, A)
    return [A - i] + u

def gW(W, r, A=3):                      # cross the letters of W from left to right
    for c in W: r = g(c, r, A)
    return r

def E(j, V, A=3):                       # runs of lengths V, first colour j, alternating
    out = []; c = j
    for a in V: out += [c] * a; c = A - c
    return out

def flip_formula(W, y, A=3):            # formula (11.14)
    out = []; Wk = list(W)
    for k in range(len(y)):
        out.append(y[k] if len(Wk) % 2 == 0 else A - y[k])
        Wk = E(y[k], Wk, A)
    return out

bad = n = 0
for m in range(1, 5):
    for W in itertools.product([1, 2], repeat=m):
        for L in range(1, 10):
            for y in itertools.product([1, 2], repeat=L):
                n += 1
                if gW(W, list(y)) != flip_formula(W, y): bad += 1
print("crossing parity (11.14) over {1,2}: %d cases, %d mismatches" % (n, bad))

bad = bad2 = n = 0
C3 = lambda r: [4 - a for a in r]
for m in range(1, 5):
    for W in itertools.product([1, 3], repeat=m):
        for L in range(1, 8):
            for y in itertools.product([1, 3], repeat=L):
                n += 1; y = list(y)
                gy = gW(W, y, 4)
                if gy != flip_formula(W, y, 4): bad += 1
                if gy != (C3(y) if m % 2 else y): bad2 += 1
print("over {1,3}: %d cases, (11.14) mismatches %d, g_W != C^|W| in %d" % (n, bad, bad2))

def f(W, x):
    V = list(W)
    for c in x: V = E(c, V)
    return sum(V) % 2
bad = n = 0
for m in range(1, 6):
    for W in itertools.product([1, 2], repeat=m):
        for L in range(0, 8):
            for x in itertools.product([1, 2], repeat=L):
                n += 1
                if f(W, x + (1,)) ^ f(W, x + (2,)) != f(W, x): bad += 1
print("parity rule f_W(x1) + f_W(x2) = f_W(x) mod 2: %d cases, %d failures" % (n, bad))

def ginv(c, r):                          # prefix-by-prefix inverse of g_c
    out = []
    for k in range(len(r)):
        for a in (1, 2):
            if g(c, out + [a])[:k + 1] == r[:k + 1]: out.append(a); break
    return out
def Ups(r):                              # (10.1), letter-including rays
    return g(r[1], r[2:]) if r[0] == 2 else ginv(3 - r[1], r[2:])

N = 16
print("Upsilon(1^inf)  begins", ''.join(map(str, Ups([1] * N))))
print("Upsilon(21^inf) begins", ''.join(map(str, Ups([2] + [1] * (N - 1)))))

bad = 0
for m in range(0, 5):
    for L in range(1, 9):
        for y in itertools.product([1, 2], repeat=L):
            y = list(y)
            if g(1, [1] * m + [2] + y) != [2] * m + [1] + g(2, y): bad += 1
print("g_1(1^m 2 y) = 2^m 1 g_2(y): mismatches", bad)

random.seed(5); bad = n = 0
for _ in range(3000):
    p = random.randint(1, 8); u = [random.choice([1, 2]) for _ in range(p)]
    if 2 not in u: continue
    i = random.choice([t for t in range(p) if u[t] == 2]) + p
    ray = lambda s, L: [u[(s + t) % p] for t in range(L)]
    L = 14
    target = g(2, ray(i + 1, L))
    if u[(i - 1) % p] == 2:
        img = Ups(ray(i - 1, L + 2)); sh = 0
    else:
        j = max(t for t in range(i - p, i - 1) if u[t % p] == 2); m = i - j - 2
        img = Ups(ray(j, L + m + 3)); sh = m + 1
    n += 1
    if img[sh:sh + L] != target: bad += 1
print("shift identity in the proof of Theorem 26(c): %d random cases, %d mismatches" % (n, bad))

# Theorem 26(d) for |O| <= S by brute force: every primitive word u with a 2, every rotation with
# u_j = 2; a rotation is refuted when no (q', p') with q' + p' <= S fits the prefix of Upsilon(sigma^j u).
S = 12; LMAX = 3 * S
def Uprefix(u, j, L):
    p = len(u); r = lambda t: u[(j + t) % p]
    W = [r(1)]; o = []
    for k in range(L):
        yk = r(k + 2); o.append(yk if len(W) % 2 == 0 else 3 - yk)
        nw = []; c = yk
        for a in W: nw += [c] * a; c = 3 - c
        W = nw
    return o
def open_pairs(o):
    L = len(o)
    return [(q, pp) for pp in range(1, S + 1) for q in range(0, S - pp + 1)
            if all(o[i] == o[i + pp] for i in range(q, L - pp))]
def primitive(u):
    p = len(u); return all(u != u[d:] + u[:d] for d in range(1, p) if p % d == 0)
unres = words = 0
for p in range(1, S + 1):
    for u in itertools.product([1, 2], repeat=p):
        if 2 not in u or not primitive(u): continue
        words += 1; ok = False
        for j in range(p):
            if u[j] != 2: continue
            for L in range(S + 1, LMAX + 1):
                if not open_pairs(Uprefix(u, j, L)): ok = True; break
            if ok: break
        if not ok: unres += 1; print("UNRESOLVED", ''.join(map(str, u)))
print("finite orbits with at most %d rays (brute force): %d primitive words, unresolved %d" % (S, words, unres))

a, b = 1.49992, 1.50008
hits = [p for p in range(1, 200) if math.floor(b ** p) >= math.ceil(a ** p)]
print("p < 200 with an integer in [1.49992^p, 1.50008^p]: exactly 14..199:", hits == list(range(14, 200)))
