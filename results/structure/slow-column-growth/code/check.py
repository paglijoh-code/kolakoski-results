"""Checks for the note on slow growth of the number of columns.  Python, standard library.
Part 1: the constants.  Part 2: r(k) for k <= 31.  Part 3: comparison of two cuts, equal tiles.
Part 4: children, and the word that a phase determines."""
from math import log, log2

# ---------- 1. constants
q = 1.5
a = log2(5 / 3)
print("1. constants")
print("   log(4/3)/log(3/2)            = %.6f" % (log(4 / 3) / log(q)))
print("   log(1.499975)/log(3/2)       = %.6f" % (log(1.499975) / log(q)))
print("   1/log2(1+log2(5/3))          = %.6f, half of it %.6f" % (1 / log2(1 + a), 0.5 / log2(1 + a)))
print("   log(4/3)/log(5/3)            = %.6f" % (log(4 / 3) / log(5 / 3)))
print("   log(1.499975)/log(1.500025)  = %.6f" % (log(1.499975) / log(1.500025)))
for kap in (0.25, 0.5, 0.75, 0.9, 0.99):
    beta = kap * log(10 / 9) / (log(5 / 3) - kap * log(q))
    # both terms of the estimate have the exponent beta
    s = kap / (log(5 / 3) - kap * log(q))
    assert abs(kap - (1 - kap) * log(q) * s - beta) < 1e-12 and beta < kap
    print("   kappa = %.2f: beta = %.4f" % (kap, beta))

# ---------- 2. r(k)
def derive(w):
    """run lengths without a first or last 1; None if a run is longer than 2"""
    r, i = [], 0
    while i < len(w):
        j = i
        while j < len(w) and w[j] == w[i]:
            j += 1
        if j - i > 2:
            return None
        r.append(j - i)
        i = j
    if r and r[0] == 1:
        r = r[1:]
    if r and r[-1] == 1:
        r = r[:-1]
    return r

def smooth(w):
    while w:
        w = derive(w)
        if w is None:
            return False
    return True

def expand(w, c):
    """expansion as bytes, first run of the letter c"""
    out = bytearray()
    for x in w:
        out += bytes((c,)) * x
        c = 3 - c
    return bytes(out)

def longest(w, cap):
    """greatest k <= cap such that w fixes some string of k digits"""
    best = 0
    stack = [(w, 1)]
    while stack:
        u, k = stack.pop()          # u is the word after k-1 expansions
        if len(u) % 2:
            continue
        best = max(best, k)
        if best >= cap:
            return best
        if sum(u) % 2 == 0:         # otherwise the next length is odd
            stack.append((expand(u, 1), k + 1))
            stack.append((expand(u, 2), k + 1))
    return best

CAP = 31
print("2. smooth words that fix strings of digits")
level = [bytes((1,)), bytes((2,))]
best = {}
for l in range(1, 17):
    if l > 1:
        level = [w + bytes((x,)) for w in level for x in (1, 2) if smooth(w + bytes((x,)))]
    if l % 2 == 0 and l < 16:
        best[l] = max(longest(w, CAP) for w in level)
        print("   length %2d: %3d words, at most %2d digits" % (l, len(level), best[l]))
W16 = bytes(int(x) for x in "2112112212112122")
assert W16 in level
best[16] = longest(W16, CAP)
print("   length 16: %3d words, one of them fixes a string of %d digits" % (len(level), best[16]))
r = [min(l for l in best if best[l] >= k) for k in range(1, CAP + 1)]
print("   r(1..%d) =" % CAP, " ".join(map(str, r)))

# ---------- 3. two cuts of K
LIM = 1500000
K = [1, 2, 2]
n = 2
while len(K) < LIM:                  # run number n has length K[n] and the letter 1 + n%2
    if n > 2 or len(K) > 3:
        K += [1 + n % 2] * K[n]
    else:
        K += [1] * K[2]
    n += 1
K = K[:LIM]
P = [0]
for x in K:
    P.append(P[-1] + x)
n = 0
while P[n + 1] <= LIM:               # K is its own sequence of run lengths
    assert all(K[s] == 1 + n % 2 for s in range(P[n], P[n + 1]))
    n += 1
KB = bytes(K)

def digits(n, k):
    out = []
    for _ in range(k):
        out.append(n % 2)
        n = P[n]
    return tuple(out)

print("3. comparison of two cuts")
TOP = 400
DEEP = 20
col = [digits(n, DEEP) for n in range(TOP)]
pairs = inner = 0
maxE = 0
for i1 in range(2, TOP):
    for i2 in range(i1 + 1, TOP):
        E = 0
        while E < DEEP and col[i1][E] == col[i2][E]:
            E += 1
        assert E < DEEP
        if E == 0:
            continue
        t, u = P[i1], P[i2]
        if i1 % 2 == 0:
            t, u = t - 1, u - 1
        assert K[t] == K[u] == 2 and 2 <= t <= 2 * i1
        dt, du = digits(t, E), digits(u, E)
        assert dt[:E - 1] == du[:E - 1] and dt[E - 1] != du[E - 1]
        s, e, s2, e2 = t, t + 1, u, u + 1
        for j in range(E):                      # j-tiles, j = 0, ..., E-1
            assert KB[s:e] == KB[s2:e2]
            k = E - 1 - j                       # digits that agree at each cut of the j-tiles
            if k in (1, 2, 3):
                for z in range(e - s):
                    x, y = digits(s + z, k + 1), digits(s2 + z, k + 1)
                    assert x[:k] == y[:k] and x[k] != y[k]
                    inner += 1
            s, e, s2, e2 = P[s], P[e], P[s2], P[e2]
        pairs += 1
        maxE = max(maxE, E)
print("   %d pairs of cuts below %d, exact agreement up to %d digits: comparison cuts before a 2," % (pairs, TOP, maxE))
print("   equal tiles on all levels, exact agreement at %d inner cuts" % inner)

# ---------- 4. children and determined words
def cross(a, s):
    if not s:
        return s
    t = s[1:]
    for _ in range(a):
        t = cross(1 + s[0], t)
    return (1 - s[0],) + t

print("4. children and determined words")
k = 10
count = 0
for n in range(3, 1003):
    w = digits(n, k + 1)
    p = P[n]
    assert digits(p, k) == w[1:]
    assert digits(p + 1, k) == cross(1 + w[0], w[1:])
    count += 1
words = 0
least = 99
for n in range(3, 503):
    w = digits(n, k)
    right, left = [], []             # letters after the cut, and before it (from the cut outwards)
    m = n
    for b in w:
        nr, c = [], 1 + b
        for x in right:
            nr += [c] * x
            c = 3 - c
        nr.append(c)
        nl, c = [], 2 - b
        for x in left:
            nl += [c] * x
            c = 3 - c
        nl.append(c)
        right, left = nr, nl
        m = P[m]
        assert K[m:m + len(right)] == right
        assert len(left) <= m and K[m - len(left):m][::-1] == left
    least = min(least, len(right), len(left))
    words += 1
assert least >= k
print("   %d cuts, %d digits: both children as stated" % (count, k))
print("   %d cuts, %d digits: the determined word stands in K, at least %d letters on each side" % (words, k, least))
