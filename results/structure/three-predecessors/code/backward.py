"""Finite checks for the parts of NOTE.md on reading K backwards (standard library).

No step of a proof depends on this program, with one exception that is stated in the note:
the explicit constant 100 in the remark after Theorem E uses the length 45 found in part 7.
K is indexed from 1.  lam(n) = P(n)-1, rho(n) = P(n)+1, P(n) = K_1+...+K_n.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import accumulate, groupby
from math import log

T = 200_000                            # sites t examined
L = 8 * T + 100                        # letters of K
K = [0, 1, 2, 2]
i, c = 3, 1
while len(K) <= L:
    K.extend([c] * K[i])
    i, c = i + 1, 3 - c
P = [0] + list(accumulate(K[1:]))


def lam(n):
    return P[n] - 1


def rho(n):
    return P[n] + 1


def smooth(w):
    while w:
        if any(x not in (1, 2) for x in w):
            return False
        r = [len(list(h)) for _, h in groupby(w)]
        if max(r) > 2:
            return False
        a = r[0] == 1
        b = len(r) - (r[-1] == 1 and len(r) > 1)
        w = r[a:b]
    return True


def forced_after(t):
    """R(t) from the definition: least m with (3-K_t)K_{t+1}...K_{t+m} not smooth."""
    def ok(m):
        return smooth([3 - K[t]] + K[t + 1:t + m + 1])
    lo, hi = 0, 1
    while ok(hi):
        lo, hi = hi, 2 * hi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if ok(mid) else (lo, mid)
    return hi


# ---------- 1. exact formula ----------
R = [0] * (T + 1)
for r in range(3, T + 1):
    if K[r + 1] == K[r + 2]:
        t, e = r, r + 1
        while t <= T:
            assert R[t] == 0           # the pair (j, r) is unique
            R[t] = e - t + 1
            t, e = lam(t), rho(e)
assert min(R[3:]) > 0
assert all(forced_after(t) == R[t] for t in range(3, 1201))
assert forced_after(1) == 2 and all(smooth([1] + K[3:3 + m]) for m in range(0, 3000, 50))
print("1. sites 3..%d: each is lam^j(r) for exactly one j and root r" % T)
print("   formula = definition for t = 3..1200;  R(3..12) =", R[3:13])
print("   R(1) = 2; site 2 is not forced by the next 2950 letters")

# ---------- 2. linear bound ----------
assert all(P[x + 6] - P[x] >= 8 for x in range(T))


def power(f, n, k):
    for _ in range(k):
        n = f(n)
    return n


assert power(lam, 3, 5) == 11 and power(lam, 4, 4) == 11 and power(lam, 3, 6) == 16
e = [t + R[t] - 1 for t in range(T + 1)]
top = max(t for t in range(3, T) if power(lam, t, 4) < L // 2)
assert all(e[t] <= power(lam, t, 5) - 6 for t in range(3, top // 2))
bad = [t for t in range(3, top + 1) if e[t] > power(lam, t, 4) - 6]
assert bad == [3, 4, 5, 6, 8, 11] and [R[t] for t in bad] == [2, 4, 7, 13, 21, 33]
assert all(R[t] < 7 * t and e[t] < 8 * t for t in range(3, T + 1))
q = max(range(3, T + 1), key=lambda t: Fraction(R[t], t))
chain = [3]
while lam(chain[-1]) <= T:
    chain.append(lam(chain[-1]))
print("2. e(t) <= lam^4(t)-6 fails only at t =", bad, "(tested to %d)" % top)
print("   largest R(t)/t = %.4f at t = %d, on the chain of 3: %s" % (R[q] / q, q, q in chain))
print("   chain:", chain[:12], " e:", [e[t] for t in chain[:7]])
print("   R/t along the chain:", " ".join("%.2f" % (R[t] / t) for t in chain[::3]))
for t in range(3, 150):                # Corollary A1(b)
    for s in range(t + 1, 400):
        if K[s] != K[t]:
            n = 0
            while K[t + 1 + n] == K[s + 1 + n]:
                n += 1
            assert n < R[t] < 7 * t

# ---------- 3. windows, mean and tail; law: t uniform on 3..N ----------
worst = 0
for j in range(20):
    ev, x = [], 3
    while True:
        a, b = x, x + 1
        for _ in range(j):
            a, b = lam(a), rho(b)
            if a > T:
                break
        if a > T:
            break
        ev += [(a + 1, 1), (b + 1, -1)]
        x += 1
    depth = 0
    for _, d in sorted(ev):
        depth += d
        worst = max(worst, depth)
assert worst <= 7
print("3. largest number of windows of one level over a site:", worst, "(bound 7)")
print("   t uniform on 3..N: N, mean of R / log N, m*Pr(R>m) for m = 1, 4, 16, ...")
for N in (2000, 20000, 200000):
    s = R[3:N + 1]
    row, m = [], 1
    while m <= N:
        row.append("%.2f" % (m * sum(v > m for v in s) / (N - 2)))
        m *= 4
    s.sort(reverse=True)               # sup over real m of m*#{R>m} is attained as m tends to a value of R
    sup = max(v * (k + 1) for k, v in enumerate(s)) / (N - 2)
    print("   %6d  %.2f  " % (N, sum(s) / (N - 2) / log(N)), " ".join(row), "  sup over all real m: %.2f" % sup)

# ---------- 4. three rows with right half H ----------
H = K[3:4003]


def expand(w, colour):
    out = []
    for x in w:
        out += [colour] * x
        colour = 3 - colour
    return out


assert ([2] + expand(H, 1))[:len(H)] == H
for c, d in (((2, 1, 2), (2, 1, 2)), ((1, 1, 2, 2, 1), (1, 2, 2, 1, 1)), ((1, 2, 2, 1, 1), (1, 1, 2, 2, 1))):
    assert expand(c, 2) == [2, *d, 2]
    assert smooth(H[:1500][::-1] + list(c) + H[:1500])
print("4. the rows with centres 212, 11221, 12211 are smooth on flanks of 1500 letters; the expansion")
print("   fixes the first and exchanges the other two")

# ---------- 5. repeats of cut 2 ----------
nu = [0]
while nu[-1] < 100000:
    nu.append(1 + sum(H[:nu[-1]]) if nu[-1] <= len(H) else P[2 + nu[-1]] - 2)
x = 2
for v in nu:
    assert v == x - 2                  # nu_j = P^j(2) - 2
    x = P[x] if x <= L else 0
steps = 0
for s in range(3, 30001):
    t, j = s, 0
    while True:
        m = min(nu[j], 300)
        assert K[t + 1:t + m + 1] == H[:m]
        if t > L // 2:
            break
        if t % 2:
            m = min(nu[j + 1], 300)
            t = lam(t)
            assert K[t + 1:t + m + 1] == [3 - y for y in H[:m]]
            break
        t, j, steps = lam(t), j + 1, steps + 1
hist = defaultdict(int)
first = None
for s in range(3, T + 1):
    t, n = s, 0
    while t <= L and t % 2 == 0:
        t, n = lam(t), n + 1
    if t > L:
        first = s
        break
    hist[n] += 1
print("5. copies of prefixes of H: %d even steps" % steps)
print("   no s with 3 <= s < %s has the column of cut 2;  number of s with 0, 1, 2, ... leading even terms:" % first)
print("  ", [hist[n] for n in range(max(hist) + 1)])

# ---------- 6. follower sets in K, small n ----------
KS = "".join(map(str, K[1:300001]))
out = []
for n in range(1, 9):
    for m in range(1, 60):
        rows = defaultdict(set)
        for i in range(len(KS) - n - m):
            rows[KS[i:i + n]].add(KS[i + n:i + n + m])
        if len({frozenset(v) for v in rows.values()}) == len(rows):
            break
    out.append((n, len(rows), m))
print("6. K, 300000 letters: (n, number of n-factors, first m with all follower sets different):")
print("  ", out)

# ---------- 7. forcing continuations in S ----------
S = [[""]]
memo = {}


def sm(w):
    if w not in memo:
        memo[w] = smooth(list(map(int, w)))
    return memo[w]


for n in range(58):
    S.append([w + a for w in S[-1] for a in "12" if (n == 0 or w[1:] + a in shorter) and sm(w + a)])
    shorter = set(S[-1])
table = []
for n in range(1, 13):
    for m in range(1, 58 - n + 1):
        pre = defaultdict(set)
        for w in S[n + m]:
            pre[w[n:]].add(w[:n])
        if len({min(x) for x in pre.values() if len(x) == 1}) == len(S[n]):
            break
    else:
        raise SystemExit("range too small")
    table.append(m)
print("7. least m such that every u in S_n has a forcing continuation of length m, n = 1..12:")
print("  ", table)
assert table[-1] == 45 and Fraction(5, 3) * (12 + 45 + 3) == 100
print("all checks passed")
