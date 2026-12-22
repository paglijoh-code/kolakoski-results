"""Finite checks for the parts of NOTE.md on reading K backwards (standard library).

No step of a proof depends on this program, with one exception that is stated in the note:
the explicit constant 100 in the remark after Theorem E uses the length 45 found in part 7.
Parts 8 and 9 (new in version 3) test Theorem B(c), Lemma 11 and Proposition B1.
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
run, lo, hi = sum(R[3:2000]), 9.0, 0.0
for N in range(2000, 200001):
    run += R[N]
    q = run / (N - 2) / log(N)
    lo, hi = min(lo, q), max(hi, q)
assert 3.7 < lo and hi < 4.21
print("   mean of R / log N over all N from 2000 to 200000: between %.3f and %.3f" % (lo, hi))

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

# ---------- 8. lower bound for the tail (Theorem B(c)); law: t uniform on 3..N ----------
roots = [r for r in range(3, T + 1) if K[r + 1] == K[r + 2]]
assert roots[:2] == [3, 7] and max(b - a for a, b in zip(roots, roots[1:])) == 4
gap = -9
for r, q in zip(roots, roots[1:]):     # Lemma 11: lam^j(q) - rho^j(r+1) <= 3
    a, b = q, r + 1
    while True:
        gap = max(gap, a - b)
        if max(a, b) > L:
            break
        a, b = lam(a), rho(b)
assert gap == 3
print("8. consecutive roots differ by at most 4; largest lam^j(r') - rho^j(r+1) = %d (bound 3)" % gap)


def charges(N, m):
    """The charging in the proof of Theorem B(c): largest number of sites charged to one t, and last site of the second case."""
    done, load, last = [False] * (N + 1), defaultdict(int), 0
    ends = [r for r in roots if r <= N + 4]    # the last one is >= N
    while True:
        for s in range(3, min(N, ends[0]) + 1):
            if not done[s]:
                done[s], last = True, max(last, s)
        for a, b in zip(ends, ends[1:]):
            if a < N and b - a >= m + 3:
                for s in range(a + 1, min(b, N) + 1):
                    if not done[s]:
                        done[s] = True
                        load[a] += 1
                        assert a >= 3 and R[a] > m
        assert ends[-1] >= N
        if ends[0] >= N:
            assert all(done[3:])
            return max(load.values(), default=0), last
        ends = [lam(x) for i, x in enumerate(ends) if i == 0 or ends[i - 1] < N]


worst = Fraction(0)
for m in (1, 2, 3, 4, 5, 7, 10, 20, 50, 100, 300):
    top, last = charges(20000, m)
    assert top <= 4 * (m + 2) and 37 * last <= 37 * 8 + 45 * (m + 2)
    worst = max(worst, Fraction(top, m + 2))
print("   sites charged to one t, divided by m+2: at most %.2f (bound 4), N = 20000" % worst)

wanted = set(range(3, 6001)) | {6000 * 11 ** k // 10 ** k for k in range(37)} | {T}
cap = T // 60 + 1
exact = [0] * (cap + 1)                # exact[v] = number of t with min(R(t), cap) = v
low, low7 = None, None
for N in range(3, T + 1):
    exact[min(R[N], cap)] += 1
    if N not in wanted:
        continue
    more = N - 2                       # more = number of t in 3..N with R(t) > m
    for m in range(1, min(N, cap - 1) + 1):
        more -= exact[m]
        need = 100 * (N - 2) - 122 * m - 850
        if need <= 0:
            break
        assert 400 * (m + 2) * more >= need
        if N >= 60 * m:
            assert 7 * m * more >= N - 2
            if m >= 50 and N == T:
                low = min(low or 99, m * more / (N - 2))
    assert sum(exact) == N - 2
print("   Pr(R>m) >= the bound of Theorem B(c), and >= 1/(7m) if N >= 60m: all N <= 6000 and %d larger N up to %d" % (sum(N > 6000 for N in wanted if N <= T), T))
print("   least m*Pr(R>m) for 50 <= m <= N/60, N = %d: %.2f" % (T, low))

# ---------- 9. exact count (Proposition B1); no law ----------
over = [0] * (T + 2)
for t in range(3, T + 1):
    over[t + 1] += 1
    if e[t] < T:
        over[e[t] + 1] -= 1
over = list(accumulate(over))
up = [0, 1]                            # up[x] = least z >= 1 with P(z) >= x-1
for x in range(2, T + 1):
    z = up[-1]
    while P[z] < x - 1:
        z += 1
    up.append(z)
errors, digits, ones = defaultdict(int), 0, 0
for s in range(3, T + 1):
    b, n, c = s, 0, 0
    while b > 6:
        z = up[b]
        n, c, b = n + 1, c + (b == P[z] + 1), z
    d = over[s] - n - c
    assert d == (s >= 4) + (b == 6)
    errors[d] += 1
    digits += n
    ones += c
print("9. windows over s = L + sum of c_j + [s>=4] + [b_L=6] for s = 3..%d; differences 0, 1, 2 occur" % T, [errors[d] for d in range(3)], "times")
print("   average of c_j: %.4f;  (1/N) sum min(R-1, N-t) / log N = %.2f" % (ones / digits, sum(over[3:T + 1]) / T / log(T)))
U = 20000                              # windows of roots over s, level by level
levels, ends = [], [(r, r + 1) for r in roots if r <= U]
while ends:
    d = [0] * (U + 2)
    for a, b in ends:
        d[a + 1] += 1
        if b < U:
            d[b + 1] -= 1
    levels.append(list(accumulate(d)))
    ends = [(lam(a), rho(min(b, U))) for a, b in ends if lam(a) < U]
most, dev = 0, 0
for s in range(3, U + 1):
    b, hi, mn, mx, tot = s, 0, 0, 0, 0
    for lev in levels:
        hi = max(hi, 0) + lev[s] - 2   # largest sum of (windows - 2) over an interval of levels ending here
        most = max(most, hi)
        if b > 6:
            z = up[b]
            tot += lev[s] - 1 - (b == P[z] + 1)
            mn, mx, b = min(mn, tot), max(mx, tot), z
            dev = max(dev, mx - mn)
assert most <= 7 and dev <= 7
print("   levels a..b-1, s <= %d: at most 2(b-a)+%d windows of roots; differs from b-a + sum of c_j by at most %d (bounds 7, 7)" % (U, most, dev))
assert 3 * 70 * 16 == 3360
print("all checks passed")
