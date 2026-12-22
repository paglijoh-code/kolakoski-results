"""Finite checks for NOTE.md (standard library; no step of a proof depends on this program).

1. Lemma 1(a),(d): counts of smooth words; the recursions t_j and M_j.
2. Lemmas 3 and 4: common prefixes, and the collapse of the three classes.
3. Theorem 1 by brute force: predecessors and continuations of all short smooth words, and in a prefix of K;
   the construction showing that three is best possible.
4. Corollary 3(b): from which m every u in S_n is the only predecessor of some v.
5. Section 10: the acceptance probabilities (exact fractions) and the constants.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import log


def runs(w):
    out, last = [], None
    for c in w:
        if c == last:
            out[-1] += 1
        else:
            out.append(1)
            last = c
    return out


memo = {"": True}


def smooth(w):
    if w not in memo:
        r = runs(w)
        if max(r) > 2:
            memo[w] = False
        else:
            if r[0] == 1:
                r = r[1:]
            if r and r[-1] == 1:
                r = r[:-1]
            memo[w] = smooth("".join(map(str, r)))
    return memo[w]


TOP = 64
S = [[""]]
for n in range(TOP):
    S.append([w + a for w in S[-1] for a in "12" if smooth(w + a)])
p = [len(x) for x in S]
assert all(n + 1 <= p[n] <= 24 * n ** 4.82 for n in range(1, TOP + 1))
print("1. p_S(1..12) =", p[1:13], f" p_S({TOP}) = {p[TOP]}")
total = [sorted(sum(map(int, w)) for w in x) for x in S]
t, M = [1, 2, 3], [1]
while t[-1] <= TOP:
    t.append(total[t[-1]][0])
while M[-1] <= TOP:
    M.append(1 + total[M[-1]][-1])
assert all(r + r // 3 <= total[r][0] and total[r][-1] <= 2 * r - r // 3 for r in range(1, TOP + 1))
print("   t_j =", t, " M_j =", M)


# ---------- 2. ----------
def T(q, a):
    out, c = [], q
    for x in a:
        out += [c] * int(x)
        c = 3 - c
    return "".join(map(str, out[1:]))


def lcp(a, b):
    n = 0
    while n < min(len(a), len(b)) and a[n] == b[n]:
        n += 1
    return n


cases = 0
for a, b in product(S[9], repeat=2):
    d = lcp(a, b)
    if d <= 6:
        for q in (1, 2):
            assert lcp(T(q, a), T(q, b)) == sum(map(int, a[:d]))
            cases += 1
print("2. common-prefix rule:", cases, "cases")
for col in product((1, 2), repeat=5):
    images = defaultdict(set)
    for w in S[6]:
        v = w
        for q in col:
            v = T(q, v)
        images["2" if w[0] == "2" else w[:2]].add(v[:t[5]])
    assert sorted(images) == ["11", "12", "2"] and all(len(x) == 1 for x in images.values())
print(f"   after five levels each class gives one word of length t_5 = {t[5]}, for all 32 colour strings")

# ---------- 3. and 4. ----------
print("3. smooth words: n, proved bound M_k, first m from which all lists have size <= 3, largest list there")
print("4. last column: first m from which every u in S_n is the only predecessor of some v")
for n in range(1, 9):
    k = next(j for j in range(len(t)) if t[j] >= n)
    big, only = [], []
    for m in range(1, TOP - n + 1):
        pre, con = defaultdict(list), defaultdict(int)
        for w in S[n + m]:
            pre[w[n:]].append(w[:n])
            con[w[:m]] += 1
        big.append(max(max(map(len, pre.values())), max(con.values())))
        only.append(len({x[0] for x in pre.values() if len(x) == 1}) == p[n])
        assert big[-1] <= 3 or m < M[k]
    m3 = max([i + 2 for i, x in enumerate(big) if x > 3], default=1)
    m4 = max([i + 2 for i, x in enumerate(only) if not x], default=1)
    late = max(big[m3 - 1:])
    print(f"   n={n}: M_k={M[k]}, from m={m3} (tested to {TOP - n}), largest {late};  only predecessor from m={m4}")

h, steps = "", 0                               # the remark in section 7: good words h
while len(h) < 3000:
    assert all(smooth(h + x) for x in ("2", "11", "12"))
    c, out = 2 if len(h) % 2 == 0 else 1, []    # colour of the first run; the run after h has letter 2
    for x in h:
        out.append(str(c) * int(x))
        c = 3 - c
    assert c == 2
    new = "".join(out) + "2"
    assert len(new) > len(h)
    h, steps = new, steps + 1
print(f"   three is best possible: {steps} steps of the construction, up to length {len(h)}")

K, i = [1, 2, 2], 2
while len(K) < 300000:
    K += [3 - K[-1]] * K[i]
    i += 1
K = "".join(map(str, K[:300000]))
assert {K[i:i + 2] for i in range(1000)} == set(S[2]) and {K[i:i + 3] for i in range(1000)} == set(S[3])
upper = [1]
while upper[-1] < 200:
    upper.append(1 + 2 * upper[-1] - upper[-1] // 3)
for n in (5, 6, 8, 10):
    m = upper[next(j for j in range(len(t)) if t[j] >= n)]
    pre = defaultdict(set)
    for i in range(len(K) - n - m):
        pre[K[i + n:i + n + m]].add(K[i:i + n])
    worst = max(map(len, pre.values()))
    assert worst <= 3
    print(f"   K, 300000 letters: n={n}, m={m}, largest list {worst}")

# ---------- 5. ----------
accept = {(1, 1): F(3, 4), (2, 1): F(1), (2, 2): F(5, 8), (3, 1): F(1), (3, 2): F(1), (3, 3): F(1, 8)}
for s in (1, 2, 3):
    inside = outside = F(0)
    for h in product(range(4), repeat=s + 1):      # hash values of N(v), then of a word outside N(v)
        j = len(set(h[:s]))
        inside += accept[s, j]                     # u is the word with hash value h[0]
        outside += accept[s, j] * (h[s] in h[:s])
    inside, outside = inside / 4 ** (s + 1), outside / 4 ** (s + 1)
    assert inside >= F(2, 3) and outside < F(1, 3)
    print(f"5. two public bits, |N(v)|={s}: member {inside}, nonmember {outside}")
three = 1 - F(7, 8) ** 3
assert three < F(1, 3) and 4 / (2 * F(7, 48) ** 2) < 95 and log(190 * log(2), 2) + 4 < 12
print("   three public bits, nonmember:", three)
r = F(2, 3)
for _ in range(5):
    r = F(1, 2) + r / (4 * (2 - r) ** 2)
assert r < F(5697, 10000) and log(1.5697) / log(1.4303) < 1.26
print(f"   theta: {log(5 / 3) / log(4 / 3):.5f}, {log(1.5697) / log(1.4303):.5f} and {log(1.50008) / log(1.49992):.7f}")
print("all checks passed")
