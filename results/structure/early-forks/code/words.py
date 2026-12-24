"""Words before the first conflict (Section 7), exact, numpy.

w_x is the word of n letters after the cut x; the edge at x is the word of n+1
letters there. Equal words get equal numbers by sorting pairs (no hashing).
L(n) = length of the shortest beginning of K in which some word of n letters
starts at cuts of both parities; N = L(n)-1; V = number of edges in the first N
letters; b(n) = number of words with both next letters there; runs = runs of cuts
with a new edge.
"""
import numpy as np

TOP = 1_300_000
K, i, c = [1, 2, 2], 2, 1
while len(K) < TOP + 10:
    K += [c] * K[i]
    c = 3 - c
    i += 1
K = np.array(K[:TOP], dtype=np.int64)
P = np.concatenate(([0], np.cumsum(K)))


def names(a, b, size):
    return np.unique(a * size + b, return_inverse=True)[1].astype(np.int64)


def levels(m, top):
    """number of the word of 2^j letters at each cut, in the first m letters"""
    r = [K[:m] - 1]
    while 2 ** len(r) <= top:
        a, h = r[-1], 2 ** (len(r) - 1)
        r.append(names(a[:-h], a[h:], m))
    return r


def analyse(n, r, m):
    j = n.bit_length() - 1
    a, h = r[j], n - 2 ** j
    w = names(a[:m - n + 1], a[h:h + m - n + 1], m) if h else a
    count = int(w.max()) + 1
    x = np.arange(len(w))
    first = np.full((2, count), len(w))        # first cut of each parity
    for q in (0, 1):
        np.minimum.at(first[q], w[x % 2 == q], x[x % 2 == q])
    end = int(first.max(axis=0).min())         # first cut that makes a conflict
    if end == len(w):
        return None
    L = end + n
    E = L - 1 - n                              # edges at the cuts 0..E-1
    if E < 1:
        return L, 0, 0, 0
    edge = w[:E] * 2 + K[n:n + E] - 1
    kinds, start = np.unique(edge, return_index=True)
    mark = np.zeros(E, bool)
    mark[start] = True
    V = len(kinds)
    b = int((np.bincount(kinds // 2) == 2).sum())
    runs = int(mark[0]) + int((mark[1:] & ~mark[:-1]).sum())
    assert runs <= b + 1
    y = V
    for _ in range(runs):
        y = int(P[min(y, TOP)])
    if E >= 2:
        assert E < y                           # N-n < P^r(V)
        total = np.concatenate(([0], np.cumsum(mark)))
        ms = np.arange(2, E + 1)
        ms = ms[P[ms] <= E]                    # step 1 of the proof, all m
        assert (total[P[ms]] > total[ms]).all()
    return L, V, b, runs


small = 25_000
r = levels(small, 700)
res = {n: analyse(n, r, small) for n in range(3, 701)}
done = [n for n in res if res[n]]
assert done == list(range(3, 701))
top = max(res[n][2] for n in done)
print("all n from 3 to 700: largest b(n) = %d (first at n = %d), largest number of runs = %d"
      % (top, next(n for n in done if res[n][2] == top), max(res[n][3] for n in done)))
print("mean of b(n): %.2f" % (sum(res[n][2] for n in done) / len(done)))
print("    n     L(n)  V=p(n+1,N)  b(n)  runs")
r = levels(TOP, 4096)
for n in (4, 8, 16, 32, 64, 128, 256, 512, 1024, 1536, 2048, 3072, 4096):
    v = analyse(n, r, TOP)
    assert n > 700 or v == res[n]
    print("%5d %8d %11d %5d %5d" % ((n,) + v))
print("checked for these n: runs <= b(n)+1, N-n < P^runs(V), and step 1 for every m")
