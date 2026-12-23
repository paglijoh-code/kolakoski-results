"""The constant 1/88 of Corollary 3. Python 3, standard library, integers only.

A tile is the expansion of one letter through n rows (n = 12 for 1/88), with any choice of the n first letters. For a
residue u of m at the first site, m(t+1) = 2x_t - m(t) gives the residues of m modulo 8 at the sites
1, ..., L (site L is the first site of the next tile). vis = the least number of these sites with m = r mod 8,
over all u and all r of the parity of u. For a whole number N let
  X = least N*vis - L over the tiles of the letter 2,   Y = the same for the letter 1.
Every 1 stands before a 2, with at most one more 1 between, since 111 is not smooth. So each residue has mass
at least 1/N if X >= 0, X + Y >= 0 and X + 2Y >= 0.
"""
import sys

Q = 8


def tiles(w, n):
    """all expansions of the word w through n rows"""
    if n == 0:
        yield w
        return
    for c in (0, 1):
        yield from tiles([1 + ((i + c) & 1) for i, r in enumerate(w) for _ in range(r)], n - 1)


def least(w):
    # m(t) = m(0) + e for even t, -m(0) + e for odd t
    even, odd = [0] * Q, [0] * Q
    e = 0
    for t, x in enumerate(w, 1):
        e = (2 * x - e) % Q
        (odd if t & 1 else even)[e] += 1
    return min(even[(r - u) % Q] + odd[(r + u) % Q] for u in range(Q) for r in range(u & 1, Q, 2))


def slow(w):
    """the same number, directly from the definition"""
    best = len(w)
    for u in range(Q):
        m, seen = u, [0] * Q
        for x in w:
            m = (2 * x - m) % Q
            seen[m] += 1
        best = min([best] + seen[u & 1::2])
    return best


n = int(sys.argv[1])
data = {}
for letter in (2, 1):
    data[letter] = []
    for i, w in enumerate(tiles([letter], n)):
        data[letter].append((least(w), len(w)))
        assert i % 16 or least(w) == slow(w)
    v, l = zip(*data[letter])
    print(f"height {n}, letter {letter}: {len(v)} tiles, lengths {min(l)} to {max(l)}, least visits {min(v)}")


def holds(N):
    X = min(N * v - l for v, l in data[2])
    Y = min(N * v - l for v, l in data[1])
    return min(X, X + Y, X + 2 * Y) >= 0, X, Y


N = 4
while not holds(N)[0]:
    N += 1
print(f"least whole N for which the three inequalities hold: {N}; X, Y = {holds(N)[1:]}; for N - 1: {holds(N - 1)[1:]}")
print(f"each residue of the right parity has mass at least 1/{N}")
