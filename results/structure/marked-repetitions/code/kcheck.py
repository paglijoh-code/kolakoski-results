"""Checks on a prefix of the Kolakoski word K (finite depth; these prove nothing).

The column of cut n (the place after the first n letters) is c(n) = (P^k(n) mod 2)_k,
P(n) = K_1 + ... + K_n.  Columns are compared on their first J entries.
  1. squares: every square uu in a prefix of K, the number of leading entries on which
     the columns at its left end and its middle agree;
  2. the least distance between distinct cuts whose columns agree on J entries;
  3. parallel pairs U != V (equal length, columns agreeing on J entries at both ends):
     near-containments as in Theorem 4 (none expected) and the least largest margin
     of a marked match after d expansions (compare Theorem 5).
"""
import re
from array import array
from itertools import accumulate

M = 7_000_000
K = bytearray([1, 2, 2])
i = 2
while len(K) < M:
    K.extend(bytes([1 if i % 2 == 0 else 2]) * K[i])   # run i (0-based) has letter 1 + i mod 2
    i += 1
K = bytes(K[:M])
CS = array('q', [0]); CS.extend(accumulate(K))      # CS[n] = P(n)


def columns(cuts, J):
    col = [0] * len(cuts)
    x = list(cuts)
    for k in range(J):
        for t in range(len(x)):
            col[t] |= (x[t] & 1) << k
        if k < J - 1:
            x = [CS[v] for v in x]
    return col


def agree(a, b, J):
    """number of leading entries on which two J-entry columns agree"""
    d = a ^ b
    return J if d == 0 else (d & -d).bit_length() - 1


# self-check: K is its own run-length sequence, and K(P(n)) starts run n
assert K[:20] == bytes([1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1])
assert all(K[CS[n]] == 1 + n % 2 for n in range(1000))
print('K prefix of length', M)

# ---- 1. squares ----
L, PMAX, JS = 200_000, 300, 8
cols = columns(range(L + 1), JS)
per = {}
worst = 0
for p in range(1, PMAX + 1):
    diff = bytes(1 if K[t] != K[t + p] else 0 for t in range(L - p))
    for m in re.finditer(b'\x00{%d,}' % p, diff):
        for s in range(m.start(), m.end() - p + 1):     # square K[s:s+2p]
            per[p] = per.get(p, 0) + 1
            worst = max(worst, agree(cols[s], cols[s + p], JS))
print('1. squares uu in the first %d letters, periods 1..%d' % (L, PMAX))
print('   occurrences by period:', ' '.join('%d:%d' % kv for kv in sorted(per.items())))
print('   largest number of leading column entries agreeing at the two halves: %d (of %d)' % (worst, JS))
print('   marked squares (agreement on all %d entries): %s' % (JS, 'none' if worst < JS else 'FOUND'))

# ---- 2. least distance between equal columns ----
N = 4000
print('2. least distance between distinct cuts 0..%d whose columns agree on J entries' % N)
for J in (4, 6, 7, 8, 12, 16, 17, 18, 20):
    cc = columns(range(N + 1), J)
    last, best = {}, None
    for n, v in enumerate(cc):
        if v in last and (best is None or n - last[v] < best[0]):
            best = (n - last[v], last[v], n)
        last[v] = n
    if best:
        d, a, b = best
        print('   J=%2d: %4d  (cuts %d, %d)%s' % (J, d, a, b,
              '  word ' + ''.join(map(str, K[a:b])) if d <= 20 else ''))
    else:
        print('   J=%2d: none' % J)

# ---- 3. parallel pairs ----
J, NP, HMAX, DMAX = 8, 1500, 20, 6
cc = columns(range(NP + HMAX + 1), J)
groups = {}
for n in range(NP):
    groups.setdefault(cc[n], []).append(n)
pairs = []
for g in groups.values():
    for x in range(len(g)):
        for y in range(x + 1, len(g)):
            a, b = g[x], g[y]
            for h in range(5, HMAX + 1):
                if cc[a + h] == cc[b + h] and K[a:a + h] != K[b:b + h]:
                    pairs.append((a, b, h))
print('3. parallel pairs U != V, starts < %d, 5 <= h <= %d, columns on %d entries: %d pairs'
      % (NP, HMAX, J, len(pairs)))
img = {}
for a, b, h in pairs:
    for s in (a, a + h, b, b + h):
        x = s
        for d in range(DMAX + 1):
            img[(s, d)] = x
            x = CS[x]
hi = max(img.values()) + 1
colhi = columns(range(hi + 1), J)
near = 0
least = [None] * (DMAX + 1)
for a, b, h in pairs:
    for d in range(DMAX + 1):
        u0, u1, v0, v1 = img[(a, d)], img[(a + h, d)], img[(b, d)], img[(b + h, d)]
        U, V = K[u0:u1], K[v0:v1]
        lu, lv = len(U), len(V)
        # all marked matches: equal spelling from starts with equal columns (to J entries)
        byc = {}
        for j in range(lv):
            byc.setdefault(colhi[v0 + j], []).append(j)
        best = None
        for i in range(lu):
            for j in byc.get(colhi[u0 + i], ()):
                ell = 0
                while i + ell < lu and j + ell < lv and U[i + ell] == V[j + ell]:
                    ell += 1
                if ell == 0:
                    continue
                if i <= 2 and lu - i - ell <= 2 and colhi[u0 + i + ell] == colhi[v0 + j + ell]:
                    near += 1
                for (p, q) in ((i, lu - i - ell), (j, lv - j - ell)):
                    mm = max(p, q)
                    best = mm if best is None or mm < best else best
        if best is not None:
            least[d] = best if least[d] is None or best < least[d] else least[d]
print('   near-containments (margins <= 2 at both ends of the U side): %d' % near)
print('   least largest margin of a marked match, by depth d:')
for d in range(DMAX + 1):
    bound = 5 + (4 / 3) ** (d - 6)
    print('   d=%d: %s   (Theorem 5 bound for d >= 6: %s)' % (d, least[d], '%.3f' % bound if d >= 6 else '-'))

# ---- 4. the {1,3} control ----
O = [1, 3, 3, 3]
i = 1
while len(O) < 400_000:
    i += 1
    O.extend([1 if i % 2 == 0 else 3] * O[i])
O = O[:400_000]
runs = []
for x in O:
    if runs and runs[-1][0] == x:
        runs[-1][1] += 1
    else:
        runs.append([x, 1])
assert [r[1] for r in runs[:-1]] == O[:len(runs) - 1]       # O is its own run-length word
OCS = [0]
for x in O:
    OCS.append(OCS[-1] + x)


def ocol(n, J=8):
    v = 0
    for k in range(J):
        v |= (n & 1) << k
        n = OCS[n]
    return v


print('4. {1,3} control: O =', ''.join(map(str, O[:20])), '...')
print('   column depends only on the parity of the cut (cuts 0..100, 8 entries):',
      all(ocol(n) == ocol(n % 2) for n in range(101)))
s = ''.join(map(str, O))
p = s.find('3131')
print('   marked square 3131 at cuts %d, %d, %d' % (p, p + 2, p + 4))
a, b = p, p + 2                # expand the root: the images of the three cuts stay a marked square
for d in range(1, 8):
    a, b = OCS[a], OCS[b]
    w = s[a:b]
    assert s[b:b + len(w)] == w and (b - a) % 2 == 0
    print('   after %d expansions: square of period %d' % (d, b - a))
U, V = s[0:6], s[2:8]
print('   Theorem 4 fails: U=%s, V=%s, common %s at margins (2,0) and (0,2); end columns equal: %s'
      % (U, V, s[2:6], ocol(0) == ocol(2) and ocol(6) == ocol(8)))
