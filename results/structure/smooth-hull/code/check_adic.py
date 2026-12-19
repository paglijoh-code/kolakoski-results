# Checks for Section 3.1 (digit coding and carry map) against Kolakoski's own self-reading tower,
# and a comparison of the exact word table of nu_sym with K's frequencies.
# Standard library only. Run: python3 -I check_adic.py
import bisect
N = 1 << 20
K = [1, 2, 2]; i = 2
while len(K) < N:
    K += [1 if K[-1] == 2 else 2] * K[i]; i += 1
K = K[:N]
start = [0]
for k in K: start.append(start[-1] + k)       # run r of K (0-based) starts at start[r]; K is its own derivative

DEPTH = 30
def digits(i):
    """(c_0; d_0, ..., d_{DEPTH-1}) at position i of K (0-based), with d_m = (p_m, c_{m+1})."""
    c0 = K[i]; ds = []
    for _ in range(DEPTH):
        r = bisect.bisect_right(start, i) - 1  # run containing i at this level = position at next level
        p = i - start[r]; c = K[r]
        ds.append('A' if c == 1 else ('B' if p == 0 else 'C'))
        i = r
    return c0, ds

def carry(c0, ds):
    """Carry map: k = least level with d_k = B; d_k -> C; d_{k-1}: A->A, C->B; d_j (j <= k-2): A->B, C->A;
    c_0 flips iff k >= 1. Returns None if no B within the computed depth."""
    if 'B' not in ds: return None
    k = ds.index('B'); new = list(ds); new[k] = 'C'
    if k >= 1: new[k - 1] = {'A': 'A', 'C': 'B'}[ds[k - 1]]
    for j in range(k - 1): new[j] = {'A': 'B', 'C': 'A'}[ds[j]]
    return (3 - c0 if k >= 1 else c0), new

M = 200000
checked = mism = 0; maxk = 0
prev = digits(0)
for i in range(M):
    nxt = digits(i + 1)
    out = carry(*prev)
    if out is not None:
        checked += 1; maxk = max(maxk, prev[1].index('B'))
        if out != nxt: mism += 1
    prev = nxt
print("carry rule vs K's tower: %d consecutive positions checked (levels < %d), %d mismatches, deepest carry level %d"
      % (checked, DEPTH, mism, maxk))

# colours are determined by the digits: c_{m+1} = 1 iff d_m = A (definition), and colours alternate along runs
# nu_sym against K: exact nu table from the cell recursion (as in check_transfer.py)
from fractions import Fraction
from functools import lru_cache
def lo(s): return s + max(1, s // 3)
def cellword(a, e, W):
    out = [] if e == 1 else [a]; c = a if e == 1 else 3 - a
    for r in W: out += [c] * r; c = 3 - c
    if W[-1] == 1: out.append(c)
    return tuple(out)
@lru_cache(None)
def nu_table(L):
    if L == 1: return {(1,): Fraction(1, 2), (2,): Fraction(1, 2)}
    s = 1
    while lo(s) < L: s += 1
    t = {}
    for w, m in nu_table(s).items():
        for a in (1, 2):
            for e in (0, 1):
                if e == 1 and w[0] != 2: continue
                c = cellword(a, e, w); t[c[:L]] = t.get(c[:L], 0) + m / 3
    return t
for L in (4, 8, 12):
    tb = nu_table(L); cnt = {}
    n = N - L
    for k in range(n): cnt[tuple(K[k:k + L])] = cnt.get(tuple(K[k:k + L]), 0) + 1
    tv = sum(abs(float(tb.get(w, 0)) - cnt.get(w, 0) / n) for w in set(tb) | set(cnt)) / 2
    print("length %2d: %4d words with nu > 0, %4d words in K's first 2^20 letters, total variation %.4f"
          % (L, len(tb), len(cnt), tv))
