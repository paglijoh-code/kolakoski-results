#!/usr/bin/env python3
"""exact finite-depth checks of the adic digit description of nu_sym.

Digits (site convention): c_0 in {1,2}; for j>=1, Z_j=(c_j,k_{j-1}), k_{j-1}<c_j.
nu_sym: c_0 fair, Z_j i.i.d. uniform on {(1,0),(2,0),(2,1)}; each depth-n cylinder has mass (1/2)3^-n.

Checks (all exact enumeration):
 1. A_n <-> (T_n, offset) is a bijection; T_n = (c_n, left-boundary letters at levels n-1..0);
    hence P(T_n=t) = L_t/(2*3^n) and offset|T_n uniform (offset step of Claim A).
 2. The carry map on digits equals "move origin one site right inside the n-tile", and it maps
    depth-n cylinders injectively to depth-n cylinders (invariance of the product law).
 3. Size bias: the site law of x^(1) has c_1 = 2 with prob 2/3, i.e. (x_0/(3/2)) * nu .
 4. Flipping c_i (keeping Z_{>i}) complements the level-i tile word and leaves levels >i fixed
    (x^(i) -> complement of x^(i), same x^(i+1), same k_i): basis of the step-3 repair.
 5. Run-length check: the level-(j) word inside the tile, read as runs from the origin's run,
    reproduces the level-(j+1) word (derivative from a site = run containing origin at index 0).
"""
import itertools, sys
from fractions import Fraction as Fr

def digit_strings(n):
    pairs = [(1,0),(2,0),(2,1)]
    for c0 in (1,2):
        for Z in itertools.product(pairs, repeat=n):
            yield (c0,) + tuple(Z)

def expand(n, A):
    """Return list of level words W[n..0] of the n-tile containing the origin, and origin offsets."""
    c = [A[0]] + [z[0] for z in A[1:]]          # c_0..c_n
    k = [z[1] for z in A[1:]]                   # k_0..k_{n-1}
    W = {n: [c[n]]}; pos = {n: 0}
    for j in range(n, 0, -1):                   # build level j-1 from level j
        word = W[j]; p = pos[j]
        # letters of level j-1: runs of length word[m]; the run at index p has letter c[j-1];
        # runs alternate in letter.
        lower = []; start_of = []
        for m, v in enumerate(word):
            letter = c[j-1] if (m - p) % 2 == 0 else 3 - c[j-1]
            start_of.append(len(lower))
            lower += [letter] * v
        W[j-1] = lower; pos[j-1] = start_of[p] + k[j-1]
    return W, pos, c, k

def tile_type(n, W):
    return (W[n][0],) + tuple(W[j][0] for j in range(n-1, -1, -1))

def runs_from(word, p):
    """run lengths of word, as list, and index of run containing p"""
    runs = []; idx = None; i = 0
    while i < len(word):
        j = i
        while j < len(word) and word[j] == word[i]: j += 1
        if i <= p < j: idx = len(runs)
        runs.append(j - i); i = j
    return runs, idx

def carry(n, A):
    c = [A[0]] + [z[0] for z in A[1:]]; k = [z[1] for z in A[1:]]
    for m in range(n):
        if k[m] < c[m+1] - 1:
            k[m] += 1
            for i in range(m):
                k[i] = 0; c[i] = 3 - c[i]
            c[m] = c[m]  # unchanged
            # note: c_i for i<m flips; c_m unchanged
            for i in range(m): pass
            return (c[0],) + tuple((c[j+1], k[j]) for j in range(n))
        # else carry
    return None  # origin at right end of the n-tile

def main(nmax):
    out = []
    for n in range(1, nmax+1):
        seen = {}; Lt = {}; ok_runs = True; ok_flip = True
        for A in digit_strings(n):
            W, pos, c, k = expand(n, A)
            t = tile_type(n, W); key = (t, pos[0])
            assert key not in seen, "A_n -> (T_n,offset) not injective"
            seen[key] = A; Lt[t] = len(W[0])
            # 5. derivative from a site
            for j in range(0, n):
                runs, idx = runs_from(W[j], pos[j])
                # inner runs of W[j] equal W[j+1] (tile word boundaries align with runs)
                if runs != W[j+1] or idx != pos[j+1]: ok_runs = False
            # 4. flip c_i keeping everything above: tile words at levels <= i complement
            for i in range(0, n):
                # flipping c_i changes the run lengths of level i-1, so levels < i are re-chosen
                # (k_{i-1} := 0); only level i and above are compared.
                cc = list(c); kk = list(k); cc[i] = 3 - cc[i]
                if i >= 1: kk[i-1] = 0
                B = (cc[0],) + tuple((cc[j+1], kk[j]) for j in range(n))
                W2, pos2, _, _ = expand(n, B)
                if W2[i] != [3 - v for v in W[i]] or pos2[i] != pos[i]: ok_flip = False
                for j in range(i+1, n+1):
                    if W2[j] != W[j]: ok_flip = False
        # 1. surjectivity onto (t, offset<L_t)
        total = sum(Lt.values()); assert total == len(seen) == 2 * 3**n
        PT = {t: Fr(L, 2 * 3**n) for t, L in Lt.items()}
        assert sum(PT.values()) == 1
        # 2. carry = move right, injective
        img = set(); ok_carry = True
        for (t, off), A in seen.items():
            B = carry(n, A)
            if off == Lt[t] - 1:
                if B is not None: ok_carry = False
                continue
            if B is None or seen.get((t, off + 1)) != B: ok_carry = False
            img.add(B)
        # 3. size bias of c_1 (site law): fraction of digit strings with c_1=2
        p2 = Fr(sum(1 for A in digit_strings(n) if A[1][0] == 2), 2 * 3**n)
        out.append(f"n={n}: cylinders={len(seen)} tile types={len(Lt)} sum L_t={total} "
                   f"bijection=OK carry=move-right:{ok_carry} runs-from-site:{ok_runs} "
                   f"flip-c_i=complement:{ok_flip} P(c_1=2)={p2}")
    print("\n".join(out))

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
