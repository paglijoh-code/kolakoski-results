#!/usr/bin/env python3
"""Exact finite checks for the note "Balance along one tower of the Kolakoski recursion".

Standard library only, integers and fractions only, one core, well under a minute.
Decimals are printed from exact fractions, rounded to nearest.
None of these checks is used in a proof.

Alphabets: {1,2} (Q = 3 labels) and {1,3} (Q = 4 labels).  A type of length r is a letter
followed by r-1 phase bits; it determines rows 0..r-1 and the length of row r, and row r up to
the exchange of the two letters.  Label law: a type t has mass L_r(t)/Q^r.
Length-weighted law: the same law conditioned on the root being the larger letter.
"""
from fractions import Fraction
from itertools import product


def expand(word, bit, big):
    """Run lengths = letters of word, alternating letters, first run letter 1 (bit 0) or big (bit 1)."""
    out = []
    a = big if bit else 1
    b = 1 + big - a
    for c in word:
        out.extend([a] * c)
        a, b = b, a
    return out


def dec(x, n):
    """Exact fraction to n decimals, rounded half up."""
    x = Fraction(x)
    s = "-" if x < 0 else ""
    k = (abs(x) * 10**n * 2 + 1).__floor__() // 2
    return f"{s}{k // 10**n}.{k % 10**n:0{n}d}"


def table(big, height):
    """Per height r: U_r, E d_r^2 and E C_r^2 under the length-weighted law, extreme lengths."""
    Q = 1 + big
    rows = []
    level = {(1,): [1], (big,): [big]}          # types of length 1, row 0
    for r in range(1, height + 1):
        U = Fraction(0)
        D2 = Fraction(0)
        C2 = Fraction(0)
        tot = 0
        lens = []
        nxt = {}
        for t, w in level.items():
            # row r up to letter exchange; continue with both bits for the next level
            v0 = expand(w, 0, big)
            L = len(v0)
            tot += L
            om = 0
            pre = []
            for c in v0:
                om += 1 if c == big else -1
                pre.append(om)
            # C_r = max |om_i * L - i * om| / L^2
            m = 0
            for i, s in enumerate(pre, 1):
                x = s * L - i * om
                if x < 0:
                    x = -x
                if x > m:
                    m = x
            U += Fraction(om * om, L)            # L * d^2
            if t[0] == big:
                D2 += Fraction(om * om, L)
                C2 += Fraction(m * m, L * L * L)  # L * C^2
                lens.append(L)
            if r < height:
                nxt[t + (0,)] = v0
                nxt[t + (1,)] = [Q - c for c in v0]
        assert tot == Q**r                        # the label law is a probability
        assert sum(lens) == big * Q**(r - 1)      # so is the length-weighted law
        rows.append((r, U / Q**r, D2 / (big * Q**(r - 1)), C2 / (big * Q**(r - 1)), min(lens), max(lens)))
        level = nxt
    return rows


def share_identity(big, height):
    """Identity (8): all unions of initial row-h sites, all h <= r, all types.  Returns the number of cases."""
    n = 0
    for r in range(1, height + 1):
        for a in (1, big):
            for bits in product((0, 1), repeat=r):
                word = [a]
                owner = {}                        # h -> index of the row-h ancestor of each current site
                for h in range(0, r + 1):
                    if h:
                        for k in owner:
                            owner[k] = [o for o, c in zip(owner[k], word) for _ in range(c)]
                        word = expand(word, bits[h - 1], big)
                    owner[h] = list(range(len(word)))
                L, L1 = len(word), sum(word)
                om = sum(1 if c == big else -1 for c in word)
                for h in range(0, r + 1):
                    size = om_v = wt = 0
                    own = owner[h] + [None]
                    for i, c in enumerate(word):
                        size += 1
                        wt += c
                        om_v += 1 if c == big else -1
                        if own[i + 1] != own[i]:  # a prefix made of complete row-h tiles
                            lhs = Fraction(wt, L1) - Fraction(size, L)
                            rhs = Fraction((big - 1) * (om_v * L - size * om), 2 * L * L1)
                            assert lhs == rhs
                            n += 1
    return n


def growth(big_rows):
    """m_{k+h} >= m_k m_h / 5 (k >= 3) and M_{k+h} <= M_k M_h from the table over {1,2}."""
    m = {0: 1}
    M = {0: 1}
    for r, _, _, _, lo, hi in big_rows:
        m[r], M[r] = lo, hi
    top = max(m)
    n = 0
    for k in range(top + 1):
        for h in range(top + 1 - k):
            assert M[k + h] <= M[k] * M[h]
            if k >= 3:
                assert 5 * m[k + h] >= m[k] * m[h]
            n += 1
    for k in range(1, top):
        assert 2 * m[k + 1] <= 3 * m[k] and 2 * M[k + 1] >= 3 * M[k]
    return n


def kolakoski(n):
    k = [1, 2, 2]
    i = 2
    while len(k) < n:
        k.extend([3 - k[-1]] * k[i])
        i += 1
    return k[:n]


def constant_ray_12(height):
    """W_r(2; 1^r) = K_2 ... K_{u_r}, and the rows are nested as prefixes."""
    w = [2]
    u = 2
    K = kolakoski(200000)
    pre = [0]
    for c in K:
        pre.append(pre[-1] + c)
    prev = None
    for r in range(height + 1):
        if r:
            w = expand(w, 1, 2)
            u = pre[u]
        assert len(w) == u - 1 and w == K[1:u]
        if prev is not None:
            assert w[: len(prev)] == prev
        prev = w
    return u


def constant_ray_13(height):
    """Over {1,3}, root 3, all phases 1: d_r for r = 1..height by the count recursion of the note."""
    A, B, C, D = 0, 1, 0, 0       # (1,even), (3,even), (1,odd), (3,odd)
    out = []
    for _ in range(height):
        A, B, C, D = D, A + 2 * B, C + 2 * D, B
        out.append(Fraction(B + D - A - C, A + B + C + D))
    # cross-check with literal words
    w = [3]
    for r in range(12):
        w = expand(w, 1, 3)
        assert Fraction(sum(1 if c == 3 else -1 for c in w), len(w)) == out[r]
    return out


def main():
    print("Label law and length-weighted law, exact enumeration of all types")
    for big, height in ((2, 14), (3, 11)):
        rows = table(big, height)
        for a, b in zip(rows, rows[1:]):
            assert b[1] <= a[1]                   # U_r is nonincreasing
        print(f"alphabet {{1,{big}}}: total masses 1 at every height; U_r nonincreasing up to height {height}")
        print("   r   U_r        E d_r^2    E C_r^2        min L_r  max L_r   (last three: root %d)" % big)
        for r, U, D2, C2, lo, hi in rows:
            print(f"  {r:2d}   {dec(U, 7)}  {dec(D2, 7)}  {dec(C2, 9)}  {lo:8d} {hi:8d}")
        if big == 2:
            print(f"  growth inequalities (2)-(4): {growth(rows)} pairs (k,h), no failure")
    print("identity (8), all types and all initial unions:")
    print(f"  {{1,2}} to height 8: {share_identity(2, 8)} cases, no failure")
    print(f"  {{1,3}} to height 6: {share_identity(3, 6)} cases, no failure")
    u = constant_ray_12(24)
    print(f"rows of K: W_r(2;1^r) = K_2...K_(u_r), nested prefixes, r <= 24 (u_24 = {u})")
    out = constant_ray_13(40)
    s_lo, s_hi = Fraction(22055694, 10**7), Fraction(22055695, 10**7)
    f = lambda z: z**3 - 2 * z**2 - 1
    assert f(s_lo) < 0 < f(s_hi)
    assert s_lo < 2 + out[-1] < s_hi
    print("constant ray over {1,3}: 2.2055694 < s < 2.2055695 for the root s of z^3 = 2z^2 + 1;")
    print("  d_r for r = 10, 20, 40: " + ", ".join(dec(out[r - 1], 7) for r in (10, 20, 40)))
    print("all checks passed")


if __name__ == "__main__":
    main()
