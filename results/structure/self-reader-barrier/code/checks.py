#!/usr/bin/env python3
"""Finite sanity checks for NOTE.md (standard-library Python 3 only).

None of these computations is a step of a proof. They check, on small cases:
  Part A  the crossing identities of Section 2 (exhaustively, small t and s);
  Part B  literal self-reading, Lemma 2.2, formula (2.3) and Lemma 2.3(a)
          on random self-readers over {1, 2, Q} (Section 2);
  Part C  Input S and Lemma 5.1 on a prefix of K, and inequality (5.2)
          of Theorem 5.3 on rows of K (Section 5).
Output is deterministic (fixed seeds).
"""
import random
import sys
from functools import lru_cache
from itertools import product

sys.setrecursionlimit(10000)

# ---------------------------------------------------------------- Part A


@lru_cache(maxsize=None)
def cross(c, x):
    """Binary crossing map g_c on a finite bit tuple x: g_c(p, y) = (1-p, g_{1+p}^c y)."""
    if not x:
        return x
    p, y = x[0], x[1:]
    for _ in range(c):
        y = cross(1 + p, y)
    return (1 - p,) + y


def power(a, k, x):
    for _ in range(k):
        x = cross(a, x)
    return x


def B(t, x):
    """Flip of bit 2t under g_1^(2^t); needs len(x) >= 2t+1."""
    return power(1, 2 ** t, x)[2 * t] ^ x[2 * t]


def A(t, x):
    """A_t(x) = (1 + x_0) B_t(sigma x); needs len(x) >= 2t+2."""
    return (1 - x[0]) * B(t, x[1:])


def vectors(n):
    return [tuple(v) for v in product((0, 1), repeat=n)]


def part_a():
    print("Part A: crossing identities (exhaustive)")
    for t in range(1, 5):
        n = 2 * t + 2
        ok_fix1 = ok_fix2 = True
        for x in vectors(n):
            y1, y2 = power(1, 2 ** t, x), power(2, 2 ** t, x)
            ok_fix1 &= y1[:2 * t] == x[:2 * t]
            ok_fix2 &= y2[:2 * t + 1] == x[:2 * t + 1]
        print(f"  t={t}: g1^(2^t) fixes 2t bits: {ok_fix1}; g2^(2^t) fixes 2t+1 bits: {ok_fix2}")
    print("  B_1 = 1 on all 3-bit vectors:", all(B(1, x) == 1 for x in vectors(3)))
    for t in range(2, 5):
        n = 2 * t + 1
        xs = vectors(n)
        dep = all(B(t, x) == B(t, x[:2 * t - 2] + (0,) * (n - 2 * t + 2)) for x in xs)
        inv = all(B(t, cross(1, x)) == B(t, x) for x in xs)
        print(f"  t={t}: B_t depends only on bits <= 2t-3: {dep}; B_t is g_1-invariant: {inv}")
    for t in range(1, 4):
        n = 2 * t + 3
        ok = True
        for x in vectors(n):
            if B(t, x) == 1:
                # B_{t+1} + x_{2t-1} must depend only on bits 0..2t-2
                for b in (0, 1):
                    xb = x[:2 * t - 1] + (b,) + x[2 * t:]
                    ref = x[:2 * t - 1] + (0,) + x[2 * t:]
                    ok &= (B(t + 1, xb) ^ b) == (B(t + 1, ref) ^ 0)
            else:
                ok &= B(t + 1, x) == 0
        print(f"  t={t}: B_(t+1) = B_t (x_(2t-1) + F_t(x_0..x_(2t-2))): {ok}")
    for t in range(2, 5):
        n = 2 * t + 2
        ok = all(sum(A(t, power(1, q, x)) for q in range(2 ** t)) % 2 == B(t - 1, x)
                 for x in vectors(n))
        print(f"  t={t}: sum_(q<2^t) A_t(g_1^q x) = B_(t-1)(x): {ok}")
    for s in range(2, 5):
        Q, H = 2 ** s + 1, 2 * s + 2
        agree = differ = True
        for x in vectors(H):
            yq, y1 = cross(Q, x), cross(1, x)
            agree &= yq[:H - 1] == y1[:H - 1]
            differ &= (yq[H - 1] ^ y1[H - 1]) == A(s, x)
        ok9 = all(sum(A(s, power(1, q, y)) for q in range(1, 2 ** s + 1)) % 2 == B(s - 1, y)
                  for y in vectors(H))
        print(f"  s={s} (Q={Q}, H={H}): g_Q = g_1 on H-1 bits: {agree}; "
              f"differ at bit H-1 by A_s: {differ}; identity (2.5): {ok9}")


# ---------------------------------------------------------------- Part B


def self_reader(length, Q, choice):
    """Word c_0 c_1 ... with run i of value a_i = 2 (i odd), choice(i) in {1, Q} (i even)."""
    c = [1, 2, 2]
    i = 2
    while len(c) < length:
        a = 2 if i % 2 else choice(i)
        c.extend([a] * c[i])
        i += 1
    return c[:length]


def prefix_sums(c):
    P = [0]
    for v in c:
        P.append(P[-1] + v)
    return P


def ray(P, i, n):
    out = []
    for _ in range(n):
        if i >= len(P):
            return None
        out.append(i % 2)
        i = P[i]
    return tuple(out)


def runs(c):
    out, k = [], 0
    while k < len(c):
        l = k
        while l < len(c) and c[l] == c[k]:
            l += 1
        out.append(l - k)
        k = l
    return out


def part_b():
    print("Part B: random self-readers over {1, 2, Q}")
    for s, rho, seed in ((2, 0.3, 1), (3, 0.2, 2)):
        Q, H = 2 ** s + 1, 2 * s + 2
        rng = random.Random(seed)
        table = {}

        def choice(i, table=table, rng=rng, Q=Q, rho=rho):
            if i not in table:
                table[i] = Q if (i >= 30 and rng.random() < rho) else 1
            return table[i]

        length = 80000
        c = self_reader(length, Q, choice)
        P = prefix_sums(c)
        rl = runs(c)
        literal = rl[:-1] == c[:len(rl) - 1]
        # crossing checks at every cut whose H-bit ray is available
        nchk = fail_h = fail_h1 = fail_f4 = 0
        x0 = (0,) * H
        cur = x0
        for i in range(length - 1):
            xi, xn = ray(P, i, H), ray(P, i + 1, H)
            if xi is None or xn is None:
                break
            nchk += 1
            if xi != cur:
                fail_f4 += 1
            if cross(c[i], xi) != xn:
                fail_h += 1
            r = 1 if c[i] in (1, Q) else 2
            if cross(r, xi[:H - 1]) != xn[:H - 1]:
                fail_h1 += 1
            cur = cross(c[i], cur)
        # toggle test, identity (2.6)
        ntog = fail_tog = fail_pref = 0
        evens = [i for i in range(40, 400, 2)]
        for i in evens:
            alt = dict(table)
            choice(i)
            alt[i] = 1 if table[i] == Q else Q
            c2 = self_reader(length, Q, lambda k, alt=alt: alt.get(k, choice(k)))
            P2 = prefix_sums(c2)

            def dH(PP, ii):
                a, b = ray(PP, ii, H + 1), ray(PP, ii + 1, H + 1)
                return None if a is None or b is None else a[H] ^ b[H]

            d1, d2 = dH(P, i), dH(P2, i)
            if d1 is None or d2 is None:
                continue
            ntog += 1
            Cs = sum(A(s, ray(P, j, H)) for j in range(P[i], P[i + 1])) % 2
            if d1 ^ d2 != Cs:
                fail_tog += 1
            if any(ray(P, j, H - 1) != ray(P2, j, H - 1) for j in range(P[i], P[i + 1] + 1)):
                fail_pref += 1
        nq = sum(1 for v in c if v == Q)
        print(f"  s={s} Q={Q} H={H}: literal self-reading on {len(rl) - 1} runs: {literal}; "
              f"Q letters among {length}: {nq}")
        print(f"    cuts checked {nchk}: g_c on H bits failures {fail_h}; "
              f"g_r(c) on H-1 bits failures {fail_h1}; left-to-right X_H failures {fail_f4}")
        print(f"    toggles {ntog}: Delta_H change != C_s failures {fail_tog}; "
              f"X_(H-1) on the run changed {fail_pref}")


# ---------------------------------------------------------------- Part C


def kolakoski(n):
    c = [1, 2, 2]
    i = 2
    while len(c) < n:
        c.extend([1 + (i % 2)] * c[i])
        i += 1
    return c[:n]


def part_c():
    print("Part C: the Kolakoski sequence")
    N = 600000
    K = kolakoski(N)
    P = prefix_sums(K)
    X = 0
    for k, v in enumerate(K):
        if v == 2:
            X |= 1 << k
    mask = (1 << N) - 1
    halves = []
    depth_max = 0
    for h in range(1, 61):
        eq = ~(X ^ (X >> h)) & mask & ((1 << (N - h)) - 1)
        # positions p with eq[p..p+h-1] all set
        run, got = eq, 1
        while got < h:
            step = min(got, h - got)
            run &= run >> step
            got += step
        run &= (1 << (N - 2 * h + 1)) - 1 if N - 2 * h + 1 > 0 else 0
        if run:
            halves.append(h)
            p = 0
            while run:
                low = run & -run
                p = low.bit_length() - 1
                run ^= low
                a, b = ray(P, p, 3), ray(P, p + h, 3)
                if a is None or b is None:
                    continue
                d = 0
                while d < 3 and a[d] == b[d]:
                    d += 1
                if d > depth_max:
                    depth_max = d
                    depth_h = h
    print(f"  square half-lengths <= 60 in the first {N} letters: {halves}")
    print(f"  largest phase-agreement depth at a square: {depth_max} (half-length {depth_h})")

    # Theorem 5.3 on rows of K
    def BL(L):
        k = 0
        while (4 / 3) ** k < L:
            k += 1
        return 2 + 2 * k

    row = [2]
    while row[-1] < N:
        row.append(P[row[-1]])
    worst = 0.0
    cases = viol = 0
    for g in range(10, 24):
        lo, hi = row[g], row[g + 1]
        for n in range(2, 40):
            if ray(P, hi, n) is None:
                break
            cnt = {}
            for i in range(lo, hi):
                key = ray(P, i, n)
                d = cnt.setdefault(key, [0, 0])
                d[K[i] - 1] += 1
            q = max(a + b for a, b in cnt.values())
            m = max(min(a, b) for a, b in cnt.values())
            Nn = hi - lo
            cases += 1
            if q >= 2:
                L = -(-4 * Nn // (q - 1))
                bound = 3 + 4 * m * BL(L)
                if q > bound:
                    viol += 1
                worst = max(worst, q / bound)
    print(f"  inequality (5.2) on rows g = 10..23, all depths n >= 2 available: "
          f"{cases} cases, {viol} violations, max q/bound = {worst:.3f}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
