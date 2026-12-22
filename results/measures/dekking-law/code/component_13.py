#!/usr/bin/env python3
"""A test of Theorem 7.1 on a law whose components are known: run lengths {1,3} instead of {1,2}. Floating point.
Labels (c_{j+1},k_j) are independent and uniform on (1,0),(3,0),(3,1),(3,2), and c_0 is fair. Put s_j = +1 if c_j=1,
else -1, and t_j = (-1)^{k_j}. The signs I_j = s_j s_{j+1} t_{j+1} are shift invariant, so this site law is not ergodic.
Complementing level j flips I_j only, so I_j plays the part of B_j.
 (1) h<=5: the Bayes identity (7.1) for every address, with the field of I_0, I_1, ... cut off at m=h+2 signs.
 (2) three independent points: -(1/h) log P(A_h | I) against the predicted limit log 4 - 0.988304 log 2, where
     0.988304 bits is the value of h_back for {1,3} from the public note entropy/information-gap.
Standard library, fixed seeds, a few seconds."""
from math import log
from random import Random
from itertools import product
from collections import defaultdict
PAIRS = [((1, 1), .25), ((-1, 1), .5), ((-1, -1), .25)]      # (s_{j+1}, t_j), parity of k only

# (1) ---------------------------------------------------------------------------------------------
worst = 0.0; n_cases = 0
for h in range(1, 6):
    m = h + 2                                    # signs I_0..I_{m-1}; pairs P_1..P_{m+1}
    joint = defaultdict(float)                   # (s_0, P_1..P_h ; I_0..I_{m-1})
    for s0 in (1, -1):
        for ps in product(PAIRS, repeat=m + 1):
            w = .5
            for _, v in ps: w *= v
            s = [s0] + [p[0][0] for p in ps]; t = [p[0][1] for p in ps]
            I = tuple(s[j] * s[j + 1] * t[j + 1] for j in range(m))
            joint[((s0,) + tuple(p[0] for p in ps[:h]), I)] += w
    pA = defaultdict(float); pAI = [defaultdict(float) for _ in range(m + 1)]; pI = [defaultdict(float) for _ in range(m + 1)]
    for (a, I), w in joint.items():
        pA[a] += w
        for i in range(m + 1):
            pAI[i][(a, I[i:])] += w; pI[i][I[i:]] += w
    for (a, I), w in joint.items():
        direct = pAI[0][(a, I)] / pI[0][I]
        q = pA[a]
        for i in range(h + 1):                   # P(B_i | tail, A) / P(B_i | tail)
            q *= (pAI[i][(a, I[i:])] / pAI[i + 1][(a, I[i + 1:])]) / (pI[i][I[i:]] / pI[i + 1][I[i + 1:]])
        worst = max(worst, abs(direct / q - 1)); n_cases += 1
print(f"(1) identity (7.1): {n_cases} atoms, max relative error below 1e-12: {worst < 1e-12}")

# (2) ---------------------------------------------------------------------------------------------
def run(h, seed):
    rng = Random(seed); extra = 60; N = h + extra
    c = [rng.choice((1, 3))]; k = []
    for _ in range(N + 2):
        a, b = rng.choice(((1, 0), (3, 0), (3, 1), (3, 2))); c.append(a); k.append(b)
    s = [1 if a == 1 else -1 for a in c]; t = [(-1) ** b for b in k]
    I = [s[j] * s[j + 1] * t[j + 1] for j in range(N)]
    def fwd(v, frm):                             # v: weights on (s_j, s_{j+1}) at j=frm; log prob of I_frm..I_{N-1}
        L = 0.0
        for j in range(frm, N):
            nv = defaultdict(float)
            for (a, b), w in v.items():
                for (c2, tt), p in PAIRS:
                    if a * b * tt == I[j]: nv[(b, c2)] += w * p
            z = sum(nv.values()); L += log(z); v = {x: y / z for x, y in nv.items()}
        return L
    top = {(a, b): .5 * (.25 if b == 1 else .75) for a in (1, -1) for b in (1, -1)}
    full = fwd(top, 0)
    # given the address A_h: I_0..I_{h-2} are determined; I_{h-1} needs k_h
    cond = fwd({(s[h - 1], s[h]): 1.0}, h - 1)
    logP = -log(2) - h * log(4) + cond - full    # log P(A_h | I)
    return -logP / h
pred = log(4) - 0.988304 * log(2)
print(f"(2) predicted log 4 - h_back = {pred:.5f} nats (log 4 = {log(4):.5f}; fair branch weights would give {log(2):.5f})")
for h in (100, 1000, 10000, 200000):
    print(f"    h={h:6d}  -(1/h) log P(A_h|I) = " + "  ".join(f"{run(h, sd):.5f}" for sd in (1, 2, 3)))
