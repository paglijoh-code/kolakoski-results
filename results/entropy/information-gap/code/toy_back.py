#!/usr/bin/env python3
"""Test the backward identity on the {1,3} toy.
Toy digits: c_0 fair; Z_{j+1} = (c_{j+1}, k_j) iid uniform on (1,0),(3,0),(3,1),(3,2).
Shift invariants I_j = s_j s_{j+1} t_{j+1}, s_j = eps(c_j), t_j = (-1)^{k_j}; (s_{j+1}, t_j) is one digit pair:
(+,+) 1/4, (-,+) 1/2, (-,-) 1/4.  Branch at level j = I_j (complement at level j flips s_j only).
Prediction of the reverse-branch identity: slope of I(A_n; Xi) = h_back = H(I_1 | I_2, I_3, ...) under the level-1 law
(s_1 = - w.p. 3/4), and h_back = E h2((1 + 2 xi_+[3]) / 4) with xi[3] = P_nu(c_0 = 3 | I_0, I_1, ...).
Exact DP over m levels (finite truncation; convergence in m is shown)."""
import sys
from math import log2
from collections import defaultdict
PAIRS = [((1, 1), .25), ((-1, 1), .5), ((-1, -1), .25)]   # (s_{j+1}, t_j)

def law(m, ps0_minus):
    """joint law of (s_0, I_0..I_{m-1}) with P(s_0=-1)=ps0_minus, other digits iid."""
    # state: (s0, Ituple, s_j, s_{j+1}) before drawing pair (s_{j+2}, t_{j+1})
    st = defaultdict(float)
    for s0, w0 in ((1, 1 - ps0_minus), (-1, ps0_minus)):
        for (s1, _t0), w in PAIRS:
            st[(s0, (), s0, s1)] += w0 * w
    for j in range(m):
        nx = defaultdict(float)
        for (s0, I, sj, sj1), w in st.items():
            for (sj2, tj1), v in PAIRS:
                nx[(s0, I + (sj * sj1 * tj1,), sj1, sj2)] += w * v
        st = nx
    out = defaultdict(float)
    for (s0, I, _, _), w in st.items():
        out[(s0, I)] += w
    return out

def H(d):
    return -sum(v * log2(v) for v in d.values() if v > 0)

def h2(p):
    return 0.0 if p <= 0 or p >= 1 else -p * log2(p) - (1 - p) * log2(1 - p)

for m in range(2, int(sys.argv[1]) + 1):
    L1 = law(m, 0.75)                      # level-1 law: s here plays s_1, I here plays I_1..I_m
    pI = defaultdict(float); pT = defaultdict(float)
    for (s, I), w in L1.items():
        pI[I] += w; pT[I[1:]] += w
    hb = H(pI) - H(pT)                     # H(I_1 | I_2..I_m) under level-1 law
    # tilt formula: d(label) = P_nu(s_0=-1 | I_0..I_{m-1}) under nu (s_0 fair)
    L0 = law(m, 0.5)
    pm = defaultdict(float); pt = defaultdict(float)
    for (s, I), w in L0.items():
        pt[I] += w
        if s == -1: pm[I] += w
    d = {I: pm[I] / pt[I] for I in pt}
    # E over parent label J=(I_2..I_m) [level-1 law] of h2((1+2 d(+,J))/4); compare weights directly too
    tilt = 0.0; maxdev = 0.0
    for J, wJ in pT.items():
        if len(J) != m - 1: continue
        dp = d.get((1,) + J); dmn = d.get((-1,) + J)
        if dp is None or dmn is None: continue
        q = (1 + 2 * dp) / 4                   # predicted P(I_1=+ | J)
        tilt += wJ * h2(q)
        actual = pI.get((1,) + J, 0) / wJ
        maxdev = max(maxdev, abs(actual - q), abs(dp + dmn - 1))
    print(f"m={m:2d}  H(I_1|I_2..I_m)={hb:.6f}  E h2((1+2xi[3])/4)={tilt:.6f}  max|P(I1=+|J)-(1+2d)/4|,|d+d'-1| = {maxdev:.2e}", flush=True)
