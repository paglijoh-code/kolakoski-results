#!/usr/bin/env python3
"""Exact I(A_n ; I_0..I_{D-1}) in the {1,3} toy for large D, via
I(A_n; I) = H(I_0..I_{D-1}) - H(I_{n-1}..I_{D-1} | s_{n-1}, s_n),
since given A_n the invariants I_0..I_{n-2} are fixed and I_{n-1}, I_n, ... depend on A_n only through
(s_{n-1}, s_n) (I_{n-1} = s_{n-1} s_n t_n with t_n in Z_{n+1}; higher I's use s_n and digits above A_n).
So the second term is H(I_{n-1}..I_{D-1} | s_{n-1}, s_n), computed exactly below."""
import sys
from math import log2
from collections import defaultdict
PAIRS = [((1, 1), .25), ((-1, 1), .5), ((-1, -1), .25)]
def H(d): return -sum(v * log2(v) for v in d.values() if v > 0)
def joint(m, ps0):
    """law of ((s_0, s_1), I_0..I_{m-1}); s_0 with P(-)=ps0."""
    st = defaultdict(float)
    for s0, w0 in ((1, 1 - ps0), (-1, ps0)):
        for (s1, _), w in PAIRS: st[((s0, s1), (), s0, s1)] += w0 * w
    for _ in range(m):
        nx = defaultdict(float)
        for (key, I, a, b), w in st.items():
            for (c, t), v in PAIRS: nx[(key, I + (a * b * t,), b, c)] += w * v
        st = nx
    out = defaultdict(float)
    for (key, I, _, _), w in st.items(): out[(key, I)] += w
    return out
D = int(sys.argv[1])
J0 = joint(D, 0.5); pI = defaultdict(float)
for (k, I), w in J0.items(): pI[I] += w
HI = H(pI)
prev = None
for n in range(1, 9):
    J = joint(D - n + 1, 0.5 if n == 1 else 0.75)   # plays (s_{n-1}, s_n), I_{n-1}..I_{D-1}
    pk = defaultdict(float)
    for (k, I), w in J.items(): pk[k] += w
    Hc = H(J) - H(pk)
    val = HI - Hc
    print(f"D={D} n={n} I(A_n;I_0..I_{D-1})={val:.6f}" + ("" if prev is None else f"  increment={val-prev:.6f}"))
    prev = val
