"""Brute-force tiles for depth n <= 14, exact arithmetic, standard library only.

A depth-n type is t = (a, g_0..g_{n-1}), a in {1,2}, g_j in {0,1}.  u_0 = a, u_{j+1} = E_{g_j}(u_j), where E_q expands a
word w into runs of lengths w[i] with alternating letters, the first run having letter 1+q.
Checks: identity f_n(t) = 1 + (1/3) sum_{j<n} delta(u_j)/1.5^j (f_n = |u_n|/1.5^n);  C_{n+1} = max_t [f_n(t) + |delta(u_t)|/(3*1.5^n)]
for n >= 0; C_n non-decreasing; prints C_n = max_t f_n(t), c_n = min over a = 2 types, and F_j = max_t delta(u_t).
"""
from fractions import Fraction as F
from itertools import product

def expand(w, q):
    out = []; x = 1 + q
    for k in w:
        out.extend([x] * k); x = 3 - x
    return out
delta = lambda w: w.count(2) - w.count(1)

N = 14
C = []; c = []; Fj = []
chain_C = None
for n in range(N + 1):
    best = F(0); worst = None; fmax = 0
    rec = F(0)
    for a in (1, 2):
        for g in product((0, 1), repeat=n):
            u = [a]; f = F(1); s = F(0)
            for j in range(n):
                s += F(delta(u)) / F(3, 2) ** j
                u = expand(u, g[j])
            f_direct = F(len(u)) / F(3, 2) ** n
            assert f_direct == 1 + s / 3                       # identity (I)
            best = max(best, f_direct)
            if a == 2: worst = f_direct if worst is None else min(worst, f_direct)
            fmax = max(fmax, delta(u))
            rec = max(rec, f_direct + F(abs(delta(u)), 3) / F(3, 2) ** n)
    if n >= 1: assert best >= C[-1]                            # C_n non-decreasing
    if n >= 1: assert best == recprev                          # C_n = max_t [f_{n-1}(t) + |delta|/(3 1.5^{n-1})]
    recprev = rec
    C.append(best); c.append(worst); Fj.append(fmax)
    print('n=%2d  max|u|=%5d  C_n=%.6f  c_n=%.6f  F_n=%d' % (n, best * F(3, 2) ** n, float(best), float(worst), fmax))
print('ALL OK')
