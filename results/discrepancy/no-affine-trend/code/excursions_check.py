"""Finite checks for Section 4 of NOTE.md (local excursions). They illustrate; no proof step uses them. One core, about a minute.
A: exact minimum over ALL real b of the fraction of starts i<N with max_{l<=L}|P(i+l)-P(i)-b l|>M.
B: chunk code of Lemma 4.3 on K: equal codes to depth J force 2^J | x'-x (no codes collide at full depth).
C: window substitution of Section 4.4 on the {1,3} control: well defined, |theta|=first letter, sum |d_{n+1}-beta d_n| bounded."""
import numpy as np
def word(N, mode):
    b = 3 if mode == '13' else 2
    w = [1, b]; i = 1
    while len(w) < N:
        run = [b if i % 2 else 1]*w[i]
        if mode == '21' and run == [2, 2]: run = [2, 1]
        w.extend(run[1:] if i == 1 else run); i += 1
    return np.array(w[:N], dtype=np.int64)
print('A: min over real b of bad fraction')
N = 200000
for mode in ('12', '13', '21'):
    x = word(N + 5000, mode); P = np.r_[0, x.cumsum()]
    for M in ((1, 2, 3) if mode == '12' else (1, 3, 6)):
        lo = np.full(N, -np.inf); hi = np.full(N, np.inf); out = []
        for l in range(1, 4097):
            s = P[l:l+N] - P[:N]
            np.maximum(lo, (s-M)/l, out=lo); np.minimum(hi, (s+M)/l, out=hi)
            if l in (64, 256, 1024, 4096):
                ok = lo <= hi
                a = np.sort(lo[ok]); z = np.sort(hi[ok])
                # number of closed intervals containing b, maximal at some left end
                depth = (np.arange(1, len(a)+1) - np.searchsorted(z, a, side='left')).max() if len(a) else 0
                out.append('L=%d: %.4f' % (l, 1 - depth/N))
        print(mode, 'M=%d' % M, '  '.join(out))
print('B: chunk code on K')
x = word(2**22, '12'); P = np.r_[0, x.cumsum()]; g = 2*P - 3*np.arange(len(P))
for m in (2, 4, 8):
    I = 10; T = 2**I; L = 3*m; bad = 0; reps = [0]*(I+1)
    for c in range(0, 8*T, T):
        s = np.arange(c, c+T); e = s + L; A, Z = c, c+T+L
        recs = [(x[i:i+L].tobytes(),) for i in s]
        for j in range(I):
            top = g[A:Z+1].max()
            recs = [r + (int(top - g[u:v+1].max()),) for r, u, v in zip(recs, s, e)]
            seen = {}
            for i, r in enumerate(recs):
                if r in seen:
                    reps[j+1] += 1; bad += (i - seen[r]) % 2**(j+1) != 0
                else: seen[r] = i
            s, e, A, Z = P[s], P[e], P[A], P[Z]
    print('m=%d repeats by depth' % m, reps[1:], 'divisibility failures', bad)
print('C: window substitution, {1,3} control')
x = word(2**20, '13'); P = np.r_[0, x.cumsum()]
beta = max(np.roots([1, -2, 0, -1]).real); m = 40; th = {}; fail = 0; n = 100000
for a in range(n):
    w = x[a:a+m].tobytes(); im = tuple(x[v:v+m].tobytes() for v in range(P[a], P[a+1]))
    fail += th.setdefault(w, im) != im
print('letters', len(th), 'conflicting images', fail, 'closed', all(v in th for im in th.values() for v in im))
idx = {w: i for i, w in enumerate(th)}; Mx = np.zeros((len(th),)*2, dtype=np.int64)
for w, im in th.items():
    for v in im: Mx[idx[v], idx[w]] += 1
v = np.eye(len(th), dtype=np.int64); d = [np.ones(len(th))]
for k in range(25): v = Mx @ v; d.append(v.sum(0).astype(float))
d = np.array(d); print('spectral radius - beta: %.1e' % (max(abs(np.linalg.eigvals(Mx))) - beta),
  ' max over letters of sum_n |d_{n+1}-beta d_n| = %.3f' % abs(d[1:] - beta*d[:-1]).sum(0).max())
x = word(2**20, '12'); par = {}; first = {}
for mm in (10, 20, 40, 80):
    seen = {}; hit = None
    for a in range(200000):
        w = x[a:a+mm].tobytes()
        if seen.setdefault(w, a % 2) != a % 2: hit = a; break
    first[mm] = hit
print('K: first cut where a length-m word recurs with the other parity', first)
