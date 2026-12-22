"""Windows that meet the defect (NOTE.md, Theorem D): the exact discrepancy d_n of the 128
pairs of Theorem A.  The pairs are rebuilt with long common flanks from the core cycles and
exit paths of surgery.py.
Usage: python3 -I windows.py [NMAX]         (default NMAX = 140)"""
import sys, os, io, contextlib
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 140
with contextlib.redirect_stdout(io.StringIO()):
    import surgery as s
    G = s.core(); R = s.classify()
prev = {G[v][1]: (v, G[v][0]) for v in G}
def step(st, c):
    """st = (A,u,v,B) with common flanks A, B; c = letter-1 of the run at site 0"""
    A, u, v, B = st; k = (c-len(A)) % 2
    def ex(cu): return s.expand(A+cu+B, k), sum(map(int, A)), sum(map(int, A+cu))
    (x, a, b), (y, _, b2) = ex(u), ex(v)
    assert x[:a+1] == y[:a+1] and x[b-1:] == y[b2-1:]
    return x[:a+1], x[a+1:b-1], y[a+1:b2-1], x[b-1:]
F = NMAX+30
def build(seed, path):
    T = 0
    while True:
        T += 2; v = seed; cols = []
        for _ in range(T): v, c = prev[v]; cols.append(c)
        st = ('', v[0], v[1], '')
        for c in reversed(cols): st = step(st, c)
        assert (st[1], st[2]) == seed
        for c in path: st = step(st, int(c))
        if min(len(st[0]), len(st[3])) >= F: return st
P = set()
for r in R:
    if r[2] != r[3]: continue
    A, u, v, B = build(r[0], r[1]); assert (u, v) == r[4]
    if u > v: u, v = v, u
    P.add((A[-F:], u, v, B[:F]))
print('pairs', len(P), 'largest span', max(len(p[1]) for p in P))
def count(p, n):
    A, u, v, B = p; L = len(A); X = A+u+B; Y = A+v+B; I = range(-n+1, len(u))
    c = Counter(X[L+i:L+i+n] for i in I); c.subtract(Y[L+i:L+i+n] for i in I)
    return sum(t == 1 for t in c.values()), sum(t == -1 for t in c.values())
low = {}; below = {}
for n in range(1, NMAX+1):
    cs = {p: count(p, n) for p in P}
    low[n] = min(map(min, cs.values()))
    below[n] = [p for p in P if cs[p] != (n+len(p[1])-1,)*2]
print('n : least number of words with d_n = +1 or of words with d_n = -1 over all pairs ; pairs below n+s-1')
for n in list(range(1, 51))+[60, 80, 100, 140]:
    if n <= NMAX: print(n, low[n], len(below[n]))
last = max(n for n in below if below[n])
print('last n with a pair below n+s-1:', last)
print('at least n-2 for 14 <= n <= %d:' % NMAX, all(low[n] >= n-2 for n in range(14, NMAX+1)),
      '; at least n for 31 <= n <= %d:' % NMAX, all(low[n] >= n for n in range(31, NMAX+1)))
for A, u, v, B in sorted(below[last], key=lambda p: p[1:3]):
    n = last; L = len(A); X = A+u+B; Y = A+v+B; I = range(-n+1, len(u))
    eq = [(i, j) for i in I for j in I if X[L+i:L+i+n] == Y[L+j:L+j+n]]
    print(u, v, 'span', len(u), 'counts', count((A, u, v, B), n), 'equal windows (start in x, start in y)', eq)
