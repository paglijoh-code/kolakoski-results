# Independent brute force for the finite-changes list (written by the referee).
# Usage: python3 -I brute.py N L   (N = flank length, L = largest central length).
# Lists every ordered pair (u,v) of central strings, first letters different and
# last letters different, that occurs as AuB and AvB in smooth words with common
# flanks |A| = |B| = N, and compares with the records of surgery.py.
import sys, os, re, io, contextlib
from functools import lru_cache
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
N = int(sys.argv[1]); L = int(sys.argv[2])
@lru_cache(maxsize=300000)
def cinf(w):                       # smooth (C-infinity) test for a finite word
    if len(w) <= 2: return True
    if '111' in w or '222' in w: return False
    runs = [len(m.group(0)) for m in re.finditer(r'1+|2+', w)]
    if runs[0] == 1: runs = runs[1:]
    if runs and runs[-1] == 1: runs = runs[:-1]
    return cinf(''.join(map(str, runs)))
level = ['1', '2']; n = 1
groups = defaultdict(set)          # (A,B) -> centres
while n < 2*N + L:
    level = [w + a for w in level for a in '12' if cinf(w + a)]
    n += 1
    if n >= 2*N + 1:
        for w in level:
            groups[(w[:N], w[-N:])].add(w[N:-N])
S = {(u, v) for cs in groups.values() for u in cs for v in cs
     if u[0] != v[0] and u[-1] != v[-1]}
with contextlib.redirect_stdout(io.StringIO()):
    import surgery
    R = surgery.classify()
rec = {r[-1] for r in R if r[2] > 0 and r[3] > 0 and max(r[2], r[3]) <= L}
print("flank", N, "max centre", L, "brute", len(S), "records", len(rec),
      "missing", len(rec - S), "extra", len(S - rec))
