"""Finite checks for core states (NOTE.md, Lemmas 6, 7, 8 and the constants of Section 8).
Usage: python3 -I core_checks.py"""
import sys, os, io, contextlib
from itertools import groupby, product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
with contextlib.redirect_stdout(io.StringIO()):
    import surgery
    CORE = {v: z[1] for v, z in surgery.core().items()}       # state -> core successor (one expansion)
    REC = surgery.classify()

def runs(w): return [(k, len(list(g))) for k, g in groupby(w)]
def smooth(w):
    while w:
        r = [n for _, n in runs(w)]
        if max(r) > 2: return False
        if r[0] == 1: r = r[1:]
        if r and r[-1] == 1: r = r[:-1]
        w = ''.join(map(str, r))
    return True
def bar(c): return str(3 - int(c))
def E(w, c):                                                   # expansion, first run has letter c
    out = []
    for a in w: out.append(c * int(a)); c = bar(c)
    return ''.join(out)
def W(n): return [w for w in map(''.join, product('12', repeat=n)) if smooth(w)]

# (1) forced flank letters of a core state, each side separately
LET = {}
for a, b in CORE:
    left  = [c for c in '12' if smooth(bar(c)+c+a) and smooth(bar(c)+c+b)]
    right = [d for d in '12' if smooth(a+d+bar(d)) and smooth(b+d+bar(d))]
    assert len(left) == len(right) == 1 and left == right
    LET[a, b] = left[0]
for s in CORE:                                                 # the forced decoding is the core predecessor
    c = LET[s]
    p = tuple(''.join(str(n) for _, n in runs(c+w+c)) for w in s)
    assert p in CORE and CORE[p] == s
print("(1) forced letter of each core state")
for s in sorted(CORE): print("   ", *s, LET[s])

# (2) matched region between two core states, started at every M with 1 <= |M| <= 7 that fits between them:
#     both rows smooth, and end letters forced when |M| >= 2
best_steps = best_len = cases = 0; wit = None
for m in range(1, 8):
    for M0 in W(m):
        for e0 in sorted(CORE):
            for f0 in sorted(CORE):
                if m > 1 and (M0[0] != LET[e0] or M0[-1] != LET[f0]): continue
                if not (smooth(e0[0]+M0+f0[0]) and smooth(e0[1]+M0+f0[1])): continue
                M, e, f, n = M0, e0, f0, 0; cases += 1
                while True:
                    e, f = CORE[e], CORE[f]; d, c = LET[e], LET[f]
                    mid = E(M, bar(d))
                    if mid[-1] == c: break                     # last run would have the letter of the next run
                    M = d + mid + c; n += 1
                    if len(M) > best_len: best_len, wit = len(M), (M0, e0, f0)
                    assert n < 100
                best_steps = max(best_steps, n)
print("(2) starts %d, most expansions %d, longest region %d" % (cases, best_steps, best_len), wit)

# (3) a one-letter common flank with the wrong letter
worst = 0
for (a, b) in CORE:
    z = bar(LET[a, b])
    for lx, ly in ('12', '21'):
        for m in range(1, 11):
            if any(smooth(lx+z+a+M) and smooth(ly+z+b+M) for M in W(m)): worst = max(worst, m)
print("(3) longest right region beside a wrong single letter", worst); assert worst == 7

# (4) constants
def phi(k): return 2 + 2*k - k//3
def it(k, n):
    for _ in range(n): k = phi(k)
    return k
def h(d):
    b, n = 9, 0
    while b <= d or n == 0: b += b//3 - 2; n += 1
    return n
def T(d): return it(best_len, max(h(d)+5, 10)) + 1
print("(4) phi^5(1) =", it(1, 5), " T(1) for single sites =", it(best_len, 6) + 1, " T(9) =", T(9), " T(36) =", T(36), " longest exit", max(len(r[1]) for r in REC),
      " exits of single-site records", sorted({len(r[1]) for r in REC if set(r[-1]) == {'1', '2'}}))
