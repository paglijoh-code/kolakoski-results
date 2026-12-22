"""Direct test of Theorem F for two core states with one matched region M between them.
Uses lists of smooth words only, no decoding.  Prints |M| and the largest F such that common
flanks of length F exist on both sides (the search stops at 3|M|+60).  About 25 seconds.
Usage: python3 -I two_core.py"""
from functools import lru_cache
from itertools import groupby, product
def smooth(w):
    while w:
        r = [len(list(g)) for _, g in groupby(w)]
        if max(r) > 2: return False
        if r[0] == 1: r = r[1:]
        if r and r[-1] == 1: r = r[:-1]
        w = ''.join(map(str, r))
    return True
@lru_cache(None)
def L(n):
    if n <= 6: return frozenset(w for w in map(''.join, product('12', repeat=n)) if smooth(w))
    m = 2
    while (m-1) + (m-1)//3 < n: m += 1
    m = min(m, n-1); out = set()
    for w in L(m):
        for c in (1, 2):
            e = ''.join(str(c if i % 2 == 0 else 3-c)*int(a) for i, a in enumerate(w))
            for o in range(int(w[0])):
                if len(e)-o >= n: out.add(e[o:o+n])
    return frozenset(out)
CORE = [('11212','21211'),('11221','212'),('12112','21121'),('122','221'),('12211','212')]
CORE += [(b, a) for a, b in CORE]
def flank(m):
    """largest F such that F-letter common flanks exist on both sides of some a M a' / b M b', |M| = m"""
    F = 0; ex = None
    while F < 3*m + 60:
        ok = None
        for a, b in CORE:
            for a2, b2 in CORE:
                G = F + 1
                X = {(w[:G], w[G+len(a):G+len(a)+m], w[-G:]) for w in L(2*G+m+len(a)+len(a2))
                     if w[G:G+len(a)] == a and w[-G-len(a2):-G] == a2}
                if not X: continue
                Y = {(w[:G], w[G+len(b):G+len(b)+m], w[-G:]) for w in L(2*G+m+len(b)+len(b2))
                     if w[G:G+len(b)] == b and w[-G-len(b2):-G] == b2}
                Z = X & Y
                if Z: ok = (a, b, min(Z), a2, b2); break
            if ok: break
        if not ok: break
        F += 1; ex = ok
    return F, ex
if __name__ == '__main__':

    for m in range(1, 41):
        F, ex = flank(m)
        print(m, F, flush=True)

