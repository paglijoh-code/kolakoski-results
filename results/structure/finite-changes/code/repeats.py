"""Repeats of small gap in two-sided smooth words over {1,2} (NOTE.md, Lemma 2).

A maximal repeat (m,p): x[a,a+m) = x[a+p,a+p+m), m,p >= 1, not extendable on either
side; its gap is g = p-m, of any sign.  By Lemma 1, decoding sends a maximal repeat with
m >= 3 to one with 1 <= m' <= m-2 and p' even, and ancestors of a repeat of gap <= 24
have gap <= 24.  So every maximal repeat of gap <= G is reached by expanding a seed with
m in {1,2} and gap <= G, where every distance except the last one is even.
Usage: python3 -I repeats.py [G]        (default G = 24)
"""
import sys
from collections import defaultdict
def expand(w, c): return ''.join('12'[(c+i) % 2]*int(a) for i, a in enumerate(w))
def smooth(w):
    while w:
        if '111' in w or '222' in w: return False
        r = []; k = 0
        while k < len(w):
            j = k
            while j < len(w) and w[j] == w[k]: j += 1
            r.append(j-k); k = j
        if r and r[0] == 1: r = r[1:]
        if r and r[-1] == 1: r = r[:-1]
        w = ''.join(map(str, r))
    return True
def repeats(G):
    """largest m for each gap, the set of types (m,p), the number of generations"""
    out = defaultdict(int); types = set(); seeds = []
    L = ['']                                       # context: one letter on each outer side, length m+p+2
    for n in range(1, G+7):
        L = [w+a for w in L for a in '12' if smooth(w+a)]
        for m in (1, 2):
            p = n-m-2
            if p < 1 or p-m > G: continue
            for w in L:
                if w[1:1+m] == w[1+p:1+p+m] and w[0] != w[p] and w[1+m] != w[1+p+m]:
                    seeds.append((w, m, p))
    cur = set(seeds); gen = 0
    while cur:
        nxt = set()
        for w, m, p in cur:
            assert w[1:1+m] == w[1+p:1+p+m] and w[0] != w[p] and w[1+m] != w[1+p+m]
            out[p-m] = max(out[p-m], m); types.add((m, p))
            if p % 2: continue
            for c in (0, 1):
                e = expand(w, c)
                mm = sum(map(int, w[1:1+m]))+2; pp = sum(map(int, w[1:1+p]))
                if pp-mm > G: continue
                s = int(w[0])-2                    # occurrence 1 starts at s+1; keep one letter before it
                if s < 0: e = '12'[(c+1) % 2]+e; s = 0
                q = s+mm+pp+2
                if q > len(e): e += '1' if e[-1] == '2' else '2'
                f = e[s:q]; assert len(f) == mm+pp+2
                if smooth(f): nxt.add((f, mm, pp))
        cur = nxt; gen += 1
    return out, types, gen, len(set(seeds))
if __name__ == '__main__':
    G = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    out, types, gen, seeds = repeats(G)
    print('gap at most', G, ': seeds', seeds, ', expansions until nothing is left', gen-1, ', types (m,p)', len(types))
    print('longest repeat for each gap', [(g, out[g]) for g in sorted(out)])
    M = max(out.values())
    print('longest repeat', M, 'at periods', sorted({p for m, p in types if m == M}))
    print('periods of squares', sorted({p for m, p in types if m >= p}))
