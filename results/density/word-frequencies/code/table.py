"""table.py LIST [LIST ...] [--classes | --parity] : intervals for the frequencies of all smooth words of length <= 38 (NOTE.md, section 7), exact rational arithmetic.
Input: certificate lists (format in certificates.py; for each class the best constant is taken).  Output: the table by length; with --classes
one line per class (each class met by the words of length <= 38) with both intervals; with --parity
the bounds of Corollary 2 (parities of the place of a window)."""
import sys
from collections import defaultdict
from fractions import Fraction as Fr
from words import comp, der, depth, mu, smooth_words, word_class

L = 38
b = Fr(1, 20000)                         # letter bound for K (density-bound)
BETA = {'K': b, 'all': 3*b}              # bound for |#2 - #1| / length: prefixes of K, every long smooth word
CHANGE = Fr(10003, 10000)                # change of length when phases are changed (NOTE.md, section 5)
S = smooth_words(L)
WORDS = [w for n in range(1, L+1) for w in S[n]]
CLASS = {w: word_class(w) for w in WORDS}


def hand(w, st):
    """Theorem 2: largest distance |f - mu| for a word of depth <= 2"""
    k, a, x, B = depth(w), CLASS[w][0], BETA[st], 3*b
    K = st == 'K'
    if k == 0:
        return x/2
    if k == 1:
        return x/(3*(3-x)) if a == '' else ({'2': 1, '1': 2}[a]*x/(3*(3-x))+x/2 if K else x/2)
    t = B*(1+B)/2
    if a == '':
        return x/(9*(3-x))+x/2+t
    if a == '2':
        return x/(9*(3-x))+t
    return ((((1+b)/(3-b)+b)/(3-b)-Fr(1, 9))+b)/2 if K else 2*x/(9*(3-x))+x/2


def orbits():
    """one-row certificates serve a whole orbit under complement, reversal and the phases c_1, c_2, c_3 (Theorem 3(b))"""
    orb = {}
    todo = defaultdict(list)
    for w in WORDS:
        if depth(w) > 2:
            a, c = CLASS[w]
            todo[(a, c[3:], len(c))].append(w)            # same class up to c_1, c_2, c_3
    for w in WORDS:
        if depth(w) > 2 and CLASS[w] not in orb:
            seen, st = {CLASS[w]}, [CLASS[w]]
            while st:
                a, c = st.pop()
                for v in todo[(a, c[3:], len(c))]:
                    for u in (CLASS[v], CLASS[v[::-1]]):
                        if u not in seen:
                            seen.add(u)
                            st.append(u)
            for t in seen:
                orb[t] = seen
    return orb


def mirror_bounds(files):
    """bounds p with |#w - #Cw| <= p * length + o(length), per class"""
    orb, every, two = orbits(), {}, defaultdict(dict)
    for f in files:
        for line in open(f):
            if line.startswith('#'):
                continue
            w, r, sign, d, ppm = line.split()[:5]
            p = Fr(int(ppm), 10**6)
            if r == '1':
                for t in orb[CLASS[w]]:
                    every[t] = min(every.get(t, 1), p*CHANGE)
            else:                                         # several rows: K only, both signs needed
                for v in (w, comp(w), w[::-1], comp(w)[::-1]):
                    s = int(sign) if v in (w, w[::-1]) else -int(sign)
                    q = two[CLASS[v]]
                    q[s] = min(q.get(s, 1), p)
    K = {t: min(every[t], max(two[t].values()) if len(two[t]) == 2 else 1) for t in every}
    return {'K': K, 'all': every}


def intervals(files):
    M, out = mirror_bounds(files), {}
    for w in WORDS:
        for st in ('K', 'all'):
            key = (CLASS[w], st)
            if key in out:
                continue
            m, x = mu(w), BETA[st]
            if depth(w) <= 2:
                out[key] = (m-hand(w, st), m+hand(w, st))
            else:
                lo, hi = out[(CLASS[der(w)], st)]
                p = M[st][CLASS[w]]
                out[key] = ((2/(3+x)*lo-p)/2, (2/(3-x)*hi+p)/2)
    return M, out


def parity(files):
    """Corollary 2.  mirror(st, a, c): bound for |#u - #Cu| / length for the class (a, c); lift(w, j, st): bound for the j-th signed sum of w per letter
    of the upper word; the expansion by one level multiplies the length by at most (3+x)/2.  Yields (j, n, bound K, bound all) for 2^-j + bound."""
    M = mirror_bounds(files)
    coset = {(a, c[3:], len(c)): (a, c) for a, c in M['all']}

    def mirror(st, a, c):
        x, t = BETA[st], 3*b*(1+3*b)
        if len(c) == 1:
            return x if a else 0
        if len(c) == 2:
            return {'': x+t, '1': x, '2': t}[a]
        p = M['all'][coset[(a, c[3:], len(c))]]                       # one row: any word with these a, c_4, c_5, ...
        return min(p, M['K'].get((a, c), p)) if st == 'K' else p

    def lift(w, j, st):
        a, c = CLASS[w]
        new = [()]
        for _ in range(j):
            new = [(x,)+y for x in (1, 2) for y in new]
        return ((3+BETA[st])/2)**j*max(mirror(st, a, y+c) for y in new)

    for j, top in ((1, 25), (2, 16), (3, 10)):
        for n in range(1, top+1):
            e = {}
            for st in ('K', 'all'):
                best = Fr(1)                                          # sum over w of the largest share of (w, j digits), as j grows
                for i in range(1, j+1):
                    best = (best+sum(lift(w, i, st) for w in S[n]))/2
                e[st] = best-Fr(1, 2**j)
            yield j, n, e['K'], e['all']


def up(x, digits):
    """decimal string, rounded up"""
    n = -((-x*10**digits).__floor__())
    return f'{n//10**digits}.{n % 10**digits:0{digits}d}'


def down(x, digits):
    n = (x*10**digits).__floor__()
    return f'{n//10**digits}.{n % 10**digits:0{digits}d}'


def rows(files):
    M, I = intervals(files)
    for n in range(1, L+1):
        r = [n, len(S[n]), max(depth(w) for w in S[n])]
        for st in ('K', 'all'):
            e = {w: max(I[(CLASS[w], st)][1]-mu(w), mu(w)-I[(CLASS[w], st)][0]) for w in S[n]}
            r += [up(max(e.values())*10**6, 1), up(max(e[w]/mu(w) for w in e)*100, 2)]
        yield r


if __name__ == '__main__':
    files = [f for f in sys.argv[1:] if not f.startswith('--')]
    if '--parity' in sys.argv:
        print('parities guessed, window length | best guess is right with probability at most 2^-j + : K, every long smooth word')
        for j, n, x, y in parity(files):
            print(f'{j} {n:2d} | {up(x, 4)} {up(y, 4)}')
    elif '--classes' in sys.argv:
        M, I = intervals(files)
        print('depth value shortest_word(s) | K: lower upper | every long smooth word: lower upper | mirror bounds in ppm: K, every')
        done = set()
        for w in WORDS:
            t = CLASS[w]
            if t in done:
                continue
            done.add(t)
            m = [f"{float(M[s][t])*1e6:.1f}" if t in M[s] else 'hand' for s in ('K', 'all')]
            print(depth(w), mu(w), w, '|', *(f'{down(I[(t, s)][0], 7)} {up(I[(t, s)][1], 7)} |' for s in ('K', 'all')), *m)
        print(len(done), 'classes')
    else:
        print('length, smooth words, depth <= | K: distance (ppm), relative (%) | every long smooth word: distance (ppm), relative (%)')
        for r in rows(files):
            print(f'{r[0]:2d} {r[1]:5d} {r[2]} | {r[3]:>6s} {r[4]:>6s} | {r[5]:>6s} {r[6]:>6s}')
