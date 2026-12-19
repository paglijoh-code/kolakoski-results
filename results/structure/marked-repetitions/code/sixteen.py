"""Exhaustive check: two distinct cuts of a smooth row with equal columns are >= 16 apart.

A word D between two cuts with equal columns (a "loop") satisfies: |E^j(D)| is even
for every j >= 0, where E^j is j-fold run-length expansion with the colours read
from the column of the left cut.  Conversely the columns of the two cuts agree in
entries 0..J exactly when |E^j(D)| is even for j = 0..J along that colour path.

For every smooth word D of length n (all 2^n words are tested for smoothness) and
every colour path, we find the largest J such that |E^j(D)| is even for j = 0..J.
If for every D of length n this maximum is below a cap, no loop of length n exists:
the computation is exhaustive (finitely many words, binary colour tree, pruned
exactly when a length becomes odd).  Usage: python3 sixteen.py [CAP16]
"""
import sys
from itertools import product

CAP = 40          # cap for lengths < 16 (never reached: every path dies well before)
CAP16 = int(sys.argv[1]) if len(sys.argv) > 1 else 24


def deriv(w):
    """Dekking derivative of a finite word (tuple); None if a run exceeds 2."""
    runs = []
    for x in w:
        if runs and runs[-1][0] == x:
            runs[-1][1] += 1
        else:
            runs.append([x, 1])
    if any(r[1] > 2 for r in runs):
        return None
    if runs and runs[0][1] == 1:
        runs = runs[1:]
    if runs and runs[-1][1] == 1:
        runs = runs[:-1]
    return tuple(r[1] for r in runs)


def smooth(w):
    while w:
        w = deriv(w)
        if w is None:
            return False
    return True


# fast expansion on byte strings over b'1', b'2' (even length only is ever needed)
_ODD = bytes.maketrans(b'12', b'34')
_MAP = {1: {ord('1'): '1', ord('2'): '11', ord('3'): '2', ord('4'): '22'},
        2: {ord('1'): '2', ord('2'): '22', ord('3'): '1', ord('4'): '11'}}


def expand(w, c):
    """E_c(w): runs of lengths w_1, w_2, ... with colours c, 3-c, c, ..."""
    buf = bytearray(len(w))
    buf[0::2] = w[0::2]
    buf[1::2] = w[1::2].translate(_ODD)
    return buf.decode('ascii').translate(_MAP[c]).encode('ascii')


def survival(D, cap):
    """Largest J <= cap such that some colour path keeps |E^j D| even for j=0..J
    (-1 if |D| is odd); also the number of colour paths alive at each depth."""
    if len(D) % 2:
        return -1, []
    alive = [0] * (cap + 1)
    best = 0
    stack = [(D, 0)]
    while stack:
        w, j = stack.pop()
        alive[j] += 1
        best = max(best, j)
        if j == cap:
            continue
        for c in (1, 2):
            if (len(w) + w.count(b'2')) % 2 == 0:   # |E_c(w)| = sum of letters
                stack.append((expand(w, c), j + 1))
    return best, alive


def main():
    # sanity checks of the expansion against a plain implementation
    def plain(w, c):
        out = []
        for x in w:
            out += [c] * x
            c = 3 - c
        return out
    for w in (b'11221221', b'2112112212112122'):
        for c in (1, 2):
            assert expand(w, c) == bytes(48 + x for x in plain([x - 48 for x in w], c))
    print('column-agreement depth of the shortest loops (exhaustive over smooth words)')
    print('n  smooth  maxJ  words attaining maxJ')
    overall = -1
    for n in range(1, 16):
        words = [bytes(48 + x for x in t) for t in product((1, 2), repeat=n) if smooth(t)]
        res = [(survival(D, CAP)[0], D) for D in words]
        m = max(r for r, _ in res)
        assert m < CAP
        top = sorted(D.decode() for r, D in res if r == m)
        overall = max(overall, m)
        print(n, len(words), m, ' '.join(top) if m >= 0 else '(odd length)')
    print('every colour path dies: columns of two cuts at distance 1..15 differ'
          ' among their first %d entries' % (overall + 2))
    words = [bytes(48 + x for x in t) for t in product((1, 2), repeat=16) if smooth(t)]
    hist = {}
    top = []
    for D in words:
        m, alive = survival(D, CAP16)
        hist[m] = hist.get(m, 0) + 1
        if m == CAP16:
            top.append((D.decode(), alive[CAP16]))
    print('n=16: %d smooth words; histogram of survival depth (cap %d):' % (len(words), CAP16))
    print(' '.join('%d:%d' % kv for kv in sorted(hist.items())))
    print('words of length 16 surviving to depth %d (paths alive at that depth):' % CAP16)
    for D, a in sorted(top):
        print(D, a)


main()
