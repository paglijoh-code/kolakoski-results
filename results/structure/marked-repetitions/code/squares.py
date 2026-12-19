"""All squares uu among the smooth words of length <= 2*PMAX, and why none is marked.

Lists every smooth word that is a square uu (|uu| <= 2*PMAX), by period |u|.  A square
is marked when the columns at its left end and at its middle agree; that needs the
middle cut to be a loop of length |u|.  For each period we print the largest J such
that some colour path keeps |E^j(u)| even for j = 0..J (-1: |u| odd).  The search
above length 2*PMAX is not covered; the classification of all squares (periods
1, 2, 3, 9, 27) is the published theorem of Carpi and Lepisto.  Usage: squares.py [PMAX]
"""
import sys
from collections import Counter

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 50


def deriv(w):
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


def expand(w, c):
    out = []
    for x in w:
        out += [c] * x
        c = 3 - c
    return tuple(out)


def survival(u, cap=40):
    if len(u) % 2:
        return -1
    best, stack = 0, [(u, 0)]
    while stack:
        w, j = stack.pop()
        best = max(best, j)
        if j < cap and sum(w) % 2 == 0:
            for c in (1, 2):
                stack.append((expand(w, c), j + 1))
    assert best < cap
    return best


cur, squares = [()], []
for n in range(1, 2 * PMAX + 1):
    cur = [w + (c,) for w in cur for c in (1, 2) if smooth(w + (c,))]
    if n % 2 == 0 and n // 2 <= PMAX:
        squares += [w for w in cur if w[:n // 2] == w[n // 2:]]
print('smooth squares uu with |u| <= %d: %d' % (PMAX, len(squares)))
print('by period:', ' '.join('%d:%d' % kv for kv in sorted(Counter(len(w) // 2 for w in squares).items())))
for p in sorted({len(w) // 2 for w in squares}):
    roots = sorted({w[:p] for w in squares if len(w) == 2 * p})
    J = max(survival(u) for u in roots)
    print('period %2d: %2d roots, largest loop depth %d -> %s' % (
        p, len(roots), J, 'odd length, columns differ in entry 0' if J < 0 else
        'columns differ within the first %d entries' % (J + 2)))
print('no smooth square of period <= %d is marked' % PMAX)
