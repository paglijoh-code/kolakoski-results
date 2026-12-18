# Exact check of the three-edge lemma with marks.
# Types are (a, x) with x a finite bit tuple; tau lowers the depth by one.
# For every column and every walk of three edges (not all labels equal), compares the n-fold expansions of a single edge and of the walk.
from itertools import product
from functools import lru_cache

@lru_cache(None)
def g(a, x):
    if not x: return x
    c, y = x[0], x[1:]
    for _ in range(a): y = g(1 + c, y)
    return (1 - c,) + y

@lru_cache(None)
def ginv(a, x):
    # inverse by the complement conjugation g_a^-1 = C g_a C (checked below)
    C = lambda z: tuple(1 - b for b in z)
    return C(g(a, C(x)))

def tau(word):
    # word: list of (a, x) joined horizontally; returns child row
    out = []
    for a, x in word:
        c, y = x[0], x[1:]
        for _ in range(a):
            out.append((1 + c, y)); y = g(1 + c, y)
    return out

def walk(x, labels):
    w = []
    for a in labels:
        w.append((a, x)); x = g(a, x)
    return w, x

def walk_left(x, labels):
    # labels read right to left, ending at x
    w = []
    for a in labels:
        x = ginv(a, x); w.append((a, x))
    return w[::-1]

# 0. inverse identity
for d in range(1, 11):
    for x in product((0, 1), repeat=d):
        for a in (1, 2):
            assert g(a, ginv(a, x)) == x and ginv(a, g(a, x)) == x
print("inverse identity C g C ok to depth 10")

def run(D, n, m, allow_triple=False, right=True):
    worst = 0; cnt = 0
    for x in product((0, 1), repeat=D):
        for labels in product((1, 2), repeat=m):
            if not allow_triple and any(labels[j] == labels[j+1] == labels[j+2] for j in range(m - 2)):
                continue
            for a in (1, 2):
                if right:
                    T = [(a, x)]; W, _ = walk(x, labels)
                else:
                    T = walk_left(x, (a,)); W = walk_left(x, labels)
                for _ in range(n): T = tau(T); W = tau(W)
                if not right: T = T[::-1]; W = W[::-1]
                k = 0
                while k < len(T) and k < len(W) and T[k] == W[k]: k += 1
                worst = max(worst, len(T) - k); cnt += 1
    return cnt, worst

for D, n in ((8, 6), (11, 9)):
    print("right, marked, three edges no triple  D,n", D, n, run(D, n, 3))
    print("left,  marked, three edges no triple  D,n", D, n, run(D, n, 3, right=False))
print("right, W=111 or 222 allowed (hypothesis dropped)", run(9, 7, 3, allow_triple=True))
print("right, two edges", run(9, 7, 2))
print("left,  two edges", run(9, 7, 2, right=False))
# four and five edges keep the same margin (used after stripping)
print("right, five edges no triple", run(8, 6, 5))
