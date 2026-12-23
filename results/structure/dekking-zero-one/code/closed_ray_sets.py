# Independent small check of closed_ray_sets.cpp: crossings through formula (11.14) with explicit words, breadth-first search,
# opposite order of the letters (2 before 1).  Two families: closed under sigma and Upsilon; closed under sigma and R.
import sys
from functools import lru_cache

def expand(w, a):
    out = []
    for c in w:
        out += [a] * c
        a = 3 - a
    return out

@lru_cache(maxsize=None)
def cross(c, y):                 # g_c(y) by (11.14): letter k is changed iff |W_k| is odd, W_0 = c, W_{k+1} = E_{y_k}(W_k)
    w, out = [c], []
    for i in y:
        out.append(3 - i if len(w) % 2 else i)
        w = expand(w, i)
    return tuple(out)

@lru_cache(maxsize=None)
def uncross(c, z):               # the inverse, letter by letter
    w, out = [c], []
    for i in z:
        j = 3 - i if len(w) % 2 else i
        out.append(j)
        w = expand(w, j)
    return tuple(out)

def ups(r):
    return cross(r[1], r[2:]) if r[0] == 2 else uncross(3 - r[1], r[2:])

def bound(x, family):            # None if x is not a prefix of the least element, else the largest set of generated prefixes
    level, later, best = {x}, set(), 1
    while len(next(iter(level))) > 0:
        k = len(next(iter(level)))
        nxt, after = later, set()
        for w in level:
            nxt.add(w[:-1]); nxt.add(w[1:])
            if family == "R":
                nxt.add(cross(w[0], w[1:]))
            elif k >= 2:
                after.add(ups(w))
        if any(w > x[:k - 1] for w in nxt):     # order: 2 before 1, so "smaller" means larger letters first
            return None
        level, later = nxt, after
        best = max(best, len(level))
    return best

def search(M, family):
    layer, nodes, n = [()], 0, 0
    while layer:
        new = []
        for x in layer:
            nodes += 1
            b = bound(x, family) if x else 1
            if b is not None and b < M:
                new += [x + (1,), x + (2,)]
        layer = new
        n += 1
    return nodes, n - 1

M = int(sys.argv[1]) if len(sys.argv) > 1 else 60
for family, name in (("U", "sigma and Upsilon"), ("R", "sigma and R")):
    nodes, n = search(M, family)
    print(f"closed under {name}: at least {M} elements (search finite: {nodes} words, longest {n})")
