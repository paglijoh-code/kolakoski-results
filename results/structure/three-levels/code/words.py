"""First program for Theorem 1(b): exhaustive check over all smooth words t of length l.

Every word over {1,b} that passes smooth() is used. All factors of smooth sequences pass (Section 3 of the note).
A case is a word t at level k, a first letter for each of the levels k-1,...,0, and a cut p in the image of t_1.
  d = length of the shortest balanced block at p in the k-fold image of t,
  e = distance from p to the end of the image of the shortest balanced block at the start of t.
A case is unresolved if neither block ends inside the image. Exact integers, standard library only.
"""
import itertools


def runs(w):
    return [len(list(g)) for _, g in itertools.groupby(w)]


def smooth(w, b):
    """Necessary condition for a factor of a smooth sequence over {1,b}."""
    while w:
        r = runs(w)
        if any(x not in (1, b) for x in r[1:-1]) or max(r[0], r[-1]) > b:
            return False
        # An end run of length 1 may be cut, so it is dropped; one of length 2..b is part of a run of length b.
        r = [None if x == 1 and i in (0, len(r) - 1) else b if x > 1 else 1 for i, x in enumerate(r)]
        w = [x for x in r if x is not None]
    return True


def smooth_words(n, b):
    words = [()]
    for _ in range(n):
        words = [w + (c,) for w in words for c in (1, b) if smooth(w + (c,), b)]
    return words


def expand(w, first, b):
    out, ends, c = [], [0], first
    for length in w:
        out += [c] * length
        ends.append(len(out))
        c = 1 + b - c
    return out, ends


def ends_of_blocks(w):
    """nxt[p] = end of the shortest balanced block that starts at the cut p, or None."""
    h = [0]
    for x in w:
        h.append(h[-1] + (-1 if x == 1 else 1))
    nxt, seen = [None] * len(h), {}
    for p in range(len(h) - 1, -1, -1):
        nxt[p] = seen.get(h[p])
        seen[h[p]] = p
    return nxt


def check(k, n, b):
    words = smooth_words(n, b)
    cases = unresolved = best = 0
    where = None
    for t in words:
        q = ends_of_blocks(t)[0]
        for firsts in itertools.product((1, b), repeat=k):
            w, tile, end = list(t), 1, q
            for c in firsts:
                w, ends = expand(w, c, b)
                tile = ends[tile]
                end = None if end is None else ends[end]
            nxt = ends_of_blocks(w)
            for p in range(tile):
                cases += 1
                values = [x - p for x in (nxt[p], end) if x is not None]
                if not values:
                    unresolved += 1
                elif min(values) > best:
                    best, where = min(values), (t, firsts, p)
    t, firsts, p = where
    print("{1,%d} k=%d l=%d: words %d, cases %d, unresolved %d, largest min(d,e) = %d" % (b, k, n, len(words), cases, unresolved, best))
    print("    first attained at t = %s, first letters %s, cut p = %d" % ("".join(map(str, t)), ",".join(map(str, firsts)), p))


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1:
        check(*map(int, sys.argv[1:4]))
    else:
        for k, n in ((1, 10), (2, 14), (3, 28)):
            check(k, n, 2)
