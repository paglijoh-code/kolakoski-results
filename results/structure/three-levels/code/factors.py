"""Second program for Theorem 1(b), written separately from words.py.

The words t are the factors of length l of the first 400,000 letters of K. Images are recomputed by expanding prefixes.
Their numbers 50, 110, 534 are the numbers of words that words.py uses, so the two programs treat the same words.
Exact integers, standard library only.
"""
import itertools

K = [1, 2, 2]
i = 2
while len(K) < 400000:
    K += [1 + (i % 2)] * K[i]
    i += 1
s = "".join(map(str, K[:400000]))


def expand(w, c):
    out = []
    for a in w:
        out += [c] * a
        c = 3 - c
    return out


def image(t, firsts):
    w = list(t)
    for c in firsts:
        w = expand(w, c)
    return w


def shortest_balanced(w, start=0):
    h = 0
    for j in range(start, len(w)):
        h += 1 if w[j] == 2 else -1
        if h == 0:
            return j + 1 - start
    return None


for k, l in ((1, 10), (2, 14), (3, 28)):
    words = sorted({s[j:j + l] for j in range(len(s) - l + 1)})
    best = cases = unresolved = 0
    for f in words:
        t = [int(ch) for ch in f]
        m = shortest_balanced(t)
        for firsts in itertools.product((1, 2), repeat=k):
            w = image(t, firsts)
            tile = len(image(t[:1], firsts))
            end = len(image(t[:m], firsts)) if m else None
            for p in range(tile):
                cases += 1
                d = shortest_balanced(w, p)
                values = [v for v in (d, end - p if end is not None else None) if v is not None]
                if values:
                    best = max(best, min(values))
                else:
                    unresolved += 1
    print("k=%d l=%d: factors of K %d, cases %d, unresolved %d, largest min(d,e) = %d" % (k, l, len(words), cases, unresolved, best))
