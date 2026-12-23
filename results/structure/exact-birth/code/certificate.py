"""Inequality (1) of NOTE.md in integers: W < 12 log2(3/2) - 1/50. Standard library.
Letters are stored as 0, 1 for 1, 2. k(U) = greatest length of a common factor of the 12-tile U and any 11-tile."""
from bisect import bisect_left
from collections import Counter
from itertools import product


def tile(code):                       # code = (root, first letters of the rows below it)
    word = bytes([code[0]])
    for start in code[1:]:
        word = bytes(start ^ (i % 2) for i, x in enumerate(word) for _ in range(1 + x))
    return word


def longest(w, suffixes):             # longest common factor; suffixes = sorted suffixes of the old tiles
    best = 0
    for i in range(len(w)):
        if i + best >= len(w):
            break
        s = w[i:]
        j = bisect_left(suffixes, s)  # a longest common prefix is attained at a neighbour in the sorted list
        for u in suffixes[max(0, j-1):j+1]:
            if len(u) <= best or u[:best+1] != s[:best+1]:
                continue
            best += 1
            while best < min(len(u), len(s)) and u[best] == s[best]:
                best += 1
    return best


def check(n):
    suffixes = sorted(w[j:] for code in product(range(2), repeat=n) for w in [tile(code)] for j in range(len(w)))
    assert len(suffixes) == 2 * 3**(n-1)
    hist = Counter()
    for code in product(range(2), repeat=n):
        w = tile(code + (0,))         # the other last letter gives the complement: same length, same k
        hist[len(w), min(len(w), longest(w, suffixes) + 8)] += 2
    sites = sum(N * c for (N, _), c in hist.items())
    assert sites == 2 * 3**n
    # log2 N <= bit_length(N^1024 - 1)/1024;  log2(3/2) >= lower/16384
    upper = sum(c * (N * (N**1024 - 1).bit_length() - 2048 * (N - M)) for (N, M), c in hist.items())
    lower = (3**16384).bit_length() - 1 - 16384
    print('sites', sites, '; W <=', upper, '/', 1024 * sites, '; log2(3/2) >=', lower, '/ 16384')
    assert 50 * 16 * upper + 16384 * sites < 50 * n * lower * sites
    print('W < 12 log2(3/2) - 1/50: true')


if __name__ == '__main__':
    check(12)
