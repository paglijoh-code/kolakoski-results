"""Exact-arithmetic checks of the exponent in Theorem 1 and the literal extremal example for Lemma 1."""
from fractions import Fraction as F
from collections import Counter
from math import log2

def expand(w, a, b, phase):
    """Replace each letter c of w by a run of c symbols; runs alternate a,b, the first run is b if phase is odd."""
    return bytearray((b if (i + phase) & 1 else a) for i, c in enumerate(w) for _ in range(c))

def row(a, b, h, bits):
    w = bytearray([b])
    for j in range(h):
        w = expand(w, a, b, (bits >> j) & 1)
    return w

def literal(w, x, d, a, b):
    """Label every position of w by (letter, d phase bits), expanding literally (no tables, no truncation)."""
    cuts = list(range(len(w)))
    lab = list(w)
    for i in range(d):
        p = [0]
        for c in w:
            p.append(p[-1] + c)
        ph = x >> i & 1
        for j, t in enumerate(cuts):
            lab[j] = 2 * lab[j] + ((t + ph) & 1)
            cuts[j] = p[t]
        if i + 1 < d:
            w = expand(w, a, b, ph)
    return Counter(lab)

def main():
    a = F(149997, 100000)   # lower bound for liminf P(m)/m (Input A, slightly weakened)
    b = F(150008, 100000)   # growth rate bound for tile lengths (Input B)
    # exact inequalities behind the printed decimals (rational arithmetic, powers of 2 kept integral)
    assert (a * a / b) ** (27 * 200) > 3650 ** 100 * 2 ** 1974     # 27 log2(a^2/b) - (1/2) log2 3650 > 9.87
    assert (a * a / b) ** (27 * 50) > 5926 ** 25 * 2 ** 476        # 27 log2(a^2/b) - (1/2) log2 5926 > 9.52
    print('weighted threshold    %.10f' % (27 * log2(a * a / b) - log2(3650) / 2))
    print('unweighted threshold  %.10f' % (27 * log2(a * a / b) - log2(5926) / 2))
    print('ceiling 18*log2(1.5)  %.10f' % (18 * log2(1.5)))
    # extremal example: double with 18 phases 99293 (least significant first), then 21 phases 896
    w = row(1, 2, 18, 99293)
    cells = literal(w, 896, 21, 1, 2)
    print('literal witness: positions %d, distinct labels %d, max multiplicity %d, sum of cubes %d'
          % (len(w), len(cells), max(cells.values()), sum(m ** 3 for m in cells.values())))
    print('multiplicity histogram', sorted(Counter(cells.values()).items()))
    assert sum(m ** 3 for m in cells.values()) == 5926

if __name__ == '__main__':
    main()
