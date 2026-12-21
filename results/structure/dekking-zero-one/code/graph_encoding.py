"""Lemma 9.9 (Appendix F): the crossings g_c are prefix isometries, and the
encoding of a pair of partial crossing maps by compressed prefix trees.

(1) For k <= 10, g_1 and g_2 are bijections of {0,1}^k; for k <= 8 they
    preserve the length of common prefixes (all pairs).
(2) For 400 random instances (k <= 12): Ph = a random set of k-bit phases
    closed enough that D_c = {t in Ph : g_c t in Ph} is nonempty, random
    subsets D_c of those domains. The encoder records only: the shape of the
    compressed prefix tree of Ph (leaves numbered left to right), the first
    bits, D_1, D_2 and the ranges as index sets, and one swap bit per
    branching node. The decoder rebuilds f_1, f_2 on indices from these data
    alone; we check that they equal g_1, g_2, and that the graph with vertices
    {1} x D_1 u {2} x D_2 and edges (c; t) -> (c'; g_c t) rebuilt from the code
    equals the graph computed directly from the strings. We also check that the
    number of swap bits is |D_c| - 1 and that sum_{r<=C} 2^(9r) < 2^(9C+1).
Standard library only; deterministic (fixed seed).
"""
import itertools
import random


def g(c, t):
    if not t:
        return t
    b, u = t[0], t[1:]
    for _ in range(c):
        u = g(1 + b, u)
    return (1 - b,) + u


def lcp(a, b):
    n = 0
    for x, y in zip(a, b):
        if x != y:
            break
        n += 1
    return n


def tree(leaves, idx, depth=0):
    """Compressed prefix tree of the sorted strings leaves[i], i in idx."""
    if len(idx) == 1:
        return idx[0]
    d = depth
    while len({leaves[i][d] for i in idx}) == 1:
        d += 1
    left = [i for i in idx if leaves[i][d] == 0]
    right = [i for i in idx if leaves[i][d] == 1]
    return (tree(leaves, left, d + 1), tree(leaves, right, d + 1))


def shape(t):
    return "*" if isinstance(t, int) else (shape(t[0]), shape(t[1]))


def number(sh, counter):
    """Rebuild a tree with leaves numbered left to right from its shape."""
    if sh == "*":
        counter[0] += 1
        return counter[0] - 1
    return (number(sh[0], counter), number(sh[1], counter))


def leaves_of(t):
    return [t] if isinstance(t, int) else leaves_of(t[0]) + leaves_of(t[1])


def induced(t, keep):
    if isinstance(t, int):
        return t if t in keep else None
    a, b = induced(t[0], keep), induced(t[1], keep)
    if a is None:
        return b
    if b is None:
        return a
    return (a, b)


def swaps(td, tr, f):
    if isinstance(td, int):
        return []
    img = {f[i] for i in leaves_of(td[0])}
    s = 0 if img == set(leaves_of(tr[0])) else 1
    assert img == set(leaves_of(tr[s]))
    return [s] + swaps(td[0], tr[s], f) + swaps(td[1], tr[1 - s], f)


def apply_swaps(td, tr, bits, f):
    if isinstance(td, int):
        assert isinstance(tr, int)
        f[td] = tr
        return
    s = bits.pop(0)
    apply_swaps(td[0], tr[s], bits, f)
    apply_swaps(td[1], tr[1 - s], bits, f)


def encode(ph, dom):
    ph = sorted(ph)
    t = tree(ph, list(range(len(ph))))
    index = {s: i for i, s in enumerate(ph)}
    code = {"shape": shape(t), "first": tuple(s[0] for s in ph)}
    for c in (1, 2):
        d = sorted(index[s] for s in dom[c])
        f = {index[s]: index[g(c, s)] for s in dom[c]}
        r = sorted(f.values())
        bits = swaps(induced(t, set(d)), induced(t, set(r)), f) if d else []
        assert len(bits) == max(len(d) - 1, 0)
        code[c] = (tuple(d), tuple(r), tuple(bits))
    return code


def decode(code):
    t = number(code["shape"], [0])
    maps = {}
    for c in (1, 2):
        d, r, bits = code[c]
        f = {}
        if d:
            apply_swaps(induced(t, set(d)), induced(t, set(r)), list(bits), f)
        maps[c] = f
    return maps


def graph_from_code(code, maps):
    verts = {(c, i) for c in (1, 2) for i in code[c][0]}
    return {((c, i), (c2, maps[c][i])) for (c, i) in verts for c2 in (1, 2) if (c2, maps[c][i]) in verts}


def graph_direct(ph, dom):
    ph = sorted(ph)
    index = {s: i for i, s in enumerate(ph)}
    verts = {(c, s) for c in (1, 2) for s in dom[c]}
    return {((c, index[s]), (c2, index[g(c, s)])) for (c, s) in verts for c2 in (1, 2) if (c2, g(c, s)) in verts}


def main():
    for k in range(11):
        strings = list(itertools.product((0, 1), repeat=k))
        for c in (1, 2):
            assert len({g(c, s) for s in strings}) == len(strings)
            if k <= 8:
                for a in strings:
                    ga = g(c, a)
                    for b in strings:
                        assert lcp(a, b) == lcp(ga, g(c, b))
    print("g_1, g_2 bijective for k <= 10, prefix isometries for k <= 8")
    rng = random.Random(20261221)
    done = 0
    sizes = []
    while done < 400:
        k = rng.randint(3, 12)
        seed = {tuple(rng.randint(0, 1) for _ in range(k)) for _ in range(rng.randint(1, 25))}
        ph = set(seed)
        for _ in range(rng.randint(0, 3)):
            ph |= {g(c, s) for s in ph for c in (1, 2)}
        dom = {}
        for c in (1, 2):
            full = [s for s in sorted(ph) if g(c, s) in ph]
            dom[c] = [s for s in full if rng.random() < 0.8]
        if not dom[1] and not dom[2]:
            continue
        code = encode(ph, dom)
        maps = decode(code)
        srt = sorted(ph)
        index = {s: i for i, s in enumerate(srt)}
        for c in (1, 2):
            assert maps[c] == {index[s]: index[g(c, s)] for s in dom[c]}
        assert graph_from_code(code, maps) == graph_direct(ph, dom)
        sizes.append(len(ph))
        done += 1
    print(f"400 random instances: decoded maps and rebuilt graphs agree (|Ph| from {min(sizes)} to {max(sizes)})")
    for cmax in range(1, 41):
        assert sum(2 ** (9 * r) for r in range(1, cmax + 1)) < 2 ** (9 * cmax + 1)
    print("sum_{r<=C} 2^(9r) < 2^(9C+1) for C <= 40")


if __name__ == "__main__":
    main()
