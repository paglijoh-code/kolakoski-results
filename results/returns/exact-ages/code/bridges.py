"""Run python3 bridges.py. No third-party dependencies."""
from functools import lru_cache

# Endpoint cuts for the eleven rows of the one-defect classification.
failures = [(7, 9), (5, 8), (4, 6), (15, 17), (27, 29), (12, 14),
            (32, 34), (22, 25), (993, 995), (41, 44), (70, 73)]


@lru_cache(None)
def cross(bits, letter):
    if not bits:
        return ()
    b, rest = bits[0], bits[1:]
    for _ in range(letter):
        rest = cross(rest, 1 + b)
    return (1 - b,) + rest


def walk(bits, word):
    for x in word:
        bits = cross(bits, x)
    return bits


def words(n):
    yield ()
    if n:
        for w in words(n - 1):
            for x in (1, 2):
                if w[-2:] != (x, x):
                    yield w + (x,)


def columns(n):
    # Construct marks independently from the actual prefix sums.
    k = bytearray([1, 2, 2])
    p = [0]
    sites = list(range(996))
    marks = [[] for _ in sites]
    for level in range(n):
        for seq, cut in zip(marks, sites):
            seq.append(cut % 2)
        if level + 1 == n:
            break
        while len(p) <= sites[-1]:
            i = len(p) - 1
            if i >= 2:
                k.extend([1 + i % 2] * k[i])
            p.append(p[-1] + k[i])
        sites = [p[c] for c in sites]
    return tuple(k), [tuple(s) for s in marks]


def verify(n, radius, pairs):
    k, marks = columns(n)
    for i in range(995):
        assert cross(marks[i], k[i]) == marks[i+1]
    expected = {(i, j, k[i:j]) for i, j in pairs if 0 <= j-i <= radius}
    bridges = list(words(radius))
    assert len(bridges) == len(set(bridges)) == {10: 463, 12: 1217}[radius]
    found = set()
    for i in {i for i, _ in pairs}:
        targets = [j for u, j in pairs if u == i]
        for w in bridges:
            dest = walk(marks[i], w)
            for j in targets:
                if dest == marks[j]:
                    found.add((i, j, w))
    assert found == expected, (found - expected, expected - found)
    print(n, "bits, radius", radius, len(pairs), "ordered pairs,", len(found), "true bridges only")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(17, 10, {(i, j) for i in range(41) for j in range(41)})
    verify(17, 12, {(i, j) for a, b in failures for i, j in [(a, b), (b, a)]})
    actual = {(a, sum(map(int, "12211212212"[:a]))) for a in range(4, 12)}
    verify(14, 10, actual | {(b, a) for a, b in actual})
