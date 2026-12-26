"""Replay with python3 pure.py. Standard library only."""
from functools import lru_cache
from itertools import product


def require(ok):
    if not ok:
        raise ValueError("check failed")


def kolakoski(last):
    k = bytearray([1, 2, 2])
    p = [0]
    while len(p) <= last:
        i = len(p) - 1
        if i >= 2:
            k.extend([1 + i % 2] * k[i])
        p.append(p[-1] + k[i])
    return k, p


k, p = kolakoski(200000)


def mark(x, n):
    out = []
    for _ in range(n):
        out.append(x % 2)
        x = p[x]
    return tuple(out)


def reflect(q):
    return tuple(1 - b for b in q)


def targets(n, both=True):
    s = {mark(8, n), mark(9, n)}
    for b in (0, 1):
        s.add((b,) + mark(11, n - 1))
    return s | {reflect(q) for q in s} if both else s


@lru_cache(None)
def move(q, a, direction):
    if not q:
        return ()
    b = q[0] if direction == 1 else 1 - q[0]
    u = q[1:]
    for _ in range(a):
        u = move(u, b + 1, direction)
    return (1 - q[0],) + u


def children(v):
    b, r = v[0], v[1:]
    return move(r, 2 - b, -1), r, move(r, 1 + b, 1)


def replay():
    for x in range(1, 1500):
        require(children(mark(x, 12)) == tuple(
            mark(p[x] + i, 11) for i in (-1, 0, 1)))
    for a, width, j, low, high in (
            (8, 0, 4, 33, 50), (9, 0, 12, 994, 1490),
            (10, 1, 3, 29, 43), (11, 1, 4, 48, 72)):
        l, r = a, a + width
        for _ in range(j):
            l, r = p[l] - 1, p[r] + 1
        require((l, r) == (low, high) and p[l] - 1 + width <= r)
        m = mark(a, 12)
        for y in range(a + 1, low + 1):
            require(mark(y, 12) not in (m, reflect(m)))
    print("actual children, contacts and early exclusions passed")


def finite():
    words = set(product((0, 1), repeat=8)) - targets(8)
    sizes = [len(words)]
    while words and len(sizes) < 11:
        words = {w + (b,) for w in words for b in (0, 1)
                 if all(z in words for z in children(w + (b,)))}
        sizes.append(len(words))
    require(sizes == [248, 458, 792, 1232, 1580, 1532, 964, 330, 36, 0])
    print("depths 0 through 9 at precision 8", sizes)
    words = set(product((0, 1), repeat=9)) - targets(9, False)
    for _ in range(14):
        require(bool(words))
        words = {w + (b,) for w in words for b in (0, 1)
                 if all(z in words for z in children(w + (b,)))}
    require(not words)
    print("forward targets alone, 9 bits, empty by depth 14")
    for n in (7, 8):
        live = set(product((0, 1), repeat=n)) - targets(n)
        require(all(any(all(z in live for z in children(w + (b,)))
                        for b in (0, 1)) for w in live))
        print("independent extensions", n, len(live))


if __name__ == "__main__":
    replay()
    finite()
