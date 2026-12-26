"""Standalone Python 3 replay of the finite cases in the three-seed test."""

from functools import lru_cache
from itertools import accumulate


def make_sums():
    # K[1:4] = 122 comprises runs 1 and 2. Finish each subsequent run in full.
    K = [0, 1, 2, 2]
    run = 3
    x = 994  # Largest y in the comparison table
    for _ in range(11):  # The twelve bits include the initial parity
        while len(K) <= x:
            K.extend([2 - (run & 1)] * K[run])
            run += 1
        x = sum(K[:x + 1])
    assert K[11:13] == [2, 2]
    return list(accumulate(K))


P = make_sums()


def history(x, n):
    # The first bit occupies the least significant position throughout.
    result = 0
    for i in range(n):
        result |= (x & 1) << i
        if i + 1 < n:
            x = P[x]
    return result


def show(word, n):
    return f'{word:0{n}b}'[::-1]


def table():
    print('a w j left right next_left overlap_margin compared equal complemented')
    for a, w, j, L, R, N in [(8, 0, 4, 33, 50, 48), (9, 0, 12, 994, 1490, 1488),
                             (10, 1, 3, 29, 43, 42), (11, 1, 4, 48, 72, 71)]:
        left, right = a, a + w
        for _ in range(j):
            left = P[left] - 1
            right = P[right] + 1
        nxt = P[left] - 1
        assert (left, right, nxt) == (L, R, N)
        assert right >= nxt + w
        base = history(a, 12)
        words = [history(y, 12) for y in range(a + 1, left + 1)]
        equal = words.count(base)
        complement = words.count(base ^ 4095)
        print(a, w, j, left, right, nxt, right - nxt - w, len(words), equal, complement)
        assert equal == complement == 0
    assert P[9] - 1 == 13
    assert (P[8] - 1, P[8] + 1) == (11, 13)
    print('lambda(9)=13, pad([8,8])=[11,13], K[11..12]=22')


@lru_cache(maxsize=1 << 18)
def cross(word, size, e):
    # e > 0 means one crossing of letter e. A negative argument encodes
    # the inverse crossing of letter -e. In both directions flip the
    # first bit. The forward input bit determines the next letter.
    if size == 0:
        return 0
    b, tail = word & 1, word >> 1
    next_e = (1 + b) if e > 0 else -(2 - b)
    for _ in range(abs(e)):
        tail = cross(tail, size - 1, next_e)
    return (tail << 1) | (1 - b)


def targets(n, both):
    mark = history(11, n - 1)
    assert cross(mark, n - 1, 2) == history(12, n - 1)
    assert history(8, n) == history(12, n - 1) << 1
    D = {history(9, n), history(8, n), mark << 1, (mark << 1) | 1}
    print(f'D({n})', ' '.join(sorted(show(v, n) for v in D)))
    if both:
        D |= {v ^ ((1 << n) - 1) for v in D}
        print(f'(D union JD)({n})', ' '.join(sorted(show(v, n) for v in D)))
    return D


def allowed(v, child_size, A):
    # All three children use the same extended history v.
    tail = v >> 1
    b = v & 1
    return (tail in A and cross(tail, child_size, b - 2) in A
            and cross(tail, child_size, 1 + b) in A)


def replay(n, both, end):
    A = set(range(1 << n)) - targets(n, both)
    print('generation bits survivors')
    print(0, n, len(A))
    for g in range(1, end + 1):
        width = n + g - 1
        assert A, 'extinction earlier than claimed'
        B = {v for u in A for v in (u, u | (1 << width)) if allowed(v, width, A)}
        if both and g == 1:
            parents = {v & ((1 << width) - 1) for v in B}
            assert parents == A
            print('parents with a valid next bit:', len(parents), 'of', len(A))
        A = B
        print(g, width + 1, len(A))
    assert not A, 'some prefixes remain at claimed extinction'


if __name__ == '__main__':
    table()
    replay(9, False, 14)
    replay(8, True, 9)
