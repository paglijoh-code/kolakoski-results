"""Finite upper bounds. No sample of K or recurrence conjecture is used."""
from itertools import groupby, product


def admissible(w):
    while w:
        lengths = [len(list(g)) for _, g in groupby(w)]
        if max(lengths) > 2:
            return False
        w = lengths[int(lengths[0] == 1):len(lengths)-int(lengths[-1] == 1)]
    return True


def words(n):
    pool = ['']
    for _ in range(n):
        pool = [w+c for w in pool for c in '12' if admissible(w+c)]
    return pool


def phases(k):
    return map(''.join, product('12', repeat=k))


def expand(w, colors):
    for c in colors:
        pair = c + ('2' if c == '1' else '1')
        w = ''.join(pair[i % 2] * int(a) for i, a in enumerate(w))
    return w


def wait(w):
    h = 0
    for i, a in enumerate(w, 1):
        h += 1 if a == '2' else -1
        if not h:
            return i
    return None  # no return in the available prefix


def minimum(x, y):
    return y if x is None else x if y is None else min(x, y)


def project(w, n, colors, cut):
    """Propagate earliest known endpoint, then include the new row's wait."""
    assert 0 <= cut < len(expand(w[0], colors))
    v = expand(w, colors)[cut:]
    prior = None if n is None else len(expand(w[:n], colors))-cut
    if prior is not None:
        assert 1 <= prior <= len(v)
    return v, minimum(prior, wait(v))


def short_levels():
    for k, n, answer in [(1,10,4), (2,14,10), (3,28,82)]:
        pool = words(n)
        cases = best = 0
        for t in pool:
            for c in phases(k):
                for j in range(len(expand(t[0], c))):
                    _, value = project(t, wait(t), c, j)
                    assert value is not None
                    best = max(best, value)
                    cases += 1
        print('level', k, 'words', len(pool), 'cases', cases, 'bound', best)
        assert best == answer


def fourth():
    pool = words(12)
    assert len(pool) == 78
    sizes = {len(expand(x, c)) for c in phases(4) for x in '12'}
    assert max(sizes) == 9
    print('fourth tile sizes', sorted(sizes))
    print('phases cases excluded_from_bound max_other continuations max_bottom')
    total = exceptional = 0
    bounds = []
    for a in phases(3):
        cases = omit = other = continued = best = 0
        for t in pool:
            for z in '12':
                c = a+z
                for j in range(len(expand(t[0], c))):
                    cases += 1
                    v, n = project(t, wait(t), c, j)
                    if a == '111' and t[0] == '2' and j == 3:
                        omit += 1
                    else:
                        assert n is not None
                        other = max(other, n)
                    # A bottom score >894 forces both remaining transitions.
                    # An endpoint within 11 letters now costs at most 11*9*9.
                    if v[0] != '2' or (n is not None and n <= 11):
                        continue
                    x, r = project(v, n, '1112', 3)
                    assert x[0] == '2'
                    # The final color is immaterial for all endpoint lengths.
                    y, s = project(x, r, '1112', 3)
                    assert s is not None
                    best = max(best, s)
                    continued += 1
        print(a, cases, omit, other, continued, best)
        total += cases
        exceptional += omit
        bounds.append((other,best))
    assert total == 6318 and exceptional == 78
    assert max(v for v, _ in bounds) == 54
    assert max(v for _, v in bounds) == 894
    print('fourth total', total, 'excluded from bound', exceptional)
    t = '22'
    for i in range(3):
        t = expand(t,'1112')[3:]
        print('iterate', i+1, 'length', len(t), 'first return', wait(t))
    assert len(t) == 284 and wait(t) == 254


if __name__ == '__main__':
    short_levels()
    fourth()
