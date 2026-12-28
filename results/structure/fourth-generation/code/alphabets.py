"""Spot checks of the hand proof, including the equality criterion.
The patterns contain the relevant prefixes of every eligible upper row.
No smoothness test or knowledge of the upper bound is used by the return finder.
"""
def expand(w, start, b):
    v = []
    for x in w:
        v.extend([start]*x)
        start = b+1-start
    return v


def patterns(b):
    yield [1,b]
    yield [b,1]
    yield [b,b,1]
    yield [b,b,b]
    for m in range(2,b+1):
        yield [1]*m + [b]*m
        yield [1]*m + [b] + [1]*m
        yield [1]*m + [b,1]*(b//2) + [b]*m


def first(w):
    h = 0
    for n, x in enumerate(w, 1):
        h += 1 if x == 1 else -1
        if not h:
            return n
    return None


def check(b):
    C = b**3+b**2+b if b>2 else 10
    target = [1]*b+[b,1]*(b//2)+[b]*b
    high = 0
    for t in patterns(b):
        for c in (1,b):
            mid = expand(t,c,b)
            bottom = expand(mid,1,b)  # exchange preserves waits
            n = first(t)
            right = sum(mid[:sum(t[:n])]) if n is not None else None
            for j in range(c*t[0]):
                d = first(bottom[j:])
                ends = [x for x in (right, j+d if d else None) if x]
                assert ends
                score = min(ends)-j
                high = max(high,score)
                if b>2:
                    assert (score == C) == (j == 0 and c == b and t == target)
    assert high == C
    q = b*b-b+1
    w = [1]+[b]*b
    i = 2
    while len(w)<2*b**4+C:
        w.extend([1 if i%2==0 else b]*w[i])
        i += 1
    assert w[q:q+3*b] == target and first(target) == 3*b
    r = sum(w[:q])
    p = sum(w[:r])
    assert sum(w[r:sum(w[:q+3*b])]) == b**3+b**2+b
    assert first(w[p:p+C]) == (None if b>2 else 10)
    print(b,C,q,p)


print('b bound ancestor cut')
for b in range(2,35,2):
    check(b)
