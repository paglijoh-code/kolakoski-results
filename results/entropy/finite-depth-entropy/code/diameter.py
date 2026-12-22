"""Checks for Lemma 7 (directed diameter of the phase graph) and for the tile maxima T_h of Lemma 8.  Integers only; a few seconds."""
import itertools

def step(a, t):
    """one letter a at phase t: lengths L_0..L_h of its tiles, and theta_a(t), by explicit expansion"""
    row = [a]; L = [1]; out = []
    for c in t:
        out.append(c if len(row) % 2 == 0 else 3 - c); r = []; x = c
        for k in row: r += [x] * k; x = 3 - x
        row = r; L.append(len(row))
    return L, tuple(out)
def run(w, t):
    S = [0] * (len(t) + 1)
    for a in w:
        L, t = step(a, t); S = [x + y for x, y in zip(S, L)]
    return S, t
s_ = lambda k: ([1] if k % 2 == 0 else [1, 2]) * 2 ** (k // 2)

K = 13; xi = ()
for k in range(1, K + 1):                         # xi_k is the letter that makes L_{k+1}(s_k; xi_1..xi_k) odd
    good = [c for c in (1, 2) if run(s_(k), xi + (c,))[0][k] % 2 == 1 and run(s_(k), xi + (c, 1))[0][k + 1] % 2 == 1]
    assert len(good) == 1; xi += (good[0],)
bar = lambda t: tuple(3 - c for c in t)
for k in range(K):
    for x, s in ((xi, s_(k)), (bar(xi), s_(k)[::-1])):
        S, y = run(s, x[:k + 1]); assert y[:k] == x[:k] and y[k] == 3 - x[k] and S[k] % 2 == 1
for k in range(9):                                # s_k closes every phase of Q_k
    assert all(run(s_(k), t)[1] == t for t in itertools.product((1, 2), repeat=k))
for h in range(1, 8):
    for t in itertools.product((1, 2), repeat=h):
        for a in (1, 2): assert step(a, bar(step(a, t)[1]))[1] == bar(t)
print('xi =', ''.join(map(str, xi)), '...; switches at xi and at its complement for k < 13, closing for k < 9, reversal for h < 8: ok')
print('h, directed diameter of the phase graph, bound 7*2^(h/2), max over phases of L_h(2;t)/(3/2)^h')
for h in range(1, 11):
    Q = list(itertools.product((1, 2), repeat=h)); E = {t: (step(1, t), step(2, t)) for t in Q}; D = 0
    for s in Q:
        seen = {s}; fr = [s]; d = 0
        while len(seen) < len(Q):
            fr = [y for x in fr for y in {E[x][0][1], E[x][1][1]} if not (y in seen or seen.add(y))]; d += 1
        D = max(D, d)
    assert D <= 7 * 2 ** (h / 2)
    print(f'{h} {D} {7 * 2 ** (h / 2):.1f} {max(E[t][1][0][h] for t in Q) / 1.5 ** h:.3f}')
