"""Test of Theorem 2 (one tree model for all pairs) on finite levels. Not a proof step.

Automorphisms of the binary tree act on n-bit strings read from the first bit, products are
taken from right to left. x = (s x^p, s x^q); the model is x' = (s x', s).
For each pair: enumerate G_n = <s, x> and G'_n = <s, x'>, build T_0 from its recursion, and test
(1) |G_n| = |G'_n| = 2^ceil((2^n+3n)/6), (2) T_0 commutes with s, (3) T_0 G_n T_0^-1 = G'_n as sets.
Standard library only.
"""
def mul(g, h):                       # (gh)(v) = g(h(v))
    return h.translate(g + bytes(range(len(g), 256)))
def inv(g):
    r = bytearray(len(g))
    for i, y in enumerate(g): r[y] = i
    return bytes(r)
def power(g, k):
    r = bytes(range(len(g)))
    while k:
        if k & 1: r = mul(r, g)
        g = mul(g, g); k >>= 1
    return r
def flip(n):                         # s on n bits; the first bit is the top bit
    h = 1 << (n - 1)
    return bytes(v ^ h for v in range(2 * h))
def pair(g0, g1):                    # fixes the first bit, sections g0, g1
    return g0 + bytes(len(g0) + y for y in g1)
def gen_x(p, q, n):
    x = bytes([0, 1])
    for k in range(2, n + 1):
        s = flip(k - 1)
        x = pair(mul(s, power(x, p)), mul(s, power(x, q)))
    return x
def group(gens, n):
    e = bytes(range(1 << n)); seen = {e}; todo = [e]
    while todo:
        new = []
        for g in todo:
            for a in gens:
                h = mul(a, g)
                if h not in seen: seen.add(h); new.append(h)
        todo = new
    return seen
def T(i, n, L):                      # T_i = (T_{i+1}, x'^{t_i} T_{i+1}), t_i = (1 - L^-i)/2
    if n == 0: return bytes([0])
    if n == 1: return bytes([0, 1])
    M = 1 << (n + 3)
    t = ((1 - pow(pow(L, -1, M), i, M)) % M) // 2
    U = T(i + 1, n - 1, L)
    return pair(U, mul(power(gen_x(1, 0, n - 1), t), U))

for p, q in [(1, 2), (2, 1), (1, 4), (2, 3), (3, 4), (5, 2), (1, 6)]:
    out = []
    for n in range(1, 7):
        G, H = group([flip(n), gen_x(p, q, n)], n), group([flip(n), gen_x(1, 0, n)], n)
        t = T(0, n, p + q); ti = inv(t); s = flip(n)
        ok = (len(G) == len(H) == 1 << -(-(2 ** n + 3 * n) // 6)
              and mul(t, s) == mul(s, t) and {mul(mul(t, g), ti) for g in G} == H)
        out.append(f"{len(G)}:{'ok' if ok else 'FAIL'}:{'equal' if G == H else 'different'}")
    print((p, q), " ".join(out))
