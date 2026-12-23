# Tests for the linear programme of Proposition 6 of NOTE.md. Exact integers, standard library. No proof uses them.
# For a word u and a number J the graph has as states the J+1 rows (row J first), each with its longest suffix that is a
# proper prefix of u. An edge reads one letter in row J with all its descendants, and no row may complete u.
# d_j(edge) = number of 2s minus number of 1s written in row j. A law as in Proposition 6(a)(ii) is a flow with all means of
# the d_j equal to 0. An integer vector a with a.d > 0 on every cycle excludes such a flow. This is tested by a potential p:
#   p(end) <= p(start) + (n+1)*a.d(edge) - 1 on every edge, n the number of states.
CASES = [  # u, J, a = (a_0, ..., a_J), the least J for which no sequence at all is left
    ("11", 1, (1, -1), 2), ("22", 1, (-1, -1), 3), ("1122", 2, (0, -1, -1), 5), ("1212", 2, (1, -1, 1), 4),
    ("11212", 3, (1, 1, -1, 0), 4), ("1121121", 4, (0, 1, 1, 1, 0), 6), ("12122122", 6, (0, -1, 1, -1, -1, -1, -1), 7)]

def suffixes(u):
    step = [[max(k for k in range(len(u)+1) if (u[:s]+c).endswith(u[:k])) for c in "12"] for s in range(len(u))]
    last = [3-int(u[0])] + [int(c) for c in u[:-1]]        # the last letter read is known from the state
    return step, last

def trim(G):                                               # keep the edges on two-sided infinite paths
    while True:
        into = {w for E in G.values() for w, _ in E.values()}
        H = {v: {c: e for c, e in E.items() if e[0] in G} for v, E in G.items() if v in into}
        H = {v: E for v, E in H.items() if E}
        if len(H) == len(G) and all(len(H[v]) == len(G[v]) for v in H): return H
        G = H

def first(u):
    step, _ = suffixes(u)
    return trim({(s,): {c: ((step[s][c-1],), (2*c-3,)) for c in (1, 2) if step[s][c-1] < len(u)} for s in range(len(u))})

def one_more(u, G):                                        # a letter c in the new row writes a run of c letters below
    step, last = suffixes(u); H = {}
    for v in G:
        x = 3-last[v[0]]
        for s in range(len(u)):
            E = {}
            for c in (1, 2):
                if step[s][c-1] == len(u): continue
                w, d = v, (0,)*len(v)
                for _ in range(c):
                    if w is None or x not in G[w]: w = None; break
                    w, e = G[w][x]; d = tuple(a+b for a, b in zip(d, e))
                if w is not None: E[c] = ((step[s][c-1],)+w, d+(2*c-3,))
            H[(s,)+v] = E
    return trim(H)

def excluded(G, a):
    n = len(G); p = dict.fromkeys(G, 0)
    edges = [(v, w, (n+1)*sum(x*y for x, y in zip(a, d))-1) for v in G for w, d in G[v].values()]
    for _ in range(n+1):
        for v, w, c in edges: p[w] = min(p[w], p[v]+c)
    return all(p[w] <= p[v]+c for v, w, c in edges)

for u, J, a, empty in CASES:
    G = first(u); j = 0
    while G:
        if j == J:
            assert len(a) == J+1 and excluded(G, a)
            assert not excluded(G, tuple(-x for x in a))   # the test can fail
            size = len(G)
        G = one_more(u, G); j += 1
    assert j == empty
    print(f"u = {u}: no law at J = {J}, certificate {a}, {size} states; no sequence at all at J = {empty}")
