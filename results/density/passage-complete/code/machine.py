"""Expansion machine, exact maximal cycle ratio, and passage test, over any alphabet {a,b}, 1 <= a < b.
Integers and fractions only.  State: bit j-1 is the next letter of level j (0 = a, 1 = b)."""
from fractions import Fraction


def table(a, b, d, r):
    """arcs[s][i] = (next state, letters written in rows 1..r, #b - #a in these rows) for input letter (a, b)[i]."""
    arcs = [((0, 0, 0), (0, 0, 0))]
    for j in range(1, d + 1):
        m, e = 1 << (j - 1), int(j <= r)
        new = []
        for s in range(2 * m):
            x = s >> (j - 1)
            t, L, D, out = s & (m - 1), 0, 0, []
            for i in range(1, b + 1):
                t, l, g = arcs[t][x][0], arcs[t][x][1], arcs[t][x][2]
                L += l + e
                D += g + e * (2 * x - 1)
                if i in (a, b):
                    out.append((t + (1 - x) * m, L, D))
            new.append(tuple(out))
        arcs = new
    return arcs


def cycle_ratio(arcs, sign=1):
    """Largest sign*D/L over closed walks, exactly.  Raises the value along positive cycles until none is left;
    the end is certified by a potential V with V(s) >= cost + V(t) on every arc."""
    n = len(arcs)
    val = Fraction(-1)
    while True:
        p, q = val.numerator, val.denominator
        w = [[(t, q * sign * D - p * L) for t, L, D in row] for row in arcs]
        V, pol, better, sweep = [0] * n, [-1] * n, None, 0
        while better is None:
            changed = False
            for s in range(n):
                for i, (t, c) in enumerate(w[s]):
                    if c + V[t] > V[s]:
                        V[s], pol[s], changed = c + V[t], i, True
            if not changed:
                assert all(V[s] >= c + V[t] for s in range(n) for t, c in w[s])
                return val
            sweep += 1
            if sweep % 4:
                continue
            seen = [0] * n
            for s0 in range(n):
                s, path = s0, []
                while pol[s] >= 0 and not seen[s]:
                    seen[s] = s0 + 1
                    path.append(s)
                    s = arcs[s][pol[s]][0]
                if pol[s] >= 0 and seen[s] == s0 + 1 and s in path:
                    cyc = path[path.index(s):]
                    v = Fraction(sum(sign * arcs[u][pol[u]][2] for u in cyc), sum(arcs[u][pol[u]][1] for u in cyc))
                    if v > val and (better is None or v > better):
                        better = v
        val = better


def push(stack, x, a, b):
    """Append letter x to a smooth word.  stack = ((letter, length, is_first_run), ...), one entry for each derivative.
    Returns the new stack, or None if the longer word is not smooth."""
    out, i = list(stack), 0
    while True:
        if i == len(out):
            out.append((x, 1, True))
            return tuple(out)
        y, l, first = out[i]
        emit = None
        if x == y:
            if l == b:
                return None
            out[i] = (x, l + 1, first)
            if l == a:                      # length a+1: it can only be a run of length b
                emit = b
        else:                               # the run (y, l) ends here
            if not first and l not in (a, b):
                return None
            if not first and l == a:
                emit = a
            out[i] = (x, 1, False)
        if emit is None:
            return tuple(out)
        x, i = emit, i + 1


def derivative(w, a, b):
    """The derivative of section 1, or None."""
    runs = []
    for x in w:
        if runs and runs[-1][0] == x:
            runs[-1][1] += 1
        else:
            runs.append([x, 1])
    out = []
    for i, (_, l) in enumerate(runs):
        end = i in (0, len(runs) - 1)
        if l > b or (not end and l not in (a, b)):
            return None
        if end and l <= a:
            continue
        out.append(b if l > a else a)
    return tuple(out)


def smooth(w, a, b):
    while w:
        w = derivative(w, a, b)
        if w is None:
            return False
    return True


def passage(arcs, a, b, beta, sign, cap, limit=400000):
    """Breadth-first passage test over all states.  Returns (closed?, live words, longest live word)."""
    p, q = beta.numerator, beta.denominator
    level = [(0, s, ()) for s in range(len(arcs))]
    live = longest = 0
    for n in range(1, cap + 1):
        new = []
        for v, s, st in level:
            for i, x in enumerate((a, b)):
                t, L, D = arcs[s][i]
                u = v + q * sign * D - p * L
                if u > 0:
                    z = push(st, x, a, b)
                    if z is not None:
                        new.append((u, t, z))
        if not new:
            return True, live, longest
        live, longest, level = live + len(new), n, new
        if live > limit:
            break
    return False, live, longest
