#!/usr/bin/env python3
"""Checks for Appendix E (columns with two predecessors).  Standard library, exact integers.

1. The certificate code/mergers.json: two lists of integer weights for the rows of Table E.1.  All objects that pass the
   tests (E.2)-(E.4) are listed (turn sets are arbitrary nonempty sets), and the weighted sum of each object is compared
   with its price.  No linear programming is used.
2. The four inequalities (E.5) for the weights of the first list.
3. Literal test on closed words cut out of K: the balances behind the certificate, the one-step form of the inequality,
   and the turn count of Proposition M1 in its one-step form (E.7).
4. Short windows contain all short columns (the case k <= 3 of Theorem M(a) is trivial).

Letters 1, 2 are written 0, 1 here, as in the names of the rows.  A turn set is a set of pairs (letter before, letter
after); its number is the sum of 2^(2l+r) over its pairs (l,r)."""
import json
from collections import defaultdict
from itertools import product
from pathlib import Path

PAIRS = [(l, r) for l in (0, 1) for r in (0, 1)]
SETS = [frozenset(p for p in PAIRS if n >> (2 * p[0] + p[1]) & 1) for n in range(16)]
NUM = {s: n for n, s in enumerate(SETS)}
SETS = SETS[1:]


def bnd(X, b):                       # turn at the start of a run of letter b
    return (1 - b, b) in X


def mid(X, b):                       # turn in the middle of a run bb
    return (b, b) in X


def out(X, a):
    return bnd(X, a) or mid(X, a)


def inn(X, a):
    return bnd(X, 1 - a) or mid(X, a)


def roles(b, Y, Z, single, first, second):
    """Role set of a lower edge of letter b from turn set Y to Z, or None if (E.2) fails."""
    if first != mid(Z, b) or second != mid(Y, b):
        return None
    if bnd(Y, b) != (single or first) or bnd(Z, 1 - b) != (single or second):
        return None
    return "".join(n for n, on in (("S", single), ("F", first), ("D", second)) if on)


CODE = {"S": 1, "F": 2, "D": 4}


def rcode(R):
    return sum(CODE[c] for c in R)


# ---- the entries of the objects (Table E.1); row names as in mergers.json ----
def lower_vertex(X):
    e = [("norm", 1), (f"x {NUM[X]}", -1)]
    for b in (0, 1):
        if bnd(X, b):
            e.append((f"p {NUM[X]} {b}", -1))
        if mid(X, b):
            e.append((f"d {NUM[X]} {b}", -1))
    return e


def upper_vertex(X, Y, b):
    x, y = NUM[X], NUM[Y]
    return ([(f"x {x}", 1), (f"p {y} {b}", 1)] + [(f"o {x} {y} {b} {a}", -1) for a in (0, 1) if out(X, a)]
            + [(f"i {x} {y} {b} {a}", -1) for a in (0, 1) if inn(X, a)])


def lower_edge(b, Y, Z, R):
    y, z = NUM[Y], NUM[Z]
    return [(f"ed {b} {y} {z}", 1)] + [(f"im {b} {y} {z} {rcode(R)} {CODE[c]}", 1) for c in R]


def upper_edge(a, b, X, U, Y, Z, M=None):
    """Letter a, first digit b at the start, turn sets X, U of the ends and Y, Z of the ends without first digit;
    M: turn set of the middle place if a = 1.  None if (E.3) or (E.4) fails."""
    if not (out(X, a) and inn(U, a) and bnd(Y, b) and bnd(Z, 1 - b)):
        return None
    x, u, y, z = NUM[X], NUM[U], NUM[Y], NUM[Z]
    e = [(f"o {x} {y} {b} {a}", 1), (f"i {u} {z} {1 - b} {a}", 1), (f"ed {a} {x} {u}", -1)]
    if a == 0:
        R = roles(b, Y, Z, True, out(X, 1), inn(U, 1))
        return R and e + [(f"im {b} {y} {z} {rcode(R)} 1", -1)]
    m = NUM[M]
    R = roles(b, Y, M, out(X, 0), True, mid(Y, b))
    Q = roles(b, M, Z, inn(U, 0), mid(Z, b), True)
    return R and Q and e + [(f"im {b} {y} {m} {rcode(R)} 2", -1), (f"im {b} {m} {z} {rcode(Q)} 4", -1), (f"d {m} {b}", 1)]


def objects():
    for X in SETS:
        yield lower_vertex(X), bnd(X, 0) and bnd(X, 1)
    for X, Y, b in product(SETS, SETS, (0, 1)):
        if bnd(Y, b):
            yield upper_vertex(X, Y, b), False
    for b, Y, Z in product((0, 1), SETS, SETS):
        for flags in product((False, True), repeat=3):
            R = roles(b, Y, Z, *flags)
            if R:
                yield lower_edge(b, Y, Z, R), False
    for a, b, X, U, Y, Z in product((0, 1), (0, 1), SETS, SETS, SETS, SETS):
        if out(X, a) and inn(U, a) and bnd(Y, b) and bnd(Z, 1 - b):
            for M in (SETS if a else (None,)):
                if a and not mid(M, b):
                    continue
                e = upper_edge(a, b, X, U, Y, Z, M)
                if e:
                    yield e, False


cert = json.loads(Path(__file__).with_name("mergers.json").read_text())
first, second = cert["finite level"], cert["full columns"]
print("1. certificate")
number, slack1, slack2 = 0, None, None
for entries, two in objects():
    number += 1
    s1 = 282 * two - sum(first[r] * v for r, v in entries)
    s2 = 216 * two - sum(second[r] * v for r, v in entries)
    slack1 = s1 if slack1 is None else min(slack1, s1)
    slack2 = s2 if slack2 is None else min(slack2, s2)
assert first["norm"] == 6 and second["norm"] == 5 and slack1 >= 0 and slack2 >= 0
print("   rows", len(first), "; objects", number, "; smallest price minus weighted sum:", slack1, "(6, 282) and", slack2, "(5, 216)")

print("2. comparison of the levels k and k+1")
w = lambda X: first[f"x {NUM[X]}"]
e = lambda a, X, U: first[f"ed {a} {NUM[X]} {NUM[U]}"]
assert all(w(X | Y) <= w(X) + w(Y) for X in SETS for Y in SETS)
cost = 0
for a, X, U in product((0, 1), SETS, SETS):
    if out(X, a) and inn(U, a):
        assert e(a, X, U) <= 0
        for Y in SETS:
            cost = max(cost, e(a, X, U) - e(a, X | Y, U), e(a, X, U) - e(a, X, U | Y))
assert cost <= 16
print("   subadditive, edge weights <= 0, largest cost of one split end", cost, "; 282 + 4*16 =", 282 + 4 * 16)


# ---- 3. literal test ----
def T(x, c):                         # crossing the letter x: formula (E.1)
    if not c:
        return c
    s = c[1:]
    for _ in range(x):
        s = T(1 + c[0], s)
    return (1 - c[0],) + s


def kol(n):
    k = [1, 2, 2]
    i = 2
    while len(k) < n:
        k += [1 + i % 2] * k[i]
        i += 1
    return k


def graph(word):
    """word: cyclic list of (letter 1 or 2, column).  Turn sets of the columns, edge set."""
    turns = defaultdict(set)
    for i, (x, c) in enumerate(word):
        turns[c].add((word[i - 1][0] - 1, x - 1))
    return {c: frozenset(t) for c, t in turns.items()}, set(word)


K = kol(40000)
P = [0]
for x in K:
    P.append(P[-1] + x)
steps = tight = full = weakseen = 0
for depth in (3, 4, 5, 6, 7):
    cols, places = [], defaultdict(list)
    for n in range(1800):
        c, y = [], n
        for _ in range(depth):
            c.append(y & 1)
            y = P[y] if y < len(P) else None
            if y is None:
                break
        cols.append(tuple(c))
        if len(c) == depth:
            places[tuple(c)].append(n)
    for c, at in places.items():
        for i, j in zip(at, at[1:]):
            for j in (j, at[-1]):
                if not 0 < j - i <= 400:
                    continue
                upper = [(K[n], cols[n]) for n in range(i, j)]
                if any(len(t[1]) != depth for t in upper):
                    continue
                assert all(T(x, d) == upper[(n + 1) % len(upper)][1] for n, (x, d) in enumerate(upper))
                lower, role = [], defaultdict(set)
                for x, d in upper:
                    b, y = d[0], d[1:]
                    for r in range(x):
                        lower.append((1 + b, y))
                        role[1 + b, y].add("S" if x == 1 else "FD"[r])
                        y = T(1 + b, y)
                tu, eu = graph(upper)
                tl, el = graph(lower)
                total = defaultdict(int)
                two = 0
                for y, X in tl.items():
                    two += bnd(X, 0) and bnd(X, 1)
                    assert bnd(X, 0) == ((0,) + y in tu) and bnd(X, 1) == ((1,) + y in tu)
                    for r, v in lower_vertex(X):
                        total[r] += v
                for d, X in tu.items():
                    for r, v in upper_vertex(X, tl[d[1:]], d[0]):
                        total[r] += v
                for x, y in el:
                    R = roles(x - 1, tl[y], tl[T(x, y)], *(q in role[x, y] for q in "SFD"))
                    assert R
                    for r, v in lower_edge(x - 1, tl[y], tl[T(x, y)], R):
                        total[r] += v
                for x, d in eu:
                    b, y = d[0], d[1:]
                    m = T(1 + b, y)
                    ent = upper_edge(x - 1, b, tu[d], tu[T(x, d)], tl[y], tl[m if x == 1 else T(1 + b, m)], tl[m] if x == 2 else None)
                    assert ent
                    for r, v in ent:
                        total[r] += v
                # all rows balance, except norm, x and ed
                assert all(v == 0 for r, v in total.items() if r.split()[0] in ("o", "i", "p", "d", "im"))
                assert total["norm"] == len(tl)
                for weights, price in ((first, 282), (second, 216)):
                    value = sum(weights[r] * v for r, v in total.items())
                    assert value <= price * two
                    tight += value == price * two and two > 0
                # (E.7)
                nf = sum(len(X) == 4 for X in tl.values())
                nd = sum(X in (frozenset(((0, 0), (1, 1))), frozenset(((0, 1), (1, 0)))) for X in tl.values())
                nw = sum(R == {"F", "D"} for R in role.values())
                assert (len(el) - len(tl)) - (len(eu) - len(tu)) == nw + nd - nf
                steps += 1
                full += nf > 0
                weakseen += nw > 0
print("3. closed words of K, one expansion:", steps, "; with a full column", full, "; with a weak edge", weakseen, "; equality in the certificate", tight)


# ---- 4. ----
def push(state, x, i=0):
    """Smoothness, letter by letter: state lists (first run?, letter, length) of the last run of each derivative."""
    if i == len(state):
        return state + ((True, x, 1),)
    new, letter, r = state[i]
    if letter == x:
        return None if r == 2 else push(state[:i] + ((new, letter, 2),) + state[i + 1:], 2, i + 1)
    nxt = state[:i] + ((False, x, 1),) + state[i + 1:]
    return push(nxt, 1, i + 1) if r == 1 and not new else nxt


print("4. windows of smooth words that contain all columns of k digits, from every start column")
for k in (1, 2, 3, 4):
    cs = list(product((0, 1), repeat=k))
    best, stack = 0, [((), c, frozenset((c,)), 0) for c in cs]
    while stack:
        state, c, seen, n = stack.pop()
        if len(seen) == len(cs):
            best = max(best, n)
            continue
        for x in (1, 2):
            new = push(state, x)
            if new is not None:
                d = T(x, c)
                stack.append((new, d, seen | {d}, n + 1))
    print(f"   k = {k}: at most {best} letters")
