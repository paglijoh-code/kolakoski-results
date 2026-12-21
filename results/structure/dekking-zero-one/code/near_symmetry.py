"""Checks of the finite tables behind Theorem 18 and the reflection pairings of Theorem 20
(NOTE.md, Section 10.11 and Appendix D). Not a proof step: the tables are proved by hand.

Standard library only. Deterministic. A few seconds.

  1. The prefix formulas (10.14) for the reflection rho, and the invariance of the fifth letter
     on rays starting with 2, on all 8-letter prefixes.
  2. On all rays of length 16: the class of every state (Table 10.1), the costs and target
     types of its two edges, the restriction (10.15), and the lower bounds for
     Z = 204 min(k - 1, 4) + U(target) - U(source) listed in Table 10.2. Edges whose cost or
     target class is not determined by 16 letters are skipped.
  3. The pairings 112 <-> 121, 21x <-> 22x', 212y <-> 221y' used in the proof of Theorem 20.
  4. The numerical constants of Theorem 18 (floating point).

Conventions as in rays_and_towers.py: g_c(iu) = (3-i) g_i^c(u), rho(iu) = i C g_i^2(u);
k(w) = 1 + index of the first 2. The representative of a state used here is the member whose
second letter is 2 (c_1 in the note).
"""
import itertools
import math
from functools import lru_cache


@lru_cache(maxsize=None)
def g(c, u):
    if not u:
        return ()
    i = u[0]
    rest = u[1:]
    for _ in range(c):
        rest = g(i, rest)
    return (3 - i,) + rest


@lru_cache(maxsize=None)
def rho(u):
    if not u:
        return ()
    i = u[0]
    rest = g(i, g(i, u[1:]))
    return (i,) + tuple(3 - c for c in rest)


def bar(x):
    return 3 - x


# 1. Prefix formulas.
bad = 0
for w in itertools.product((1, 2), repeat=8):
    Kw = rho(w)
    if w[0] == 1:
        a, b, d, e = w[1:5]
        ep = e if a == b else bar(e)
        bad += Kw[:5] != (1, bar(a), bar(b), d, ep)
    else:
        bad += Kw[4] != w[4]
        if w[1] == 2:
            i, j, a, f = w[2:6]
            fp = bar(f) if i == j else f
            bad += Kw[:6] != (2, 1, bar(i), bar(j), a, fp)
print("prefix formulas (10.14) and fifth-letter invariance, 8-letter prefixes, failures", bad)


# 2. Class tables.
def rep2(w):
    return w if w[1] == 2 else rho(w)


def cls(w):
    c = rep2(w)
    if c[0] == 2:
        i, j, a = c[2], c[3], c[4]
        if a == 1:
            return "22ij1"
        if i == j:
            return "22ii2"
        return "22122" if (i, j) == (1, 2) else "22212"
    if c[:4] == (1, 2, 1, 2):
        return "1212"
    if c[:4] == (1, 2, 1, 1):
        return "1211"
    if c[:4] == (1, 2, 2, 1):
        return "1221"
    return "12222" if c[4] == 2 else "12221"


def k_cost(w):
    for idx, c in enumerate(w):
        if c == 2:
            return idx + 1
    return None


TYPE1 = {"1212", "1211", "12222", "12221", "1221"}
U = {"22ii2": 3, "22122": 1, "22212": 0, "22ij1": 36, "12222": 262, "1212": 291,
     "1211": 422, "1221": 364, "12221": 393}
# Table 10.1: for type-1 classes, (N, target type) of the chosen edge and of its mate.
T1 = {"1212": ((1, 1), (2, 2)), "1211": ((1, 1), (2, 1)), "12222": ((1, 2), (3, 2)),
      "12221": ((1, 2), (3, 1))}
# Type-2 classes: allowed target classes of the type-2 edge (None = any) and of the type-1 edge.
T2 = {"22ij1": (None, {"1211", "1221"}), "22ii2": (None, {"12222", "12221"}),
      "22122": ({"22ii2", "22ij1"}, {"1212"}), "22212": ({"22122", "22ij1"}, {"1212"})}
# Table 10.2: lower bounds for Z on the two edges; for 22ii2 split by the type-1 target.
ZB = {("22ii2", "12222"): (33, 259), ("22ii2", "12221"): (-3, 390), "22122": (2, 290),
      "22212": (1, 291), "22ij1": (-36, 328), "12222": (-58, 350), "1212": (175, 117),
      "1211": (44, 248), "1221": (-160, 452), "12221": (-189, 481)}

LEN = 16
fail = 0
seen = set()
for w in itertools.product((1, 2), repeat=LEN):
    c = rep2(w)
    x = cls(c)
    edges = []
    for v in (c, rho(c)):
        k = k_cost(v)
        if k is None or k + 5 > LEN:
            edges.append(None)
        else:
            edges.append((k - 1, cls(v[k:])))
    seen.add(x)
    e1, e2 = edges
    typ = lambda cl: 1 if cl in TYPE1 else 2
    if x in T1:
        if e1 and (e1[0], typ(e1[1])) != T1[x][0]:
            fail += 1
        if e2 and (e2[0], typ(e2[1])) != T1[x][1]:
            fail += 1
    elif x == "1221":
        if e1 and (e1[0], typ(e1[1])) != (1, 2):
            fail += 1
        if e2 and e2[0] < 4:
            fail += 1
    else:
        ta, tb = T2[x]
        if e1 and (e1[0] != 0 or typ(e1[1]) != 2 or (ta and e1[1] not in ta)):
            fail += 1
        if e2 and (e2[0] != 0 or e2[1] not in tb):
            fail += 1
        if x == "22ii2" and e1 and e2 and e2[1] == "12222" and e1[1] != "22ij1":
            fail += 1  # restriction (10.15)
    key = (x, e2[1]) if x == "22ii2" else x
    if x == "22ii2" and not e2:
        keys = [("22ii2", "12222"), ("22ii2", "12221")]
    else:
        keys = [key]
    for idx, e in enumerate(edges):
        if e is None:
            continue
        z = 204 * min(e[0], 4) + U[e[1]] - U[x]
        if all(z < ZB[kk][idx] for kk in keys):
            fail += 1
print("classes seen:", len(seen), "of 9")
print("Tables 10.1-10.2 and (10.15), all rays of length", LEN, "failures", fail)

# 3. Pairings.
bad = 0
for z in itertools.product((1, 2), repeat=3):
    bad += rho((1, 1, 2) + z)[:4] != (1, 2, 1, z[0])
    bad += rho((2, 1) + z)[:3] != (2, 2, bar(z[0]))
    bad += rho((2, 1, 2) + z)[:4] != (2, 2, 1, bar(z[0]))
print("pairings 112-121, 21x-22x', 212y-221y', failures", bad)

# 4. Constants.
q = 1.5
c = math.log(q)
b = math.log(4 / 3)
print("73/102 > log(4/3)/log(3/2):", 73 / 102 > b / c, " 3^12 > 2^19:", 3 ** 12 > 2 ** 19)
print("2 log(4/3) < log(9/5):", 2 * b < math.log(9 / 5),
      " log(4/3)/log(9/5) = %.4f" % (b / math.log(9 / 5)))
V = lambda s: ((1 - s) * 182 ** 2 + s * 335 ** 2) / 204 ** 2
print("lower bound on JS for a violator: %.2e" % ((73 / 102 - b / c) ** 2 / (2 * V(b / math.log(9 / 5)))))


def h2(x):
    return 0.0 if x <= 0 or x >= 1 else -x * math.log(x) - (1 - x) * math.log(1 - x)


def M(t):
    return max(1 + q ** -2, t + 1 / q, t * (1 + 1 / q)) / q


worst = 0.0
for s in (0.01, 0.05, 0.1, 0.2, 0.25, 0.3, 7 / 23):
    t = s / (1 - 2 * s)
    lhs = math.log(2) + s * math.log(t) - (1 - s) * math.log(1 + t) - s * math.log(M(t))
    rhs = (1 - s) * (math.log(2) - h2(s / (1 - s))) + s * math.log(27 / 13)
    worst = max(worst, abs(lhs - rhs))
print("(10.19) = value of (10.18) at t = s/(1-2s), s <= 7/23:", worst < 1e-12)
