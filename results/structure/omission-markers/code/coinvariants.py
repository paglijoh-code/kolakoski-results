#!/usr/bin/env python3
"""Section 8: tests of Theorem 8.1 on small examples. Not used in any proof.
Python 3 standard library only. A few seconds.

For a minimal subshift Y that is closed under reversal: take a long prefix w of a sequence in Y and a
word u of Y. If the sums of f over all returns to u vanish, f is a coboundary. If f = v + v(S), they
vanish as soon as u is long enough to fix v at its start. So, for windows of n letters and a much
longer u, the rank over F2 of the matrix (words of n letters) x (returns to u) is the dimension of
the classes that such windows see, and N = 1 + J adds to the row of a word the row of its reversal.
Finite tables: n and |u| are chosen by hand, and the values shown do not change with n.
f is counted as the number of central words of long palindromes, both parities of the length.
"""
from itertools import groupby


def substitute(rule, start, length):
    w = start
    while len(w) < length:
        w = "".join(rule[c] for c in w)
    return w[:length]


def self_reading(a, b, length):
    out = [a] * a
    i = 1
    sym = b
    while len(out) < length:
        out += [sym] * (out[i] if i < len(out) else sym)
        sym = a + b - sym
        i += 1
    return "".join(map(str, out[:length]))


def blocks(w, step, times):
    for _ in range(times):
        w = step(w)
    return w


def rank(rows):
    piv = {}
    for r in rows:
        while r:
            h = r.bit_length()
            if h not in piv:
                piv[h] = r
                break
            r ^= piv[h]
    return len(piv)


def coinvariants(w, n, m):
    """(d2, rank of N) at window n, with returns to the word u of m letters."""
    u = w[len(w) // 3:len(w) // 3 + m]
    occ = []
    i = w.find(u)
    while i >= 0:
        occ.append(i)
        i = w.find(u, i + 1)
    rets = sorted({w[p:q + m] for p, q in zip(occ, occ[1:])})
    row = {}
    for j, r in enumerate(rets):
        for i in range(len(r) - m):
            v = r[i:i + n]
            row[v] = row.get(v, 0) ^ (1 << j)
    assert all(v[::-1] in row for v in row), "window set not closed under reversal"
    return rank(row.values()), rank([row[v] ^ row[v[::-1]] for v in row]), len(rets)


def centres(w, length):
    """number of central words (41 or 40 letters) of palindromes of about this length"""
    out = 0
    for odd in (1, 0):
        half = length // 2
        found = set()
        for c in range(half, len(w) - half - 1):
            left = w[c - half:c]
            right = w[c + odd:c + odd + half]
            if w[c - 1] == w[c + odd] and left == right[::-1]:
                found.add(w[c - 20:c + odd + 20])
        out += len(found)
    return out


L = 60000
rev = lambda s: s[::-1]
examples = [
    ("Fibonacci", substitute({"a": "ab", "b": "a"}, "a", L)),
    ("Tribonacci", substitute({"a": "ab", "b": "ac", "c": "a"}, "a", L)),
    ("Thue-Morse", substitute({"a": "ab", "b": "ba"}, "a", L)),
    ("period doubling", substitute({"a": "ab", "b": "aa"}, "a", L)),
    ("run lengths {1,3}", self_reading(3, 1, L)),
    ("W -> W ab W^R", blocks("aab", lambda s: s + "ab" + rev(s), 14)[:L]),
    ("W -> W ab W^R ba W", blocks("aab", lambda s: s + "ab" + rev(s) + "ba" + s, 9)[:L]),
]
print("example               d2  rank N  dim ker N/im N   f  predicted")
for name, w in examples:
    seen = []
    for n, m in ((6, 400), (10, 400), (14, 400)):
        seen.append(coinvariants(w, n, m)[:2])
    f = centres(w, 600)
    d, r = seen[-1]
    quotient = d - 2 * r
    predicted = 1 if f == 0 else f - 1
    assert quotient == predicted, (name, seen, f)
    print("%-20s %3d %7d %15d %3d %10d   windows 6, 10, 14: %s" % (
        name, d, r, quotient, f, predicted, ", ".join("%d/%d" % s for s in seen)))
print("Theorem 8.1 agrees with all examples")
