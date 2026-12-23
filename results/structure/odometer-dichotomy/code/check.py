#!/usr/bin/env python3
"""Checks for NOTE.md: Lemma 4 on small cases, the finite parts of Propositions 10 and 11, and the remark on even k.
Python 3, standard library, exact integer arithmetic (decimals are only printed). No proof depends on this program.

The table is that of the note relatives/mixed-alphabets, Section 2: capitals stand for the letter b in x, small letters
for the letter 1. sigma(t) = TABLE[t]^k for a capital t, TABLE[t] for a small t; tau(t) is sigma(t) read backwards.
In sections 2 to 6 the letters 1 and b are coded as 0 and 1."""
import itertools
from fractions import Fraction
from math import log10

TABLE = {'A': 'abcdabcd', 'B': 'fghijkle', 'C': 'CACACACA', 'D': 'BGBGBGBG', 'E': 'HIHIHIHI', 'F': 'JDJDJDJD',
         'G': 'ACACACAC', 'H': 'GBGBGBGB', 'I': 'efghijkl', 'J': 'bcdabcda',
         'a': 'A', 'b': 'e', 'c': 'B', 'd': 'a', 'e': 'C', 'f': 'd', 'g': 'D', 'h': 'm', 'i': 'E', 'j': 'n',
         'k': 'F', 'l': 'f', 'm': 'b', 'n': 'c'}
SYM = sorted(TABLE)

def word(t, back, k):
    w = TABLE[t][::-1] if back else TABLE[t]
    return w * k if t.isupper() else w

# ---------------------------------------------------------------- 1. Lemma 4
def lemma4():
    def trivial(w, n, a, b):                       # g_n(w) = 1, by (4)
        if n == 0: return True
        if len(w) % 2: return False
        if n == 1: return True
        for c in (a, b):
            v, d = [], c
            for l in w: v += [d] * l; d = a + b - d
            if not trivial(v, n - 1, a, b): return False
        return True
    for a, b in ((1, 2), (2, 3), (1, 4), (3, 4), (1, 8)):
        least = {}
        for L in range(2, 11, 2):
            for w in itertools.product((a, b), repeat=L):
                for n in range(1, 5):
                    if not trivial(w, n, a, b): break
                    s = sum(w); val = (s & -s).bit_length() - 1
                    least[n] = min(least.get(n, 99), val)
        assert all(val >= n // 2 for n, val in least.items())
        print('  {%d,%d}: least power of 2 in the sum, n = 1, ..., 4: %s' % (a, b, [least[n] for n in sorted(least)]))

# ---------------------------------------------------------------- 2. Proposition 10
def fixed(first, back, k, n):
    """First n symbols of u = tau sigma(u) (first = 'A', back = True) or v = sigma tau(v) ('a', False)."""
    w = first
    while len(w) < n:
        up = ''
        for r in w:
            up += word(r, not back, k)
            if len(up) >= n: break
        w = ''.join(word(r, back, k) for r in up[:n])
    return w[:n]

def lengths(k, N):
    out = [{t: 1 for t in SYM}]
    for _ in range(N):
        out.append({t: sum(out[-1][r] for r in word(t, False, k)) for t in SYM})
    return out

def prop10():
    small = 'abcdefghijklmn'
    want = [(small, 1), ('bdfhjlmn', 1), ('fhjlm', 1), ('hl', 1), ('BI', 2), ('c', 2), ('n', 2), ('j', 2), ('BI', 2)]
    for k in (1, 3, 5, 7):
        L = lengths(k, 21)
        for n in range(1, 22):
            sy, res = want[n - 1] if n <= 9 else want[4 + (n - 5) % 4]
            assert {t: L[n][t] % 4 for t in SYM if L[n][t] % 4} == {t: res for t in sy}
        p = 'CA' + 'elkjihgf' * k
        assert p.count('j') == k and all(sum(L[2 * m][t] for t in p) % 4 == 2 for m in (4, 6, 8, 10))
    print('  k = 1, 3, 5, 7: residues mod 4 as in the table of Step 1, period 4 from n = 5 (to n = 21)')
    for k in (1, 3):
        i = fixed('A', True, k, 400000).find('CA' + 'elkjihgf' * k + 'C')
        j = fixed('a', False, k, 400000).find('AC' + 'fghijkle' * k + 'A')
        assert i >= 0 and j >= 0
        print('  k = %d: pC occurs in u at place %d, p\'A in v at place %d' % (k, i, j))
    for k in (2, 4, 6):
        L = lengths(k, 20)
        assert all(L[n][t] % 2 ** (n // 5) == 0 for n in range(21) for t in SYM)
    print('  k = 2, 4, 6: 2^r divides L_n for n >= 5r (to n = 20)')

# ---------------------------------------------------------------- 3. crossing maps
def cross(c, s, b):
    """State s after the letter c of the row above."""
    if not s: return s
    rest = s[1:]
    for _ in range(b if c else 1): rest = cross(s[0], rest, b)
    return (1 - s[0],) + rest

def crossing(k, d, back, N, swap):
    """Crossing maps on d entries: g(1), g(b), and gamma_0, ..., gamma_N as permutations of the list of states.
    back: is the first step gamma_0 -> gamma_1 taken with tau? swap: are the letters of the row exchanged (x-bar)?"""
    S = list(itertools.product((0, 1), repeat=d)); one = tuple(range(len(S)))
    g = [tuple(S.index(cross(c, s, 8 * k)) for s in S) for c in (0, 1)]
    out = [{t: g[t.isupper() != swap] for t in SYM}]
    for _ in range(N):
        new = {}
        for t in SYM:
            p = one
            for r in word(t, back, k): p = tuple(out[-1][r][i] for i in p)
            new[t] = p
        out.append(new); back = not back
    return S, one, g, out

LIST = [{'al': 'acegik', 'be': 'bdfhjlmn'}, {'al': 'bdn', 'be': 'fhjlm'}, {'al': 'fjm', 'be': 'hl'}, {'al': 'hl'},
        {'io': 'BI'}, {'io': 'c'}, {'io': 'n'}, {'io': 'j'}, {'io': 'BI'}]

def prop11_table():
    for k in (1, 3, 5, 7):
        for back in (True, False):                 # x-bar (u above it), y-bar (v above it)
            S, one, (al, be), out = crossing(k, 3, back, 17, True)
            io = tuple(S.index((p, q, 1 - r)) for p, q, r in S)
            then = lambda p, q: tuple(q[i] for i in p)
            assert then(al, al) == io and then(be, be) == one and then(be, al) == then(io, then(al, be))
            name = {al: 'al', be: 'be', io: 'io'}
            for n in range(1, 18):
                got = {}
                for t in SYM:
                    if out[n][t] != one: got[name[out[n][t]]] = got.get(name[out[n][t]], '') + t
                assert got == LIST[n - 1 if n <= 9 else 4 + (n - 5) % 4]
    print('  k = 1, 3, 5, 7: list of Step 2 right below x-bar and below y-bar, period 4 from n = 5 (to n = 17)')

def prop11_pairs():
    for k in (1, 3):
        for back in (True, False):
            image = {}
            for t in SYM:
                w = t
                for i in range(4): w = ''.join(word(r, back if i % 2 else not back, k) for r in w)
                assert w.count('j') % 2 == (t == 'j')                      # (8)
                for e in (0, 1):
                    q, image[t, e] = e, set()
                    for r in w: image[t, e].add((r, q)); q ^= r == 'j'
            now, n = image, 1
            while any(len(v) < 48 for v in now.values()):
                now = {x: set().union(*(image[y] for y in v)) for x, v in now.items()}; n += 1
                assert n < 20
            print('  k = %d, %s: (8) holds; the substitution on 48 pairs is primitive (all entries positive at power %d)'
                  % (k, 'x-bar' if back else 'y-bar', n))

# ---------------------------------------------------------------- 4. the sequences, from run lengths alone
def expand(w, c, b):
    out = []
    for l in w: out += [c] * (b if l else 1); c = 1 - c
    return out

def rows(s, w, b):
    for c in s: w = expand(w, c, b)
    return w

def power(p): return ''.join(c * n for c, n in p)
FIRST = {'x-bar': power([('1', 1)] + [('8', 8), ('1', 8)] * 3 + [('8', 8), ('1', 3)]),
         'y-bar': power([('1', 1), ('8', 8)] * 4 + [('1', 1), ('8', 1)] * 4 + [('1', 8), ('8', 8)])}

def direct(k, n, m):
    """x and y from the rule D(x) = y, D(y) = x, x begins with b, y with 1. The table is only used for the comparison."""
    b = 8 * k; x, y = [1], [0]
    while len(x) < n: y = expand(x, 0, b)[:n]; x = expand(y, 1, b)[:n]
    L8 = lengths(k, 8)[8]
    for name, base, first, back in (('x-bar', x, 'A', True), ('y-bar', y, 'a', False)):
        w = [1 - c for c in base]; sym = fixed(first, back, k, n)
        assert all(t.islower() == bool(c) for t, c in zip(sym, w))
        g = crossing(k, 3, back, 0, True)[2]
        state = q = pos = i = 0
        while pos + L8[sym[i]] <= n:               # state before each piece, against the parity of the symbols j
            for c in w[pos:pos + L8[sym[i]]]: state = g[c][state]
            pos += L8[sym[i]]; q ^= sym[i] == 'j'; i += 1
            assert state == q
        least = 99
        for s in itertools.product((0, 1), repeat=3):
            r, d = rows(s, w[:m], b), 0
            if k == 1 and s == (0, 0, 0): assert ''.join('18'[c] for c in r[:60]) == FIRST[name]
            while len(r) > 40:                     # derivatives; the last run may be cut and is dropped
                runs = [len(list(h)) for _, h in itertools.groupby(r)][:-1]
                assert all(l in (1, b) for l in runs)
                r = [int(l == b) for l in runs]; d += 1
            least = min(least, d)
        print('  k = %d, %s: %d letters agree with the table; state right after %d pieces; 8 states, prefixes have >= %d derivatives%s'
              % (k, name, n, i, least, '; first 60 letters as in the note' if k == 1 else ''))
    if k == 1:
        assert rows((1, 0, 0, 0), x[:200], b)[:10000] == rows((0, 0, 0), [1 - c for c in y[:n]][:3000], b)[:10000]
        print('  k = 1: E_(b,1,1,1)(x) = E_(1,1,1)(y-bar) on 10000 letters')

# ---------------------------------------------------------------- 5. slow approach to 1/2
def share(N):
    """k = 1: (length, #8 - #1) of the prefix of E_(1,1,1)(x-bar) below the first piece, exact integers."""
    S, _, _, out = crossing(1, 3, True, N, True)
    D, L = {}, {}
    for t in SYM:
        for i, s in enumerate(S):
            v = rows(s, [int(t.islower())], 8); D[t, i], L[t, i] = 2 * sum(v) - len(v), len(v)
    res, back = {0: (L['A', 0], D['A', 0])}, True
    for n in range(N):
        D2, L2 = {}, {}
        for t in SYM:
            for i in range(8):
                a = c = 0; q = i
                for r in word(t, back, 1): a += D[r, q]; c += L[r, q]; q = out[n][r][q]
                D2[t, i], L2[t, i] = a, c
        D, L, back = D2, L2, not back
        res[n + 1] = (L['A', 0], D['A', 0])
    return res

def slow():
    r = share(512)
    for n in (8, 32, 128, 512):
        l, d = r[n]
        print('  below %3d half-steps: length %s, share of 8: 1/2 %+.3e'
              % (n, l if n == 8 else 'about 10^%d' % (len(str(l)) - 1), float(Fraction(d, 2 * l))))
    print('  growth of #8 - #1: exponent %.3f' % float((log10(r[512][1]) - log10(r[256][1])) / (log10(r[512][0]) - log10(r[256][0]))))

# ---------------------------------------------------------------- 6. even k
def even():
    for k in (2, 4):
        for d in (1, 2, 3, 4):
            when = []
            for swap in (True, False):
                _, one, _, out = crossing(k, d, True, 20, swap)
                bad = [n for n in range(21) if any(p != one for p in out[n].values())]
                when.append(bad[-1] + 1); assert when[-1] <= 20
            print('  k = %d, %d rows: all crossing maps are 1 from n = %d on (below x-bar), n = %d (below x)' % (k, d, *when))

if __name__ == '__main__':
    print('1. Lemma 4, all words of even length <= 10'); lemma4()
    print('2. Proposition 10'); prop10()
    print('3. Proposition 11, Steps 1 to 3'); prop11_table(); prop11_pairs()
    print('4. Proposition 11, sequences built from run lengths alone'); direct(1, 600000, 3000); direct(3, 20000, 300)
    print('5. b = 8: letters in prefixes of E_(1,1,1)(x-bar)'); slow()
    print('6. Even k'); even()
    print('all checks passed')
