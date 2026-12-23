"""Checks for Theorem C (NOTE.md, section 5) that need no search.  Standard library only.
1. The logs of the long runs in expected/full-run/: every root is covered exactly once, every chunk ended by exhaustion, and the sums.
2. The additive constant of Theorem C from the output of code/ends.cpp (argument 1), and M_0..M_9 by literal expansion.
3. Lemma 3 and the change of sign, letter by letter, on random finite smooth words.
Exit code 2 if a log is incomplete."""
import random
import re
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

LOGS = Path(__file__).resolve().parent.parent / 'expected' / 'full-run'
incomplete = False
# the totals printed in NOTE.md: live words, longest, max cost
NOTE_A = {1: (351263364217, 977, 3588876400), -1: (349509639175, 1008, 3391681950)}
NOTE_C = (430005263805, 1399, 1600784100)


def parse(text, prog, d, r, ppm, sign):
    """one chunk -> (range or None, number of ranges, live, longest, maxB)"""
    if prog == 'A':
        assert re.search(rf'^h={d} r={r} ppm={ppm} limit=2048 roots={2**d} ', text, re.M)
        res = re.findall(r'^sign=(\S+) live=(\d+) longest=(\d+) max_excess=(\d+) unresolved=(\d+) ', text, re.M)
        rng = re.findall(r'^block range \[(\d+),(\d+)\)$', text, re.M)
        assert re.findall(r'^(CERTIFIED|OPEN|SAMPLE)', text, re.M) == ['CERTIFIED']
        total = 2**d // 2**13                                    # program A: blocks of 2^13 consecutive roots
    else:
        assert re.search(rf'^table d={d} r={r} ', text, re.M)
        res = re.findall(rf'^sign=(\S+) ppm={ppm} roots=2\^{d} live=(\d+) longest=(\d+) maxB=(\d+) .* unresolved=(\d+) ', text, re.M)
        rng = re.findall(r'^batch range \[(\d+),(\d+)\) of (\d+)$', text, re.M)
        assert re.findall(r'^(EXHAUSTED|OPEN|SAMPLE)', text, re.M) == ['EXHAUSTED']
        total = 2**d // 2**12                                    # program B: batch b holds the roots b + i*2^(d-12), i < 2^12
        assert all(int(x[2]) == total for x in rng)
    assert len(res) == 1 and len(rng) <= 1 and int(res[0][0]) == sign and res[0][4] == '0'
    lo, hi = (int(rng[0][0]), int(rng[0][1])) if rng else (0, total)
    return lo, hi, total, int(res[0][1]), int(res[0][2]), int(res[0][3])


def totals(texts, *par):
    rows = sorted(parse(t, *par) for t in texts)
    pos, gaps, total = 0, [], rows[0][2]
    for lo, hi, *_ in rows:
        assert pos <= lo < hi <= total                           # no root twice
        if pos < lo:
            gaps.append((pos, lo))
        pos = hi
    if pos < total:
        gaps.append((pos, total))
    return sum(x[3] for x in rows), max(x[4] for x in rows), max(x[5] for x in rows), gaps, len(rows)


# ---- 1. logs ----
print('Theorem A, 28 levels, 15 rows, 50 ppm')
for sign in (1, -1):
    out = {}
    for P in 'AB':
        out[P] = totals([f.read_text() for f in sorted(LOGS.glob(f'program{P}_50_s{sign}*.log'))], P, 28, 15, 50, sign)
        assert not out[P][3]
    assert out['A'][:3] == out['B'][:3] == NOTE_A[sign]
    print(f'  sign {sign:+d}: all 2^28 roots once in both programs; live {out["A"][0]}, longest {out["A"][1]}, max cost {out["A"][2]}')
print('Theorem C, 26 levels, 1 row, 100 ppm, sign +1')
out = {}
for P in 'AB':
    chunks = re.split(r'^== chunk .*\n', (LOGS / f'smooth_program{P}.log').read_text(), flags=re.M)[1:]
    out[P] = live, longest, top, gaps, n = totals(chunks, P, 26, 1, 100, 1)
    print(f'  program {P}: {n} chunks; live {live}, longest {longest}, max cost {top}; roots',
          'all 2^26 once' if not gaps else f'INCOMPLETE, missing ranges {gaps}')
    incomplete |= bool(gaps)
assert not out['A'][3] and out['A'][:3] == NOTE_C
if out['B'][3]:
    assert out['B'][0] < out['A'][0] and out['B'][1] <= out['A'][1] and out['B'][2] <= out['A'][2]
else:
    assert out['A'][:3] == out['B'][:3]
    print('  programs agree: live, longest, max cost')

# ---- 2. additive constant ----
M = [int(x.split()[1]) for x in open(sys.argv[1]) if x[0].isdigit()]
assert len(M) == 26


def expand(x, first):
    return [first if i % 2 == 0 else 3 - first for i, a in enumerate(x) for _ in range(a)]


def disc(w):
    return sum(2*a - 3 for a in w)


for i in range(10):
    best = 0
    for state in product((1, 2), repeat=i):
        for letter in (1, 2):
            row = [letter]
            for c in state:
                row = expand(row, c)
            best = max(best, abs(disc(row)))
    assert best == M[i]
C = F(out['A'][2], 10**6) + 2*sum(M)
assert C < 2769
print(f'M_0..M_25 = {M}, sum {sum(M)} (M_0..M_9 also by literal expansion); constant of Theorem C {float(C):.4f} < 2769')


# ---- 3. Lemma 3 and the sign, literally ----
def runs(w):
    r = []
    for i, a in enumerate(w):
        if i and w[i-1] == a:
            r[-1] += 1
        else:
            r.append(1)
    return r


def derive(w):
    """D(w), left letter cut off (or None), right letter cut off (or None), first letter of the first run kept"""
    r = runs(w)
    if not r:
        return [], None, None, 1
    left = w[0] if r[0] == 1 else None
    if left:
        r = r[1:]
    right = w[-1] if r and r[-1] == 1 else None
    if right:
        r = r[:-1]
    return r, left, right, (3 - w[0] if left else w[0])


def smooth(w):
    while w:
        w = derive(w)[0]
        if any(a > 2 for a in w):
            return False
    return True


rng = random.Random(26)
words, levels = 0, 8
for _ in range(60):
    w = []
    for _ in range(rng.randint(1, 260)):                         # random smooth word: extend to the right while possible
        for a in rng.sample((1, 2), 2):
            if smooth(w + [a]):
                w.append(a)
                break
        else:
            break
    down = [(w, None, None, 1)]
    for j in range(levels):
        down.append(derive(down[-1][0]))
    row = [(a, 'v') for a in down[levels][0]]                    # letters with the piece they belong to
    for j in range(levels, 0, -1):
        _, left, right, first = down[j]
        new = [(first if i % 2 == 0 else 3 - first, tag) for i, (a, tag) in enumerate(row) for _ in range(a)]
        row = ([(left, ('u', j-1))] if left else []) + new + ([(right, ("u'", j-1))] if right else [])
        assert [a for a, _ in row] == down[j-1][0]
    tags = [t for _, t in row]
    order = sorted(set(tags), key=tags.index)
    assert tags == [t for x in order for t in [x]*tags.count(x)]  # the pieces are consecutive words
    outer = 0
    for t in order:
        piece = [a for a, s in row if s == t]
        if t != 'v':
            assert abs(disc(piece)) <= M[t[1]]
            outer += abs(disc(piece))
    v = [a for a, s in row if s == 'v']
    assert abs(disc(w)) <= abs(disc(v)) + outer <= abs(disc(v)) + 2*sum(M[:levels])
    x = down[1][0]
    assert disc(expand(x, 1)) == -disc(expand(x, 2)) and len(expand(x, 1)) == len(expand(x, 2))
    words += 1
print(f'Lemma 3 letter by letter on {words} random smooth words, {levels} levels; the last phase changes the sign')
sys.exit(2 if incomplete else 0)
