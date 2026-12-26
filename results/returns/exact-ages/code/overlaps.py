"""Check all small seeds and the first ten positive ages."""
from itertools import accumulate
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bridges import columns

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

letters, marks = columns(17)
P = list(accumulate(letters, initial=0))
assert P[15] - 15 == 8
survivors = []
print("a length steps right-cut next-left-cut gap")
for a in range(4, 15):
    for length in (0, 1):
        x, y = a + length, P[a] - 1
        steps = 0
        while 0 < y-x < 6:
            assert y <= 995
            x, y = P[x] + 1, P[y] - 1
            steps += 1
        print(a, length, steps, x, y, y-x)
        if x >= y:
            survivors.append((a, length))

assert survivors == [(a, h) for a in range(4, 10) for h in (0, 1)] + [(10, 1), (11, 1)]
print("growing overlaps:", survivors)
r = max(a+h for a, h in survivors)
for age in range(1, 11):
    r = P[r] + 1
    print("age", age, "maximum right cut", r)
assert r == 847
assert len(marks) == 996 and all(len(m) == 17 for m in marks)
for a in range(4, 12):
    assert marks[a] not in marks[a+1:]
print("No later 17-bit match to cuts 4 through 11 through cut 995.")
