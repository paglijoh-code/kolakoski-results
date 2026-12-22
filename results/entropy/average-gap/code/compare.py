"""Compare two lists of numerical data: the same labels, and values that differ by at most 0.00002."""
import sys

a, b = ([line.split() for line in open(name)] for name in sys.argv[1:3])
assert len(a) == len(b) > 0
for x, y in zip(a, b):
    assert x[:-1] == y[:-1] and abs(float(x[-1]) - float(y[-1])) <= 2e-5, (x, y)
