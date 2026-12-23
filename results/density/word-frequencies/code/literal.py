"""literal.py BIN : the counts of passage.cpp against direct counting.  Random state, smooth driver (a factor of K), 9 levels, 1 or 4 counted rows,
written out letter by letter: total length equal, and |count - (#w - #Cw)| <= 2k per row (end effects), for one word of every class of the list below."""
import random
import subprocess
import sys
from certificates import count_vector
from words import comp, depth

BIN, LIST = sys.argv[1:3]
rnd = random.Random(5)
K, i = [1, 2, 2], 2
while len(K) < 60000:
    K += [3-K[-1]]*K[i]
    i += 1


def count(S, w):
    n, i = 0, S.find(w)
    while i >= 0:
        n, i = n+1, S.find(w, i+1)
    return n


tests, worst, largest = 0, 0, 0
for w in ['22', '12', '121', '1121', '1122', '11211']+sorted({x.split()[0] for x in open(LIST) if x[0] != '#'}, key=lambda w: (len(w), w)):
    k, g = count_vector(w)
    for r in (1, 4):
        d = 9
        state, a = rnd.randrange(2**d), rnd.randrange(50000)
        row = K[a:a+300]
        cmd = [BIN, 'count', d, r, k]+g+[state, ''.join(map(str, row))]
        G, N = map(int, subprocess.run(list(map(str, cmd)), capture_output=True, text=True).stdout.split())
        A = length = 0
        for h in range(d, 0, -1):
            c = ((state >> (h-1)) & 1)+1
            row = [x for i, y in enumerate(row) for x in [c if i % 2 == 0 else 3-c]*y]
            if h <= r:
                S = ''.join(map(str, row))
                A += count(S, w)-count(S, comp(w))
                length += len(row)
        assert length == N and abs(A-G) <= 2*k*r, (w, r, A, G)
        tests, worst, largest = tests+1, max(worst, abs(A-G)/r), max(largest, abs(A))
print(f'{tests} literal comparisons: lengths equal; largest |count - direct count| per row {worst}; largest count {largest}')
