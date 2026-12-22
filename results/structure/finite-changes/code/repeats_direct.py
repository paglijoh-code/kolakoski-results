"""Second computation of the types of repeats.py, without decoding: list all smooth words of
length L, find all maximal repeats of gap <= 24 with m+p+2 <= L in them, compare.
Usage: python3 -I repeats_direct.py [L]     (default L = 84)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from repeats import smooth, repeats
L = int(sys.argv[1]) if len(sys.argv) > 1 else 84
W = ['']
for n in range(L):
    S = set(W)                                     # every factor of a smooth word is smooth
    W = [w+a for w in W for a in '12' if (n == 0 or (w+a)[1:] in S) and smooth(w+a)]
found = set()
for w in W:
    for p in range(1, L-2):                        # first occurrence starts at index 1
        if w[0] == w[p]: continue
        m = 0
        while 1+p+m < L and w[1+m] == w[1+p+m]: m += 1
        if m and 1+p+m < L and p-m <= 24: found.add((m, p))
pred = {(m, p) for m, p in repeats(24)[1] if m+p+2 <= L}
print('length', L, 'smooth words', len(W), 'types found', len(found), 'predicted', len(pred), 'equal', found == pred)
