"""certificates.py BIN LIST : reruns every line of a certificate list and compares the three totals.
A line of a list:  word rows sign d ppm live longest max   (NOTE.md, section 6).  'max' is in units of 10^-6."""
import subprocess
import sys
from words import comp, depth, word_class


def count_vector(w):
    """k and the vector g of passage.cpp for the count #w - #Cw"""
    k = depth(w)
    g = [0]*(2 << k)
    for v, s in ((w, 1), (comp(w), -1)):
        a, c = word_class(v)
        i = sum((x-1) << j for j, x in enumerate(c))
        for x in ((0, 1) if a == '' else (int(a)-1,)):
            g[(x << k)+i] += s
    return k, g


def search(BIN, w, r, sign, d, ppm, cap=2048):
    k, g = count_vector(w)
    cmd = list(map(str, ['nice', BIN, 'search', d, r, ppm, sign, cap, k]+g))
    o = subprocess.run(cmd, capture_output=True, text=True).stdout.strip()
    return [f.split('=')[1] for f in o.split()[:3]] if o.endswith('CERTIFIED') else None


if __name__ == '__main__':
    BIN = sys.argv[1]
    n = ok = 0
    for line in open(sys.argv[2]):
        if line.startswith('#'):
            continue
        w, r, sign, d, ppm, *want = line.split()
        got = search(BIN, w, int(r), int(sign), int(d), int(ppm))
        n += 1
        ok += got == want
        if got != want:
            print('DIFFERENT', line.strip(), got)
    print(f'{ok} of {n} certificates reproduced: live words, longest, maximum')
    sys.exit(ok != n)
