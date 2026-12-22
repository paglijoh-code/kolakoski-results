"""Checker (standard library, Python integers only; shares no code with gen.py).
usage: check.py CERTFILE CYLINDER...     Each file line: "cylinder prefix N".
For every cylinder: (a) its prefixes cover it (binary tree walk) with no unused line;
(b) for every line, 3^N * l_N(2,prefix) > 3^N, from the literal rows W_0..W_N."""
import sys
from collections import Counter

def excess(p, N):
    # literal rows: entries of W_j are the run lengths of W_{j+1}, colours alternate from p[j]
    assert len(p) >= N
    rows = [[2]]
    for j in range(N):
        colour, new = int(p[j]), []
        for run in rows[-1]:
            new += [colour] * run
            colour = 3 - colour
        rows.append(new)
    # val = 3^h * (best packing of height h below each entry), h = N - depth
    val = [1 if x == 2 else 0 for x in rows[N]]
    for d in range(N - 1, -1, -1):
        unit, i, up = 3 ** (N - d), 0, []
        for x in rows[d]:
            s = 2 * sum(val[i:i + x]); i += x
            up.append(max(s, unit) if x == 2 else s)
        assert i == len(val)
        val = up
    return val[0] - 3 ** N

def main():
    cert = {}
    for line in open(sys.argv[1]):
        c, p, N = line.split()
        assert set(p) <= {'1', '2'} and p.startswith(c) and p not in cert.setdefault(c, {}), line
        cert[c][p] = int(N)
    ok = set(cert) == set(sys.argv[2:])
    if not ok: print('cylinder list mismatch')
    for c in sys.argv[2:]:
        leaves = cert.get(c, {}); top = max(map(len, leaves), default=0)
        used, holes, stack = set(), [], [c]
        while stack:
            p = stack.pop()
            if p in leaves: used.add(p)
            elif len(p) >= top: holes.append(p)
            else: stack += [p + '1', p + '2']
        bad, worst = [], None
        for p, N in leaves.items():
            e = excess(p, N)
            if e <= 0: bad.append((p, N, e))
            elif worst is None or e * 3 ** worst[2] < worst[0] * 3 ** N: worst = (e, p, N)
        good = not holes and not bad and used == set(leaves) and bool(leaves)
        ok &= good
        print('PASS' if good else 'FAIL', c, 'leaves', len(leaves), 'maxN', max(leaves.values(), default=0),
              'least l_N-1 = %d/3^%d at %s' % (worst[0], worst[2], worst[1]) if worst else '',
              'holes %s bad %s' % (holes[:3], bad[:3]) if not good else '')
    print('ALL PASS' if ok else 'FAILED'); sys.exit(not ok)
main()
