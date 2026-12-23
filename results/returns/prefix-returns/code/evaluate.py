"""Evaluation of the two scans of Section 4.3.
    evaluate.py scan34 DIR X    logs of scan34 in DIR (piece*.log, piece*.ck); X = end of a piece in pieces.txt
    evaluate.py scan35 FILE X   log of scan35, which must have reached X
J(m) = number of leading zeros of the column C(m).  Both forms print a digest of the list (m, min(J(m), 34), P(m), K_m) over all cuts
m <= X with J(m) >= 23; equal digests mean equal lists."""
import hashlib, os, sys
mode, src, X = sys.argv[1], sys.argv[2], int(sys.argv[3])
here = os.path.dirname(os.path.abspath(__file__))
fmt = lambda n: f'{n:,}'
Z, V = {}, {}                                       # Z: zero column; V[k]: cuts that agree with S^k v, v = C(2)
if mode == 'scan34':
    state = total = cut = n = 0
    for i, line in enumerate(open(here + '/pieces.txt')):
        a, x, b, y = line.split()
        a, x, b = int(a), int(x, 16), int(b)
        if a >= X: break
        M, end, s, done = open(f'{src}/piece{i}.ck').read().split()
        assert done == '1' and int(M) == b and a == cut and x == state, f'piece {i} does not join the piece before'
        state = int(end, 16)
        for l in open(f'{src}/piece{i}.log'):
            t, m, k, r, c = map(int, l.split())
            (Z if t < 0 else V.setdefault(t, {}))[m] = (k, total + r, c)
        total += int(s); cut = b; n += 1
    assert cut == X, 'X is not the end of a piece'
    print(f'{n} pieces join, from cut 0 to X = {fmt(X)};  P(X) = {fmt(total)}')
    LV = 34
else:
    for l in open(src):
        p = l.split()
        if len(p) == 4 and p[0].isdigit() and int(p[0]) <= X: Z[int(p[0])] = (int(p[1]), int(p[2]), int(p[3][0]))
    LV = 35

def J(m):                                           # (J, True), or (lower bound, False) if the images leave the range
    k, p, _ = Z[m]
    if k < LV: return k, True
    if p > X: return LV, False
    j, e = J(p)                                     # J(m) = J(P(m)) + 1
    assert j >= LV - 1
    return j + 1, e
R = {m: J(m) for m in Z}
for m, (k, p, _) in Z.items():
    if k > 23 and p <= X: assert Z[p][0] >= min(k, LV) - 1
lst = lambda Y: [(m, min(z[0], 34), z[1], z[2]) for m, z in sorted(Z.items()) if m <= Y]
for Y in (2866959044, 99012092369, 901999951872):
    if Y <= X: print(f'cuts m <= {fmt(Y)} with J >= 23: {len(lst(Y))}, digest {hashlib.sha256(repr(lst(Y)).encode()).hexdigest()[:32]}')
op = [m for m in sorted(R) if not R[m][1]]
N0 = op[0] - 1 if op else X
print(f'J is known for every cut m <= {fmt(N0)}: no zero column there' + (f'; the next cut has J >= {R[op[0]][0]}' if op else ''))
print('cuts up to there with J >= 34:', '  '.join(f'{fmt(m)}: {R[m][0]}' for m in sorted(R) if m <= N0 and R[m][0] >= 34))
print('first cut with J >= 36:', next((fmt(m) for m in sorted(R) if R[m][0] >= 36), 'none found'))
if mode == 'scan34':
    def A(s, k=0):                                  # agreement of C(s) with S^k v
        if k > 14: return 34, False
        g, p, _ = V[k][s]
        if g < 34: return g, True
        if p > X: return 34, False
        j, e = A(p, k + 1)
        return j + 1, e
    B = {s: A(s) for s in V[0] if s >= 3}
    # The step over a letter is an automorphism of the binary tree, so it keeps the length of agreement.  If s-2 has J >= 23 and C(s)
    # agrees with v on >= 23 bits, the two letters between them are 1, 2 (11, 21, 22 give other first four bits), and 1, 2 lead from
    # the zero column to v.  So the agreement of C(s) with v is J(s-2).
    for s in B:
        if s - 2 in R:
            if B[s][1] and R[s-2][1]: assert B[s][0] == R[s-2][0]
            if not B[s][1]: B[s] = max(B[s], R[s-2], key=lambda q: (q[1], q[0]))
    op = [s for s in sorted(B) if not B[s][1]]
    N2 = op[0] if op else X + 1
    print(f'column of cut 2: no cut 3 <= s < {fmt(N2)} has it' + (f'; the next cut agrees on >= {B[op[0]][0]} bits' if op else ''))
    best, out = 0, []
    for s in sorted(B):
        if s < N2 and B[s][0] > best: best = B[s][0]; out.append(f'{fmt(s)}: {best}')
    print('  records of the agreement with C(2), from 23 bits on:', '  '.join(out))
