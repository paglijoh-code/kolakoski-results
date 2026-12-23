"""Finite check of the word identities in the proof of Proposition D1, and of the remark on cut 1.  A few seconds."""
from itertools import product
def E(q, w):                                     # expansion, first colour q
    o = ''
    for i, c in enumerate(w): o += str(q if i % 2 == 0 else 3 - q) * int(c)
    return o
F = lambda L: E(2, L)[1:]
N = 40000; K = [1, 2, 2]
r = 2
while len(K) < N: K += [1 + r % 2] * K[r]; r += 1
K = ''.join(map(str, K[:N])); P = [0]
for c in K: P.append(P[-1] + int(c))
bad = sum(F(K[:n][::-1]) != K[:P[n] - 1][::-1] for n in range(4, 3000, 2))
print('reversed prefix at even n goes to the one at P(n)-1 by F:', bad, 'failures')
bad = 0; worst = {}
for w in map(''.join, product('12', repeat=9)):
    if '111' in w or '222' in w: continue
    L, k = w, 0
    while not L.startswith(('212', '12211', '11221')): L = F(L); k += 1
    bad += (L[:3] == '212') != (w[0] == '2'); worst[w[:2]] = max(k, worst.get(w[:2], 0))
print('steps to a complete centre:', worst, '; centre 212 iff first letter 2:', bad, 'failures')
U, c, x = '', 2, {'212': '212', '12211': '11221', '11221': '12211'}; bad = 0
for j in range(12):
    bad += U != K[2:c]
    for Z in x: bad += F(Z + U) != x[Z] + '2' + E(1, U)
    U = '2' + E(1, U); c = P[c]
print('F(Z U) = Z\' 2 E_1(U) and U_j = K_3..K_{P^j(2)}:', bad, 'failures')

# Remark on cut 1: a column 1^r 0 at n >= 2.  Then K_2.. follows P^r(n), and one level later the letters 1 and 2 are exchanged.
X = K.translate(str.maketrans('12', '21')); one = [1]
c = bad = 0
for n in range(3, 20000, 2):
    r, t, e = 0, n, 2                               # e: letters K_2..K_(e-1) follow the cut; one letter after P(n)
    while t % 2 and P[t] < N: r += 1; t = P[t]; e = 3 if r == 1 else P[e - 1] + 1
    if t % 2 or r < 1 or P[t] + P[e - 1] > N: continue
    c += 1
    bad += K[t:t + e - 2] != K[1:e - 1]             # after P^r(n)
    u = P[e - 1]
    bad += K[P[t] - 1:P[t] + u - 1] != X[0:u]       # after P^(r+1)(n), with the letter before
print('remark on cut 1:', c, 'cuts,', bad, 'failures')
