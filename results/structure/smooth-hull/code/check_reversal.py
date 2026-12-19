"""Length-4 reversal space of stationary binary laws under CR-invariance (remark after Lemma 1.5).

Unknowns: lam[w], w in {1,2}^4.  Constraints: shift-stationarity at length 4 (left and right
marginals to length 3 agree) and CR-invariance lam[w] = lam[CRw].  Then on the solution space:
  - lam[v] = lam[Rv] and lam[v] = lam[Cv] for every word v of length <= 3 (marginals);
  - the antisymmetric part d(w) = lam[w] - lam[Rw] spans a space of dimension 1, with
    d(1121) = d(1212) = d(2122) = -d(1122) = J := lam[1212] - lam[2121].
Exact rational linear algebra; standard library only.
"""
from fractions import Fraction
from itertools import product

W4 = [''.join(p) for p in product('12', repeat=4)]
idx = {w: i for i, w in enumerate(W4)}
C = lambda w: ''.join('2' if c == '1' else '1' for c in w)
R = lambda w: w[::-1]

def vec(d):
    v = [Fraction(0)] * 16
    for w, c in d.items(): v[idx[w]] += c
    return v

rows = []
for v in (''.join(p) for p in product('12', repeat=3)):     # stationarity
    rows.append([x - y for x, y in zip(vec({v + a: 1 for a in '12'}), vec({a + v: 1 for a in '12'}))])
for w in W4:                                                  # CR-invariance
    rows.append([x - y for x, y in zip(vec({w: 1}), vec({C(R(w)): 1}))])

def nullspace(A, n):
    A = [r[:] for r in A]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c]; A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * n; v[f] = Fraction(1)
        for i, c in enumerate(piv): v[c] = -A[i][f]
        basis.append(v)
    return basis

B = nullspace(rows, 16)
print("solution space of stationarity + CR at length 4: dimension", len(B))

def marg(lam, v):          # left marginal: sum over the extensions of v to length 4 on the right
    k = 4 - len(v)
    return sum(lam[idx[v + ''.join(t)]] for t in product('12', repeat=k))

ok_short = all(marg(b, v) == marg(b, R(v)) and marg(b, v) == marg(b, C(v))
               for b in B for L in (1, 2, 3) for v in (''.join(p) for p in product('12', repeat=L)))
print("words of length <= 3: R-symmetric and C-symmetric on the whole space:", ok_short)

D = [[b[idx[w]] - b[idx[R(w)]] for w in W4] for b in B]
def rank(M):
    return len(M[0]) - len(nullspace(M, len(M[0]))) if M else 0
# rank of the linear map b -> d(b): row rank of the matrix whose rows are d(basis vectors)
print("dimension of the antisymmetric part d at length 4:", rank(D))
rel = all(d[idx['1121']] == d[idx['1212']] == d[idx['2122']] == -d[idx['1122']]
          == b[idx['1212']] - b[idx['2121']] for b, d in zip(B, D))
print("d(1121) = d(1212) = d(2122) = -d(1122) = J on the whole space:", rel)
nz = sorted(w for w in W4 if any(d[idx[w]] != 0 for d in D))
print("words with d(w) != 0 somewhere:", ' '.join(nz))
