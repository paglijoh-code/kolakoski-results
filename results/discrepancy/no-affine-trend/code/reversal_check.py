# Section 10A: exact tests of the identities in Lemma 10.5 on windows of K, the estimate for E rho_1 in Lemma 10.4,
# and the two counting steps of Section 10A.6. Nothing here enters a proof.
import random
from fractions import Fraction as Fr
random.seed(10)
T = 400000
k = [0, 1, 2, 2]; i = 3; c = 1
while len(k) <= T: k += [c]*k[i]; c = 3-c; i += 1
k = k[:T+1]
P = [0]*(T+1)
for i in range(1, T+1): P[i] = P[i-1]+k[i]

def pi(W, a, b):               # W on [a,b]; run lengths of the complete runs, the run at site 1 having index 1; 0 iff its letter is 1
    runs = []; s = a
    for t in range(a+1, b+2):
        if t > b or W[t] != W[t-1]: runs.append((s, t-1)); s = t
    q0 = next(q for q, (x, y) in enumerate(runs) if x <= 1 <= y)
    return {q-q0+1: y-x+1 for q, (x, y) in enumerate(runs) if 0 < q < len(runs)-1}, int(W[1] == 2)

S = lambda w: ({r-1: v for r, v in w[0].items()}, 1-w[1])      # shift with parity
Si = lambda w: ({r+1: v for r, v in w[0].items()}, 1-w[1])
B = lambda w: ({1-r: v for r, v in w[0].items()}, 1-w[1])
same = lambda u, v: u[1] == v[1] and len(set(u[0]) & set(v[0])) > 30 and all(u[0][r] == v[0][r] for r in set(u[0]) & set(v[0]))
N = 60; n_ok = [0]*4; trials = 3000
for _ in range(trials):
    n = random.randrange(N, T-N-2)
    W = {r: k[n+r] for r in range(-N+2, N+1)}                  # symmetric about site 1
    R = {r: W[2-r] for r in W}
    (d, e), (dr, er) = pi(W, -N+2, N), pi(R, -N+2, N)
    n_ok[0] += e == er and set(dr) == {2-r for r in d} and all(dr[r] == d[2-r] for r in dr)
    w = (W, n % 2); par = random.randrange(2)
    n_ok[1] += same(B(S(w)), Si(B(w))) and same(B(Si(w)), S(B(w)))
    al, de = Fr(random.randrange(1, 20), 100), Fr(random.randrange(1, 20), 100)
    g = lambda w, a: (w[1] == par and w[0][0] == w[0][1] == 2) - a*w[0][1]
    inc = g(B(w), de) - de*(W[1]-W[0])                         # increment of G*
    n_ok[2] += inc == (w[1] != par and W[0] == W[1] == 2) - de*W[1]
    n_ok[3] += g(w, al)+inc == (W[0] == W[1] == 2) - (al+de)*W[1]
print("pi(RW) = (RW', eps'); B with the shift; increment of G*; increment of the sum:", n_ok, "of", trials)

a = b = 0.0; out = []
for i in range(1, T+1):
    a += P[i]/i**2; b += k[i]/i
    if i in (10**3, 10**4, 10**5, T): out.append("%.3f" % (a-b))
print("sum of P(i)/i^2 minus sum of k_i/i up to 10^3, 10^4, 10^5, 4*10^5:", *out)

w1, w2 = [1, 1, 2, 2], [2, 2, 1, 1]
def count(x, w):               # prefix counts of occurrences that end by site n
    c = [0]*(len(x)+1)
    for n in range(1, len(x)+1): c[n] = c[n-1]+(n >= 4 and x[n-4:n] == w)
    return c
n = 3000; kp = k[3:3+2*n+1]; rev = kp[::-1]                     # the first 2n+1 letters of k3k4..., and their reversal
C2, Cr = count(k[1:2*n+10], w2), count(rev, w1); worst = 0; inj = True; m = 2*n+1
for t in (1, 2, 3, 5, 10, 100, 1000, n):
    js = [m-i-t for i in range(1, n+1)]
    inj &= len(set(js)) == n and min(js) >= 1 and max(js)+t <= m
    worst = max(worst, max(abs(C2[i+t]-C2[i]-Cr[m-i-t+t]+Cr[m-i-t]) for i in range(1, n+1)))
print("reflection: starts different and in range:", inj, " largest difference of the two increments:", worst)
box = True
for L in range(2, 40):
    h = L//2
    for l in range(1, h+1):
        for t in range(1, l+1): box &= max(t+u for u in range(1, h+1)) <= L and L <= 3*h
print("lengths t+u stay within L, and L <= 3 floor(L/2):", box)
