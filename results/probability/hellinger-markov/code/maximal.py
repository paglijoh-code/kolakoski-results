# Referee check of C3 section 1.3 (deterministic part of the simultaneous
# maximal bound (6)) with the sums written out directly, not via the note's
# intermediate bounds.  For a decreasing sequence D with d_r = D_r - D_{r+1}:
#   S1(J) = 4 * sum_{0<=i<min(2J,k)} sqrt( sum_{s>=max(J,n)} d_{s+i} )
#   S2(J) = 4 * sum_{i=J}^{k-1}      sqrt( sum_{n<=s<J} d_{s+i} )     (J>n)
#   S0    = sum_{s>=n} ( sum_{r>=s} sqrt(d_r) )^2                     ((5))
# Claim: sum_J S1^2 + sum_J S2^2 + S0 <= C * E_n uniformly in k and D,
#   E_n = sum_{r>=max(1,n//2)} r D_r.
# Includes the threshold shape D_r = 1/(r^2 log^2 r), where sum sqrt(D)=inf.
import math, random
def run(D, n, k):
    R = len(D) - 1                      # D[1..R], D beyond R is 0
    Dx = lambda r: D[r] if r <= R else 0.0
    E = sum(r * D[r] for r in range(max(1, n // 2), R + 1))
    tot1 = tot2 = 0.0
    J = 1
    while J <= k:
        a = max(J, n)
        s1 = 4 * sum(math.sqrt(Dx(a + i)) for i in range(min(2 * J, k)))
        tot1 += s1 * s1
        if J > n:
            s2 = 4 * sum(math.sqrt(max(0.0, Dx(n + i) - Dx(J + i)))
                         for i in range(J, k))
            tot2 += s2 * s2
        J *= 2
    tail = 0.0; s0 = 0.0
    for r in range(R, n - 1, -1):
        tail += math.sqrt(max(0.0, Dx(r) - Dx(r + 1)))
        s0 += tail * tail
    return tot1 / E, tot2 / E, 4 * s0 / E
random.seed(1)
worst = [0, 0, 0]
R = 1 << 14
shapes = {
 "r^-2 log^-2": [0] + [1 / ((r + 1) ** 2 * math.log(r + 2) ** 2) for r in range(1, R + 1)],
 "r^-3":        [0] + [1 / r ** 3 for r in range(1, R + 1)],
 "r^-2.01":     [0] + [1 / r ** 2.01 for r in range(1, R + 1)],
 "geometric":   [0] + [0.9 ** r for r in range(1, R + 1)],
}
# random step functions (plateaus then drops): adversarial for the band sums
for t in range(6):
    D = [0.0] * (R + 1); v = 1.0; r = 1
    while r <= R:
        L = random.choice([1, 2, 7, 50, 400, 3000])
        for q in range(r, min(R, r + L - 1) + 1):
            D[q] = v / (r + L) ** 2 / math.log(r + L + 2) ** 2
        r += L
    for q in range(R - 1, 0, -1):
        D[q] = max(D[q], D[q + 1])
    shapes["steps%d" % t] = D
for name, D in shapes.items():
    best = [0, 0, 0]
    for n in (2, 5, 33, 300):
        for k in (1, 3, 64, 1000, R // 2):
            x = run(D, n, k)
            best = [max(a, b) for a, b in zip(best, x)]
    worst = [max(a, b) for a, b in zip(worst, best)]
    print("%-12s ratios  S1 %.2f  S2 %.2f  (5) %.2f" % ((name,) + tuple(best)))
print("worst ratios to E_n: %.2f %.2f %.2f (bounded => (5),(6) constants uniform in k)" % tuple(worst))
