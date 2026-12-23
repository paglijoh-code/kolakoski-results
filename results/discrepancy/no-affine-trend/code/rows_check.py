"""Section 12: constants (exact or with a stated margin), and tests of Steps 1 and 2 on random stacks. Standard library only.
No step of the proof rests on the random tests."""
import random
from fractions import Fraction as F
from math import log2, floor

random.seed(12)
clog = lambda n: (n - 1).bit_length()                     # ceil(log2 n)

# --- constants
ok = True
for B in range(1, 3001):
    u1 = clog(max(8 * B, 16))
    ok &= 2 + log2(u1) <= 8 * B and max(8 * B, 16) >= 8 * B
print("H0 <= 2^(3080 B) for B <= 3000:", ok)
u = clog(16)
for q in range(1, 512):                                    # B = 1: u_(q+1) = 2 I_q = 64 u_q
    u = 2 * 32 * u
print("B = 1: 8 I_Q = 2^(3072 B + 2) u_1:", 8 * 32 * u == 2 ** 3074 * 4)
print("words: 64 (3m)^5 <= m^9 at m = 16:", 64 * (3 * 16) ** 5 <= 16 ** 9)
print("vectors: (16/15)^8 < 2:", F(16, 15) ** 8 < 2, "; exponent 9/32 + 3/8 + 1/4 =", F(9, 32) + F(3, 8) + F(1, 4))
g = 1.5 ** -0.5
print("lengths: sum of the bad rows below 0.364 m:", (1 / 15) / (1 - g) < 0.364, "; with m/8 below m/2:", 0.125 + 0.364 < 0.5)
c = 2 / log2(1.5)
print("1 + 2 log_r(5 R/16) < 3.42 log2(1 + R) for R <= 10^6:",
      all(1 + c * log2(5 * R / 16) < 3.42 * log2(1 + R) for R in range(1, 10 ** 6 + 1)), "; slope", c < 3.42)
print("allowed k: 1 - (4 + 3.42)/20 =", 1 - (4 + F(342, 100)) / 20, ">= 0.629; (0.629 - 1/8) 8 >= 4:", (F(629, 1000) - F(1, 8)) * 8 >= 4)

# --- the comparison with the mean-square note: H consecutive rows of range <= B give H < 2^(3612 B^2)
worst = 0
for B in range(1, 2001):
    s = floor(F(51303, 100) * B * B) + 1
    assert F(999, 1000) * s * 1000 / (2048 * 1001) > F(B * B, 4)
    u0 = 1
    while 4 ** u0 < 700 * s:
        u0 += 1
    lg = log2(1001 * 64) + 7 * (s - 1) + log2(u0)          # log2 of 1001 J
    worst = max(worst, lg / (B * B))
print("mean square: log2(1001 J) <= 3612 B^2 for B <= 2000:", worst <= 3612, "; largest quotient %.1f" % worst)


# --- Steps 1 and 2 on random stacks (rows of an expansion tower over a random word)
def expand(w, col):
    out = []
    for a in w:
        out += [col] * a
        col = 3 - col
    return out


I, m = 10, 3
T = 1 << I
for trial in range(4):
    row = [random.choice((1, 2)) for _ in range(T + 3 * m)]
    sig = list(range(T + 3 * m + 1))                       # sigma_j of the cuts of row k
    codes = [[tuple(row[x:x + 3 * m])] for x in range(T)]
    bound, good = 0.0, True
    for j in range(I):
        P = [0]
        for a in row:
            P.append(P[-1] + a)
        h = [2 * P[v] - 3 * v for v in range(len(P))]
        top = max(h)
        for x in range(T):
            codes[x].append(top - max(h[sig[x]:sig[x + 3 * m] + 1]))
        rho = max(max(h[sig[x]:sig[x + m] + 1]) - min(h[sig[x]:sig[x + m] + 1]) for x in range(T))
        bound += 0.5 * 1.5 ** (-j - 1) * rho
        sig = [P[v] for v in sig]
        good &= all(abs(sig[x + m] - sig[x] - 1.5 ** (j + 1) * m) <= 1.5 ** (j + 1) * bound + 1e-6 for x in range(T))
        row = expand(row, random.choice((1, 2)))
    print(f"random stack {trial}: different codes {len(set(map(tuple, codes)))} of {T}; bound for the lengths holds: {good}")
