"""Checks for the note 'The mean square of the Kolakoski discrepancy is unbounded'.
Part A re-evaluates constants (with a safety margin where roots or logarithms occur).
Part B tests inequalities on a prefix of K, in integers. Python 3, standard library."""
from fractions import Fraction as F
from math import log2, log, comb

def show(name, ok):
    assert ok, name
    print("ok  " + name)

EPS = 1e-9
r = 1.5
geo = lambda t: 1 / (1 - r ** -t)
print("A. constants")
show("sum r^(-j/2) < 5.4495", geo(0.5) < 5.4495 - EPS)
show("irregular indices < K*/1000", F(54495, 10000) * F(1001, 1000) < F(5455, 1000))
show("256*5455/2048 < 700", F(256 * 5455, 2048) < 700)
show("step 0 coefficient < 5.24", 0.5 * 24 ** (1 / 3) / r * geo(0.5) < 5.24)
show("window drift < 0.433", geo(0.25) / 24 < 0.433)
show("words: 6+10u <= 0.18*64u for u >= 5", F(6 + 50) <= F(18, 100) * 320)
show("vectors: 1/4 + log2(17/15) < 0.431", 0.25 + log2(17 / 15) < 0.431 - EPS)
for u in (5, 6, 7):
    I = 64 * u
    n = sum(comb(I, m) * comb(I // 16, m) * 2 ** m for m in range(I // 16 + 1))
    show("exact count of code vectors, u=%d" % u, 64 * 4 ** (5 * u) * n * 8 <= 2 ** I)
show("mean over horizons: 2048*1.001/0.999 < 2053", F(2048 * 1001, 999) < 2053)
show("horizon count: 1/log2(5/3) > 1.3569", 1 / log2(5 / 3) > 1.3569 + EPS)
show("1.3569 - 3.714/1000 > 1.353", F(13569, 10000) - F(3714, 1000000) > F(1353, 1000))
show("quotient >= s/4203", F(2499, 10000) * F(999, 1000) * F(1353, 1000) / 2048 / F(69315, 100000) >= F(1, 4203))
show("0.9807/(7*4203) >= 1/30000", F(9807, 10000) / (7 * 4203) >= F(1, 30000))
show("0.9807/(7*2053) >= 1/14700", F(9807, 10000) / (7 * 2053) >= F(1, 14700))
show("0.0193x >= 16 + log2(x)/2 at x = 3000", 0.0193 * 3000 >= 16 + log2(3000) / 2)
show("4/17 > 3450/14700", F(4, 17) > F(3450, 14700))
show("16*17^(1/500) < 17", 16 * 17 ** (1 / 500) < 17 - EPS)
H = H2 = F(0)
for Y in range(1, 18):
    H += F(1, Y); H2 += F(1, Y * Y)
show("small N: H_17 > 3.4 and 1/4*(1-1.65/3.4) > 0.1", H > F(34, 10) and F(1, 4) * (1 - F(165, 340)) > F(1, 10))

print("B. a prefix of K")
N = 2 * 10 ** 6
K = [1, 2, 2]; i = 2
while len(K) < N:
    K.extend([1 + i % 2] * K[i]); i += 1
h = 0; s1 = 0; s2 = 0; sig = 0; last = -1
ok_step = ok_len = ok_end = ok_mono = ok_low = True
avg = 0.0; HN = 0.0; marks = {}
for n in range(N):                 # h = h(n), sig = sigma(n)
    ok_step &= 2 * sig == 3 * n + h
    ok_len &= 4 * n - 2 <= 3 * sig <= 5 * n + 2
    s1 += h; s2 += h * h; Y = n + 1
    q = Y * s2 - s1 * s1           # q = Y^2 * V_Y
    ok_low &= 4 * q >= Y * (Y - 1)
    if last >= 0:                  # Y*V_Y is nondecreasing: q/Y >= last/(Y-1)
        ok_mono &= q * (Y - 1) >= last * Y or Y == 1
    last = q
    avg += q / Y ** 3; HN += 1 / Y
    if Y in (10 ** 3, 10 ** 5, 10 ** 6): marks[Y] = avg / HN
    h += 2 * K[n] - 3; sig += K[n]
    a = abs(h)
    ok_end &= (a ** 3 - a) * Y <= 12 * q
show("(F2) 2*sigma(n) = 3n + h(n)", ok_step)
show("(F3) (4n-2)/3 <= sigma(n) <= (5n+2)/3", ok_len)
show("(F5) Y*V_Y nondecreasing", ok_mono)
show("(F6) V_Y >= (Y-1)/(4Y)", ok_low)
show("(F7) H^3 - H <= 12*Y*V_Y", ok_end)
for Y in sorted(marks):
    print("weighted average of V_Y up to N = %d: %.2f" % (Y, marks[Y]))
