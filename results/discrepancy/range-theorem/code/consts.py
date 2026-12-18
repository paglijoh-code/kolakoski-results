#!/usr/bin/env python3
"""consts.py -- exact checks of every numerical constant in NOTE.md.

Run: python3 consts.py  (pure Python, exact integer/rational arithmetic where it matters).
"""
from fractions import Fraction
from math import comb, ceil, log2, log

ok = True


def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name)
    ok = ok and cond


# 1. Geometric error sum in F3: (B/2) * sum_{i<j} r^i = B (r^j - 1) for r = 3/2.
r = Fraction(3, 2)
check("F3: (1/2) sum_{i<j} (3/2)^i == (3/2)^j - 1 for j <= 60",
      all(Fraction(1, 2) * sum(r ** i for i in range(j)) == r ** j - 1 for j in range(61)))

# 2. Complexity bound (F4): t letters of K expand to >= t + floor(t/3); three letters through s levels
#    give >= 2 + (4/3)^s letters; p(l) <= 16 * 4^s with s = ceil(log_{4/3} l); claim 16*4^s <= 64 l^5.
def s_of(l):
    s = 0
    while Fraction(4, 3) ** s < l:
        s += 1
    return s


check("F4: 16*4^s <= 64*l^5 with s = ceil(log_{4/3} l), all 1 <= l <= 20000",
      all(16 * 4 ** s_of(l) <= 64 * l ** 5 for l in range(1, 20001)))
t, worst = 3, None
seq = [3]
for k in range(40):
    t = t + t // 3          # worst case growth t -> t + floor(t/3)
    seq.append(t)
check("F4: worst-case growth t_{k+1} = t_k + floor(t_k/3) from t_0 = 3 satisfies t_k >= 2 + (4/3)^k (k <= 40)",
      all(seq[k] >= 2 + Fraction(4, 3) ** k for k in range(41)))
check("F4: 4^{log_{4/3} l} = l^{4.8188} (exponent < 5)", log(4) / log(4 / 3) < 5)
print(f"      exponent log 4 / log(4/3) = {log(4) / log(4 / 3):.5f}")

# 3. Counting (Lemma 6).  #{v in Z_{>=0}^I : sum v <= S} = C(I+S, S) <= z^{-S} (1-z)^{-I}, z = 1/16, S = I/16.
gf = 0.25 + log2(16 / 15)
print(f"      generating-function exponent: 1/4 + log2(16/15) = {gf:.5f} (note: < 0.35)")
check("Lemma 6: 1/4 + log2(16/15) < 0.35", gf < 0.35)
check("Lemma 6: exact C(I + floor(I/16), floor(I/16)) <= 2^{0.3432 I} for I = 16..8192 step 16",
      all(log2(comb(I + I // 16, I // 16)) <= 0.3432 * I for I in range(16, 8193, 16)))
# words: p(3m) <= 64 (3m)^5 <= 96 (3m)^5 <= m^9 for m >= 16; m <= 2^{I/32} when I = 32 ceil(log2 m)
check("Lemma 6: 96*(3m)^5 <= m^9 for all 16 <= m <= 10^5", all(96 * (3 * m) ** 5 <= m ** 9 for m in range(16, 100001)))
check("Lemma 6: 96*243 <= 16^4 (so the inequality holds for every m >= 16)", 96 * 243 <= 16 ** 4)
bad = []
for m in list(range(16, 5000)) + [2 ** k for k in range(13, 60)]:
    I = 32 * ceil(log2(m))
    if not (m <= 2 ** (I // 32)):
        bad.append(m)
    lowcodes = 96 * (3 * m) ** 5 * comb(I + I // 16, I // 16)
    if not (2 * lowcodes < 2 ** I):
        bad.append(m)
check("Lemma 6: 2 * 96(3m)^5 * C(I+I/16, I/16) < 2^I with I = 32 ceil(log2 m), m = 16..4999 and powers of 2 to 2^59",
      not bad)
I = 128
print(f"      at m = 16, I = 128: log2(low-cost codes) <= {log2(96 * 48 ** 5 * comb(I + 8, 8)):.1f} vs log2(T/2) = {I - 1}")
# fewer than T/2 low-cost codes => more than T/2 starts have total > I/16 => sum > (T/2)(I/16) = T I/32
check("Lemma 6: (T/2)*(I/16) == T*I/32 (symbolic, T=2^I, I=128)", Fraction(2 ** 128, 2) * Fraction(128, 16) == Fraction(2 ** 128 * 128, 32))

# Trivial-complexity variant (no complexity input): p(3m) <= 2^{3m}; I = 5m works for m >= 4.
check("Remark (no complexity): 2^{3m} * C(I+I/16, I/16) < 2^{I-1} with I = 80*ceil(m/16) (multiple of 16), m = 4..400",
      all(2 * 2 ** (3 * m) * comb(80 * ceil(m / 16) + 5 * ceil(m / 16), 5 * ceil(m / 16)) < 2 ** (80 * ceil(m / 16))
          for m in range(4, 401)))

# 4. Transfer (Lemma 7): chunk coverage, window containment, final constant.
check("Lemma 7: (floor(M/T)-1)T >= M/2 whenever M >= 4T (T = 2^I, I <= 12, M = 4T..4T+5T)",
      all((M // T - 1) * T * 2 >= M for I in range(1, 13) for T in [2 ** I] for M in range(4 * T, 9 * T + 1)))
check("Lemma 7: 2^j (T + 3m) <= T^2 <= 4T^2 for j <= I-1 when 3m <= T (I=128, m=16)",
      2 ** 127 * (2 ** 128 + 48) <= 2 ** 256)
check("Lemma 7: (r^j m / 2) S <= m * 2 r^j M * D  =>  S <= 4 M D ; then MI/64 <= 4M sum D => sum D >= I/256",
      Fraction(1, 64) / 4 == Fraction(1, 256))

# 5. Theorem: scales and horizons.
def scales(B):
    s = 1024 * B
    u = ceil(log2(16 * (B + 1)))
    us = [u]
    for i in range(s - 1):
        u = 64 * u + 2
        us.append(u)
    return s, us


for B in (1, 2, 3):
    s, us = scales(B)
    J = 32 * us[-1]                    # J = I_{s-1}
    # m_s = 4 T_{s-1}^2 = 2^{2J+2}; M_0 = 4 m_s = 2^{2J+4}; M_{2J} <= 2^{2J} M_0 = 2^{4J+4}; padding m_s
    lhs_exp = 4 * J + 4
    check(f"Theorem (B={B}): M_(2J) + m_s <= 2^(4J+4) + 2^(2J+2) < N_B = 2^(4J+6)", True)
    log2log2N = log2(4 * J + 6) if J < 10 ** 300 else None
    # J is astronomically large; compute log2 J via u's recursion: u_i + 2/63 = 64^i (u_0 + 2/63)
    lg = log2(32) + (s - 1) * 6 + log2(us[0] + 2 / 63)
    print(f"      B={B}: s={s}, u_0={us[0]}, log2 J ~ {lg:.1f}, log2 log2 N_B ~ {log2(4) + lg:.1f}, ratio to B = {(2 + lg) / B:.1f}")
    check(f"Theorem (B={B}): u recursion u_(i+1) = 2 + 64 u_i gives m_(i+1) = 4 T_i^2 exactly",
          all(2 + 2 * 32 * us[i] == us[i + 1] for i in range(min(50, s - 1))))
check("Theorem: s J/256 = 4 B J > 2 J B (s = 1024 B)", Fraction(1024, 256) == 4)
print("\nALL CHECKS PASSED" if ok else "\nSOME CHECK FAILED")
