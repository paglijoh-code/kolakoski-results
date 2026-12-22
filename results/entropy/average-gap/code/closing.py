"""Closing arithmetic of the note in exact fractions. Square roots and logarithms are replaced by rational bounds on the safe side.

up(x) and down(x) are rational upper and lower bounds of sqrt(x). Printed decimals are rounded values of these bounds.
"""
from fractions import Fraction as Q
from math import isqrt

SCALE = 10**30


def down(x):
    return Q(isqrt(x.numerator * SCALE**2 // x.denominator), SCALE)


def up(x):
    return down(x) + Q(1, SCALE)


def log_bounds(x, terms=40):
    """log x = 2 (t + t^3/3 + ...), t = (x-1)/(x+1), for 1 < x <= 2"""
    t = (x - 1) / (x + 1)
    s = sum(t**(2 * k + 1) / (2 * k + 1) for k in range(terms))
    return 2 * s, 2 * s + 2 * t**(2 * terms + 1) / (1 - t * t)


two, three_halves = log_bounds(Q(2)), log_bounds(Q(3, 2))
D_lo, D_hi = two[0] / three_halves[1], two[1] / three_halves[0]
assert D_hi - D_lo < Q(1, 10**20)
print("D = log 2/log(3/2) = %.9f" % D_lo)


def Lambda_bound(s, eta):
    """upper bound of log(((1+eta)^-s + (1-eta)^-s)/2) for 0 < s < 6, eta <= 1e-4:
    log(1+x) <= x, first two terms of the series in eta^2, and 2 times the second one covers the rest"""
    return s * (s + 1) / 2 * eta**2 + 2 * s * (s + 1) * (s + 2) * (s + 3) / 24 * eta**4


# Lemma 4 and Lemma 5
LAM, M, BB = Q(212, 100), Q(232, 100), Q(256, 1000)
assert (1 - Q(134, 1000))**2 < Q(3, 4)
a = LAM * M / 4
C0 = 18 * (up(a) + up(BB * Q(134, 1000)))**2
C1 = 18 * (up(a) + up(BB))**2
print("1 - sqrt(3)/2 < 0.134;  C0 = %.4f <= 30.15;  with kappa <= 1 only: %.4f <= 46.95" % (C0, C1))
assert C0 <= Q(3015, 100) and C1 <= Q(4695, 100)
C0, C1, MU, K = Q(3015, 100), Q(4695, 100), Q(10295, 10**11), 13


def Psi(x, theta, V):
    return (up(x) + up(x + MU + K * x / theta + theta * V / 2))**2


# part 1
c = Q(879, 10**10)
rate = Psi(2 * c, Q(44, 10), Q(2071, 10**10))
print("part 1: 14000*30.15*Psi(2*8.79e-8) = %.6f < 1" % (14000 * C0 * rate))
assert 14000 * C0 * rate < 1

# part 2, at the two balance levels
for beta, eta, theta, V in ((Q(8, 10**5), Q(8, 10**5), Q(44, 10), Q(2071, 10**10)), (Q(5, 10**5), Q(5, 10**5), Q(273, 100), Q(2068, 10**10))):
    r = Q(3, 2) - 2 * beta
    limit = beta / 3 * sum(r**-i for i in range(15))
    assert limit < eta
    s = Q(3862, 1000)
    cstar = (1 + D_hi) * Lambda_bound(s, eta) / (s - D_hi)
    P = Psi(2 * cstar, theta, V)
    print("balance %d ppm: limsup eta_n <= %.5e < %.0e;  c* <= %.5e;  Psi(2c*) <= %.4e" % (beta * 10**6, limit, eta, cstar, P))
    print("   sufficient average: 30.15*Psi = %.4e = 1/%d;  with kappa <= 1 only: %.4e = 1/%d" % (C0 * P, 1 / (C0 * P), C1 * P, 1 / (C1 * P)))
    assert C0 * P < Q(1, 14000)
    if beta == Q(8, 10**5):
        assert cstar < Q(75637, 10**12) < c and C0 * P < Q(6467, 10**8)
    else:
        assert cstar < Q(29547, 10**12) and C0 * P < Q(1, 27000) and C1 * P < Q(1, 17000)

# the constant of section 6.2: c*/eta^2 tends to (1+D)(sqrt D + sqrt(1+D))^2/2
print("c*/eta^2 -> %.5f" % ((1 + D_hi) * (up(D_hi) + up(1 + D_hi))**2 / 2))
