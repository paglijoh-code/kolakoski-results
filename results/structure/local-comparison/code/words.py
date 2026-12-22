# In the comments: column = ray of first letters; colour = first letter.
# Literal words against the formulas of NOTE.md, and the exact arithmetic of Theorem 8. Standard library only. A few seconds.
from fractions import Fraction as F
import itertools

def expand(w, i, a, b):                        # runs of lengths w[0], w[1], ... in alternating letters, first letter i
    out = []
    for c in w: out += [i]*c; i = a+b-i
    return out
def word(c, y, a=1, b=2):
    w = [c]
    for i in y: w = expand(w, i, a, b)
    return w
def g(c, y, a=1, b=2):
    if not y: return ()
    u = y[1:]
    for _ in range(c): u = g(y[0], u, a, b)
    return (a+b-y[0],)+u
C = lambda y, s=3: tuple(s-i for i in y)
def L(y): return len(word(2, y))
def S(y): return len(word(1, y))

for n in range(0, 10):
    for y in itertools.product((1, 2), repeat=n):
        # column to the right of a letter c: compare the expansion of the block c,2 with the two parts
        for c in (1, 2):
            w = [c, 2]
            for i in y: w = expand(w, i, 1, 2)
            assert w == word(c, y)+word(2, g(c, y))
            # reading c from its right end: the colours are C g_c(y)
            assert word(c, C(g(c, y))) == word(c, y)[::-1]
        assert L(C(g(2, y))) == L(y) and S(C(g(1, y))) == S(y)
        if n:
            u = y[1:]
            assert S(y) == (S(u) if y[0] == 1 else L(u))
            assert L(y) == (S(u)+S(g(1, u)) if y[0] == 1 else L(u)+L(g(2, u)))
print('crossing maps, reflections and recursions agree with literal words: n <= 9')

for n in range(0, 9):
    for y in itertools.product((1, 3), repeat=n):
        assert g(1, y, 1, 3) == g(3, y, 1, 3) == C(y, 4)
        w = [3, 1, 3, 3, 1, 1, 1, 3]; parts = []; z = y
        for c in w: parts += word(c, z, 1, 3); z = C(z, 4)
        v = w
        for i in y: v = expand(v, i, 1, 3)
        assert v == parts
print('over {1,3} both crossing maps are the complement: n <= 8')

# (iterated) discrepancies and lengths: L_{i+1} = (3 L_i + D_i)/2
for y in itertools.product((1, 2), repeat=10):
    w = word(2, y[:-1]); D = w.count(2)-w.count(1)
    assert 2*L(y) == 3*len(w)+D
print('2 L_(i+1) = 3 L_i + D_i: n <= 10')

# Theorem 8: b = 50 ppm, |d_i| <= 5b for large i, windows of 15 rows
b = F(1, 20000)
A = sum(F(2, 3)**j for j in range(15))
eta = (1-F(5, 3)*b)**(-14)-1                   # relative error of L_{T-j}/L_T against (2/3)^j
assert eta < F(12, 10000)
assert 1+F(12, 10000)+5*F(12, 10000) == F(10072, 10000)
rate = F(10072, 10000)*b/3+(F(5, 3)*b)**2
print('error per row below 1.7e-5:', rate < F(17, 10**6), ' value %.5e' % float(rate))
assert F(3588876400, 10**6) < 3600 and F(3391681950, 10**6) < 3600
