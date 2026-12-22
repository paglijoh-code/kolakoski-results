"""Digits of the fixed ray v_f = 112 u_f of Psi (NOTE.md, Section 2), computed two ways from literal rows.
(a) From the definition: v_f is the unique v in [1121] with Phi(v) = v, where Phi(112u) = rho(1 g u), rho = C g,
    and g = g_2 flips letter j of a ray x exactly when L_j(2,x) is odd. Letter j of Phi(v) is determined by
    v_0..v_{j+2} and is a bijective function of v_{j+2}, so the fixed point is computed letter by letter.
(b) From the relation g u_f = 2112 u_f (letter j of u_f = letter j of 2112u_f, flipped when L_j(2,u_f) is odd).
usage: python3 -I vf_digits.py N   (prints the first N letters of u_f; asserts (a) == (b))"""
import sys
import numpy as np


class Rows:
    """Rows W_0 = 2, W_1, ... of the expansion of a letter 2 along a ray given letter by letter; L_j parities."""
    def __init__(self):
        self.row = np.array([2], dtype=np.int8)
        self.par = [1]                      # parity of L_0 = 1

    def push(self, colour):                 # append ray letter j = len(par)-1, building W_{j+1}
        n = len(self.row)
        cols = np.where(np.arange(n) % 2 == 0, colour, 3 - colour).astype(np.int8)
        self.row = np.repeat(cols, self.row)
        self.par.append(len(self.row) % 2)


def flip(x, odd):
    return 3 - x if odd else x


def by_definition(n):
    u, y = [], [1]                          # u = offshoot, y = 1 g u
    ru, ry = Rows(), Rows()
    ry.push(1)
    # j indexes the letter of Phi(v); Phi(v)_j = v_j with v = 112u fixes u_{j-1} (= v_{j+2}).
    v = [1, 1, 2]
    for j in range(1, n + 1):
        target = v[j]
        yj = flip(3 - target, ry.par[j])    # Phi(v)_j = C( flip(y_j, L_j(2,y) odd) )
        uj1 = flip(yj, ru.par[j - 1])       # y_j = (g u)_{j-1} = flip(u_{j-1}, L_{j-1}(2,u) odd)
        u.append(uj1); v.append(uj1)
        ru.push(uj1)
        y.append(yj)
        if j < n:
            ry.push(yj)
    assert v[3] == 1                        # v lies in [1121]
    return ''.join(map(str, u[:n]))


def by_relation(n):
    u, r = [], Rows()
    for j in range(n):
        t = [2, 1, 1, 2][j] if j < 4 else u[j - 4]
        c = flip(t, r.par[j])
        u.append(c)
        if j < n - 1:
            r.push(c)
    return ''.join(map(str, u))


if __name__ == '__main__':
    n = int(sys.argv[1])
    a, b = by_definition(n), by_relation(n)
    assert a == b, (a, b)
    print(a)
