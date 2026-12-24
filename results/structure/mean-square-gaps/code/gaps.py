"""Mean square gaps of the splits of the tree at cut 1 under the laws Q_n, against the largest gap.
Law Q_{j+s}: a split vertex v at depth j has the weight |image of v after s steps| / (N_{j+s} - 1); vertices with one child count 0.
Only vertices whose images fit into the first N letters are used, so every number is a value for this prefix only.
Floating point; no proof uses this program."""
import sys
import numpy as np
from tree import build, image

N = int(sys.argv[1])
K, P, D, B, S = build(N)
J = len(B) - 1
print("N = %d, complete levels 0..%d, N_J = %d" % (N, J, B[J][-1]))
bias = lambda p, q: (D[q] - D[p]) / (q - p)
x = {}; G = {}
for j in range(J):
    p, c, q = S[j + 1]
    img = {t: (image(P, N, p, t), image(P, N, c, t), image(P, N, q, t)) for t in range(0, J - j + 1)}
    for a in range(0, J - j):
        pa, ca, qa = img[a]
        if (qa < 0).any():
            break
        g2 = (bias(pa, ca) - bias(ca, qa)) ** 2
        x[a] = max(x.get(a, 0.0), g2.max() ** .5)
        for s in range(1, a + 2):
            if j + s > J or (img[s - 1][2] < 0).any():
                break
            w = (img[s - 1][2] - img[s - 1][0]).astype(float)
            G[(j, s, a)] = float((w * g2).sum() / (B[j + s][-1] - 1))
print(" a  x_a     deepest j  rms(s=1)  rms(s=a+1)  sup(j>=8)  sup(all j, all s)")
for a in range(1, J):
    ks = [k for k in G if k[2] == a]
    if not ks:
        break
    jm = max(k[0] for k in ks)
    deep = [G[k] for k in ks if k[0] >= 8]
    nat = G.get((jm, a + 1, a))
    print("%2d  %.4f  %2d        %.4f    %s      %s     %.4f" % (a, x[a], jm, G[(jm, 1, a)] ** .5,
          "%.4f" % nat ** .5 if nat is not None else "  -   ", "%.4f" % max(deep) ** .5 if deep else "  -   ",
          max(G[k] for k in ks) ** .5))
r = lambda t: image(P, N, np.array([1, 2, 3]), t)
print("root split |M_a - m_a|:", " ".join("%d:%.4f" % (a, abs(bias(r(a)[0], r(a)[1]) - bias(r(a)[1], r(a)[2]))) for a in range(1, J)))
