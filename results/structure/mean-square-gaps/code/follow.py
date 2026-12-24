"""Law Q_w: a uniform letter of K(1, N_w], W = its piece at depth w. For each w: the exact identity
F_h(W) - M_{h+w} = sum over the splits on the path of (1_left - pi_h) g_h (largest error printed), and the Q_w-share of
the pieces with max over H0 <= h <= J-w of |F_h(W) - M_{h+w}| above 0.02, 0.05, 0.1. Floating point; no proof uses it."""
import sys
import numpy as np
from tree import build, image

N = int(sys.argv[1])
K, P, D, B, S = build(N)
J = len(B) - 1
bias = lambda p, q: (D[q] - D[p]) / (q - p)
M = [bias(1, B[j][-1]) for j in range(J + 1)]
# identity, for w = 8 and all h that fit
w = 8; worst_id = 0.0
start = [image(P, N, B[j], w - j) for j in range(w + 1)]           # left cuts of the depth-j pieces, carried to depth w
for h in range(0, J - w + 1):
    if image(P, N, np.array([B[w][-1]]), h)[0] < 0:
        break
    for k in range(len(B[w]) - 1):
        p, q = int(B[w][k]), int(B[w][k + 1]); tot = 0.0
        for j in range(w):
            a = int(np.searchsorted(start[j], p, side="right") - 1)
            u0 = int(P[B[j][a]]); sp = S[j + 1]; i = int(np.searchsorted(sp[0], u0))
            if i < sp.shape[1] and sp[0][i] == u0:                  # the ancestor is binary
                c, u1 = int(sp[1][i]), int(sp[2][i]); r = w - j - 1
                L = image(P, N, np.array([u0, c, u1]), r + h)
                pi = (L[1] - L[0]) / (L[2] - L[0]); g = bias(L[0], L[1]) - bias(L[1], L[2])
                tot += ((1 - pi) if image(P, N, np.array([c]), r)[0] >= q else -pi) * g
        Wh = image(P, N, np.array([p, q]), h)
        worst_id = max(worst_id, abs(bias(Wh[0], Wh[1]) - M[h + w] - tot))
print("identity (2.1) for w = %d, all pieces and heights that fit: largest error %.1e" % (w, worst_id))
for H0 in (8, 12):
    for w in (6, 10, 14):
        p, q = B[w][:-1].copy(), B[w][1:].copy(); wt = (q - p) / (q - p).sum(); worst = np.zeros(len(p))
        for h in range(0, J - w + 1):
            if h >= H0:
                worst = np.maximum(worst, np.abs(bias(p, q) - M[h + w]))
            if P[q[-1]] > N:
                break
            p, q = P[p], P[q]
        print("w=%2d, heights %d..%d: Q_w-mean of the maximum %.4f; share above .02 %.4f, above .05 %.4f, above .1 %.4f" %
              (w, H0, h, (wt * worst).sum(), wt[worst > .02].sum(), wt[worst > .05].sum(), wt[worst > .1].sum()))
