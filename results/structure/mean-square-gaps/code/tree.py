"""The tree at cut 1 on the first N letters of K (shared by the two programs)."""
import numpy as np


def build(N):
    K = bytearray([0, 1, 2, 2]); i = 3; c = 1
    while len(K) <= N:
        K += bytes([c]) * K[i]; c = 3 - c; i += 1
    K = np.frombuffer(bytes(K[:N + 1]), np.uint8).astype(np.int64)      # K[1..N]
    P = np.zeros(N + 1, np.int64); P[1:] = np.cumsum(K[1:])
    D = np.zeros(N + 1, np.int64); D[1:] = np.cumsum(2 * K[1:] - 3)     # number of 2s minus number of 1s
    B, S = [np.array([1, 2])], [None]       # B[j]: cuts between the pieces of depth j; S[j+1]: splits (p, c, q) of depth-j vertices
    while True:
        img = P[B[-1]]
        if img[-1] > N:
            break
        p, q = img[:-1], img[1:]; L = q - p
        f, s2 = K[np.minimum(p + 1, N)], K[np.minimum(p + 2, N)]
        sp = np.where(L == 3, np.where(f == 1, p + 2, p + 1), np.where((L == 2) & (f == 2) & (s2 == 2), p + 1, -1))
        S.append(np.stack([p[sp >= 0], sp[sp >= 0], q[sp >= 0]]))
        B.append(np.unique(np.concatenate([img, sp[sp >= 0]])))
    return K, P, D, B, S


def image(P, N, x, t):
    """P^t(x) for an array x, -1 where it passes N."""
    x = x.copy()
    for _ in range(t):
        ok = (x >= 0) & (x <= N); y = np.full_like(x, -1); y[ok] = P[x[ok]]; y[y > N] = -1; x = y
    return x
