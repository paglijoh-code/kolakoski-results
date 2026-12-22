# Tests the identities in the proof of Lemma 4.5 of NOTE.md on random finite rows. Standard library, about a second. Not used in a proof.
import random
random.seed(1)

def E(first, w):
    out = []; c = first
    for x in w: out += [c]*x; c = 3-c
    return out

# Lemma 4.5: the two selectors of a row, of its complement and of the reversed rows
def tower(y, beta, c):                                      # bits at the start of run 0; returns the bits at every run
    z = E(1+beta, y); t = E(1+c, z)                         # rows Y2 and Y3
    return z, t
def read(z, t):                                             # beta and c at every run start of z
    b, c, i, j = [], [], 0, 0
    run = [0]*len(z)
    for k, x in enumerate(z): run[k] = t[j]-1; j += x
    while i < len(z):
        k = i
        while k < len(z) and z[k] == z[i]: k += 1
        b.append(z[i]-1); c.append(run[i]); i = k
    return b, c
for _ in range(3000):
    y = [random.choice((1, 2)) for _ in range(random.randint(1, 30))]
    beta, c, h = (random.randint(0, 1) for _ in range(3))
    yc = [3-u for u in y]
    z, t = tower(y, beta, c); zc, tc = tower(yc, beta, (c+beta+h) % 2)
    b1, c1 = read(z, t); b2, c2 = read(zc, tc)
    assert b1 == b2 and all((p+q+r) % 2 == h for p, q, r in zip(c1, c2, b1))
    r1, s1 = read(z[::-1], t[::-1]); r2, s2 = read(zc[::-1], tc[::-1])
    assert r1 == b1[::-1] and s1 == [(p+u-1) % 2 for p, u in zip(c1, y)][::-1]
    assert all((p+q+r) % 2 == 1-h for p, q, r in zip(s1, s2, r1))
print("Lemma 4.5: h is constant along the row and becomes h+1 after reversal, ok in 3000 random towers")
