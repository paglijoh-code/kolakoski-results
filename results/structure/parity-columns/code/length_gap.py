"""Appendix B: the longest blocks among the first 3*10^7 letters of K that do not contain B, or one of its three images."""
N = 3 * 10 ** 7
K = bytearray(b"\1\2\2")
i = 2
while len(K) < N:
    K += (b"\1" if i % 2 == 0 else b"\2") * K[i]
    i += 1
K = bytes(K[:N])
B = K[:226][::-1] + K[1:340]
swap = bytes.maketrans(b"\1\2", b"\2\1")
best = 0
for name, w in (("B", B), ("B reversed", B[::-1]), ("B exchanged", B.translate(swap)), ("B reversed and exchanged", B[::-1].translate(swap))):
    at, i = [], K.find(w)
    while i >= 0:
        at.append(i)
        i = K.find(w, i + 1)
    gap, start = max((y - x, x) for x, y in zip(at, at[1:]))      # the block from start+1 to start+gap+len(w)-2
    block = K[start + 1:start + gap + len(w) - 1]
    assert w not in block
    best = max(best, len(block))
    print("%-25s %3d times; longest block between two of them without it: %d letters" % (name, len(at), len(block)))
print("largest:", best)
assert best == 4177387
