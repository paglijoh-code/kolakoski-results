"""Finite check for the note "free-levels", Section 6.6 (Proposition F). Python 3, standard library.
Usage: cover.py D [D ...].  No proof in the note depends on this program.

Along one smooth word x_0 x_1 ... let s_i be the string of D bits that the action of x_0 ... x_{i-1} makes of a
start string s_0.  The program counts the pairs (s_i, x_i).  If all 2^(D+1) pairs occur, then for every letter a
and every string R of length D - 1 the pairs (R0, a) and (R1, a) both occur, and the word between the two places
is a word V that begins with a, is followed by a, fixes R and moves the next bit.
"""
import sys


def tables(D):
    """actions of the letters 1 and 2 on strings of D bits (first bit = highest)"""
    a, b = [0], [0]
    for _ in range(D):
        h = len(a)
        a, b = [h + i for i in a] + b, [h + a[a[i]] for i in range(h)] + [b[b[i]] for i in range(h)]
    return a, b


def smooth(depth=70):
    """a one-sided smooth sequence of bits (0 is the letter 1), from a stack of run counters"""
    let = [(j * j // 3) & 1 for j in range(depth + 1)]
    left = [let[j + 1] + 1 for j in range(depth)] + [1 << 60]
    while True:
        yield let[0]
        j = 0
        left[0] -= 1
        while left[j] == 0:
            let[j] ^= 1
            j += 1
            left[j] -= 1
        while j:
            j -= 1
            left[j] = let[j + 1] + 1


for D in map(int, sys.argv[1:]):
    a, b = tables(D)
    move = (a, b)
    total = 2 << D
    seen = bytearray(total)
    count = s = n = 0
    for y in smooth():
        k = 2 * s + y
        if not seen[k]:
            seen[k] = 1
            count += 1
            if count == total:
                break
        s = move[y][s]
        n += 1
        if n == 10 ** 8:
            break
    print(f"D={D}: {count} of {total} pairs (string of {D} bits, next letter) in {n + 1} letters")
