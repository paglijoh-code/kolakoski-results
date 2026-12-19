"""Checks of the finite steps in the hand proof of Theorem 2(a) (distance >= 10).

Part 1 is the original verifier of the parity table, unchanged in its output.
Part 2 re-checks the case analysis for lengths 2, 4, 6, 8 by listing every word
without 111 or 222 that passes the parity rule (15), and confirming that each is
excluded by the reason the proof gives.
"""
from itertools import product


def image(word, first):
    return "".join(str(1 + ((first - 1 + i) % 2)) * int(c)
                   for i, c in enumerate(word))


def odd_twos(word):
    return word[::2].count("2")


# ---- Part 1: the original verifier (table of Section 4) ----
for word in ("11221221", "22112112", "21121221"):
    child = image(word, 1)
    print(word, child, odd_twos(child))

for colors in ("1", "2", "12", "22", "121", "221", "222", "2211", "2222"):
    word = "11221221"
    for c in colors:
        word = image(word, int(c))
    child = image(word, 1)
    half = len(child) // 2
    odd = odd_twos(child)
    even = child.count("2") - odd
    assert len(child) % 2 == 0 and odd % 2 == even % 2
    allowed = "".join(str(color) for color, value in ((1, odd), (2, half - odd))
                      if value % 2 == half % 2)
    print(colors, len(word), len(child), odd, allowed or "-")


# ---- Part 2: the case analysis ----
def rule15(w):
    """(15): even length, and on each parity class the number of 2s is n/2 mod 2."""
    n = len(w)
    if n % 2:
        return False
    return (w[0::2].count("2") % 2 == (n // 2) % 2 and
            w[1::2].count("2") % 2 == (n // 2) % 2)


def formula16(a):
    """(16): number of 2s on odd sites of E_1(a), by addition."""
    o, s = 0, 0
    for i, x in enumerate(a, start=1):
        if i % 2 == 0 and (x == "2" or s % 2 == 0):
            o += 1
        s += int(x)
    return o


def dies(w, depth=8):
    """True if every colour path fails (15) within `depth` expansions."""
    level = [w]
    for _ in range(depth):
        level = [image(v, c) for v in level for c in (1, 2)]
        level = [v for v in level if rule15(v)]
        if not level:
            return True
    return False


def rotations(w):
    return {w[i:] + w[:i] for i in range(len(w))}


def runs(w):
    r = []
    for x in w:
        if r and r[-1][0] == x:
            r[-1][1] += 1
        else:
            r.append([x, 1])
    return r


def alt5(w):        # an alternating factor of length 5: three singleton runs inside
    return "12121" in w or "21212" in w


def three_doubles(w):   # three consecutive complete runs of length 2
    r = [k for _, k in runs(w)]
    inner = r[1:-1] if len(r) > 2 else []
    full = ([r[0]] if r[0] == 2 else [0]) + inner + ([r[-1]] if len(r) > 1 and r[-1] == 2 else [0])
    return "222" in "".join(map(str, full))


# formula (16) agrees with direct counting on every row of the table
for colors in ("", "1", "2", "12", "22", "121", "221", "222", "2211", "2222"):
    word = "11221221"
    for c in colors:
        word = image(word, int(c))
    assert formula16(word) == odd_twos(image(word, 1))
print("formula (16) agrees with direct counts on all table rows")

reps8 = ["11221221", "22112112", "21121221"]
for n in (2, 4, 6, 8):
    cands = ["".join(t) for t in product("12", repeat=n)]
    cands = [w for w in cands if "111" not in w and "222" not in w and rule15(w)]
    reasons = {}
    for w in cands:
        if n == 2:
            why = "image fails (15)" if w == "22" and dies(w, 1) else None
        elif n == 4:
            why = "images have length 6" if w in ("1212", "2121") else None
        elif alt5(w):
            why = "alternating factor of length 5"
        elif n == 6:
            ok = w == "112211" or w in rotations("211211")
            why = "all colour paths fail (15)" if ok and dies(w) else None
        else:
            if three_doubles(w):
                why = "three consecutive doubles"
            elif any(w in rotations(r) for r in reps8):
                why = "all colour paths fail (15)" if dies(w) else None
            else:
                why = None
        assert why is not None, w
        reasons.setdefault(why, []).append(w)
    for why in sorted(reasons):
        print(n, why, " ".join(reasons[why]))
for w in ("1212", "2121"):
    assert all(len(image(w, c)) == 6 for c in (1, 2))
print("lengths 2, 4, 6, 8: every candidate excluded")
