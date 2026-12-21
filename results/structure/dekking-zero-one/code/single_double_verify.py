"""Verify one finite single-double lower-bound certificate. Python 3."""
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value):
    require(type(value) is int, "expected an integer")
    return value


def verify_prefix(record, radius, height, num, den):
    bits = record["bits"]
    require(type(bits) is str and set(bits) <= {"0", "1"}, "bad bits")
    s = len(bits)
    require(2 <= s <= height and height - s != 1, "inadmissible depth")
    matches = record["matches"]
    require(type(matches) is list and len(matches) == s, "bad match list")

    # parents[j][k] names the source of site k of row j+1.
    rows = [[2]]
    parents = []
    for bit in bits:
        child = []
        parent = []
        for i, length in enumerate(rows[-1]):
            colour = 1 + (int(bit) ^ (i & 1))
            child.extend([colour] * length)
            parent.extend([i] * length)
        rows.append(child)
        parents.append(parent)

    site = integer(record["end"])
    require(0 <= site < len(rows[s]) and rows[s][site] == 2,
            "terminal site must carry 2")
    path = [0] * (s + 1)
    path[s] = site
    for j in range(s - 1, -1, -1):
        path[j] = parents[j][path[j + 1]]
    require(path[0] == 0, "wrong root")

    hits = [0] * s
    for j, raw in enumerate(matches):
        p = integer(raw)
        if p == -1:
            continue
        word = rows[j]
        i = path[j]
        require(radius <= i < len(word) - radius and
                radius <= p < len(word) - radius, "block crosses boundary")
        require((p - i) % 2 == 1, "same parity")
        require(word[i-radius:i+radius+1] == word[p-radius:p+radius+1],
                "different blocks")
        hits[j] = 1
    score = sum(a * b for a, b in zip(hits, hits[1:]))
    require(den * score >= num * height, "insufficient score")
    return bits


def verify(data):
    radius = integer(data["radius"])
    height = integer(data["height"])
    num = integer(data["numerator"])
    den = integer(data["denominator"])
    require(radius >= 1 and height >= 2 and 0 < num <= den, "bad parameters")
    records = data["witnesses"]
    require(type(records) is list and records, "empty certificate")
    prefixes = sorted(verify_prefix(r, radius, height, num, den)
                      for r in records)
    for a, b in zip(prefixes, prefixes[1:]):
        require(not b.startswith(a), "overlapping prefixes")
    covered = sum(1 << (height - len(p)) for p in prefixes)
    require(covered == 1 << height, "incomplete cover")
    return radius, height, num, den


if __name__ == "__main__":
    m, h, a, b = verify(json.load(sys.stdin))
    print(f"VERIFIED: A_{m}({h})/{h} >= {a}/{b}")
