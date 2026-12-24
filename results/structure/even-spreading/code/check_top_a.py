"""First check of top-table.txt (Theorem 9): integers and the standard library only."""
from collections import deque
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read():
    rows = Path(__file__).with_name("top-table.txt").read_text().splitlines()
    table = [tuple(map(int, line.split())) for line in rows]
    for bit, left, right in table:
        require(bit in (0, 1), "bad output")
        require(min(left, right) >= 0 and max(left, right) < len(table), "bad edge")
    return table


def check_rule(table, digit):
    # State after digit + z, state after z, state after P(z),
    # mask on the NEXT letter, and length capped at two.
    start = (table[0][digit], 0, 0, 0, 0)
    queue = deque([start])
    seen = {start}
    while queue:
        w, u, v, flip, depth = queue.popleft()
        if depth == 2:
            expected = table[u][0] ^ (table[v][0] if digit == 2 else 0)
            require(table[w][0] == expected, "recursion failed")
        for c in (1, 2):
            nxt = (table[w][c], table[u][c], table[v][3-c if flip else c],
                   table[u][0], min(2, depth+1))
            if nxt not in seen:
                queue.append(nxt)
                seen.add(nxt)
    return len(seen)


def check():
    table = read()
    level = [0]
    for seed in ([1], [1, 1], [0, 1, 1, 0]):
        require([table[u][0] for u in level] == seed, "bad initial layers")
        level = [table[u][c] for u in level for c in (1, 2)]
    print("states", len(table), "product sizes", *(check_rule(table, i) for i in (1, 2)))

    sinks = {u for u, row in enumerate(table) if row == (0, u, u)}
    reach = sinks
    distance = 0
    while len(reach) < len(table):
        larger = reach | {u for u, (_, l, r) in enumerate(table) if l in reach or r in reach}
        require(len(larger) > len(reach), "sink unreachable")
        reach = larger
        distance += 1
    print("even sinks", sorted(sinks), "maximum distance", distance)

    def advance(w):
        return [w[l]+w[r] for _, l, r in table]

    counts = [b for b, _, _ in table]
    for _ in range(100):
        counts = advance(counts)
    require(counts[0] > 0, "empty layer")
    for x, y in zip(counts, advance(counts)):
        require(2*988831159681*x <= 10**12*y <= 2*988831159682*x, "bad ratio")
    print("odd count at 100", counts[0], "ratio bounds OK")


if __name__ == "__main__":
    check()
