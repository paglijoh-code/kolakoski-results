"""Two exact identities on partial labelled graphs. Python 3."""
from collections import deque


def avoidance_graph(word):
    # A state is len(word) * (2 * position_bit + sum_bit) + k.
    # k is the longest suffix matching a proper prefix of word.
    m = len(word)
    end_tag = 2 * (m % 2) + (sum(map(int, word)) % 2)
    graph = []
    for tag in range(4):
        for k in range(m):
            out = []
            for a in (1, 2):
                newtag = tag ^ (2 + a % 2)
                suffix = word[:k] + str(a)
                if suffix == word and newtag == end_tag:
                    out.append(-1)
                else:
                    r = max(i for i in range(m) if suffix.endswith(word[:i]))
                    out.append(m * newtag + r)
            graph.append(tuple(out))
    return graph


def pullback(graph):
    # State 2*q+b is at a boundary, about to read a run of colour 1+b.
    result = []
    for out in graph:
        for b in (0, 1):
            one = out[b]
            two = -1 if one == -1 else graph[one][b]
            result.append(tuple(-1 if q == -1 else 2*q + 1-b
                                for q in (one, two)))
    return result


def trim(graph):
    # A vertex on a bi-infinite path cannot be deleted.
    n = len(graph)
    prev = [[] for _ in range(n)]
    degree = [0] * n
    for u, row in enumerate(graph):
        for v in row:
            if v != -1:
                prev[v].append(u)
                degree[u] += 1
    indeg = [len(row) for row in prev]
    queue = deque(i for i in range(n) if not indeg[i] or not degree[i])
    gone = bytearray(n)
    while queue:
        u = queue.popleft()
        if gone[u]:
            continue
        gone[u] = 1
        for v in graph[u]:
            if v != -1 and not gone[v]:
                indeg[v] -= 1
                if not indeg[v]:
                    queue.append(v)
        for p in prev[u]:
            if not gone[p]:
                degree[p] -= 1
                if not degree[p]:
                    queue.append(p)
    index = {}
    for u in range(n):
        if not gone[u]:
            index[u] = len(index)
    return [tuple(index.get(v, -1) for v in graph[u]) for u in index]


def verify():
    certificate = {
        "1122": [16, 16, 20, 30, 54, 92, 122, 128, 78, 0],
        "2122": [16, 16, 19, 26, 39, 45, 8, 0, 0, 0],
    }
    for word, expected in certificate.items():
        graph = avoidance_graph(word)
        sizes = [len(graph)]
        for _ in range(9):
            graph = trim(pullback(graph))
            sizes.append(len(graph))
        if sizes != expected or graph:
            raise ArithmeticError("graph identity not certified for " + word)
        print(word, " ".join(map(str, sizes)))
    print("Both trimmed pullbacks are empty.")


if __name__ == "__main__":
    verify()
