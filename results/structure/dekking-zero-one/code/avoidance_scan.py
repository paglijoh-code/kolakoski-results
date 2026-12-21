"""Avoidance pullbacks for short smooth words and for the marker words U_h (Appendix B of NOTE.md).
Python 3, standard library only.

For a smooth word u (Dekking's convention), start from the automaton that reads the words omitting u,
and repeat: pull back through one run-length expansion, then trim vertices with no incoming or no
outgoing edge. The script asserts that the graph becomes empty. It does this for every smooth word of
length <= 26 and for the marker words U_0, ..., U_8 of Section 5.2, and prints the number of steps and
the largest graph met. Usage: python3 avoidance_scan.py [max_length] [max_marker_height].
"""
import sys
from collections import deque


def is_smooth(w):
    # Runs of length <= 2 at every level; a boundary run is deleted only if it has length 1;
    # a single run gives 11 -> 2, 22 -> 2, 1 -> empty, 2 -> empty.
    w = list(w)
    while w:
        runs, i = [], 0
        while i < len(w):
            j = i
            while j < len(w) and w[j] == w[i]:
                j += 1
            runs.append(j - i)
            i = j
        if max(runs) > 2:
            return False
        if len(runs) == 1:
            w = [2] if runs[0] == 2 else []
            continue
        if runs[0] == 1:
            runs = runs[1:]
        if runs[-1] == 1:
            runs = runs[:-1]
        w = runs
    return True


def smooth_words(n):
    words = [()]
    for _ in range(n):
        words = [w + (a,) for w in words for a in (1, 2) if is_smooth(w + (a,))]
    return words


def avoidance_graph(u):
    # State k: the longest suffix read so far that is a proper prefix of u. Completing u is forbidden.
    m = len(u)
    graph = []
    for k in range(m):
        out = []
        for a in (1, 2):
            s = u[:k] + (a,)
            if s == u:
                out.append(-1)
            else:
                out.append(max(i for i in range(m) if s[len(s) - i:] == u[:i] or i == 0))
        graph.append(tuple(out))
    return graph


def pullback(graph):
    # State 2*q+b sits at a run boundary, about to read a run of colour 1+b (length 1 or 2).
    result = []
    for out in graph:
        for b in (0, 1):
            one = out[b]
            two = -1 if one == -1 else graph[one][b]
            result.append(tuple(-1 if q == -1 else 2 * q + 1 - b for q in (one, two)))
    return result


def trim(graph):
    n = len(graph)
    prev = [[] for _ in range(n)]
    outdeg = [0] * n
    for u, row in enumerate(graph):
        for v in row:
            if v != -1:
                prev[v].append(u)
                outdeg[u] += 1
    indeg = [len(p) for p in prev]
    queue = deque(i for i in range(n) if not indeg[i] or not outdeg[i])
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
                outdeg[p] -= 1
                if not outdeg[p]:
                    queue.append(p)
    index = {}
    for u in range(n):
        if not gone[u]:
            index[u] = len(index)
    return [tuple(index.get(v, -1) for v in graph[u]) for u in index]


def steps_to_empty(u, cap=60):
    graph = trim(avoidance_graph(u))
    peak = len(graph)
    for r in range(cap + 1):
        if not graph:
            return r, peak
        graph = trim(pullback(graph))
        peak = max(peak, len(graph))
    raise ArithmeticError("no emptiness within the cap for " + "".join(map(str, u)))


def tau(n):
    # Concatenation of all binary strings, by increasing length, each length in lexicographic order.
    bits, length = [], 1
    while len(bits) < n:
        for k in range(2 ** length):
            bits += [int(c) for c in format(k, "0%db" % length)]
        length += 1
    return bits[:n]


def markers(h):
    # U_0 = 2 marked at 0. Expand all of U_j so that the run of the mark has colour 1 + tau_j,
    # pad each end with the opposite letter, and mark the first child of the old mark.
    t = tau(h)
    word, mark = [2], 0
    result = [tuple(word)]
    for j in range(h):
        colour = 1 + (t[j] ^ (mark % 2))
        child, starts = [], []
        for a in word:
            starts.append(len(child))
            child += [colour] * a
            colour = 3 - colour
        first = starts[mark]
        assert child[first] == 1 + t[j]
        word = [3 - child[0]] + child + [3 - child[-1]]
        mark = first + 1
        assert is_smooth(word)
        result.append(tuple(word))
    return result


def main(top, height):
    print("length words max_steps max_vertices")
    total = 0
    for n in range(1, top + 1):
        words = smooth_words(n)
        total += len(words)
        results = [steps_to_empty(w) for w in words]
        print(n, len(words), max(r for r, _ in results), max(p for _, p in results))
    print("All %d smooth words of length 1..%d: every trimmed pullback is empty." % (total, top))
    print("marker length steps max_vertices")
    for h, u in enumerate(markers(height)):
        r, p = steps_to_empty(u)
        print("U_%d" % h, len(u), r, p)
    print("U_0..U_%d: every trimmed pullback is empty." % height)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 26, int(sys.argv[2]) if len(sys.argv) > 2 else 8)
