"""Run python3 cuts40.py. All inputs below are inclusive."""
from itertools import combinations, groupby

last, height = 40, 7
K = [1, 2, 2]
written_runs = 2


def P(x):
    global written_runs
    while len(K) < x:
        assert written_runs < len(K)
        color = 1 + written_runs % 2
        K.extend([color] * K[written_runs])
        written_runs += 1
    return sum(K[:x])


paths = []
for a in range(last + 1):
    orbit = [a]
    for _ in range(height):
        orbit.append(P(orbit[-1]))
    paths.append(orbit)
print("Cuts 0 through", last, "levels 0 through", height)
print("Orbit of 40:", *paths[-1])
assert paths[-1][-1] == 690
assert [len(list(g)) for _, g in groupby(K)] == K[:written_runs]
first = [0] * (height + 1)
for a, c in combinations(range(last + 1), 2):
    for i, (u, v) in enumerate(zip(paths[a], paths[c])):
        if u % 2 != v % 2:
            first[i] += 1
            break
    else:
        raise AssertionError((a, c))
print("First disagreement counts:", *first)
print("Separated:", sum(first), "of", last * (last + 1) // 2)
