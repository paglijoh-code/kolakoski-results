"""Generate both short proof tables, recording the complete rejection list."""
from certify import admissible, expand, phases, project, wait

starts = ('12', '21', '1121', '1122', '2211', '2212')
pending = []
rejected = set()
leaves = []


def pair(t, c, j):
    return project(t, wait(t), c+'1', j)


def visit(t, c, j):
    v, n = pair(t, c, j)
    if n is None and (c, t[0], j) != ('111', '2', 3):
        for a in '12':
            if admissible(t+a):
                visit(t+a, c, j)
            elif (t+a)[-3:] not in ('111', '222'):
                rejected.add(t+a)
        return
    if v[0] == '1':
        v, m = project(t, wait(t), c+'2', j)
        assert m == n and v[0] == '2'
    x, r = project(v, n, '1112', 3)
    _, s = project(x, r, '1112', 3)
    assert s is not None
    leaves.append((c, j, t, n, r, s))


def show(n):
    return '*' if n is None else str(n)


print('phase', *starts)
for c in phases(3):
    line = [c]
    for t in starts:
        offsets = range(len(expand(t[0], c+'1')))
        scores = [pair(t, c, j)[1] for j in offsets]
        high = [j for j in offsets if scores[j] is None or scores[j] > 11]
        if high:
            j, = high
            pending.append((t, c, j))
            line.append(show(scores[j])+'_'+str(j))
        else:
            line.append(show(max(scores)))
    print(*line)
assert len(pending) == 12
for item in pending:
    visit(*item)
print('Rejected besides triples:', *sorted(rejected))
print('phase offset prefix n1 n2 n3')
for c, j, t, n, r, s in leaves:
    print(c, j, t, show(n), show(r), s)
assert len(leaves) == 18
assert max(n for c,j,t,n,r,s in leaves if (c,t[0],j) != ('111','2',3)) == 54
assert max(row[-1] for row in leaves) == 894
