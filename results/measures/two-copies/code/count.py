# Test of the count in A10.2 (Lemma G) on finite smooth rows. Python 3, standard library only.
# A top row y of smooth letters is expanded j times; each expansion has one free first letter,
# so every place of y gets its own column. For each n in [N, 2N] and each place k of y whose n-word
# has a next copy in y with J = j, every pair (a, b) with a in the image of the first B letters and
# b in the image of the last B letters is a witness. The test checks:
#   - the word on [a, b] occurs again at a + l_j (l_j odd);
#   - the first odd gap between successive copies of this word lies in [a, a + l_j];
#   - no (charged site, presentation) is used twice, a presentation being (top word, column, offset);
#   - the number of presentations of one word, and of charges of one site and length.
# Fixed seeds, so the output is reproducible. No proof depends on these numbers.
import random
from collections import defaultdict


def expand(word, first):
    out, starts, c = [], [], first
    for v in word:
        starts.append(len(out))
        out += [c] * v
        c = 3 - c
    starts.append(len(out))
    return out, starts


def smooth_row(size, rng):
    w = [rng.choice((1, 2))]
    while len(w) < size:
        w, _ = expand(w, rng.choice((1, 2)))
    a = rng.randrange(len(w) - size + 1)
    return w[a:a + size]


def one_row(B, N, j, size, seed):
    rng = random.Random(seed)
    y = smooth_row(size, rng)
    rows, place = [y], [list(range(len(y) + 1))]
    for _ in range(j):
        w, st = expand(rows[-1], rng.choice((1, 2)))
        rows.append(w)
        place.append([st[p] for p in place[-1]])
    bottom = ''.join(map(str, rows[-1]))
    top = ''.join(map(str, y))
    witnesses = defaultdict(list)
    for n in range(N, 2 * N + 1):
        nxt, last = {}, {}
        for k in range(len(y) - n, -1, -1):
            u = top[k:k + n]
            nxt[k] = last.get(u)
            last[u] = k
        for k, k2 in nxt.items():
            if k2 is None:
                continue
            ell = [place[i][k2] - place[i][k] for i in range(j + 1)]
            if any(e % 2 for e in ell[:j]) or ell[j] % 2 == 0:
                continue
            a0, e0 = place[j][k], place[j][k + n]
            assert bottom[a0:e0] == bottom[a0 + ell[j]:e0 + ell[j]]
            column = tuple(rows[i][place[i][k]] for i in range(1, j + 1))
            for a in range(a0, place[j][k + B]):
                for b in range(place[j][k + n - B], e0):
                    witnesses[b - a + 1].append((a, a + ell[j], (top[k:k + n], column, a - a0)))
    res = dict(witnesses=0, skipped=0, later=0, pres=0, charges=0, odd=0)
    for r, lst in witnesses.items():
        visits = defaultdict(list)
        for i in range(len(bottom) - r + 1):
            visits[bottom[i:i + r]].append(i)
        where = {}
        for v in visits.values():
            for t, i in enumerate(v):
                where[i] = (v, t)
            res['odd'] += sum((q - p) % 2 for p, q in zip(v, v[1:]))
        pres, used, charges = defaultdict(set), set(), defaultdict(int)
        for a, end, key in lst:
            v, t = where[a]
            pres[v[0]].add(key)
            if v[t + 1] != end:
                res['skipped'] += 1
            while (v[t + 1] - v[t]) % 2 == 0:
                t += 1
            assert v[t + 1] <= end
            if v[t] != a:
                res['later'] += 1
            assert (v[t], key) not in used
            used.add((v[t], key))
            charges[v[t]] += 1
            res['witnesses'] += 1
        res['pres'] = max(res['pres'], max(map(len, pres.values())))
        res['charges'] = max(res['charges'], max(charges.values()))
    return res


def case(B, N, j, size, rows):
    R = [one_row(B, N, j, size, 7919 * s + 101 * B + 13 * N + j) for s in range(rows)]
    S = lambda k: sum(x[k] for x in R)
    M = lambda k: max(x[k] for x in R)
    print(f"B={B} N={N} j={j}: {rows} rows of {size} letters, {S('witnesses')} witnesses, "
          f"{S('skipped')} with a copy strictly inside, {S('later')} charged to a later gap, "
          f"at most {M('pres')} presentations of one word (bound 4^(B+8)), at most {M('charges')} charges "
          f"of one site and length; all checks hold")


if __name__ == '__main__':
    for j, size in enumerate((1500, 1200, 1000, 800)):
        case(2, 14, j, size, 2)
    case(3, 14, 2, 1000, 2)
