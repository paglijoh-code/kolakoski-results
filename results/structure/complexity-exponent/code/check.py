# Finite checks for NOTE.md. Standard library only. No proof uses them.
# Integer checks are exact; powers with the exponent D are in double precision.
import itertools, math
from collections import defaultdict
D = math.log(2)/math.log(1.5)

def J(c, w):                         # padded expansion, right pad c
    out = [c]; col = 3-c
    for x in reversed(w):
        out += [col]*x; col = 3-col
    out.append(col)
    return tuple(reversed(out))
M = [{(): ()}]                       # M[k][p] for all records of depth k
for k in range(1, 14):
    M.append({(c,)+p: J(c, w) for p, w in M[-1].items() for c in (1, 2)})
Mw = {p: w for lev in M for p, w in lev.items()}
Y = lambda p: len(Mw[p])+4
N = lambda p: sum(Mw[p])+6
S = lambda k, s: sum(Y(p)**-s for p in M[k])

assert J(1, ()) == (2, 1) and J(2, (2, 1)) == (1, 2, 2, 1, 2)
for k in range(13):
    for p in M[k]:
        a, b = (1,)+p, (2,)+p
        assert N(p) == Y(a) == Y(b) == Y(p)+2+Mw[p].count(2)
        assert 4*Y(p) <= 3*Y(a) and 3*Y(a) <= 5*Y(p)
        assert N(a)+N(b) == 3*N(p)
    assert sum(map(Y, M[k])) == 4*3**k
assert len(set(Mw.values())) == len(Mw)
print("1  (2.1), the mean 4(3/2)^k, and M injective: depth <= 13")

# marks 0, 6, 12, ... in M(v): Lemma 2.1 and the bijections in Proposition 3.1
def images(v, h):
    w0 = Mw[v]; marks = range(0, len(w0)+1, 6)
    assert 24*len(marks) >= Y(v) >= len(marks)
    for b in itertools.product((1, 2), repeat=h):
        w = w0; iv = [(i, i) for i in marks]; rec = [()]*len(iv)
        for c in reversed(b):
            F = [1]
            for x in w: F.append(F[-1]+x)
            iv = [(F[a]-1, F[e]+1) for a, e in iv]; w = J(c, w)
            rec = [(w[e-1],)+r for r, (a, e) in zip(rec, iv)]
        assert w == Mw[b+v] and iv[0][0] >= 0 and iv[-1][1] <= len(w)
        assert all(w[a:e] == Mw[r] for (a, e), r in zip(iv, rec))
        assert all(x[0]-y[1] >= 6 for y, x in zip(iv, iv[1:]))
        yield b, rec
cnt = 0
for j in range(0, 9):
    for v in list(M[j])[::max(1, 2**j//8)]:
        for h in (1, 2, 4):
            seen = defaultdict(set)
            for b, rec in images(v, h):
                for i, r in enumerate(rec): seen[i].add(r)
            assert all(len(s) == 2**h for s in seen.values()); cnt += 1
print("2  images of marks: right words, gaps >= 6, one bijection per mark:", cnt, "cases")

K = [1, 2, 2]; i = 2
while len(K) < 60000:
    K += [3-K[-1]]*K[i]; i += 1
P = [0]
for x in K: P.append(P[-1]+x)
Ks = "".join(map(str, K))
LK = 20000
def starts(w, upto=LK):
    s = "".join(map(str, w)); r = []; x = Ks.find(s)
    while 0 <= x <= upto:
        r.append(x); x = Ks.find(s, x+1)
    return r
for j in range(1, 8):
    I = defaultdict(set)
    for g in range(1, LK+1):
        a = b = g; ok = True
        for t in range(j):
            if a < 1 or b >= len(P): ok = False; break
            a, b = P[a]-1, P[b]+1
        if ok and a <= LK: I[tuple(K[a:b])].add(a)
        if a > LK: break
    assert all(set(starts(w)) == I.get(w, set()) for w in M[j].values())
print("3  Lemma 2.2: occurrences of M(p) starting at sites <= 20001 are the blocks I_j(g), j <= 7")

# per-v bound (a) for the records seen in a prefix of K, and for all records
pre = Ks[:LK]
R = [{p for p in M[k] if "".join(map(str, M[k][p])) in pre} for k in range(12)]
for k in range(1, 12): assert all(p[1:] in R[k-1] for p in R[k])
for name, dic in (("prefix of K", R), ("all records", [set(m) for m in M[:12]])):
    worst = 0
    for s in (0.5, 1.0, D, 3.0):
        Z = [sum(Y(p)**-s for p in d) for d in dic]
        for j in range(8):
            for h in range(0, 5):
                T = defaultdict(float)
                for p in dic[j+h]: T[p[h:]] += Y(p)**-s
                for v, t in T.items():
                    q = t*Y(v)**s/Z[h]; assert q <= 72**s*(1+1e-9)
                    if s == D: worst = max(worst, q)
    print("4  Proposition 3.1(a),", name+": largest ratio at s = D is %.2f, bound 72^D = %.0f" % (worst, 72**D))

# smooth words by brute force
def deriv(w):
    l = [len(list(g)) for _, g in itertools.groupby(w)]
    if len(l) == 1: return () if l[0] == 1 else ((2,) if l[0] == 2 else None)
    if max(l) > 2: return None
    if l[0] == 1: l = l[1:]
    if l and l[-1] == 1: l = l[:-1]
    return tuple(l)
def smooth(w):
    while w:
        w = deriv(w)
        if w is None: return False
    return True
cur = [()]; p = [1]
for n in range(1, 41):
    cur = [w+(c,) for w in cur for c in (1, 2) if smooth(w+(c,))]; p.append(len(cur))
def frontier(n):
    st = [()]; f = []
    while st:
        z = st.pop()
        if Y(z) >= n+4: f.append(z)
        else: st += [(1,)+z, (2,)+z]
    return f
for n in range(1, 40):
    F = frontier(n); assert len(F) == p[n+1]-p[n]
    assert all(n <= len(Mw[z]) and 3*len(Mw[z]) < 5*n+8 for z in F)
print("5  (4.2) and (4.4): #F(n) = p(n+1) - p(n), 1 <= n < 40; p(40) =", p[40])

EX = [4**D*S(k, D) for k in range(14)]
print("6  E X_k^-D, k = 0..13:", " ".join("%.5f" % x for x in EX))
q = [1, 2]                            # p(n) from (4.4)
for n in range(1, 120): q.append(q[-1]+len(frontier(n)))
assert q[:41] == p
least = 9
for n in range(1, 60):
    for k in range(14):
        if 4*(5/3)**k < n+4:
            b = ((n+4)/5)**D*EX[k]
            assert len(frontier(n)) >= b and q[2*n] >= n*b
            least = min(least, len(frontier(n))/b)
for k in range(9):
    for z in M[k]:
        for m in range(1, 5):
            t = sum(N(b+z)**-D for b in itertools.product((1, 2), repeat=m))
            assert t >= N(z)**-D*(1-1e-12)
print("7  Lemmas 6.1 and 6.2: ok; least #F(n)/bound = %.3f" % least)

# at most 6 pairs (record of depth j, offset) in one window
best = 0
for j in range(2, 13):
    iv = []
    for g in range(20, 8000):
        a = b = g
        for t in range(j):
            if b >= len(P): break
            a, b = P[a]-1, P[b]+1
        else:
            if b < len(K): iv.append((a, b))
    if len(iv) < 50: continue
    ls = sorted(b-a for a, b in iv)
    for n in {ls[0], ls[len(ls)//2], ls[-1]}:
        good = [a for a, b in iv if b-a >= n and 3*(b-a) < 5*n+8]; t = 0
        for s in range(len(good)):
            while good[s]-good[t] >= n: t += 1
            best = max(best, s-t+1)
assert best <= 6
print("8  largest number of pairs of one depth in one window:", best, "(proved: 6)")

# right-special words in a prefix of K against Lemma 4.1
for n in range(1, 25):
    f = {pre[i:i+n+1] for i in range(LK-n)}
    rs = len(f)-len({u[:-1] for u in f})
    m = sum(1 for k in range(12) for r in R[k] if len(Mw[r]) < n)
    assert rs <= 4*m
print("9  Lemma 4.1 on a prefix of K: n <= 24")

# the control in Remark 3 of 4.5
x = "1"+"".join("0"*i+"1" for i in range(1, 400))
r = []
for n in (10, 20, 40, 80):
    c = len({x[i:i+n] for i in range(len(x)-n)}); assert c <= n*n+n+1; r.append("%.3f" % (c/n/n))
print("10 control sequence, p(n)/n^2 at n = 10, 20, 40, 80:", " ".join(r))
c = 4**D*(4/5)**D*(5/3)**(-27*D)*72**-D/27
# Section 4.6: the window, the ancestor record and one place determine the record and the start;
# the blocks lose at most 4 letters at each end.
import random
random.seed(1)
def runs(x):                          # (length, letter, start) of each run
    out = []; i = 0
    while i < len(x):
        j = i
        while j < len(x) and x[j] == x[i]: j += 1
        out.append((j-i, x[i], i)); i = j
    return out
tested = 0; worst = 0
for _ in range(60):
    k = 17; z = tuple(random.choice((1, 2)) for _ in range(k))
    rows = [()]                       # rows[i] = M(z without its first k-i letters)
    for c0 in reversed(z): rows.append(J(c0, rows[-1]))
    rows = rows[::-1]                 # now rows[i] = M(z_i)
    n = 400; big = rows[0]
    for s in [0, 1, len(big)-n]+[random.randrange(len(big)-n) for _ in range(12)]:
        x = big[s:s+n]; der = [x]; place = [s]
        while len(der[-1]) > 30:
            i = len(der)-1; R = runs(der[-1])
            end = place[-1]+R[0][0]   # place where the second run of the window starts
            y = tuple(q[0] for q in R[1:-1])
            # its number among the runs of rows[i]; run 0 is the left pad
            pos = 1; g = 0
            while pos < end: pos += rows[i+1][g]; g += 1
            assert pos == end and rows[i+1][g:g+len(y)] == y
            der.append(y); place.append(g)
        h = len(der)-1
        assert 14 <= len(der[-1]) <= 30
        # reconstruct from (x, M(z_h), place)
        w = rows[h]; g = place[h]; dx = [x]
        for i in range(h): dx.append(tuple(q[0] for q in runs(dx[-1])[1:-1]))
        for i in range(h-1, -1, -1):
            R = runs(dx[i]); col = R[1][1]
            last = col if (len(w)-g) % 2 == 1 else 3-col      # letter of the last inner run
            new = J(3-last, w); start = 1+sum(w[:g])-R[0][0]
            assert new[start:start+len(dx[i])] == dx[i]
            w = new; g = start
        assert w == big and g == s
        tested += 1
    # loss at the ends: images of a block of 41 sites at level 5, window as tight as possible
    lev = 5; m = len(rows[lev])
    for _ in range(12):
        y0 = random.randrange(m-41); lo, hi = y0, y0+41
        L = [(lo, hi)]
        for i in range(lev-1, -1, -1):
            lo, hi = 1+sum(rows[i+1][:lo]), 1+sum(rows[i+1][:hi]); L.append((lo, hi))
        L.reverse()                   # L[i] = image in rows[i]
        a0 = L[0][0]-random.randrange(4); b0 = L[0][1]+random.randrange(4)
        a0 = max(a0, 0); b0 = min(b0, len(big)); x = big[a0:b0]; p = a0
        for i in range(lev):
            R = runs(x); end = p+R[0][0]; pos = 1; g = 0
            while pos < end: pos += rows[i+1][g]; g += 1
            x = tuple(q[0] for q in R[1:-1]); p = g
            worst = max(worst, p-L[i+1][0], L[i+1][1]-(p+len(x)))
assert worst <= 4
assert math.log(1.500025)/math.log(1.499975)-1 < 1/12000 and math.log(1.50004)/math.log(1.49996)-1 < 1/7600
assert math.log(5/3)/12000 < 5e-5
print("11 Section 4.6: record and start recovered from", tested, "windows; largest loss at an end:", worst, "(proved: 4)")
print("12 constant c of the proof for h = 27: about %.0e" % c)
