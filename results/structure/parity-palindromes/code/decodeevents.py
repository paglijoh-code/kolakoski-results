from collections import defaultdict, Counter
from itertools import product, groupby

def opposite(a):
    return str(3-int(a))

def language(n):
    if n <= 4:
        return {w for w in map(''.join, product('12', repeat=n))
                if '111' not in w and '222' not in w}
    q = n-1
    while q-1+(q-1)//3 >= n+1:
        q -= 1
    assert q+q//3 >= n+1 or n in [5,6]
    ans = set()
    for w in language(q):
        z = ''.join('12'[i%2]*int(a) for i,a in enumerate(w))
        for j in range(int(w[0])):
            assert len(z) >= n+j
            v = z[j:j+n]
            ans.add(v)
            ans.add(v.translate(str.maketrans('12','21')))
    return ans

def parse(x):
    return ''.join(str(len(list(g))) for k,g in groupby(x))

pairs = [('122','221'), ('11212','21211'), ('12112','21121'),
         ('112','211'), ('22121','12122'), ('12212','21221'),
         ('211211','112112'), ('221221','122122'),
         ('11221221','21121122'), ('22112112','12212211')]

def event_check(mode,n,r):
    S = language(n)
    by = defaultdict(set)
    lower = n
    for x in S:
        if mode == 'Q':
            s = [(i,str(i%2)) for i,c in enumerate(x) if c == '2']
        else:
            s = [(i,x[i]) for i in range(0,n-1,2) if x[i] != x[i+1]]
        if s[0][0]:
            continue
        lower = min(lower,len(s))
        assert len(s) >= 2*r
        t = ''.join(c for i,c in s[:2*r])
        pos = tuple(i for i,c in s[:2*r])
        z = x[:pos[-1]+(1 if mode == 'Q' else 2)]
        by[t].add((pos,z))
    cnt = Counter()
    for t,A in by.items():
        for pos,x in A:
            for q,y in A:
                dif = [i for i in range(2*r-1)
                       if pos[i+1]-pos[i] != q[i+1]-q[i]]
                if r-1 not in dif or pos[r]-pos[r-1] >= q[r]-q[r-1]:
                    continue
                assert len(dif) == 2 and pos[-1] == q[-1]
                i,j = dif
                assert i == r-1 or j == r-1
                assert pos[i] == q[i] and pos[j+1] == q[j+1]
                a = next(k for k in range(len(x)) if x[k] != y[k])
                b = max(k for k in range(len(x)) if x[k] != y[k])+1
                u,v = sorted([x[a:b],y[a:b]])
                assert a >= pos[i] and b <= pos[j+1]+(mode == 'M')
                cnt[u,v,j-i,a-pos[i]] += 1
        assert len({p for p,z in A}) == len(A)
    print(mode,n,r,len(S),lower,len(by),sum(cnt.values()))
    for k in sorted(cnt):
        print(*k,cnt[k])
    assert set((u,v) for u,v,d,a in cnt) == {
        tuple(sorted(pairs[i])) for i in ([1,3,6] if mode == 'Q' else [6,7,8,9])}

def inverse_check():
    for i,(u,v) in enumerate(pairs):
        S = language(len(u)+6)
        P = set()
        for x in S:
            if not x.startswith(u,3):
                continue
            y = x[:3]+v+x[-3:]
            if y in S:
                p = tuple(parse(w[2:-2]) for w in (x,y))
                P.add(p)
        assert len(P) == 1
        p, = P
        k = next(j for j,b in enumerate(pairs) if sorted(b) == sorted(p))
        print(i,*p,k)
        assert k < (3 if i < 6 else 6 if i < 8 else 8)
    A = pairs[:3]+[p[::-1] for p in pairs[:3]]
    for d in range(10,20):
        hits = 0
        for size in [3,5]:
            S = language(d+size+10)
            for x in S:
                for u,v in A:
                    if not x.startswith(u,5):
                        continue
                    for w,z in A:
                        if len(w) == size and x.startswith(w,5+d):
                            y = x[:5]+v+x[5+len(u):5+d]+z+x[-5:]
                            hits += (y in S)
        assert not hits
    print('forbidden start distances 10..19 verified')

if __name__ == '__main__':
    inverse_check()
    event_check('Q',122,28)
    event_check('M',188,26)
