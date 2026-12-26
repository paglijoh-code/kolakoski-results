"""Exact integer check of the six-phase table for b = 16(2k+1), for every k >= 0 at once. The table is made here.
Digits: 0 is the letter 1, 1 is the letter b."""
from functools import lru_cache

DIRECTIVE=(0,0,0,1,0,1)
SIZE=(100,99,124,103,95,120)
ORDER=(1,4,5,0,3,2)
D=15

def seed(i,h):
    return (i,DIRECTIVE[(i-1)%6],sum(DIRECTIVE[(i+j)%6]<<j for j in range(h)))

def generate():
    # Only a way to name the states. All properties will be checked on the maps.
    @lru_cache(None)
    def step(m,a,d):
        if d==0:return 0
        u=m>>1
        for _ in range(16 if a else 1):
            u=step(u,m&1,d-1)
        return 2*u+1-(m&1)
    def children(t,d,n):
        i,a,m=t
        u,c=m>>1,m&1
        for _ in range(n if a else 1):
            yield ((i+1)%6,c,u)
            u=step(u,c,d-1)
    states={seed(i,D+32) for i in range(6)}
    for d in range(D+32,D,-1):
        states={y for t in states for y in children(t,d,16)}
    def shorten(t):
        i,a,m=t
        return i,a,m%(1<<(D-1))
    back={shorten(t):t for t in states}
    assert len(back)==len(states)
    assert tuple(sum(t[0]==i for t in states) for i in range(6))==SIZE
    U,V={},{}
    for t in states:
        w=[back[y] for y in children(t,D,32)]
        U[t],V[t]=w[:16],w[16:]
    return U,V

def structure(U,V):
    colour={}
    pairs=set()
    for t,w in U.items():
        i,a,m=t
        assert (len(w),len(V[t]))==((16,16) if a else (1,0))
        block=w+V[t]+w if a else w
        assert all(y in U and y[0]==(i+1)%6 and y[1]==m%2 for y in block)
        colour[t]=m%2
        pairs.update(zip(block,block[1:]))
    for i in range(6):
        assert U[seed(i,D)][0]==seed((i+1)%6,D)
    while True:
        more={(U[x][-1],U[y][0]) for x,y in pairs}
        if more<=pairs:break
        pairs.update(more)
    assert all(colour[x]!=colour[y] for x,y in pairs)
    print('legal pairs',*[sum(x[0]==i for x,y in pairs) for i in range(6)])
    support={t:{t} for t in U}
    for _ in range(30):
        support={t:set().union(*(support[x] for x in w)) for t,w in U.items()}
    assert all(len(support[t])==SIZE[t[0]] for t in U)
    print('all six 30-step matrices positive')

def returns(U,V):
    fails=[]
    for parity in (0,1):
        val={t:1 for t in U}
        first={}
        for h in range(1,len(U)+1):
            val={t:sum(val[x] for x in (V[t] if parity and t[1] else U[t]))%2
                 for t in U}
            for t in U:
                if t[1] and val[t]:first.setdefault(t,h)
        assert set(first.values())=={9}
        assert [sum(t[0]==i for t in first) for i in range(6)]==[0,8,0,0,4,0]
        fails.append(set(first))
    assert fails[0]==fails[1]
    print('long symbols',sum(t[1] for t in U),'nonreturns',len(first),'first odd length at step 9')
    return fails[0]

def mul(p,q):
    z=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):z[i+j]+=a*b
    return z

def compare(U,V):
    def step(v):
        def total(w):return list(map(sum,zip(*(v[x] for x in w))))
        out={}
        for t,w in U.items():
            p=total(w)
            q=total(V[t]+w) if t[1] else [0]*len(p)
            out[t]=[x+y for x,y in zip(p+[0],[0]+q)]
        return out
    n={t:[1] for t in U}
    z={t:[t[1]] for t in U}
    for _ in range(42):n,z=step(n),step(z)
    for i,j in zip(ORDER,ORDER[1:]):
        a,b=seed(i,D),seed(j,D)
        denom=[x+y for x,y in zip(n[a],n[b])]
        numer=[x+y for x,y in zip(z[a],z[b])]
        for t in U:
            if t[0] not in (i,j):continue
            p,q=mul(n[t],numer),mul(z[t],denom)
            if t[0]==j:p,q=q,p
            assert p[0]>q[0] and all(x>=y for x,y in zip(p,q))
        print('frequency order',i,'<',j)
    for t in U:
        p,q=n[t],[2*x for x in z[t]]
        if t[0] in (2,3):p,q=q,p
        assert p[0]>q[0] and all(x>=y for x,y in zip(p,q))
    print('phases 2 and 3 above half, others below')

def example(U,fail):
    def step(v):return {t:sum(v[y] for y in w) for t,w in U.items()}
    n={t:1 for t in U}
    z={t:t[1] for t in U}
    r={t:int(t in fail) for t in U}
    for _ in range(120):n,z,r=step(n),step(z),step(r)
    for i in range(6):
        def digits(a,b):
            v={10**12*a[t]//b[t] for t in U if t[0]==i}
            assert len(v)==1
            return v.pop()
        print(i,'trillionths of 16 frequency, nonreturn and return shares',
              digits(z,n),digits(r,z),digits({t:z[t]-r[t] for t in U},z))

if __name__=='__main__':
    U,V=generate()
    structure(U,V)
    fail=returns(U,V)
    compare(U,V)
    example(U,fail)
