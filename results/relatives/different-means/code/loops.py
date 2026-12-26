"""Exact integer check of the two loops of 18 steps for b = 16k, for every k >= 1 at once.
Digits: 0 is the letter 1, 1 is the letter b. ROOT lists the 44 states in hexadecimal."""
from itertools import product

ROOT={format(int(w,16),'08b') for w in """
02 03 04 05 08 0c 10 14 1a 1b 1c 1d 24 2c 34 3c 44 4c 54 5c
62 63 64 65 68 6c 70 74 7a 7b 7c 7d 84 94 9c a4 ac b4 c4 d4 dc e4 ec f4
""".split()}
CONTROLS=('101011010100100100','100100100100100100')
assert len(ROOT)==44

def image(x,d):
    t=x+d
    if x[0]=='0':return [t[1:]]
    r=t[2:]
    w=[]
    for _ in range(16):
        w.append(x[1]+r)
        h=1 if x[1]=='1' else r.index('1')+2
        assert h<=len(r)
        r=r[:h].translate(str.maketrans('01','10'))+r[h:]
    assert r==t[2:]
    return w

def build(control):
    alphabet=ROOT
    loop=[]
    for d in control:
        mapping={x:image(x,d) for x in alphabet}
        for x,w in mapping.items():
            assert len(w)==(16 if x[0]=='1' else 1)
            assert all(len(y)==8 and y[0]==x[1] for y in w)
        alphabet={y for w in mapping.values() for y in w}
        loop.append(mapping)
    assert alphabet==ROOT and len(loop)==18
    return loop

def propagate(pairs,loop):
    for f in loop:
        assert all(x[1]!=y[1] for x,y in pairs)
        out={(f[x][-1],f[y][0]) for x,y in pairs}
        for w in f.values():
            out.update(zip(w,w[1:]))
            if len(w)>1:out.add((w[-1],w[0]))
        pairs=out
    return pairs

def close(loops):
    pairs=set()
    while True:
        more=set().union(*(propagate(pairs,L) for L in loops))
        if more<=pairs:break
        pairs.update(more)
    print(len(pairs),'pairs at the common boundary')

def counts(loop):
    # Entries of n and z are coefficient lists in k-1.
    n={x:[1] for x in ROOT}
    z={x:[int(x[0])] for x in ROOT}
    support={x:{x} for x in ROOT}
    for f in reversed(loop):
        def pull(v):
            out={}
            for x,w in f.items():
                p=list(map(sum,zip(*(v[y] for y in w))))
                out[x]=[a+int(x[0])*b for a,b in zip(p+[0],[0]+p)]
            return out
        n,z=pull(n),pull(z)
        support={x:set().union(*(support[y] for y in w)) for x,w in f.items()}
    assert all(v==ROOT for v in support.values())
    nums=[10**9*z[x][0]//n[x][0] for x in ROOT]
    print('positive, b=16 proportions times 10^9 in',min(nums),max(nums)+1)
    return n,z

def multiply(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):a[i+j]+=x*y
    return a

if __name__=='__main__':
    loops=list(map(build,CONTROLS))
    close(loops)
    (n0,z0),(n1,z1)=map(counts,loops)
    for x,y in product(ROOT,repeat=2):
        p=multiply(n0[x],z1[y])
        q=multiply(n1[y],z0[x])
        assert p[0]>q[0] and all(a>=b for a,b in zip(p,q))
    print(len(ROOT)**2,'strict comparisons for every k >= 1')
