"""Exact integer check of the table for b = 16k, for every k >= 1 at once."""
from pathlib import Path

def read():
    code,images={},{}
    for line in Path(__file__).with_name('table.txt').read_text().splitlines():
        i,x,c,w=line.split()
        i=int(i)
        assert i in range(3) and c in ('1','b') and len(x)==1
        assert (i,x) not in code and len(w)==(16 if c=='b' else 1)
        code[i,x]=int(c=='b')
        images[i,x]=[((i+1)%3,y) for y in w]
    assert [sum(t[0]==i for t in code) for i in range(3)]==[35,44,37]
    return code,images

def closure(code,images):
    colour={}
    edges=set()
    for t,w in images.items():
        assert len({code[y] for y in w})==1
        colour[t]=code[w[0]]
        edges.update(zip(w,w[1:]))
        if code[t]:edges.add((w[-1],w[0]))
    for i in range(3):
        assert images[i,'a'][0]==((i+1)%3,'a')
        assert colour[i,'a']==int(i==2)
    while True:
        more={(images[x][-1],images[y][0]) for x,y in edges}
        if more<=edges:break
        edges.update(more)
    assert all(colour[x]!=colour[y] for x,y in edges)
    print('adjacencies',*[sum(x[0]==i for x,y in edges) for i in range(3)])
    sets={t:{t} for t in code}
    for _ in range(15):
        sets={t:set().union(*(sets[y] for y in w)) for t,w in images.items()}
    assert all(sets[t]=={x for x in code if x[0]==t[0]} for t in code)
    print('all three 15-step matrices positive')

def product(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):r[i+j]+=x*y
    return r

def positive(p,q):
    return p[0]>q[0] and len(p)==len(q) and all(x>=y for x,y in zip(p,q))

def compare(code,images):
    # Polynomials in k-1. A long image contributes k copies.
    def step(v):
        out={}
        for t,w in images.items():
            p=list(map(sum,zip(*(v[y] for y in w))))
            out[t]=[a+code[t]*b for a,b in zip(p+[0],[0]+p)]
        return out
    n={t:[1] for t in code}
    z={t:[code[t]] for t in code}
    for _ in range(15):n,z=step(n),step(z)
    checks=0
    for x in code:
        for y in code:
            if (x[0],y[0]) in ((1,0),(0,2)):
                assert positive(product(z[y],n[x]),product(z[x],n[y]))
                checks+=1
    print('strict ordered comparisons',checks)
    for t in code:
        twice=[2*a for a in z[t]]
        if t[0]==2:assert positive(twice,n[t])
        else:assert positive(n[t],twice)
    print('strict comparison with one half',len(code))

def example(code,images):
    n={t:1 for t in code}
    z=code.copy()
    for _ in range(99):
        n={t:sum(n[y] for y in w) for t,w in images.items()}
        z={t:sum(z[y] for y in w) for t,w in images.items()}
    for i in range(3):
        values=[10**12*z[t]//n[t] for t in code if t[0]==i]
        assert min(values)==max(values)
        print('b=16, phase',i,'floor(10^12 frequency)',values[0])

if __name__=='__main__':
    codes,rules=read()
    closure(codes,rules)
    compare(codes,rules)
    example(codes,rules)
