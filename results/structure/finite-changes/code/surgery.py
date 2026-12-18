from itertools import product
from collections import Counter

def W(n):
    return [''.join(a) for a in product('12', repeat=n)
            if not ('111' in ''.join(a) or '222' in ''.join(a))]

def expand(w, c):
    return ''.join(str(1+((c+i)%2))*int(a) for i,a in enumerate(w))

def step(state, c):
    x,y = (expand(w,c) for w in state)
    return (x[1:-1],y[1:-1]), (len(x)-2,len(y)-2)

def core():
    short = sum([W(n) for n in range(1,9)],[])
    V = {(x,y) for x in short for y in short
         if len(x)%2==len(y)%2 and x[0]!=y[0] and x[-1]!=y[-1]}
    initial = len(V)
    while True:
        G = {v:[] for v in V}
        for v in V:
            for c in (0,1):
                z,ab = step(v,c)
                if min(ab)>0 and z in V:
                    G[v].append((c,z))
        U = {v for v in V if G[v]} & {z for v in V for c,z in G[v]}
        if V==U:
            break
        V=U
    assert all(len(G[v])==1 for v in V)
    assert sorted(G[v][0][1] for v in V)==sorted(V)
    print("initial, core",initial,len(V))
    return {v:G[v][0] for v in V}

def classify():
    G=core()
    records=[]
    def exits(seed,path,state,choices):
        for c in choices:
            z,ab=step(state,c)
            a,b=ab
            assert z not in G
            new=path+str(c)
            records.append((seed,new,a,b,z))
            if (a-b)%2==0:
                assert min(a,b)>0
                assert z[0][0]!=z[1][0] and z[0][-1]!=z[1][-1]
                exits(seed,new,z,[0,1])
    for v in sorted(G):
        c,z=G[v]
        print(*v,c,*z)
        records.append((v,"",len(v[0]),len(v[1]),v))
        exits(v,"",v,[1-c])
    assert len({r[:2] for r in records})==len(records)
    return records

def report(R):
    fixed=[r for r in R if r[2]==r[3]]
    def signs(r):
        x,y=r[-1]
        return y.count('2')-x.count('2')
    def hamming(r):
        x,y=r[-1]
        return sum(a!=b for a,b in zip(x,y))
    print("ordered counts by exit depth")
    for d in range(1+max(len(r[1]) for r in R)):
        a=[r for r in R if len(r[1])==d]
        f=[r for r in a if r[2]==r[3]]
        print(d,len(a),len(f))
    print("all, equal alignment",len(R),len(fixed))
    print("absolute lag",sorted(Counter(abs(r[2]-r[3]) for r in R).items()))
    print("signed lengths",min(min(r[2:4]) for r in R),
          max(max(r[2:4]) for r in R))
    print("Hamming",sorted(Counter(map(hamming,fixed)).items()))
    print("change in twos",sorted(Counter(map(signs,fixed)).items()))
    for key in (lambda r:r[2],hamming):
        v=max(fixed,key=key)
        print("witness",*v[0],v[1],*v[-1],v[2],hamming(v))
    assert all(r[2]==r[3] and r[-1][0]==r[-1][1][::-1] and signs(r)==0
               for r in fixed if not r[1])

if __name__=="__main__":
    report(classify())

def oddstep(w,c):
    return ''.join('13'[(c+i)%2]*int(a) for i,a in enumerate(w))[1:-1]

u,v = '113','311'
assert (oddstep(u,0),oddstep(v,0))==(v,u)
sizes=[]
for j in range(8):
    assert u==v[::-1] and u[0]!=v[0]
    sizes.append(len(u))
    u,v = oddstep(u,int(j==0)),oddstep(v,int(j==0))
print("odd control",sizes)
