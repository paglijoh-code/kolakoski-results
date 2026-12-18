from pathlib import Path
from fractions import Fraction as Q
def lines(f):
    return [t.split() for t in Path(f).read_text().splitlines()[1:]]
def tile(x):
    row=[2]
    rows=[]
    for a in x:
        rows.append(row)
        row=[1+((j+a)&1) for j,w in enumerate(row) for _ in range(w)]
    u=[1]*len(row);l=[i-1 for i in row]
    size=sum(row)
    D=1
    for r in rows[::-1]:
        D*=3
        v,w=[],[]
        i=0
        for a in r:
            v.append(min(D,2*sum(u[i:i+a])))
            w.append(max(D*(a-1),2*sum(l[i:i+a])))
            i+=a
        assert i==len(u)
        u,l=v,w
    return l[0],u[0],size
A={tuple(map(int,t[:2])):list(map(int,t[2:])) for t in lines('mass95.log')}
for k in [13,14]:
    v=[tile(map(int,bin(i)[2:].zfill(k))) for i in range(1<<k)]
    for h,s in A:
        if k!=h:continue
        hit=[size for l,u,size in v if 100*l>=s*u]
        assert [len(hit),sum(hit),3**(k+1)]==A[k,s]
print('literal target check passed')
for s,m in [(301,183),(321,84),(331,43),(341,14),(351,6)]:
    _,a,b=A[20,s]
    # Conditional probability <= 2 D (s/100 - 1/2) / .01 times block power
    assert 2*(s-1)*(s-50)*10**m*(b-a)**(1000000//21)<100*b**(1000000//21)
    print('D',Q(s-1,100),'probability < 10^-',m)
x=lines('ring95.log')
assert lines('previous44.log')==x[:44] and lines('spine95.log')==x[:66]
for n,t in enumerate(x,1):
    h,N,u,l=map(int,t[:4])
    assert h==n and u==3**n and ((l>3*u)==(n>=71))
    if n<=19:assert (l,u)==tile([1]*n)[:2]
print('K logs agree, first crossing',len(x))
def size(a,i):
    w=[a]
    for j in range(8):
        w=[1+(((i>>j)^k)&1) for k,m in enumerate(w) for _ in range(m)]
    return len(w)
assert max(size(a,i) for a in (1,2) for i in range(256))==50
assert 50**8*128<2**64
assert 3**71*sum(50**t*2**i/Q(3,2)**(8*t+i) for t in range(9) for i in range(8))<2**128
print('width checks passed')
