from pathlib import Path
from fractions import Fraction
import sys
def expand(w,b):
    a=1+b
    t=bytearray()
    for x in w:
        t.append(a)
        if x==2:t.append(a)
        a=3-a
    return t
def direct(bits):
    rows=[bytearray([2])]
    for b in bits:rows.append(expand(rows[-1],b))
    u=[1]*len(rows[-1])
    l=[x-1 for x in rows[-1]]
    p=1
    for row in rows[-2::-1]:
        p*=3
        j=0
        v,w=[],[]
        for a in row:
            v.append(min(p,2*sum(u[j:j+a])))
            w.append(max((a-1)*p,2*sum(l[j:j+a])))
            j+=a
        assert j==len(u)
        u,l=v,w
    return l[0],u[0]
def read(s):return [list(map(int,line.split()[:-3])) for line in Path(s).read_text().splitlines()[1:]]
sp=read(sys.argv[2])
for n,a,b,i,c,d,j,l,u,h2,h3 in read(sys.argv[1]):
    assert sp[n-1][2:]==[u,l]
    def at(x):return direct([(x>>k)&1 for k in range(1,n+1)])
    assert at(i)==(a,b) and at(j)==(c,d)
    if n<=11:
        v=[at(x) for x in range(1,2**(n+1),2)]
        t=[Fraction(*z) for z in v]
        assert (min(t),max(t))==(Fraction(a,b),Fraction(c,d))
        assert (sum(z<=2 for z in t),sum(z<=3 for z in t))==(h2,h3)
print('All types through 11, both witnesses and K through',n,'agree')
w=bytearray([2])
for b in '100010110001000010001110010101010':w=expand(w,int(b))
assert len(w)==1326821
# seek small witness by beam
beam=[('',bytearray([2]))]
for h in range(1,31):
    z=[(s+str(b),expand(v,b)) for s,v in beam for b in range(2)]
    beam=sorted(z,key=lambda t:len(t[1]))[:6]
    s,v=beam[0]
    ratio=Fraction(len(w)*2**33,3**33)/Fraction(len(v)*2**h,3**h)
    if ratio>Fraction(41,10):break
print('low witness',s,len(v),'ratio >=',ratio,float(ratio))
assert ratio>Fraction(41,10)
if '--full' in sys.argv:
    targets=[]
    for i in range(1<<14):
        l,u=direct([(i>>k)&1 for k in range(14)])
        if l>3*u:targets.append(Fraction(l,u))
    q=min(targets)
    assert len(targets)==260 and q==Fraction(4782969,1586704)
    s=Fraction(3007,1000)
    assert 1-s/q>Fraction(2,1000)
    assert Fraction(2,1000)*Fraction(2,3)**17/s>Fraction(6,10**7)
    assert 15*s*Fraction(2,3)**30<Fraction(236,10**6)
    print('Targets',len(targets),'min',q,'finite constants checked')
