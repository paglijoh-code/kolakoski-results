"""The odd-odd fixed-point control, including the transient unary letter."""
from fractions import Fraction as Q
from itertools import product
X=(3,1)
def tau(s):
    a,b=s
    return [(1+2*b,b^(i%2)) for i in range(a)]
def expand(rows,remove=False):
    new={}
    for s,num in rows.items():
        for t in tau(s):new[t]=new.get(t,0)+num
    if remove: new.pop(X,None)
    return new
x=y={X:1}
print('h N f b')
for j in range(1,15):
    x=expand(x);y=expand(y)
    f=y.pop(X,0)
    assert f=={1:2,3:1}.get(j,0)
    assert sum(y.values())=={1:1,2:3}.get(j,2)
    print(j,sum(x.values()),f,sum(y.values()))
q=Q(59999,40000)
assert q**46>125853400
assert Q(1,q**46)<Q(7946,10**12)
print('ratio bound %.10f, reciprocal %.13g'%(q**46,1/q**46))
# Test the pivot formula with both choices of the free bit, all small words.
def run(u,c):return [1+(c+i)%2 for i,x in enumerate(u) for _ in range(x)]
cnt=0
for n in range(2,13,2):
    for w in product([1,2],repeat=n):
        if sum(w)%2:continue
        for s in (0,1):
            obs=len(run(run(run(w,s),0),0))%2
            want=(sum(run(w,0)[::2])+s*(sum(w)//2))%2
            assert obs==want
            cnt+=1
print('pivot checks',cnt)
