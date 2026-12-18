from fractions import Fraction as F
from math import sqrt

# A nonreversible chain. Rows are old states, columns are new states.
P=[[F(v,10) for v in r] for r in [[5,4,1],[2,1,7],[1,6,3]]]
p=[[F(15,20),F(4,20),F(1,20)]]
E=range(3)
for _ in range(40):
    u=p[-1]
    p.append([sum(u[x]*P[x][y] for x in E) for y in E])

def H(n):
    return sum((sqrt(p[n+1][x])-sqrt(p[n][x]))**2 for x in E)
def back(s,x,y):
    return p[s][x]*P[x][y]/p[s+1][y]

count=0
for s in range(1,17):
    for j in range(16):
        h=s+j
        defect=0.
        for y in E:
            v=[sqrt(back(h,x,y)/back(s,x,y)) for x in E]
            w=[sqrt(back(h+1,x,y)/back(s,x,y)) for x in E]
            assert abs(sum(float(back(s,x,y))*v[x]**2 for x in E)-1)<1e-13
            loss=sum(float(back(s,x,y))*(v[x]-w[x])**2 for x in E)
            defect+=sqrt(p[h+1][y]*p[h+2][y])*loss
        assert abs(defect-(H(h)-H(h+1)))<1e-13
        count+=1
print("backward checks",count)
# Finite nonnegative sequences for the two deterministic estimates.
for power in (5,8,11):
    N=2**power
    d=[0]+[(1+(i*131%257))/(i+5)**4 for i in range(1,N+1)]
    tail=0.
    a=0.
    energy=0.
    for i in range(N,0,-1):
        tail+=sqrt(d[i])
        a+=tail*tail
        energy+=i*i*d[i]
    assert a<=6*energy
    A=[sqrt(1+j%3)/(j+1) for j in range(power+1)]
    B=[sum(2**(-(k-j)/2)*A[k] for k in range(j,power+1))
       for j in range(power+1)]
    assert sum(x*x for x in B)<=12*sum(x*x for x in A)
    print("deterministic",N,"ok")
# Escape example. Adjacent Hellinger losses in a truncated product.
def prob(i):
    return .5+.125/sqrt(i+1)
for n in (100,1000,10000):
    defect=0.
    for j in range(n,100*n):
        a,b=prob(j),prob(j+1)
        defect+=(sqrt(a)-sqrt(b))**2+(sqrt(1-a)-sqrt(1-b))**2
    print("sum of factor losses times n^2",n,"%.7f"%(n*n*defect))
