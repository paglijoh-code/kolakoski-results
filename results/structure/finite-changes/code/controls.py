"""Controls for Theorem D: (a) {1,3}: long repeats of small gap, and the pairs grown from 113/311;
(b) characteristic Sturmian (Fibonacci) pair: d_n vanishes."""
from collections import Counter
def ex(w,c): return ''.join('13'[(c+i)%2]*int(a) for i,a in enumerate(w))
def count(X,Y,L,q,n):
    c=Counter(X[L+i:L+i+n] for i in range(-n+1,q)); c.subtract(Y[L+i:L+i+n] for i in range(-n+1,q))
    v=c.values(); return sum(t==1 for t in v),sum(t==-1 for t in v),max(map(abs,v))
# (a)
A=u=v=B=None; st=('','113','311','')
def step(st,c):
    A,u,v,B=st; k=(c-len(A))%2; x=ex(A+u+B,k); y=ex(A+v+B,k)
    a=sum(map(int,A)); b=a+sum(map(int,u)); assert sum(map(int,u))==sum(map(int,v))
    return (x[:a+1],x[a+1:b-1],y[a+1:b-1],x[b-1:])
for j in range(9): st=step(st,int(j==0))
A,u,v,B=st; print('{1,3}: span',len(u),'flanks',len(A),len(B))
W=A+u+B
best={}
for p in range(1,len(W)//2):
    r=m=0
    for t in range(len(W)-p):
        r=r+1 if W[t]==W[t+p] else 0
        m=max(m,r)
    if p-m<=24: best[p]=m
print('{1,3}: (period, longest repeat) with gap<=24, last ones',sorted(best.items())[-6:])
st=('','113','311','')
for j in range(8):
    st=step(st,int(j==0)); A,u,v,B=st
    N=min(len(A),len(B))
    row=[(n,)+count(A+u+B,A+v+B,len(A),len(u),n)+(n+len(u)-1,) for n in (10,20,40,80,160) if n<=N]
    print('{1,3} span',len(u),'(n,+1,-1,max,n+s-1):',row)
# (b)
a,b='0','01'
while len(b)<3000: a,b=b,b+a
f=b; X=f[:1500][::-1]+'01'+f[:1500]; Y=f[:1500][::-1]+'10'+f[:1500]
A,u,v,B=step(('','113','311',''),1)
for j in range(8): A,u,v,B=step((A,u,v,B),0)
print('{1,3} span',len(u),': max |d_n| for all n<=',min(len(A),len(B)),':',max(count(A+u+B,A+v+B,len(A),len(u),n)[2] for n in range(1,min(len(A),len(B))+1)))
print('Fibonacci pair: max |d_n|, n<=200:',max(count(X,Y,1500,2,n)[2] for n in range(1,201)))
