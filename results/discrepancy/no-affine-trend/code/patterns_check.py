"""Checks for Section 6 of NOTE.md (pattern counts): exact table of Lemma 6.1, Lemma 6.2, control words. Integer arithmetic except the fits. No proof step uses them."""
import numpy as np
def kol(N):
    w=[1,2,2]; i=2
    while len(w)<N:
        w.extend([1+(i%2)]*w[i]); i+=1      # run i+1 has letter 1 for even i
    return np.array(w[:N],dtype=np.int64)
W=['11','12','21','22','112','121','122','211','212','221']
AB={'11':(-1,-.5,2),'112':(-1,-.5,2),'211':(-1,-.5,2),'22':(1,-.5,-1),'122':(1,-.5,-1),'221':(1,-.5,-1),
    '12':(0,.5,0),'21':(0,.5,0),'121':(-1,1,1),'212':(1,1,-2)}
def counts(x):
    N=len(x); n=np.arange(1,N+1); P=x.cumsum()
    R=1+np.r_[0,(x[1:]!=x[:-1]).cumsum()]
    C={}; e={}
    for w in W:
        k=len(w); m=np.ones(N-k+1,bool)
        for t in range(k): m&=(x[t:N-k+1+t]==int(w[t]))
        end=np.zeros(N,np.int64); end[k-1:]=m; e[w]=end; C[w]=end.cumsum()
    return n,P,R,C,e
def fit(f,n):
    w=1.0/n; w/=w.sum(); nb=(w*n).sum(); fb=(w*f).sum()
    s=(w*(n-nb)*(f-fb)).sum()/(w*(n-nb)**2).sum()
    return (w*(f-fb-s*(n-nb))**2).sum()**.5
N=2**21; x=kol(N); n,P,R,C,e=counts(x)
r2=R//2; r1=(R+1)//2
ex={'11':2*n-P-r1,'22':P-n-r2,'12':r2,'21':r1-1}
ex['112']=ex['11']-e['11']; ex['211']=ex['11']; ex['122']=ex['22']; ex['221']=ex['22']-e['22']
ex['121']=2*r2-P+n-e['12']; ex['212']=2*r1+P-2*n-1-e['21']
for w in W:
    assert (C[w]==ex[w]).all()
    A,B,c=AB[w]; d=C[w]-A*P-B*R-c*n
    print(w,(A,B,c),'exact ok; remainder in [%g,%g]'%(d.min(),d.max()))
assert all(not ((x[:-2]==a)&(x[1:-1]==a)&(x[2:]==a)).any() for a in (1,2))
j=R; th=P[j-1]-n; assert set(np.unique(th))=={0,1}; print('P(R(n))-n in {0,1} for n <=',N)
def show(name,x):
    n,P,R,C,e=counts(x); print(name); 
    for M in (2**12,2**16,2**20):
        print('  N=2^%d'%np.log2(M),'P %.2f'%fit(P[:M],n[:M]),*['%s %.2f'%(w,fit(C[w][:M],n[:M])) for w in W])
show('K',x)
f=np.array([1]);g=np.array([1,2])           # Fibonacci word, 1 frequent
while len(g)<2**20: f,g=g,np.r_[g,f]
show('Fibonacci (Sturmian control)',g[:2**20])
k=np.arange(1,2**19+1); band=(np.floor(np.log2(k)/2).astype(int))%2   # constant on [4^i,4^(i+1))
y=[]
for t in band+1: y+=[2,2]+[1]*int(t)
show('22 1^a, a in {1,2} constant on bands (control 2)',np.array(y[:2**20]))
y=np.array([[1,1,2],[1,2,2]])[band].ravel()
show('blocks 112/122 constant on bands (control 3)',y[:2**20])
