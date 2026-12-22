"""Checks for Section 9 of NOTE.md (one logarithm for runs and word counts). One core, a few seconds. No proof step rests on this.
1. J(n) (completed runs) against R(n), and the increment rule J(i+1) - J(i) = [K_{i+1} != K_{i+2}].
2. The ten word counts and the two letter counts against s(P + bJ) + cn (or J/2): residual ranges.
3. Recurrence (9.2) for pairs of cuts followed back through ancestors (parent = J), in exact fractions.
4. Sampled fitted costs U_N(f,L) for f = P + bJ and f = J on K and on the self-reading word over {1,3}."""
import numpy as np, random
from fractions import Fraction as Fr
def word(a,b,n):
    s=[a]+[b]*b if a==1 else [a]*a; i=2 if a==1 else 1; c=a if a==1 else b
    while len(s)<n: s+= [c]*s[i]; c=a+b-c; i+=1
    return np.array(s[:n],dtype=np.int64)
n=2**21
K=np.r_[0,word(1,2,n+2)]                        # K[1..]
P=np.cumsum(K)[:n+1]; idx=np.arange(n+1)
J=np.searchsorted(P,idx,side='right')-1        # max{j : P(j) <= n}
R=np.searchsorted(P,idx,side='left')           # min{j : P(j) >= n}
print("1. J in {R-1, R}:",bool(((R-J>=0)&(R-J<=1)).all()),
      " J(i+1)-J(i) = [K_{i+1} != K_{i+2}]:",bool((np.diff(J)[:n-2]==(K[1:n-1]!=K[2:n])).all()))
def count(w):
    L=len(w); hit=np.zeros(n+1,bool); hit[L:]=True
    for t,a in enumerate(w): hit[L:]&=K[1+t:n+2-L+t]==a
    return np.cumsum(hit)
table=[('1',-1,0,2),('2',1,0,-1),('11',-1,Fr(1,2),2),('112',-1,Fr(1,2),2),('211',-1,Fr(1,2),2),('22',1,Fr(-1,2),-1),('122',1,Fr(-1,2),-1),
       ('221',1,Fr(-1,2),-1),('121',-1,-1,1),('212',1,1,-2)]
for w,s,b,c in table:
    C=count(tuple(int(t) for t in w)); r=2*C-2*s*P-int(2*s*b)*J-2*c*idx
    print("2. %-4s = %+d(P %+s J) %+d n + r,  r in [%s, %s]"%(w,s,b,c,Fr(int(r.min()),2),Fr(int(r.max()),2)))
for w in ('12','21'):
    C=count(tuple(int(t) for t in w)); r=2*C-J
    print("2. %-4s = J/2 + r,  r in [%s, %s]"%(w,Fr(int(r.min()),2),Fr(int(r.max()),2)))
random.seed(3); bad=0; dmax=0
for _ in range(20000):
    beta=random.choice([Fr(1499,1000),Fr(3,2),Fr(1501,1000)]); b=Fr(random.randint(-100,100),100); rho=b/beta; alpha=beta+b/beta
    y=random.randrange(10**5,n-4000); y2=y+random.randrange(1,3000)
    G=lambda u:int(P[u])+b*int(J[u])-alpha*u            # a height with the increments of the transfer identity (Section 9.2) along K
    chain=[(y,y2)]
    for _ in range(12): chain.append((int(J[chain[-1][0]]),int(J[chain[-1][1]])))
    chain=chain[::-1]                               # ancestors first; level j+1 is the child of level j
    D=[v-u for u,v in chain]; E=[int(P[v])-int(P[u])-beta*(v-u) for u,v in chain]
    d=[D[j+1]-beta*D[j]-E[j] for j in range(len(D)-1)]; dmax=max(dmax,max(abs(t) for t in d))
    for j in range(1,len(D)):
        g=G(chain[j][1])-G(chain[j][0]); bad+= E[j]!=rho*E[j-1]+g+rho*d[j-1]
print("3. recurrence (9.2): 20000 pairs x 12 levels, violations:",bad,", max |d_j| =",dmax)
rng=np.random.default_rng(1)
def cost(f,N,L,M=10000):
    i=rng.integers(1,N+1,M); l=rng.integers(1,L+1,M); df=(f[i+l]-f[i]).astype(float)
    a0=np.median(df/l); grid=a0+np.linspace(-1,1,101)*min(.05,40/L)
    return min(np.log(2+abs(df-a*l)).mean() for a in grid)
for name,(x) in (('K',K[1:]),('{1,3}',word(1,3,n+2))):
    Q=np.r_[0,np.cumsum(x)][:n+1]; JJ=np.searchsorted(Q,idx,side='right')-1
    out=[]
    for N,L in ((2**10,2**8),(2**14,2**12),(2**20,2**18)):
        out.append(' '.join('%.2f'%cost(Q+b*JJ if b is not None else JJ.astype(float),N,L) for b in (0,.5,-.5,1,-1,None)))
    print("4. %-5s costs for P, P+J/2, P-J/2, P+J, P-J, J at (N,L)=(2^10,2^8),(2^14,2^12),(2^20,2^18):"%name,' | '.join(out))
