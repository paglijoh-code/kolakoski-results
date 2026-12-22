"""Checks of finite statements in Section 5 of NOTE.md (one logarithm). One core, a few seconds. No step of the proof rests on this."""
import math, random
import numpy as np
random.seed(1)

def kol(n):
    k=[1,2,2]; i=2; c=1
    while len(k)<n:
        k+= [c]*k[i]; c=3-c; i+=1
    return k[:n]

N=5_000_000
K=np.array(kol(N),dtype=np.int64)              # K[i-1] is letter i
P=np.concatenate([[0],np.cumsum(K)])           # P[n]

# 1. expansion: K(P(a),P(b)] from K(a,b] and parity; the two phases are complementary, sums add to 3*length
def expand(w,par):                              # par = a mod 2; run a+1 is a run of 1s iff a is even
    out=[]
    for t,x in enumerate(w): out+=[1 if (par+t)%2==0 else 2]*x
    return out
bad=0
for _ in range(2000):
    a=random.randrange(1,10**6); b=a+random.randrange(1,60)
    w=K[a:b].tolist(); e=expand(w,a%2); f=expand(w,1-a%2)
    bad+= e!=K[P[a]:P[b]].tolist() or sum(e)+sum(f)!=3*sum(w)
print("1. expansion/complement failures:",bad)

# 2. deterministic part of Lemma 5.1 (stopping), beta=3/2, H=h/2-c, on real row segments of K
beta=1.5; viol=0; runs=0; ratio=0
Hh=P-1.5*np.arange(N+1)
for n0,T,J in [(5000,1500,14),(20000,3000,12),(60000,4000,9)]:
    for c in (float(np.median(Hh[n0:n0+T])),0.0):
        for B in (4,6,10,20):
            Y=np.arange(n0,n0+T); A=np.zeros(T); tot=0.0; x=np.arange(T)
            for j in range(J):
                H=Hh[Y]-c
                U=A<=B                          # not stopped before level j
                if not U.any(): break
                yu,xu=Y[U],x[U]
                if len(yu)>1:                   # spacing (5.4)
                    d=(yu-yu[0])/beta**j-(xu-xu[0]); viol+= np.abs(d).max()>2*B+1e-9
                cj=np.minimum(np.abs(H)/beta**j,B); th=math.sqrt(B)*beta**(-j/2)
                tot+=cj[U].sum()
                big=U&(cj>th); mult={}; site=0
                q=cj*beta**j
                lo,hi=yu.min()-int(B*beta**j)-2,yu.max()+int(B*beta**j)+2
                diff=np.zeros(hi-lo+2,dtype=np.int64)
                for t in np.nonzero(big)[0]:
                    r=int(q[t]//2); viol+= (2*r+1)<q[t]/2
                    diff[Y[t]-r-lo]+=1; diff[Y[t]+r+1-lo]-=1
                m=np.cumsum(diff)[:hi-lo+1]
                viol+= m.max()>4*B              # multiplicity
                s0=max(lo,0); seg=np.abs(Hh[s0:min(hi+1,N)]-c)
                cnt=(seg>0.5*math.sqrt(B)*beta**(j/2)).sum()
                viol+= cj[big].sum()>8*B*beta**(-j)*cnt+1e-9
                A+=np.abs(H)/beta**j; Y=P[Y]
            viol+= B*(A>B).sum()>tot+1e-6; runs+=1
print("2. stopping-lemma runs:",runs,"violations:",viol)

# 3. control 22 -> 21: slope gamma, bounded error, phase means average to gamma
g=(1+math.sqrt(3))/2
L=400000; c=[1,2]; r=2                         # run lengths = the word itself; run r has 1..1 (odd) or 2,21 (even)
# start: run 1 = "1", run 2 = "21" (length 2)
c=[1,2,1]; r=3
while len(c)<L:
    l=c[r-1]; c+= ([1]*l if r%2 else [2,1][:l]); r+=1
C=np.array(c[:L]); Q=np.concatenate([[0],np.cumsum(C)])
n=np.arange(1,L//2)
print("3. control: P(P(n))=P(n)+floor(n/2):",bool((Q[Q[n]]==Q[n]+n//2).all()),
      " max|P(n)-gamma n| = %.3f"%np.abs(Q-g*np.arange(L+1)).max())
def ex2(w,par):
    out=[]
    for t,x in enumerate(w): out+= [1]*x if (par+t)%2==0 else [2,1][:x]
    return out
bad=0
for _ in range(1000):
    a=random.randrange(1,1000); b=a+random.randrange(1,80); w=C[a:b].tolist()
    bad+= sum(ex2(w,0))+sum(ex2(w,1))!=2*sum(w)+len(w)
print("   control: phase sums add to 2*len+|w| failures:",bad," 2+1/gamma-2gamma = %.1e"%(2+1/g-2*g))

# 4. constants used in Step A of Section 5.6
eps=1/50; d=math.cos(4*math.pi*eps)**2
print("4. d=%.4f  2^0.1*1.501/(2d)=%.4f (<1)"%(d,2**.1*1.501/(2*d)))
