#!/usr/bin/env python3
"""Fixed leaves.  Part 1: exact enumeration of G_n, n <= 6 (Theorem C, the law of F_n, the survivor pair law).
Part 2: a recursion on the coordinates (chi, d), in floating point (Lemmas 3-5, Theorems D and F).
Needs NumPy."""
from itertools import product
from collections import Counter
from fractions import Fraction as Fr
import numpy as np, sys
def g(c,b):
    if not b: return b
    u=b[1:]
    for _ in range(c): u=g(1+b[0],u)
    return (1-b[0],)+u
def image(n):
    V=list(product((0,1),repeat=n)); ix={v:i for i,v in enumerate(V)}
    gens=[tuple(ix[g(c,v)] for v in V) for c in (1,2)]
    e=tuple(range(len(V))); seen={e}; fr=[e]
    while fr:
        nx=[]
        for x in fr:
            for s in gens:
                y=tuple(s[i] for i in x)
                if y not in seen: seen.add(y); nx.append(y)
        fr=nx
    return V,seen
print("PART 1: enumeration. joint[k][f] = #{(g, ordered fixed pair) : split depth k, F(g)=f}")
enum={}; EF={}
for n in range(1,7):
    V,G=image(n); N=len(G); J=[Counter() for _ in range(n)]; H=Counter()
    for x in G:
        fx=[i for i,a in enumerate(x) if i==a]; f=len(fx); H[f]+=1
        # pairs split at depth k: group fixed leaves by prefixes
        for k in range(n):
            c=Counter(i>>(n-1-k) for i in fx)
            t=sum(2*c[2*p]*c[2*p+1] for p in range(1<<k))
            if t: J[k][f]+=t
    enum[n]=(N,J); EF[n]=(N,H)
    tot=[Fr(sum(j.values()),N) for j in J]
    print(f"n={n} |G_n|={N} law of F: {dict(sorted(H.items()))}")
    print("   E #pairs by split depth k=0..n-1:",[str(t) for t in tot],"sum",sum(tot),"4n-5 =",4*n-5)
    if n>=2: assert tot==[4]*(n-2)+[2,1] and sum(tot)==4*n-5 and sum(f*c for f,c in H.items())==N
    if n>=2:
        assert [Fr(sum(f*c for f,c in j.items()),N) for j in J]==[16*(2*n-k-4) for k in range(n-2)]+[8*(n-1),4*(n-1)]
        sv=[Fr(sum(Fr(c,f*(f-1)) for f,c in j.items()))/(N-H[0]) for j in J]; assert sum(sv)==1
        print("   survivor pair law, Pr(D=k):",[str(t) for t in sv]," Pr(D/n >= 1/2) = %.4f"%float(sum(sv[-(-n//2):])))
    print("   mixed: E[F * #pairs_k] =",[str(Fr(sum(f*c for f,c in j.items()),N)) for j in J])
def q_enum(n,k,s):
    N,J=enum[n]; return sum(c*np.exp(-s*f) for f,c in J[k].items())/N

print("PART 2: recursion on (chi,d)")
def mean(T):    # Haar mean of a function supported on alpha=0; T indexed [chi,d] mod M, same parity only
    M=T.shape[0]
    if M==1: return T[0,0]/2
    return (T[0::2,0::2].mean()+T[1::2,1::2].mean())/4
def hat(T): # conditional expectation given d (alpha=0)
    M=T.shape[0]
    if M==1: return T[0,:].copy()
    r=np.empty(M); r[0::2]=T[0::2,0::2].mean(0); r[1::2]=T[1::2,1::2].mean(0); return r
def conv(X,Y):  # C[chi(u),chi(v)] = average over delta = chi(u) mod 2 of X[bu,delta] Y[bv,-delta]
    M=X.shape[0]; Yr=Y[:,(-np.arange(M))%M]
    if M==1: return X@Yr.T
    C=np.zeros((M,M))
    for p in (0,1): C[p::2,p::2]=X[p::2,p::2]@Yr[p::2,p::2].T/(M//2)
    return C
def lift(C,zero):
    M=C.shape[0]; b=np.arange(2*M); B,D=np.meshgrid(b,b,indexing='ij')
    ok=(B%2==0)&(D%2==0)
    out=np.full((2*M,2*M),zero); out[ok]=C[((3*B[ok]-D[ok])//2)%M,((3*B[ok]+D[ok])//2)%M]; return out
def shrink(Ts):
    while Ts[0].shape[0]>=4:
        h=Ts[0].shape[0]//2
        if all(np.abs(T-T[np.ix_((np.arange(2*h)+a)%(2*h),(np.arange(2*h)+c)%(2*h))]).max()<1e-12 for T in Ts for a,c in((h,0),(0,h))):
            Ts=[T[:h,:h] for T in Ts]
        else: break
    return Ts
def run(s,n,verbose=False):
    e=np.full((1,1),np.exp(-2*s)); m=np.full((1,1),2*np.exp(-2*s)); Q=[np.full((1,1),2*np.exp(-2*s))]
    # level 1: F=2 when alpha=0; one split at depth 0
    p=[1-np.exp(-s),0.5*(1-np.exp(-2*s))]; mu=[np.exp(-s),mean(m)]; q=[None,[mean(Q[0])]]
    worst=0; low=np.inf
    for j in range(1,n):
        C=lambda X,Y: conv(X,Y)
        ne=lift(C(e,e),1.0); nm=lift(C(m,e)+C(e,m),0.0)
        nQ=[lift(2*C(m,m),0.0)]+[lift(C(x,e)+C(e,x),0.0) for x in Q]
        ts=shrink([ne,nm]+nQ); e,m,Q=ts[0],ts[1],ts[2:]
        p.append(mean(1-e)); mu.append(mean(m)); q.append([mean(x) for x in Q])
        if j>=2:   # level j+1 >= 3: Lemma 3(b),(c) and the bounds of Lemma 4
            rat=[hat(1-e).max()/(4*p[j])]+[hat(m).max()/(4*mu[j])]+[hat(Q[k+1]).max()/(4*q[j][k]) for k in range(len(Q)-1)]
            worst=max(worst,max(rat))
            if j+1<n: pass
    for j in range(3,n):
        d=p[j]-p[j+1]; assert 2*p[j]**2-1e-12<=d<=2*p[j-1]*p[j]+1e-12
        assert 4*mu[j]**2-1e-11<=q[j+1][0]<=4*mu[j-1]*mu[j]+1e-11
        for r0,r1,r2 in [(mu[j-1],mu[j],mu[j+1])]+[(q[j-1][k-1],q[j][k],q[j+1][k+1]) for k in range(1,j-2)]:
            I=r1-r2
            assert 4*p[j-1]*r1-4*r0*(p[j-1]-p[j])-1e-11<=I<=4*p[j-1]*r1+1e-11
    return p,mu,q,worst,e.shape[0]
for s in (0.03,0.2,1.0):
    p,mu,q,w,_=run(s,6)
    err=max(abs(q[n][k]-q_enum(n,k,s)) for n in range(2,7) for k in range(n))
    print(f"s={s}: recursion vs enumeration n=2..6, max difference < 1e-12: {err<1e-12}; sup ratio in domination <= 1: {w<=1+1e-12}")
print("limit check: n * max_{k<=n-3} | q_{n,k}(s/n) - 4(1+2s)^-2 (1+2(1-k/n)s)^-2 |")
for s in (0.25,1.0,4.0):
    row=[]
    for n in (6,8,10,12,14,16,18):
        p,mu,q,w,M=run(s/n,n); assert w<=1+1e-12
        row.append(n*max(abs(q[n][k]-4/(1+2*s)**2/(1+2*(1-k/n)*s)**2) for k in range(n-2)))
    print(f"s={s}: n=6,8,...,18:"," ".join(f"{x:.3f}" for x in row),f"(table size at n=18: {M})")
print("survival (eps = infinity): Lemma 4(a), Lemma 5, Theorem F")
def survival(n):
    e=np.zeros((1,1)); h=[1.0,0.5]; bad=0
    for j in range(1,n):
        e=shrink([lift(conv(e,e),1.0)])[0]; h.append(mean(1-e))
        if j+1>=4: bad+=(1-e).max()>8*h[j-1]*(1+1e-9)              # Lemma 5(a) at level j+1
        if j>=4: P=hat(1-e)[0::2]; bad+=(4*h[j]-P).max()>16*h[j-2]*h[j]*(1+1e-9) or (4*h[j]-P).min()<-1e-12   # (b)
    return h,bad
h,bad=survival(14); assert bad==0 and abs(h[6]-1023/16384)<1e-14
for j in range(3,14): assert 2*h[j]**2-1e-13<=h[j]-h[j+1]<=2*h[j-1]*h[j]+1e-13
print("Pr(F_7=0) = 31730273/2^25:",abs(1-h[7]-31730273/2**25)<1e-13)
print("1/Pr(F_n>0) - 2n - 2 log n, n=6,8,...,14:"," ".join("%.4f"%(1/h[n]-2*n-2*np.log(n)) for n in range(6,15,2)))
print("ALL CHECKS PASSED")
