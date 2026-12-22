#!/usr/bin/env python3
"""Finite checks for NOTE.md, Section 6 (Theorem 6.1): a literal self-reader over {1, 2, Q}, Q = 2^s+1,
with a permanent bias eta.  The rule is that of Section 6.2, started after the first 40 runs of K.
eta = p/q is handled exactly.  The theorem needs s >= 12 and |eta| <= 1e-4; the runs with s <= 6 test
the mechanism only.  Printed per (s, eta): self-reading of the whole sample, (#2 - #odd)/n, the range of
Phi at run starts, the density of Q, and the crossing rule to depth 2s+1 on the cuts whose ray is
available inside the sample.  Standard-library Python 3 only; no proof depends on this program."""
import sys
def build(s,p,q,n,l0=40):
    Q=2**s+1; G=2**(s-1)
    W=[1,2,2]; l=2; last=-10**9; phi=None
    # Phi*q = -sum_{u<j} ((-1)^u q + p) c_u, updated run by run
    F=0
    for u in range(3): F-= ((q if u%2==0 else -q)+p)*W[u]
    lo=hi=F; taken=[]
    while len(W)<n:
        c=W[l]; pos=len(W); sg=-1 if pos%2==0 else 1
        if l%2: a=2
        else:
            a=1
            if l>=l0 and c==1 and l-last>G and sg*F<0: a=Q; last=l; taken.append(l)
        W+=[a]*c
        F+= a*((sg*q if c%2 else 0)-p*c)
        lo=min(lo,F); hi=max(hi,F); l+=1
    return W,Q,G,lo/q,hi/q,taken
def rle(W):
    out=[];i=0
    while i<len(W):
        j=i
        while j<len(W) and W[j]==W[i]: j+=1
        out.append(j-i); i=j
    return out
def gc(c,x):
    if not x: return x
    t=x[1:]
    for _ in range(c): t=gc(1+x[0],t)
    return (1-x[0],)+t
for s,p,q in ((3,1,100),(3,-1,50),(4,1,100),(5,1,1000),(6,1,50),(12,1,10000),(12,-1,10000)):
    n=3_000_000
    W,Q,G,lo,hi,tk=build(s,p,q,n)
    R=rle(W); ok=R[:-1]==W[:len(R)-1]
    e=sum(1 for c in W if c==2); N=len(W); nq=W.count(Q)
    P=[0]
    for c in W[:200000]: P.append(P[-1]+c)
    d=2*s+1; m=0
    def X(i):
        x=[]
        for _ in range(d):
            x.append(i%2)
            if i>=len(P): return None
            i=P[i]
        return tuple(x)
    bad=tested=0
    for i in range(2,4000):
        a,b=X(i),X(i+1)
        if a and b: tested+=1; bad+= gc(1 if W[i]!=2 else 2,a)!=b
    print(f"s={s} Q={Q} G={G} eta={p/q}: n={N} selfreading={ok} (evens-odds)/n={(2*e-N)/N:.6f} "
          f"Phi in [{lo:.1f},{hi:.1f}] Q-density={nq/N:.5f} (1/G={1/G:.4f}) crossings to depth {d}: {bad} bad of {tested}")
