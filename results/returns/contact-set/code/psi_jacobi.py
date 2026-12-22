"""Independent check of psi.cpp at small width: numpy Jacobi iteration (not in place), exact integers, scale 2^28.
The crossing tables are built by the same recursion as in psi.cpp but checked against LITERAL crossing (expanding
the crossed letter row by row) on 300 random words. The converged table must equal the one saved by psi.cpp.
usage: python3 -I psi_jacobi.py W TABLEFILE"""
import numpy as np, random, sys, itertools
from fractions import Fraction
w=int(sys.argv[1]);n=1<<w;S=1<<28
# literal crossing map on w-letter states: cross one letter s: level-0 digit flips; recursively lift
def cross_lit(s,digs):
    d=list(digs);block=[s]
    for k in range(len(d)):
        nxt=[]
        for x in block: nxt+= [d[k]]*x; d[k]=3-d[k]
        block=nxt
    return d
def idx(d):
    r=0
    for x in d:r=2*r+x-1
    return r
G=[None,None]
G1=np.zeros(1,np.int64);G2=np.zeros(1,np.int64)
for k in range(w):
    m=1<<k; G1,G2=np.concatenate([m|G1,G2]),np.concatenate([m|G1[G1],G2[G2]])
random.seed(5)  # fixed seed: deterministic output
for _ in range(300):
    d=[random.choice((1,2)) for _ in range(w)]
    assert idx(cross_lit(1,d))==G1[idx(d)] and idx(cross_lit(2,d))==G2[idx(d)]
A=np.zeros(n,np.int64);B=np.full(n,S,np.int64);t=0
while True:
    M=(A,B);NA=[];NB=[]
    for i,g in ((0,G1),(1,G2)):
        x=M[i];NA.append(2*np.minimum(x[::2],x[1::2])//3)
        y=x+x[g];NB.append(np.maximum(S,2*np.minimum(y[::2],y[1::2])//3))
    NA=np.concatenate(NA);NB=np.concatenate(NB);t+=1
    if (NA==A).all() and (NB==B).all(): break
    assert (NA>=A).all() and (NB>=B).all(); A,B=NA,NB
print('w',w,'Jacobi steps',t,'surv',int((B==S).sum()),'mean2',B.mean()/S)
if len(sys.argv)>2:
    f=np.fromfile(sys.argv[2],dtype=np.uint32);print('equals C++ table:',(f[:n]==A).all() and (f[n:]==B).all())
