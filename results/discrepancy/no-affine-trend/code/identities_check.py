"""Finite sanity checks: Pisot-interval inequalities, phase transport and run-expansion identities on K. No finite check proves the theorems."""
from fractions import Fraction as F
from itertools import product
from math import cos, log, pi
from random import Random
from statistics import mean

a,b = F(1499,1000), F(1501,1000)
assert 0 < 1+b-b*b <= 1+a-a*a
assert b**3*(1+a-a*a)<1<a*a-1
assert 4+5*b-6*a*a<0
assert b**4*(1+b-b*b)>b*b-1
assert b**6-2*a**5+b**4-a**2+b-1<0
print("Pisot interval checks passed (exact fractions)")

def expand(w,b):
    return tuple(1+(b^(i&1)) for i,x in enumerate(w) for _ in range(x))
def length(w,phase):
    for b in phase:
        w=expand(w,b)
    return sum(w)
def transport(w,phase):
    new=[]
    for b in phase:
        new.append(b^(len(w)%2))
        w=expand(w,b)
    return tuple(new)
nchecks=0
for n in range(1,7):
    for w in product((1,2),repeat=n):
        for q in range(1,7):
            phases=list(product((0,1),repeat=q-1))
            assert set(transport(w,p) for p in phases)==set(phases)
            assert sum(length(w,p) for p in phases)==3**(q-1)*sum(w)
            for p in phases:
                t=transport(w,p)
                assert length(w+(2,1),p)==length(w,p)+length((2,1),t)
                nchecks+=1
print("prefix sums, phase transport and uniform phase averaging",nchecks)
w=[1,2,2]
i=2
while len(w)<1_000_000:
    w.extend([1+(i&1)]*w[i]);i+=1
P=[0]
for c in w:P.append(P[-1]+c)
def Q(n,q):
    for _ in range(q):n=P[n]
    return n
rng=Random(9819)
for trial in range(2000):
    i=rng.randrange(30000);j=i+rng.randrange(1,31);q=rng.randrange(1,8)
    phase=tuple(Q(i,k)%2 for k in range(q-1))
    assert length(w[i:j],phase)==Q(j,q)-Q(i,q)
    target=w[P[i]:P[j]]
    s=2*sum(target)-3*len(target)
    if s:
        guesses=[2*sum(expand(w[i:j],p))-3*len(target) for p in [0,1]]
        assert guesses[i%2]==s and guesses[1-i%2]==-s
print("literal K tests",trial+1)

