"""Section 5 certificate check (standard library only, exact rational arithmetic): every leaf of the two sign-branching
dual certificates, and the resulting bounds in ppm.
  kappa = 2: code/variation-100ppm.json, per-block constant 2b (Lemma 3(a)), bound must be < 82.09;
  kappa = 3: code/variation.json,        per-block constant 3b (Lemma 3(b)), bound must be < 84.81.
The checker was written for kappa = 3 by the discoverer of Section 5. In version 3 the number kappa became a parameter
(it enters in r and in the last constraint, and nowhere else); for kappa = 3 the constraints are those of version 2."""
import json
from fractions import Fraction as F
from pathlib import Path
n=24
m=n+15
q=F(40000,60001)
Q=10**12
def var(kind,j):return kind+str(j)
def row(rhs,*terms):return (F(rhs),terms)
def fail(): raise ValueError('invalid certificate')
def constraints_for(kappa):
    r=F(40000,60000-kappa)                    # 2/(3-kappa*b), b=1/20000
    A=sum(r**i for i in range(15))
    rows=[]
    for j in range(n+1):
        rows.append(row(20000*r**j,('v',j,20000),('v',j+1,19999),('u',j,20000)))      # (19)
        for b in [1,-1]:
            rows.append(row(0,('u',j,-1),*(('x',k,b) for k in range(j+2,j+15))))
        if j<n:
            rows.append(row(0,('v',j+2,1),('v',j+15,-1),('u',j,-1),('u',j+1,-1)))      # (20)
    for j in range(m):
        for b in [1,-1]:
            rows.append(row(0,('x',j,b),('v',j,-1)))
        rows.append(row(0,('u',j,-1)))
        rows.append(row(kappa*r**j/A,('v',j,1)))                                       # (21)
    return r,A,rows
def verify(rows,node,path):
    if isinstance(node,dict):
        col=node['split']
        if not(0<=col<n) or col in dict(path) or len(node['branches'])!=2:fail()
        for b,child in zip([1,-1],node['branches']):
            yield from verify(rows,child,path+[(col,b)])
        return
    constraints=rows+[row(0,('v',j,1),('x',j,-b)) for j,b in path]
    leftover={var('v',j):Q for j in range(n)}
    cost=F(0)
    for index,value in node:
        if type(value)!=int or value<0 or not 0<=index<len(constraints):fail()
        constant,terms=constraints[index]
        cost+=value*constant
        for kind,j,coefficient in terms:
            key=var(kind,j)
            leftover[key]=leftover.get(key,0)-value*coefficient
    # All coordinates have absolute value <= 2. Unused u's are set to zero.
    cost+=2*sum(abs(z) for z in leftover.values())
    yield cost/Q
for kappa,name,limit in [(2,'variation-100ppm.json','82.09'),(3,'variation.json','84.81')]:
    r,A,rows=constraints_for(kappa)
    cert=json.loads(Path(__file__).with_name(name).read_text())
    values=list(verify(rows,cert,[(0,1)]))
    out=max(values)*50*A*(1-q)/(1-r**n)
    if out>=F(limit):fail()
    print('per-block constant',50*kappa,'ppm: leaves',len(values),'largest bound in ppm rounded UP',-(-out*10**9//1)/10**9)
