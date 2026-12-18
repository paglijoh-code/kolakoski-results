"""Exact checks that no Pisot number lies in [1.499,1.501]: interval inequalities, Sturm counts, brute force."""
from fractions import Fraction as F
import sympy as sp, numpy as np, itertools, math
x=sp.symbols('x')
a,b=F(1499,1000),F(1501,1000)
g=lambda n,t:t**n*(1+t-t*t)
# (i) exact interval inequalities, re-derived
assert 1+b-b*b>0                                   # 1+x-x^2>0 and decreasing on [a,b] (2x-1>0)
assert b**3*(1+a-a*a)<1 and 1<a*a-1                # n<=3: g_n<=g_3<1<x^2-1  (x>1 => g_n increasing in n)
assert 4+5*b-6*a*a<0                               # g_4' = x^3(4+5x-6x^2) <0 on [a,b]
assert g(4,b)>b*b-1>1                              # n>=4: g_n>=g_4>=g_4(b)>b^2-1>=x^2-1 and >1
assert b**6-2*a**5+b**4-a**2+b-1<0                 # sporadic polynomial negative on [a,b]
print("exact inequalities OK; margins:",float(1-b**3*(1+a-a*a)),float(g(4,b)-(b*b-1)),float(-(b**6-2*a**5+b**4-a**2+b-1)))
# (ii) Sturm root counts in [a,b] for both families n<=80 and the sporadic one
A,B=sp.Rational(1499,1000),sp.Rational(1501,1000)
for n in range(0,81):
    for p in (x**n*(x*x-x-1)+1, x**n*(x*x-x-1)+x*x-1):
        assert sp.Poly(p,x).count_roots(A,B)==0,(n,p)
assert sp.Poly(x**6-2*x**5+x**4-x**2+x-1,x).count_roots(A,B)==0
print("Sturm: no root in [1.499,1.501] for n<=80 in both families and sporadic")
# (iii) the three forms reproduce the classical small Pisot numbers
def big(p):
    r=np.roots([float(c) for c in sp.Poly(p,x).all_coeffs()]); r=r[abs(r.imag)<1e-9].real
    return max(r)
vals=sorted(set(float(round(big(p),6)) for n in range(1,12) for p in (x**n*(x*x-x-1)+1, x**n*(x*x-x-1)+x*x-1))|{round(big(x**6-2*x**5+x**4-x**2+x-1),6)})
print("list values:",[float(v) for v in vals if v>1.0001][:12])
# (iv) independent brute force: every Pisot number in [1.499,1.501] of degree d<=6 (none expected).
# If beta<=1.501 is Pisot of degree d, |e_k| < beta*C(d-1,k-1)+C(d-1,k), |const|=1.
# float prefilter (sign change or near-zero at the endpoints), then numpy roots on survivors.
found=[];tested=0;surv=0
for d in range(2,7):
    rng=[]
    for k in range(1,d):
        m=math.floor(1.501*math.comb(d-1,k-1)+math.comb(d-1,k)); rng.append(np.arange(-m,m+1))
    grids=np.meshgrid(*rng,indexing='ij'); C=np.stack([gr.ravel() for gr in grids],1).astype(np.float64)
    for c0 in (-1,1):
        def ev(t):
            v=np.full(len(C),t**d)
            for k in range(1,d): v=v+C[:,k-1]*t**(d-k)
            return v+c0
        va,vb=ev(1.499),ev(1.501)
        idx=np.nonzero((va*vb<=0)|(abs(va)<1e-6)|(abs(vb)<1e-6))[0]
        tested+=len(C);surv+=len(idx)
        for i in idx:
            co=[1]+[int(c) for c in C[i]]+[c0]; r=np.roots(co)
            inwin=[z.real for z in r if abs(z.imag)<1e-9 and 1.4989<z.real<1.5011]
            if inwin and sum(abs(r)>=1-1e-7)==1: found.append((co,inwin))
print("brute force degree<=6: tested",tested,"polys; sign-change survivors",surv,"; Pisot in window:",found)
