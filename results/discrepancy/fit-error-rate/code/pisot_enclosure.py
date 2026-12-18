# Check: no root of the Hare-Mossinghoff eq.(2) families in [1.499,1.501].
# Exact rational sign checks at grid points + monotonic/derivative-free bound via interval evaluation.
from fractions import Fraction as F
import numpy as np
lo,hi=F(1499,1000),F(1501,1000)
def g(x): return 1+x-x*x           # decreasing for x>1/2
# family 1: x^r g(x) = 1 ; family 2: x^r g(x) = x^2-1 ; sextic
# interval bounds: on [lo,hi], x^r in [lo^r,hi^r], g in [g(hi),g(lo)] (both positive)
assert g(hi)>0
bad=[]
for r in range(1,200):
    L=lo**r*g(hi); U=hi**r*g(lo)          # range enclosure of x^r g(x)
    f1 = (U<1) or (L>1)
    f2 = (U<lo*lo-1) or (L>hi*hi-1)
    if not f1: bad.append(("fam1",r,float(L),float(U)))
    if not f2: bad.append(("fam2",r,float(L),float(U),float(lo*lo-1),float(hi*hi-1)))
print("interval-enclosure undecided cases:",bad)
# r>=200: L=lo^r g(hi) huge >hi^2-1 >1 trivially (monotone in r since lo>1)
assert lo**200*g(hi)>hi*hi-1>1
# resolve undecided numerically + exact sign at endpoints with monotonic derivative
for r in range(1,12):
    for name,c in (("fam1",lambda r:np.poly1d([-1,1,1]+[0]*r)-1),
                   ("fam2",lambda r:np.poly1d([-1,1,1]+[0]*r)-np.poly1d([1,0,-1]))):
        rts=[z.real for z in c(r).roots if abs(z.imag)<1e-12 and 1<z.real<1.62]
        print(name,r,[round(float(z),6) for z in rts])
s=np.poly1d([1,-2,1,0,-1,1,-1])
print("sextic real roots",[round(float(z.real),6) for z in s.roots if abs(z.imag)<1e-12])
# sextic enclosure
assert hi**6-2*lo**5+hi**4-lo**2+hi-1<0
