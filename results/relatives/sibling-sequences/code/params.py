# params.py: c, h for each PCO-1 rule, from the theorem data (e,f), written as (A m + B + (C m + E) sqrt d)/F.
import sys
from fractions import Fraction as Fr
from math import lcm
for line in open(sys.argv[1]):
    f=line.split(); tag=f[0]; w=f[1:5]
    if ' PCO1:' not in line or ' aper ' not in line: continue
    pc=[t for t in f if t.startswith('PCO1:')][0][5:].split(',')
    b=int(pc[0][2:]); s=int(pc[1][2:]); mode=pc[2]; off=int(pc[3])
    L={1:len(w[0]),2:len(w[1])}; l=L[3-b]; dl=L[b]-L[3-b]
    if abs(dl)!=1: continue
    e,ff=(s-2,off) if mode=='start' else (s-1,-off)
    d=l*l+2*dl
    c0,c1=(Fr(-l,2),Fr(1,2)) if dl==1 else (Fr(l,2),Fr(-1,2))
    # h = num/den in Q(sqrt d): (x0+x1 r)/(y0+y1 r) = (x0+x1 r)(y0-y1 r)/(y0^2-y1^2 d)
    if dl==1: x0,x1=1-e*l-ff-c0*e,-c1*e; y0,y1=1+c0,c1
    else:     x0,x1=e*l+ff-c0*e,-c1*e;   y0,y1=c0-1,c1
    nn=y0*y0-y1*y1*d; h0=(x0*y0-x1*y1*d)/nn; h1=(x1*y0-x0*y1)/nn
    # c(m+h) = c0 m + (c0h0 + c1h1 d) + (c1 m + c0h1 + c1h0) r
    terms=[c0, c0*h0+c1*h1*d, c1, c0*h1+c1*h0]
    F=lcm(*[t.denominator for t in terms])
    A,B,C,E=[int(t*F) for t in terms]
    # check quadratic and identity numerically
    import math; r=math.sqrt(d); c=c0+c1*r; h=h0+h1*r
    assert abs(2*dl*c*c+2*l*c-1)<1e-12 and 0<c<0.5
    print(tag,*w,b,A,B,C,E,F,d, file=sys.stdout)
    print(f"# {tag} l={l} dl={dl} e={e} f={ff} c={float(c):.6f} h={h0}+{h1}*sqrt{d} ch={float(c*h):.6f}",file=sys.stderr)
