"""Checks for Part I of NOTE.md (branching pasts). Standard library, one core.
Exact integers unless 'float' is said. No proof rests on this program."""
from itertools import product
from fractions import Fraction as F
def pad(w,q,a,b):
    o=a+b-q; out=[]; c=o
    for x in reversed(w): out.append((c,x)); c=a+b-c
    E=[]
    for (c1,x) in reversed(out): E+= [c1]*x
    c0 = o if not w else a+b-E[0]
    return [c0]*a+E+[q]*a
def W(p,a,b):                      # record p = q0 q1 ... (q0 outermost)
    w=[]
    for q in reversed(p): w=pad(w,q,a,b)
    return w
def Z(y,a,b):                      # y = signs in record order; the last one acts first
    m=(a+b)//2; d=(b-a)//2
    z=[2,2*(a+1),2*(a+1)+2*a*m]
    for e in reversed(y): z.append(m*z[-1]-d*d*z[-3]-2*(d-1)+2*d*d*e*z[-3])
    return z[-1]
# 1. Section 2: |W(p)|+2 = Z(s_1..s_{j-2}), s_i=[q_i != q_{i+1}]; W(p) is a proper suffix of W(pq)
for a,b,J in((1,3,8),(1,5,7),(1,7,6),(3,5,5),(3,7,5)):
    n=0
    for j in range(2,J+1):
        for p in product((a,b),repeat=j):
            s=[int(p[i]!=p[i+1]) for i in range(j-1)]
            w=W(p,a,b); assert len(w)+2==Z(s[1:],a,b); n+=1
            v=W(p[:-1],a,b); assert len(v)<len(w) and w[len(w)-len(v):]==v
    print(f"1. {{{a},{b}}}: length formula and nesting, {n} records: ok")
# 2. Lemma 3 for {1,3}: B_y f4 <= 2 B_y A (sum norm), first three basis vectors <= A/2, so Q <= (5/2) R
def B13(e,v): x,y,z,h=v; return (x+y+h+2*e*z,x,y,h+2*e*z)
worst=F(0); worst4=F(0)
for l in range(0,14):
    for y in product((0,1),repeat=l):
        def act(v):
            for e in reversed(y): v=B13(e,v)
            return sum(v)
        R=act((8,4,2,0)); f=act((0,0,0,1)); Q=act((1,1,1,1))
        assert f<=2*R and 2*Q<=5*R
        worst=max(worst,F(Q,R)); worst4=max(worst4,F(f,R))
print("2. {1,3}: 2Q<=5R for all sign words of length<=13; max Q/R =",round(float(worst),4),"(float), max f4 part/R =",round(float(worst4),4),"(float)")
# 3. Lemma 4, {1,5}: closed forms for the sign words 0^k and 0^k 1
for k in range(0,200):
    z0=lambda j:F(8*2**j+(-1)**j,3)-1
    Y=lambda j:F(4*j*2**j,3)-F(20*2**j+16*(-1)**j,9)
    assert Z([0]*k,1,5)==z0(k+2) and Z([0]*k+[1],1,5)==z0(k+3)+Y(k+3)
print("3. {1,5}: closed forms for signs 0^k and 0^k 1, k<200: ok")
# 4. jumps of one step Z(y e)/Z(y), maximum over all y of length l (float)
for a,b in((1,3),(3,5),(3,7),(5,7),(1,5),(1,7),(1,9)):
    r=[]
    for l in(2,6,10,14):
        r.append(max(Z(y+(e,),a,b)/Z(y,a,b) for y in product((0,1),repeat=l) for e in(0,1)))
    t=[Z((0,)*k+(1,),a,b)/Z((0,)*k,a,b) for k in(2,6,10,14,30)]
    print(f"4. {{{a},{b}}}: max jump, l=2,6,10,14:"," ".join(f"{x:.2f}" for x in r),"| on 0^k->0^k1, k=2,6,10,14,30:"," ".join(f"{x:.2f}" for x in t))
# 5. mass (weights Z^{-d}, normalized, sign words of length 17) of the sign words that begin with y, times Z(y)^d;
#    d from U_17=U_16 (float). A cylinder [p] of records has a quarter of this mass.
def level(a,b,l):
    m=(a+b)//2; dl=(b-a)//2; L=[((2*(a+1)+2*a*m,2*(a+1),2),())]
    # build records from the inside: chronological step appends at the front of y
    for _ in range(l): L=[((m*z[0]-dl*dl*z[2]-2*(dl-1)+2*dl*dl*e*z[2],z[0],z[1]),(e,)+y) for z,y in L for e in(0,1)]
    return [(z[0],y) for z,y in L]
for a,b in((1,3),(3,5),(1,5),(1,7)):
    P,Pm=level(a,b,17),level(a,b,16)
    lo,hi=0.3,1.3
    for _ in range(26):
        d=(lo+hi)/2
        if sum(z**-d for z,_ in P)>sum(z**-d for z,_ in Pm): lo=d
        else: hi=d
    U=sum(z**-d for z,_ in P); out=[]
    for i in(4,7,10):
        M={}
        for z,y in P: M[y[:i]]=M.get(y[:i],0)+z**-d/U
        v=[M[y]*Z(y,a,b)**d for y in M]; w=[M[y]*Z(y,a,b)**d for y in M if y[-1]==1]
        out.append(f"[{min(v):.2f},{max(v):.2f}] ending in 1 [{min(w):.2f},{max(w):.2f}]")
    print(f"5. {{{a},{b}}}: d~{d:.4f}; (mass of y)*Z(y)^d over sign words y of length 4,7,10:","; ".join(out))
    if a==1 and b>3:            # 6. Lemma 10(b): the mass of z 1 0^k is O(g_k^-d Z^-d), g_k = Z(0^k 1)/Z(0^k) (float)
        for k in(1,3,5,7):
            g=Z((0,)*k+(1,),a,b)/Z((0,)*k,a,b); q=[]
            for l in(0,2,4):
                M={}
                for z,y in P: M[y[:l+1+k]]=M.get(y[:l+1+k],0)+z**-d/U
                q+=[M[u+(1,)+(0,)*k]*Z(u+(1,)+(0,)*k,a,b)**d*g**d for u in product((0,1),repeat=l)]
            print(f"6. {{{a},{b}}}: k={k}: mass(z10^k)*Z^d*g_k^d in [{min(q):.1f},{max(q):.1f}], mass*Z^d at most {max(q)/g**d:.2f}")
