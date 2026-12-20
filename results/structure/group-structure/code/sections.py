import numpy as np
# action of g1=A, g2=B on {0,1}^n: index = first bit * 2^{n-1} + tail ; g_c(i,t)=(1-i, g_{1+i}^c t)
def level(n):
    A=B=np.array([0])
    for k in range(n):
        a=len(A)
        A,B=np.r_[a+A,B],np.r_[a+A[A],B[B]]
    return A,B
def mul(g,h): return g[h]          # right to left: (gh)(v)=g(h(v))
def inv(g):
    r=np.empty_like(g); r[g]=np.arange(len(g)); return r
def pw(g,k):
    r=np.arange(len(g))
    if k<0: g=inv(g);k=-k
    for _ in range(k): r=mul(g,r)
    return r
def W(*gs):
    r=np.arange(len(gs[0]))
    for g in gs: r=mul(r,g)
    return r
def sections(g):
    m=len(g)//2
    assert (g[:m]<m).all(), "not in St(1)"
    return g[:m], g[m:]-m
I=lambda n: np.arange(2**n)
eq=np.array_equal
for n in range(2,13):
    A,B=level(n); Ai,Bi=inv(A),inv(B)
    s=W(A,Bi,A); m=2**(n-1)
    flip=np.r_[np.arange(m)+m,np.arange(m)]
    assert eq(s,flip)
    x=mul(s,A); assert eq(x,mul(Ai,B)); assert eq(A,mul(s,x)); assert eq(B,W(s,x,x))
    y=W(s,x,s)
    A1,B1=level(n-1); s1=W(A1,inv(B1),A1); x1=mul(s1,A1)
    x0,x1s=sections(x); assert eq(x0,A1) and eq(x1s,B1)
    y0,y1=sections(y); assert eq(y0,B1) and eq(y1,A1)
    xi,yi=inv(x),inv(y)
    U=W(x,yi,x); V=W(y,xi,y); r=mul(U,U); t=mul(V,V)
    p=W(s,pw(x,3),s,pw(x,3)); assert eq(p,W(pw(y,3),pw(x,3)))
    # p at level n
    sx3_1=W(s1,pw(x1,3))
    U0,U1=sections(U); assert eq(U0,s1) and eq(U1,sx3_1)
    V0,V1=sections(V); assert eq(V0,sx3_1) and eq(V1,s1)
    p1=mul(sx3_1,sx3_1)
    r0,r1=sections(r); assert eq(r0,I(n-1)) and eq(r1,p1)
    t0,t1=sections(t); assert eq(t0,p1) and eq(t1,I(n-1))
    rt=mul(r,t); assert eq(rt,mul(t,r))
    # order of p at level n
    def order(g):
        k=1;h=g.copy()
        while not eq(h,I(n)): h=mul(g,h);k+=1
        return k
    print(n,"ok; ord r",order(r),"ord t",order(t),"ord p",order(p),"ord x",order(x))
