"""Checks for Section 8 and Appendix A of NOTE.md (the explicit bound). One core, a few seconds, sympy and numpy.
A: the inequalities between the constants of Appendix A, in exact integers and fractions.
B: facts on K used in Section 8: the word count (F3) and the two images of a word.
C: the control word over {1,3}: Steps 1-5 of Section 8.3 run and end at a Pisot number (2.2055...).
D: lower bounds for the best B(M) of Theorem A*, from the start i = 0 (N = 1).
E: the least B if only N >= B is required (M = 1, 2).
No proof step rests on B, C, D or E."""
from fractions import Fraction as F
import math, sympy as sp

print("A. constants (exact integers / fractions)")
def u_last(A):
    u=(16*(A+1)-1).bit_length()                 # u_0 = ceil(log2 m_0), m_0 = 16(A+1)
    for _ in range(1024*A-1): u=64*u+2          # u_{q+1} = 64 u_q + 2, q < s-1
    return u
for A in (1,2,3,8,12,20):
    e=128*u_last(A)+6                           # log2 L_0(A)
    print(f"  A={A}: log2 log2 L_0(A) <= 6150 A:", e.bit_length()<=6150*A)
assert all(64*(3*m)**5<=m**9 for m in range(16,5000))
assert 16**10000 < 15**10000 * 2**932           # (16/15)^I < 2^(0.0932 I), so 2^(I/4)(16/15)^I < 2^(0.3432 I)
print("  Lemma 8.2(ii) counts: ok")
ok=all(w**3>5*w*w+2*w+1 and 2+6*math.log2(w)<=w**3-1 and math.log2(8*w*w)<3*w**3-1 for w in range(64,400))
print("  Section 8.3 inequalities for 64<=w<400 (monotone beyond):", ok)
print("  path count vs growth, 64<=w<400:", all(8*w*w*math.log(1.49915)+math.log(.19)>(w-1)*math.log(16*w*w+1) for w in range(64,400)))
print("  final height (checked at e = 10; monotone in e), M<=200:", all(35+15*math.log2(M)+15*2**10 <= 2**(10+5) for M in range(1,201)))
a,b=F(1499,1000),F(1501,1000)
assert b**3*(1+a-a*a)<1<a*a-1 and b**4*(1+b-b*b)>b*b-1 and b**6-2*a**5+b**4-a*a+b-1<0
print("  no root of the listed Pisot polynomials in [1.499,1.501]: ok")

def word(a,b,n):                                # self-reading word over {a,b} starting with a (a=1, b=2: K)
    s=[a]+[b]*b if a==1 else [a]*a; i=2 if a==1 else 1; c=a if a==1 else b
    while len(s)<n: s+= [c]*s[i]; c=a+b-c; i+=1
    return s[:n]

print("B. facts on K, first 10^6 letters")
K=word(1,2,10**6); P=[0]
for x in K: P.append(P[-1]+x)
s=''.join(map(str,K))
print("  factors p(l) <= 64 l^5:", [(l,len({s[i:i+l] for i in range(200000)})) for l in (1,2,3,5,10,20,40)])
def expand(w,first):
    o=[];c=first
    for x in w: o+=[c]*x; c=3-c
    return o
for i,l in ((0,50),(7,300),(1234,1000),(40001,3000)):
    assert K[P[i]:P[i+l]]==expand(K[i:i+l],1+i%2)
    assert sum(expand(K[i:i+l],1))+sum(expand(K[i:i+l],2))==3*(P[i+l]-P[i])
print("  images and the sum 3l: ok")

print("C. control {1,3}: Steps 1-5 run and return a Pisot number")
W=word(1,3,400000); Q=[0]
for x in W: Q.append(Q[-1]+x)
x=sp.symbols('x'); rho=float(max(sp.Poly(x**3-2*x**2-1,x).nroots(),key=abs))
err=[Q[n]-rho*n for n in range(len(Q))]; A=max(err)-min(err)
m=int(A/abs(rho-2))+1
print(f"  rho={rho:.6f}, all interval errors <= {A:.3f}, window m={m}")
theta={}; todo=[tuple(W[u:u+m]) for u in range(1,1+math.ceil(2*A/(rho-1)))]; bad=0; steps=0
pos={}
for u in range(100000):
    w=tuple(W[u:u+m]); pos.setdefault(w,[]).append(u) if len(pos.get(w,()))<50 else None
frontier=set(todo); alph=set(todo)
while frontier:
    new=set()
    for w in frontier:
        ims={tuple(W[Q[u]:Q[u+m]]) for u in pos[w]}; bad+=len(ims)>1
        im=ims.pop(); theta[w]=[im[t:t+m] for t in range(w[0])]; new|=set(theta[w])
    frontier=new-alph; alph|=new; steps+=1
print(f"  closed alphabet: {len(alph)} windows after {steps} steps, conflicting images: {bad}")
def two_returns():
    for w in sorted(alph):
        V=[w]
        for h in range(1,7):
            V=[y for z in V for y in theta[z]]
            p=[i for i,z in enumerate(V) if z==w]
            if len(p)>1: return h,V[p[0]:p[1]]
h,U=two_returns(); d=[]
from collections import Counter
cnt=Counter(U)
for n in range(41):
    d.append(sum(cnt.values())); c2=Counter()
    for z,k in cnt.items():
        for y in theta[z]: c2[y]+=k
    cnt=c2
e=[d[n+1]-rho*d[n] for n in range(24)]
print(f"  h={h}, |U|={len(U)}, sum |e_n| (n<24) = {sum(map(abs,e)):.3f} <= 2hA = {2*h*A:.3f}")
for r in range(1,20):                           # minimal recurrence of d
    H=sp.Matrix(r,r,lambda i,j:d[i+j])
    if H.det()==0: continue
    c=H.LUsolve(sp.Matrix(r,1,lambda i,j:-d[i+r]))
    if all(sum(c[j]*d[n+j] for j in range(r))+d[n+r]==0 for n in range(40-r)): break
chi=sp.Poly(x**r+sum(c[j]*x**j for j in range(r)),x)
print("  minimal polynomial of d:", sp.factor(chi.as_expr()), "| roots of modulus >= 1:", [str(sp.N(z,8)) for z in chi.nroots(n=20) if abs(z)>1-1e-9])

print("D. start 0 on K (N = 1): least l at which it is bad for every real b")
for M in (1,2,3):
    lo,hi=F(-9),F(9);L=0
    while True:
        L+=1; a_,b_=F(P[L]-M,L),F(P[L]+M,L)
        if max(lo,a_)>min(hi,b_): break
        lo,hi=max(lo,a_),min(hi,b_)
    print(f"  M={M}: start 0 good up to l={L-1} for b in [{lo}, {hi}]; so B({M}) >= {L}")

print("E. range N >= B only: does every real b have at least N/B starts i < N that are not good for (b, M, B)?")
import numpy as np
def in_range(M,B,n=10**5):
    p=np.array(P[:n+B+1]); s=np.arange(n); lo=np.full(n,-9.); hi=np.full(n,9.)
    for l in range(1,B+1):
        q=p[s+l]-p[s]; lo=np.maximum(lo,(q-M)/l); hi=np.minimum(hi,(q+M)/l)
    t=1/(4*B*B); fail=set()                     # end points are fractions with denominators <= B: distinct ones differ by >= 1/B^2, so t makes the comparison exact
    for b in np.unique(np.round(lo,9)):         # the number of good starts is largest at a lower end point
        N=s+1; notgood=np.cumsum((b<lo-t)|(b>hi+t)); fail|=set(N[(N>=B)&(notgood*B<N)].tolist())
    return f"fails, first at N={min(fail)}" if fail else "holds"
for M,B in ((1,8),(1,9),(2,58),(2,59)): print(f"  M={M}, B={B}, every N with B <= N <= 10^5: {in_range(M,B)}")
