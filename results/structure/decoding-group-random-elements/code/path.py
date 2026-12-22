# Checks for Section 8 (the path of a survivor).
# Part 1: exact, from the letter maps only.  Part 2: floating-point recursion on (chi, d).
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import product
import numpy as np, math
def g(c,b):
    if not b: return b
    u=b[1:]
    for _ in range(c): u=g(1+b[0],u)
    return (1-b[0],)+u
def image(n):
    V=list(product((0,1),repeat=n)); ix={v:i for i,v in enumerate(V)}
    gens=[tuple(ix[g(c,v)] for v in V) for c in (1,2)]
    e=tuple(range(len(V))); seen={e}; fr=[e]
    while fr:
        nx=[]
        for x in fr:
            for s in gens:
                y=tuple(s[i] for i in x)
                if y not in seen: seen.add(y); nx.append(y)
        fr=nx
    return seen
N=6; G=image(N)
def proj(x,j): return tuple(x[i<<(N-j)]>>(N-j) for i in range(1<<j))
def F(p): return sum(i==a for i,a in enumerate(p))
print("PART 1. G_6, order",len(G)); okb=True
groups={j:defaultdict(Counter) for j in range(2,N)}   # g_j -> counter of paths (F_0..F_6)
paths=Counter()
for x in G:
    pr=[proj(x,j) for j in range(N+1)]; pa=tuple(F(p) for p in pr); paths[pa]+=1
    for j in range(2,N): groups[j][pr[j]][pa]+=1
bad=0; cases=0; mx=Fr(0)
for j in range(2,N):
    for gj,c in groups[j].items():
        tot=sum(c.values()); Z=Fr(F(gj),4)
        for k in range(1,N-j+1):
            m=[sum(Fr(q*(pa[j+k]-pa[j])**r,4**r) for pa,q in c.items())/tot for r in (1,2,3,4)]
            cases+=1
            ok=m[0]==0 and m[1]==k*Z and m[2]==Fr(3*k*(k-1),2)*Z and m[3]<=3*k*k*Z*Z+4*k**3*Z
            bad+=not ok
            if Z: mx=max(mx,m[3]/(3*k*k*Z*Z+4*k**3*Z))
print("conditional moments of Z_{j+k}-Z_j given g_j (Proposition 2(a)):",cases,"cases, failures",bad,", largest ratio in the 4th-moment bound",mx)
for n in range(2,N+1):
    pn=Fr(sum(q for pa,q in paths.items() if pa[n]),len(G)); worst=Fr(0)
    for j in range(n):
        for i in range(j+1,n+1):
            w=sum(Fr(q*(pa[i]-pa[j])**4) for pa,q in paths.items() if pa[n])/len(G)/pn/n**4
            worst=max(worst,w/Fr((i-j)**2,n*n))
    okb=okb and pn>=Fr(1,4*(n-1)) and worst<=2**14
    print(f" n={n}: P(F_n>0)={pn} >= 1/(4(n-1)): {pn>=Fr(1,4*(n-1))}; max E*|dX|^4/(dt)^2 = {float(worst):.3f} (Proposition 2(c): at most 2^14)")
def joint_enum(n,s): # E exp(-sum s_j F_j), j=1..n; s_n may be inf
    return sum(q*math.exp(-sum(s[j]*pa[j] for j in range(1,n+1) if pa[j])) for pa,q in paths.items())/len(G)
def mean(T):
    M=T.shape[0]
    return T[0,0]/2 if M==1 else (T[0::2,0::2].mean()+T[1::2,1::2].mean())/4
def conv(X):
    M=X.shape[0]; Y=X[:,(-np.arange(M))%M]
    if M==1: return X@Y.T
    C=np.zeros((M,M))
    for p in (0,1): C[p::2,p::2]=X[p::2,p::2]@Y[p::2,p::2].T/(M//2)
    return C
def lift(C):
    M=C.shape[0]; b=np.arange(2*M); B,D=np.meshgrid(b,b,indexing='ij'); ok=(B%2==0)&(D%2==0)
    o=np.ones((2*M,2*M)); o[ok]=C[((3*B[ok]-D[ok])//2)%M,((3*B[ok]+D[ok])//2)%M]; return o
def shrink(T):
    while T.shape[0]>=4:
        h=T.shape[0]//2
        if max(np.abs(T-np.roll(T,h,0)).max(),np.abs(T-np.roll(T,h,1)).max())<1e-14: T=T[:h,:h]
        else: break
    return T
def joint(n,s):
    e=np.full((1,1),math.exp(-2*s[n]))
    for j in range(n-1,0,-1): e=shrink(math.exp(-2*s[j])*lift(conv(e)))
    return mean(e)+0.5
print("PART 2. joint transform by recursion")
rng=np.random.default_rng(1); err=0
for n in range(2,7):
    for _ in range(20):
        s=[0]+list(rng.random(n)*0.5)
        if _%2: s[n]=math.inf
        err=max(err,abs(joint(n,s)-joint_enum(n,s)))
print(" recursion against enumeration, n=2..6, 100 random weights: max error < 1e-12:",err<1e-12)
v=lambda t,a: 1/(2*t) if a==math.inf else a/(1+2*t*a)
def V(a,b,r): return v(1/3,a+v(1/3,b+v(1/3,r)))
print(" E*[exp(-a X_{1/3} - b X_{2/3} - r X_1)]: limit, then (n/log n)*(value - limit)")
for a,b,r in ((1,0,0),(0,1,0),(0,0,1),(1,1,1),(4,2,1),(20,0,0)):
    lim=2*(V(a,b,math.inf)-V(a,b,r)); row=[]
    for n in (6,9,12,15,18):
        s=[0.]*(n+1); s[n//3]=a/n; s[2*n//3]=b/n
        s[n]=r/n; A=joint(n,s); s[n]=math.inf; B=joint(n,s); s0=[0.]*n+[math.inf]
        row.append(((A-B)/(1-joint(n,s0))-lim)*n/math.log(n))
    print(f"  (a,b,r)=({a},{b},{r}): limit {lim:.4f};"," ".join(f"{x:+.3f}" for x in row))
print("ALL CHECKS PASSED" if bad==0 and err<1e-12 and okb else "FAILURE")
