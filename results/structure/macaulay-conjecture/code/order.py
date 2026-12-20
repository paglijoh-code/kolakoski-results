# |K_n^{p,q}| vs MacAulay's |J_n| = 2^{ceil((2^n+3n)/6)}, via Schreier-Sims on the leaves of T_{n+1} (2^n leaves... K_n acts on depth n+1 tree)
import sys
from sympy.combinatorics import Permutation, PermutationGroup
from math import ceil
def gens(n,p,q):
    # element as function on leaves {0,1}^{n}: [x]_n = (flip; [p]^x_{n-1}, [q]^x_{n-1}), [x]_1 = flip on 1 bit
    # represent element of Aut(T_n) (n bits) as permutation list on 2^n leaves; bit 0 = root
    memo={}
    def el(x,n):
        if (x,n) in memo: return memo[(x,n)]
        if n==1: r=[1,0]
        else:
            P=el(p,n-1); Q=el(q,n-1); N=1<<(n-1)
            def pw(a,k):
                r=list(range(N))
                for _ in range(k): r=[a[i] for i in r]
                return r
            L=pw(P,x); R=pw(Q,x)
            r=[0]*(2*N)
            # leaf index = rootbit*N + rest ; element: apply section by root bit, then flip root
            for i in range(N):
                r[i]=N+L[i]; r[N+i]=R[i]
        memo[(x,n)]=r; return r
    return el(p,n),el(q,n)
def g(n): return -(-(2**n+3*n)//6)
for (p,q) in [(1,2),(2,3),(1,4),(3,4),(2,5),(1,6)]:
    out=[]
    for n in range(1,int(sys.argv[1])+1):
        a,b=gens(n,p,q)
        G=PermutationGroup([Permutation(a),Permutation(b)])
        o=G.order(); e=2**g(n)
        out.append(f"{n}:{'=' if o==e else 'NE'}" + ("" if o==e else f"({o} vs {e})"))
    print((p,q)," ".join(out),flush=True)
