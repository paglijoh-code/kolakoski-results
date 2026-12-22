"""Largest F such that some unlisted pair AuB, AvB of smooth words has |u|=|v|=s, |A|=|B|=F.
Uses lists of smooth words only.  Columns: s, F, F/s, one extremal pair (u, v, number of
disagreements).  About 30 seconds for s <= 31.
Usage: python3 -I buffer.py [SMAX]      (default SMAX = 31)"""
import sys,os
from functools import lru_cache
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import surgery
    R=surgery.classify()
LIST={r[-1] for r in R if r[2]==r[3]}
def E(w,c): return ''.join(str(c if i%2==0 else 3-c)*int(a) for i,a in enumerate(w))
@lru_cache(None)
def L(n):
    if n<=6:
        from itertools import product
        from two_core import smooth
        return frozenset(w for w in map(''.join,product('12',repeat=n)) if smooth(w))
    # least m with every smooth m-word having first-letter-deleted sum >= n
    m=2
    while (m-1)+(m-1)//3<n: m+=1
    if m>=n: m=n-1
    out=set()
    for w in L(m):
        for c in (1,2):
            e=E(w,c)
            for o in range(int(w[0])):
                if len(e)-o>=n: out.add(e[o:o+n])
    return frozenset(out)
def bad(s,F):
    G={}
    for w in L(s+2*F):
        G.setdefault((w[:F],w[F+s:]),[]).append(w[F:F+s])
    ex=None;c=0
    for k,g in G.items():
        if len(g)>1:
            for i,u in enumerate(g):
                for v in g[:i]:
                    if u[0]!=v[0] and u[-1]!=v[-1] and (u,v) not in LIST:
                        c+=1; e=(k,min(u,v),max(u,v),sum(a!=b for a,b in zip(u,v))); ex=e if ex is None else min(ex,e)
    return c,ex
if __name__=='__main__':
    for s in range(1,(int(sys.argv[1]) if len(sys.argv)>1 else 31)+1):
        F=0
        last=None
        # existence is monotone decreasing in F
        while True:
            c,ex=bad(s,F+1)
            if not c: break
            F+=1; last=ex
        print(s,F,round(F/s,2),last and last[1:],flush=True)
