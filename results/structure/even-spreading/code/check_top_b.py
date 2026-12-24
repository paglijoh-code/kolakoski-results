"""Second check of top-table.txt (Theorem 9) and a check of Proposition 10.
Written from the statement alone, independently of check_top_a.py.
Strings over {1,2} are read left to right. Line i+1 of the table is
(output bit, next state after 1, next state after 2) of state i.
Rule for |z| >= 2: t(1z) = t(z), t(2z) = t(z) xor t(Pz), where P keeps
colour 1 and changes colour j >= 2 iff t(z[1..j-2]) = 1 (P is A_t in the note)."""
import itertools
from collections import deque
from pathlib import Path
path=Path(__file__).with_name('top-table.txt')
rows=[l.split() for l in open(path) if l.strip()]
S=len(rows)
# (a) deterministic and complete
assert all(len(r)==3 for r in rows), "bad line"
out=[int(r[0]) for r in rows]; d1=[int(r[1]) for r in rows]; d2=[int(r[2]) for r in rows]
assert all(b in (0,1) for b in out) and all(0<=x<S for x in d1+d2)
print(f"(a) {S} states, each with one output bit in {{0,1}} and two successors in range: deterministic and complete")
def run(z):
    s=0
    for c in z: s=d1[s] if c==1 else d2[s]
    return s
t=lambda z: out[run(z)]
# (b) top levels
lev={n:{z for z in itertools.product((1,2),repeat=n) if t(z)} for n in range(3)}
print("(b) O_0, O_1, O_2 =",[sorted(''.join(map(str,z)) for z in lev[n]) for n in range(3)])
assert lev[0]=={()} and lev[1]=={(1,),(2,)} and lev[2]=={(1,2),(2,1)}
# brute-force cross-check of the rule by direct recursion from the top, lengths up to 15
def P(z):
    return tuple(c if j==0 else (c if not t(z[:j-1]) else 3-c) for j,c in enumerate(z))
bad=0
for n in range(2,15):
    for z in itertools.product((1,2),repeat=n):
        if t((1,)+z)!=t(z) or t((2,)+z)!=(t(z)^t(P(z))): bad+=1
assert bad==0
print("    direct check of both identities for 2<=|z|<=14: failures",bad)
# (c) product traversal. After reading z (length m) keep (S_z, S_1z, S_2z, S_Pz, f, k):
#   f = flip bit for digit m+1 of Pz = t(z[1..m-1]) if m>=1, and 0 for m=0; k = min(m,2).
#   On input c: S_z, S_1z, S_2z read c; S_Pz reads c xor f; new f = out(S_z) (the OLD state = output at z);
#   because digit m+2 is flipped iff t(z[1..m]) = output at z.
start=(0,d1[0],d2[0],0,0,0)
def step(st,c):
    sz,s1,s2,sp,f,k=st
    nx=lambda s,cc: d1[s] if cc==1 else d2[s]
    cp=c if not f else 3-c
    return (nx(sz,c),nx(s1,c),nx(s2,c),nx(sp,cp),out[sz] if k>=0 else 0,min(k+1,2))
# first step: m=0 -> new f must be t(z[1..0]) = t(empty) = out(state 0)  (digit 2 flips iff t(empty)=1); consistent with rule
seen={start}; dq=deque([start]); fails=0
while dq:
    st=dq.popleft()
    sz,s1,s2,sp,f,k=st
    if k==2 and (out[s1]!=out[sz] or out[s2]!=(out[sz]^out[sp])): fails+=1
    for c in (1,2):
        n=step(st,c)
        if n not in seen: seen.add(n); dq.append(n)
assert fails==0
print(f"(c) reachable tuples {len(seen)}; identity failures {fails}")
# (d) absorbing even state, backward reachability
absorb=[s for s in range(S) if out[s]==0 and d1[s]==s and d2[s]==s]
assert len(absorb)==1
print("(d) absorbing zero states:",absorb)
a=absorb[0]; pred=[[] for _ in range(S)]
for s in range(S): pred[d1[s]].append(s); pred[d2[s]].append(s)
dist={a:0}; dq=deque([a])
while dq:
    s=dq.popleft()
    for p in pred[s]:
        if p not in dist: dist[p]=dist[s]+1; dq.append(p)
assert len(dist)==S and max(dist.values())<=10
print(f"    states reaching it: {len(dist)} of {S}; longest shortest path {max(dist.values())}")
reach0={0}; dq=deque([0])
while dq:
    s=dq.popleft()
    for n in (d1[s],d2[s]):
        if n not in reach0: reach0.add(n); dq.append(n)
print(f"    states reachable from state 0: {len(reach0)}")
# (e) exact integer bounds
w=out[:]; W=[w]
for n in range(1,131):
    w=[w[d1[s]]+w[d2[s]] for s in range(S)]; W.append(w)
print("    w_100(0) =",W[100][0])
lo,hi=988831159681,988831159682
ok=all(2*lo*W[100][s]<=10**12*W[101][s]<=2*hi*W[100][s] for s in range(S))
assert ok and W[100][0]>0
print("(e) entrywise 2*lo*w100 <= 1e12*w101 <= 2*hi*w100:",ok)
from fractions import Fraction
for n in (100,110,130-1):
    r=Fraction(W[n+1][0],2*W[n][0]); print(f"    x_{n+1}/x_{n} = {float(r):.15f}")
# also check entrywise bound at other n for robustness
print("    entrywise bounds also at n=110, 129:",[all(2*lo*W[n][s]<=10**12*W[n+1][s]<=2*hi*W[n][s] for s in range(S)) for n in (110,129)])
print("    first n with entrywise bounds:",next(n for n in range(1,130) if all(2*lo*W[n][s]<=10**12*W[n+1][s]<=2*hi*W[n][s] for s in range(S))))
print("    share of O_n at n = 10, 20, 31, 50, 100:",[round(W[n][0]/2**n,6) for n in (10,20,31,50,100)])
# Proposition 10 by brute force: tops (layers 0..2), layer 3 from the rule
# f(v) = t(v1)+t(v2)+t(v) mod 2 at heights 0..2. Which tops have f = 0 there?
words=[()]+[(c,) for c in (1,2)]+list(itertools.product((1,2),repeat=2))
passing=[]
for bits in itertools.product((0,1),repeat=7):
    T=dict(zip(words,bits))
    def Pz(z): return tuple(c if j==0 else (c if not T[z[:j-1]] else 3-c) for j,c in enumerate(z))
    for z in itertools.product((1,2),repeat=2):
        T[(1,)+z]=T[z]; T[(2,)+z]=T[z]^T[Pz(z)]
    if all((T[v+(1,)]^T[v+(2,)]^T[v])==0 for v in words): passing.append(bits)
assert passing==[(0,)*7,(1,1,0,1,0,0,0)]
print("(f) tops with f=0 at lengths 0-2 (t(e);t1,t2;t11,t12,t21,t22):",passing)
