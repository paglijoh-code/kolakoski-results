"""Independent checks for Sections 7 and 8, written by a reader; imports none of the other programs.  About 20 seconds.
Smoothness is tested by the usual derivative with incomplete end runs dropped."""
from itertools import product, groupby
from functools import lru_cache
def rl(w): return [len(list(g)) for _,g in groupby(w)]
@lru_cache(None)
def smooth(w):
    if len(w)<=1: return True
    r=rl(w)
    if max(r)>2: return False
    i=1 if r[0]==1 else 0; j=len(r)-1 if r[-1]==1 else len(r)
    return smooth(''.join(map(str,r[i:j])))
def E(w,c):
    o=[]; 
    for a in w: o.append(c*int(a)); c='21'[int(c)-1]
    return ''.join(o)
def bar(c): return '21'[int(c)-1]
S=[[''],['1','2']]
for n in range(2,46): S.append([w+c for w in S[-1] for c in '12' if smooth(w+c)])
# A. core and transient walks
W=[w for n in range(1,9) for w in map(''.join,product('12',repeat=n)) if '111' not in w and '222' not in w]
V={(a,b) for a in W for b in W if a[0]!=b[0] and a[-1]!=b[-1] and (len(a)-len(b))%2==0}
def st(s,c): return tuple(E(w,c)[1:-1] for w in s)
succ={v:[(c,st(v,c)) for c in '12' if st(v,c) in V] for v in V}
U=set(V)
while True:
    img={z for v in U for _,z in succ[v]}
    U2={v for v in U if v in img and any(z in U for _,z in succ[v])}
    if U2==U: break
    U=U2
core={v:[(c,z) for c,z in succ[v] if z in U] for v in U}
assert all(len(x)==1 for x in core.values()); 
cur=V-U; k=0
while cur: cur={z for v in cur for _,z in succ[v] if z not in U}; k+=1
print('A vertices',len(V),'core',len(U),'walks outside the core have at most',k-1,'edges')
# B. exits
nx=lambda s:[sum(map(int,w))-2 for w in s]
mx=0; single=set(); rec=set()
def ex(s,d,lens):
    global mx
    mx=max(mx,d); assert s not in U
    if all(s): rec.add(s)
    if set(s)=={'1','2'}: single.add(d)
    if (lens[0]-lens[1])%2==0:                     # lens: signed lengths S-2 (a trimmed '1' has length -1)
        assert min(lens)>0
        for c in '12': ex(st(s,c),d+1,nx(s))
for v in U:
    rec.add(v); ex(st(v,bar(core[v][0][0])),1,nx(v))
print('B longest exit',mx,'single-letter exits',single,'max listed length',max(max(map(len,s)) for s in rec))
# C. Lemma 6
lam={}
for a,b in U:
    l={w[1] for w in ('12','21') if smooth(w+a) and smooth(w+b)}; r={w[0] for w in ('12','21') if smooth(a+w) and smooth(b+w)}
    assert l==r and len(l)==1; lam[a,b]=l.pop()
    c=lam[a,b]; p=tuple(''.join(map(str,rl(c+w+c))) for w in (a,b)); assert p in U and core[p][0]==(c,(a,b))
print('C forced letters ok', sorted((*k,v) for k,v in lam.items() if k[0]<k[1]))
# D. Lemma 7, with and without the requirement that the two starting rows are smooth
for need in (True,False):
 best=(0,0); cnt=0
 for m in range(1,8):
   for M in S[m]:
     for e in U:
       for f in U:
         if m>1 and (M[0]!=lam[e] or M[-1]!=lam[f]): continue
         if need and not (smooth(e[0]+M+f[0]) and smooth(e[1]+M+f[1])): continue
         cnt+=1; x,p,q,n=M,e,f,0
         while n<200:
             p,q=core[p][0][1],core[q][0][1]; mid=E(x,bar(lam[p]))
             if mid[-1]==lam[q]: break
             x=lam[p]+mid+lam[q]; n+=1
         best=(max(best[0],n),max(best[1],len(x)))
 print('D rows smooth:',need,'starts',cnt,'most expansions, longest region',best)
# E. Lemma 8
w=0
for a,b in U:
    z=bar(lam[a,b])
    for m in range(1,13):
        if any(smooth(l+z+a+M) and smooth(bar(l)+z+b+M) for l in '12' for M in S[m]): w=m
print('E longest right region with a wrong single letter',w)
# F. direct test of Lemma 9 (mirror): maximal left flank A, right agreement of length G; is reversed A a prefix of M ?
G=40; tot=badc=0; longest=0; viol=[]
def left(ab,M,F,A=''):
    global tot,badc,longest
    a,b=ab
    for l in '12':
        if smooth(l+A+a+M) and smooth(bar(l)+A+b+M):
            tot+=1; longest=max(longest,len(A))
            if A[::-1]!=M[:len(A)]: badc+=1; viol.append((l+A,a,b,M))
    if len(A)<F:
        for c in '12':
            if smooth(c+A+a+M) and smooth(c+A+b+M): left(ab,M,F,c+A)
for ab in sorted(U):
    for M in S[G]:
        if smooth(ab[0]+M) and smooth(ab[1]+M): left(ab,M,30)
print('F mirror: maximal flanks tested',tot,'longest',longest,'violations',badc)
# the violations must be cases outside Lemma 9: |M| = 40 is too short to keep 8 letters when A dies.  Decode them by hand:
def dec(l,A,a,b,M):
    h=0; out=[(len(A),len(M))]
    while len(A)>=2 and len(M)>=2:
        c=A[-1]; d=M[0]
        F=rl(A[1:-1]); a,b=(''.join(map(str,rl(c+w+d))) for w in (a,b)); A=''.join(map(str,F))
        r=rl(M[1:]); M=''.join(map(str,r[:-1]))            # last run of M may be cut
        h+=1; out.append((len(A),len(M)))
    return out,A,a,b,M
for w in viol: print('  violation',w,'\n   lengths (A,M) by height, last state:',dec(w[0][0],w[0][1:],*w[1:]))
# G. constants
phi=lambda k:2+2*k-k//3
def it(k,n):
    for _ in range(n): k=phi(k)
    return k
def h(d):
    b,j=9,0
    while j==0 or b<=d: b+=b//3-2; j+=1
    return j
T=lambda d:it(44,max(h(d)+5,10))+1
print('G',[it(1,i) for i in range(7)],it(44,6)+1,T(9),T(36),(5/4)**10,(5/4)**3, 2*1.5**32/4.112, (4*2*1.5**32/4.112-2)/3)
# H. length ratios
rows={'2'}; out=[]
for n in range(1,17):
    rows={E(r,'1') for r in rows}|{E(r,'2') for r in rows}
    L=[len(r) for r in rows]; out.append(round(max(L)/min(L),4))
print('H rho(1..16)',out)
