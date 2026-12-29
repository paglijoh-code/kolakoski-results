# written only from the paper's pseudocode
import sys
sys.setrecursionlimit(10000)
d,q,sg=map(int,sys.argv[1:4]); t,h,m=5,6,4096
nxt=[(0,0)]; cost=[(0,0)]
for k in range(1,d+1):
    H=1<<(k-1); N=[None]*(2*H); C=[None]*(2*H)
    for b in (0,1):
        g=q*sg*(1 if b else -1)-1
        for r in range(H):
            s1=nxt[r][b]; s2=nxt[s1][b]
            N[b*H+r]=((1-b)*H+s1,(1-b)*H+s2)
            C[b*H+r]=(g+cost[r][b],2*g+cost[r][b]+cost[s1][b])
    nxt,cost=N,C
FULL=(1<<d)-1
def app(rec,x):
    rec=list(rec); i=0
    while True:
        if i==len(rec): rec.append(x); return tuple(rec)
        c=rec[i]
        if (c-1)%2==x-1:
            if c>=5: return None
            rec[i]=x+4; x=2
        else:
            rec[i]=x+2
            if c not in(3,4): return tuple(rec)
            x=1
        i+=1
def smooth(w):
    r=()
    for x in w:
        r=app(r,x)
        if r is None:return None
    return r
sm={}
def smc(w):
    if w not in sm: sm[w]=smooth(w)
    return sm[w]
gate=live=longest=best=0
def fwd(s,c,rec,n):
    global live,longest,best
    assert n<m,"open branch"
    for x in(1,2):
        c2=c+cost[s][x-1]
        if c2<=0: continue
        r=app(rec,x)
        if r is None: continue
        live+=1; longest=max(longest,n+1); best=max(best,c2)
        fwd(nxt[s][x-1],c2,r,n+1)
def past(sb,c,u,v,s,cv):
    global gate
    if len(u)==h:
        gate+=1; fwd(s,cv,smc(u+v),t); return
    for x in(1,2):
        c2=c+cost[sb][x-1]
        if c2<=0 and smc((x,)+u+v) is not None: past(nxt[sb][x-1],c2,(x,)+u,v,s,cv)
def start(s0,s,c,v):
    if len(v)==t: past(s0^FULL,0,(),v,s,c); return
    for x in(1,2):
        c2=c+cost[s][x-1]
        if c2>0 and smc(v+(x,)) is not None: start(s0,nxt[s][x-1],c2,v+(x,))
for s in range(1<<d): start(s,s,0,())
print(d,q,sg,"gate",gate,"live",live,"longest",longest,"max",best)
# seed
K=[1,2,2];i=2
while len(K)<3000:K+= [1+i%2]*K[i]; i+=1
A=[0];s=0;a=0
while True:
    A.append(A[-1]+cost[s][K[a]-1]); s=nxt[s][K[a]-1]; a+=1
    if a>=h and all(A[a]<=A[a-j] for j in range(1,h+1)): break
print("seed",a,s,A[a])
