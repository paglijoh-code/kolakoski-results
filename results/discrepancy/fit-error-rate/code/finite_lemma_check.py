# Exhaustive check of the shifted-birth counting in the Finite Lemma.
# For each n: b = first cut whose n-window already occurred at a cut of opposite parity.
# Cuts 0..b-1 are conflict-free; H = max j with U_j <= b.  For EVERY new pair x in E_{j+1}\E_j (2<=j<H)
# and EVERY shift s=1..n//8 check: w_{n+1}(y-s) in E_j \ E_{j-2}; the floor(n/8) words are distinct.
# Also check E_j strictly increasing and (H-2)floor(n/8) <= 2|E_H|.
from itertools import accumulate
from bisect import bisect_right
import sys
def kol(N):
    a=[1,2,2]; i=2
    while len(a)<N:
        a.extend([1 if i%2==0 else 2]*a[i]); i+=1
    return bytes(a[:N])
N=1_200_000
w=kol(N); P=list(accumulate(w,initial=0))
# sanity: K is its own run-length encoding
assert all(w[P[i]:P[i+1]]==bytes([1+i%2])*w[i] for i in range(200000))
tot_new=tot_shift=0
for n in [16,24,32,64,128,256,384,512,768,1024,1280,1536,2048]:
    seen={}; b=None
    for x in range(N-n):
        v=w[x:x+n]; a=seen.setdefault(v,x)
        if (x-a)%2: b=x; break
    if b is None: print(n,"no conflict found in range"); continue
    U=[8*n]
    while P[U[-1]]<=b: U.append(P[U[-1]])
    H=len(U)-1
    if U[0]>b: print(f"n={n} first conflict at cut {b} < U_0={8*n}: lemma vacuous"); continue
    # first occurrence of each (n+1)-word among cuts < U_H-1
    first={}; wid=[0]*(U[H])
    for x in range(U[H]-1):
        wid[x]=first.setdefault(w[x:x+n+1],x)      # wid[x] = first cut with the same (n+1)-word
    def inE(x,j): return wid[x] < U[j]-1          # word at x belongs to E_j
    sizes=[len({wid[x] for x in range(U[j]-1)}) for j in range(H+1)]
    strict=all(sizes[j]<sizes[j+1] for j in range(H))
    new=sh=0
    for j in range(2,H):
        for x in range(U[j]-1,U[j+1]-1):
            if inE(x,j): continue
            new+=1
            y=bisect_right(P,x)-1; r=x-P[y]
            assert r in (0,1) and U[j-1]-1<=y<U[j]
            ids=set()
            for s in range(1,n//8+1):
                z=y-s
                assert z<U[j]-1 and inE(z,j) and not inE(z,j-2), (n,j,x,s)
                ids.add(wid[z]); sh+=1
            assert len(ids)==n//8
    ok=(H-2)*(n//8)<=2*sizes[H]
    print(f"n={n} first-conflict cut b={b} H={H} |E_j|={sizes} strict={strict} new pairs={new} shifts={sh} (5):{(H-2)*(n//8)}<={2*sizes[H]} {ok}")
    assert ok and (strict or H==0)
    tot_new+=new; tot_shift+=sh
print("TOTAL new pairs",tot_new,"shift checks",tot_shift,"all passed")
