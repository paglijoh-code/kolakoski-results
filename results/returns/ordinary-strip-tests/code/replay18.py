from itertools import accumulate, combinations, groupby
import json

N = 65536
k = [0,1,2,2]
for run in range(3,N+1):
    if len(k)>N: break
    k.extend([2-run%2]*k[run])
k = k[:N+1]
lengths = [len(list(g)) for _,g in groupby(k[1:])]
assert lengths[:-1]==k[1:len(lengths)]
P = list(accumulate(k))

def separation(t,y):
    u,v=t,y
    for i in range(11):
        if (u-v)%2:
            return [t,y,i,u,v]
        if i < 10:
            u,v=P[u],P[v]
    raise ValueError((t,y))

# The contact pairs in root-test imply all starts >= next_left are
# covered for h<=1: the next interval has positive width, and all
# consecutive intervals after contact overlap by at least two.
for a,b,last in [(6,6,16),(7,7,28),(7,8,13),(8,8,33),(8,9,23),
                 (9,9,994),(10,11,42),(11,12,71)]:
    bands=[]
    l,r=a,b
    while l<last:
        bands.append((l,r))
        l,r=P[l]-1,P[r]+1
    assert l==last and bands[-1][1]>=last and r>l
    for h in (0,1):
        pool=[x for x in range(6,last) if not any(u<=x and x+h<=v for u,v in bands)]
        tests=[separation(x,y) for x,y in combinations(pool,2)
               if (x-y)%2==0 and k[x+1:x+1+h]==k[y+1:y+1+h]
               and k[x]!=k[y] and k[x+h+1]!=k[y+h+1]]
        print(json.dumps(dict(seed=[a,b],width=h,pool=pool,tests=tests),separators=(',',':')))
