"""Exceptional matches outside a supplied chain. No assumptions about which second root exists."""
import json
from itertools import accumulate

N = 65536
k = [0,1,2,2]
j = 3
while len(k) <= N:
    k.extend([2-j%2]*k[j])
    j += 1
p = list(accumulate(k[:N+1]))

def uncovered(a,b,h):
    starts = set(range(6,a))
    while True:
        c = p[a]-1
        starts.update(range(max(a,b-h+1), c))
        if b>=c:
            return sorted(starts)
        a,b = c,p[b]+1

def compare(t,y):
    left,right = t,y
    i = 0
    while left%2 == right%2:
        if right>N:
            return [t,y,None,left,right]
        left,right = p[left],p[right]
        i += 1
    return [t,y,i,left,right]

for a,d in [(6,0),(7,0),(7,1),(8,0),(8,1),(9,0),(10,1),(11,1)]:
    for h in (0,1):
        pool = uncovered(a,a+d,h)
        tests = []
        for t in pool:
            for y in pool:
                if y<=t or (y-t)%2:
                    continue
                if k[t+1:t+1+h]!=k[y+1:y+1+h]:
                    continue
                if k[t]==k[y] or k[t+h+1]==k[y+h+1]:
                    continue
                tests.append(compare(t,y))
        print(json.dumps(dict(seed=[a,a+d],width=h,pool=pool,tests=tests),separators=(',',':')))
