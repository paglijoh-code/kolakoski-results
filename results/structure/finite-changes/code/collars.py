from itertools import product
from math import log

def words():
    for n in range(1,9):
        for x in product("12",repeat=n):
            w="".join(x)
            if not ("111" in w or "222" in w):
                yield w

def step(w,c):
    blocks=[str(1+(c^int(i%2)))*int(s) for i,s in enumerate(w)]
    return "".join(blocks)[1:-1]

W=list(words())
V={(x,y) for x in W for y in W if x[0]!=y[0] and x[-1]!=y[-1]
   and (len(x)-len(y))%2==0}
core=set()
for v in V:
    for code in product(range(2),repeat=4):
        a,b=v
        for c in code:
            a,b=step(a,c),step(b,c)
            if (a,b) not in V:
                break
        else:
            if (a,b)==v:
                core.add(v)
                break
print("four-step returns",len(core))
assert len(core)==10
T=V-core
sizes=[]
while T:
    sizes.append(len(T))
    T={(step(a,c),step(b,c)) for a,b in T for c in range(2)} & (V-core)
    assert len(sizes)<=10
print("transient sets",sizes+[0])

def bound(d):
    # d is the maximum of the two central lengths.
    b,h=9,0
    while b<=d or not h:
        b+=b//3-2
        h+=1
    r=2
    for i in range(h+5-1):
        r=3+2*(r-1)-(r-1)//3
    return h,h+5,r
for d in [1,9,10,12,20,25,26,36,37,50,100,1000,10000]:
    print(d,*bound(d))
print("exponents","%.9f"%(log(5/3)/log(4/3)),
      "%.9f"%(log(1.500075)/log(1.499925)))
