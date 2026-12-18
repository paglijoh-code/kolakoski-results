def gen(b, wrong, N):
    x = [1,b]
    i = 1
    while len(x)<N:
        w = [b if i%2 else 1]*x[i]
        if wrong and w==[2,2]:
            w[1]=1
        if i==1:
            w=w[1:]
        x.extend(w)
        i+=1
    return bytes(x[:N])

def masks(x,n,b):
    m={}
    for i in range(len(x)-n):
        v=x[i:i+n]
        t=2*(i%2)+int(x[i+n]==b)
        m[v]=m.get(v,0)|(1<<t)
    return m

for b,wrong in [(2,False),(3,False),(2,True)]:
    x=gen(b,wrong,131072)
    print('rule',b,wrong,'prefix',''.join(map(str,x[:16])))
    print('n factors special mixed four lifted failed')
    for n in (4,8,16,32,64):
        m=masks(x,n,b)
        special=sum(bool(z&5 and z&10) for z in m.values())
        mixed=sum(bool(z&3 and z&12) for z in m.values())
        four=sum(z==15 for z in m.values())
        # Input first N/3 ensures enough room for the image and both tests.
        a=masks(x[:len(x)//3],n,b)
        seen=set()
        failed=0
        for v,z in a.items():
            for t in (0,1):
                if ((z>>(2*t))&3)!=3: continue
                u=b''.join(bytes([b if (j+t)%2 else 1])*d
                            for j,d in enumerate(v))
                u+=bytes([b if (n+t)%2 else 1])
                assert u not in seen
                seen.add(u)
                if not all(u+bytes([d]) in x for d in (1,b)):
                    failed+=1
        if not wrong: assert failed==0
        print(n,len(m),special,mixed,four,len(seen),failed)
