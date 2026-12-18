def seq(n,d):
    x=bytearray([1]+[d]*d)
    i=2
    while len(x)<n:
        x.extend([1 if i%2==0 else d]*x[i])
        i+=1
    return bytes(x[:n])

def check(d,n):
    x=seq(n,d)
    inv=bytes.maketrans(bytes([1,d]),bytes([d,1]))
    # Endpoints p[i] and run index (zero based) for each output site.
    p=[0]
    r=[]
    for i,a in enumerate(x):
        p.append(p[-1]+a)
        r.extend([i]*a)
    assert all(x[j]==1+(d-1)*(r[j]%2) for j in range(n))
    for m in (8,16,32,64,128,256):
        old={}
        count=0
        deepest=0
        for j in range(n-m+1):
            w=x[j:j+m]
            key=(w[::-1],j%2)
            old[w,j%2]=j
            if key not in old:
                continue
            i=old[key]
            a,b=p[i],p[i+m]
            c,e=p[j],p[j+m]
            if max(b,e)>n:
                break
            assert x[a:b]==x[c:e][::-1].translate(inv)
            count+=1
            u,v=a,e
            h=0
            while b-a>=4*d:
                a,b,c,e=r[a]+1,r[b-1],r[c]+1,r[e-1]
                h+=1
                assert b-a==e-c>0 and x[a:b]==x[c:e][::-1]
                l,t=a,e
                for k in range(h):
                    assert (l+t)%2==int(k<h-1)
                    l,t=p[l],p[t]
                assert l>=u and t<=v
            deepest=max(deepest,h)
        print(d,m,count,deepest)

for d in (2,3):
    check(d,2**16)
