from array import array
N=2_000_000
k=bytearray([1,2,2])
i=2
while len(k)<N+4:
    k.extend([1+(i%2)]*k[i]);i+=1
p=array('I',[0])
for a in k:p.append(p[-1]+a)
# exact sets are compared only at positions with enough letters left
def offsets(n):
    w=k[:n]
    t=k.find(w,1)
    while t!=-1 and t+n<=N:
        yield t
        t=k.find(w,t+1)
s=list(offsets(3))
m=2
for j in range(30):
    u=p[m]+1
    if u>N:break
    f=[a for a in s if a+u<=N]
    assert f==list(offsets(u))
    assert [a for a in s if a+m+1<=N]==list(offsets(m+1))
    print(j,m+1,u,len(f),min(f,default='-'))
    s=[p[a] for a in f if a%2==0 and p[a]<N]
    m=u
# threshold for prefix-ratio bound
A=B=2
for j in range(31):
    if j>=23: print('j',j,'P^j(2)',A,'F^j(2)',B)
    A=p[A];B=1+p[B]
