# Python 3. No third-party packages. Run without -O.
from fractions import Fraction as F
from random import Random
from bisect import bisect_right
from itertools import accumulate
def word(n,rule="K"):
    # Initial singleton, followed by the output of the first even run.
    a = {"K":[1,2,2], "odd":[1,3,3,3], "gate":[1,2,1]}[rule]
    i = 2
    while len(a)<n:
        r=a[i]
        v=1 if i%2==0 else (3 if rule=="odd" else 2)
        a.extend([2,1] if rule=="gate" and v==2 and r==2 else [v]*r)
        i+=1
    return bytes(a[:n])
def sums(a):
    return list(accumulate(a,initial=0))
def errors(a):
    p=sums(a)
    return sum(a[p[i]:p[i+1]]!=bytes([1+i%2])*v
               for i,v in enumerate(a) if p[i+1]<=len(a))
def conflict(w,n):
    seen={}
    for b in range(len(w)-n+1):
        a=seen.setdefault(w[b:b+n],b)
        if (b-a)%2: return a,b
def complement(a,b,k,w,p):
    assert w[a:a+k]==w[b:b+k] and (a-b)%2
    r=p[a+k]-p[a]
    assert p[b+k]-p[b]==r
    return sum(w[p[a]+j]+w[p[b]+j]!=3 for j in range(r))
def arithmetic():
    a,b=F(1499,1000),F(1501,1000)
    assert b**3*(1+a-a*a)<1<a*a-1
    assert 4+5*a-6*a*a<0 and b**4*(1+b-b*b)>b*b-1
    assert b**6-2*a**5+b**4-a*a+b-1<0
    # Exact atanh series bounds for ln x, x in (1,3].
    def ln(x):
        t=(x-1)/(x+1)
        v=2*sum(t**i/i for i in range(1,61,2))
        return v,v+2*t**61/(61*(1-t*t))
    c=F(58488,100000)
    z=ln(F(3))[1]/ln(F(3,2))[0]+F(23,100000)
    assert c*(z-1)<1
    print("Pisot interval and exponent pass",round(float(c*(z-1)),10))
def audit():
    # Each j is tested while w(x) is parity unique at cuts < U_{j+1}.
    # First appearance of a conflict at cut b allows us to stop there.
    nmax=1536
    w=word(500000); p=sums(w)
    rows=shift=images=0
    for n in [16,19,32,48,64,96,128,160,256,384,512,768,1024,nmax]:
        a,b=conflict(w,n)
        assert p[b+n] <= len(w)
        assert complement(a,b,n,w,p)==0
        u=[8*n]
        while p[u[-1]]<=b: u.append(p[u[-1]])
        end=min(len(u)-1,6)
        seen={}
        for x in range(u[end]-1):
            seen.setdefault(w[x:x+n+1],x)
        starts=set(seen.values())
        for j in range(2,end):
            # sample one new adjacent pair at the end of each epoch
            x=next(i for i in range(u[j+1]-2,u[j]-2,-1) if i in starts)
            y=bisect_right(p,x)-1
            assert u[j-1]-1<=y<u[j]
            labels=[]
            for s in range(1,n//8+1):
                z=y-s
                q=w[z:z+n+1]
                v=seen[q]
                assert u[j-2]-1<=v<u[j]-1
                assert p[z+n+1]-p[y]>=n+2
                assert w[x:x+n+1]==w[p[v+s]+x-p[y]:p[v+s]+x-p[y]+n+1]
                labels.append(q)
                shift+=1
            assert len(set(labels))==len(labels)
            rows+=1
        # Every available child window from every input site in range
        tab={}
        for y in range(u[end-1] if end>=1 else 0):
            old=w[y:y+n]
            children=tuple(w[t:t+n] for t in range(p[y],p[y+1]))
            assert tab.setdefault(old,children)==children
            images+=1
        if n in (384,768,1024,1536):
            print("n first-a first-b checked-epochs",n,a,b,max(0,end-2))
    print("epochs shifts substitutions",rows,shift,images)
def controls():
    n=32768
    rng=Random(108)
    k=word(n)
    iid=bytes(1+(rng.randrange(100)<53) for _ in range(n))
    few=bytearray(k)
    few[127]=3-few[127]
    flips=bytearray(k)
    for j in range(61,n,97):
        if flips[j]==1: flips[j]=2
    cases=[("K",k),("iid",iid),("one",bytes(few)),("flips",bytes(flips)),
           ("odd",word(n,"odd")),("gate",word(n,"gate"))]
    for name,w in cases:
        p=sums(w)
        assert (errors(w)==0)==(name=="K")
        if name=="odd":
            assert all((y-x)%2==0 for x,y in enumerate(p))
        k=8
        # Repeat the test at every subsequent cut with a preceding opposite copy.
        seen={}
        attempts=bad=0
        for b in range(n//3-k+1):
            v=w[b:b+k]
            if (v,1-b%2) in seen:
                a=seen[v,1-b%2]
                bad+=bool(complement(a,b,k,w,p))
                attempts+=1
            seen.setdefault((v,b%2),b)
        if name=="K": assert not bad and attempts>0
        if name in ("one","gate","flips","iid"): assert bad>0
        if name=="odd": assert not attempts
        print(name,"#high",sum(v>1 for v in w),"literal failures",errors(w),
              "failed pairs",bad,"of",attempts)
def finite():
    # Check a concrete version of the anchored interval implication.
    # At 8, all starting offsets with a common 8-word and opposite parity,
    # and one rational slope on either side. Also test the chord directly.
    w=word(20000)
    p=sums(w)
    n=8
    seen={}
    visits=0
    for b in range(8000):
        v=w[b:b+n]
        if (v,1-b%2) in seen:
            a=seen[v,1-b%2]
            assert p[b+n]<=len(w)
            u,t=p[a],p[b]
            L=p[a+n]-u
            for m in range(1,L+1):
                assert p[u+m]-p[u]+p[t+m]-p[t]==3*m
            for A,B in ((149,100),(151,100),(p[-1],len(w))):
                X=B*(p[u+L]-p[u])-A*L
                Y=B*(p[t+L]-p[t])-A*L
                assert 2*max(abs(X),abs(Y))>=abs(3*B-2*A)*L
            visits+=1
        seen.setdefault((v,b%2),b)
    print("exact anchored comparisons",visits)
arithmetic()
audit()
controls()
finite()
def odd_loop():
    # A=11 B=13 C=33. The fourth formal letter 31 is not needed.
    t={'A':'B','B':'BC','C':'ABC'}
    def it(w,j):
        for _ in range(j): w=''.join(t[v] for v in w)
        return w
    def letters(w):
        return bytes(int(n) for v in w for n in {'A':'11','B':'13','C':'33'}[v])
    assert it('B',2)=='BCABC'
    assert letters(it('B',11))==word(2*len(it('B',11)),'odd')
    # Numerical slope 2.21 used only in the exact finite algebra check.
    def cost(w): return 100*len(it(w,1))-221*len(w)
    for m in range(1,7):
        for s in (0,1):
            # Prefixes generated by choosing either occurrence, outermost first.
            cuts=[0]
            for _ in range(m):
                row=it('B',2*_ )
                cuts=[len(it(row[:i],2))+skip for i in cuts for skip in (0,3)]
                assert all(it(row,2)[c]=='B' for c in cuts)
            before=it('B',2*m)
            val=[cost(it(before[:i],s)) for i in cuts]
            assert max(val)-min(val)==sum(abs(cost(it('BCA',2*j+s))) for j in range(m))
    print("odd control, 12 independent-choice identities pass")
odd_loop()
