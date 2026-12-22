# Six words of W_2 (words in x, y that become trivial after two formal expansions), printed as GAP exponent lists
# [generator, exponent, generator, exponent, ...] for orbits.g.  Each word is checked by formal expansion before it is
# printed (functions phi, toE, triv; the search in lift needs no trust).  Usage: python3 -I words.py > words.g ; needs only the standard library.
import itertools
def red(w):
    o=[]
    for c in w:
        if o and o[-1]==-c:o.pop()
        else:o.append(c)
    return tuple(o)
def inv(w):return tuple(-c for c in reversed(w))
def mul(*ws):
    r=()
    for w in ws:r=red(r+tuple(w))
    return r
def pw(w,n):
    if n<0:return pw(inv(w),-n)
    r=()
    for _ in range(n):r=mul(r,w)
    return r
def cj(g,w):return mul(g,w,inv(g))
def com(a,b):return mul(a,b,inv(a),inv(b))
x=(1,);y=(2,);p=mul(pw(y,3),pw(x,3))
r=pw(mul(x,inv(y),x),2);t=pw(mul(y,inv(x),y),2)
def sub(w,X,Y):
    r=()
    for c in w:
        g=X if abs(c)==1 else Y
        r=mul(r,g if c>0 else inv(g))
    return r
mu=lambda w:tuple(-c for c in w)
th=lambda w:sub(w,mul(inv(x),y),mul(y,inv(x)))
# formal sections: words in s,x ; s=3 with s^2=1
def redP(w):
    o=[]
    for c in w:
        if abs(c)==3:
            if o and o[-1]==3:o.pop()
            else:o.append(3)
        elif o and o[-1]==-c:o.pop()
        else:o.append(c)
    return tuple(o)
def phi(w,i):
    A=(3,1);B=(3,1,1);Ai=(-1,3);Bi=(-1,-1,3)
    P=[(A,Ai),(B,Bi)]
    if i:P=P[::-1]
    o=()
    for c in w:o=redP(o+P[abs(c)-1][0 if c>0 else 1])
    return o
def toE(w): # word of P with even s -> E
    f=0;o=[]
    for c in w:
        if c==3:f^=1
        else:o.append((2 if f else 1)*(1 if c>0 else -1))
    assert f==0
    return red(o)
def lift(n):
    """n in C: word with formal sections (1,n)"""
    F=[];w=n
    while True:
        # negative y
        if -2 in w:
            i=w.index(-2);a=w[:i];b=w[i+1:]
            F.append((mul(a,(1,1,1)),-1)); w=mul(a,(1,1,1,2,2),b); continue
        for i in range(len(w)-2):
            if w[i:i+3]==(2,2,2):break
        else:i=-1
        if i>=0:
            a=w[:i];F.append((a,1));w=mul(a,(-1,-1,-1),w[i+3:]);continue
        # x powers after a y: find 2 followed by x^3 or x^-1
        hit=False
        for i in range(len(w)-1):
            if w[i]==2 and w[i+1]==-1:
                a=w[:i];F.append((mul(a,y),-1));F.append((a,1));w=mul(a,(-1,-1,-1,2),(1,1,1),w[i+1:]);hit=True;break
            if w[i]==2 and w[i+1:i+4]==(1,1,1):
                a=w[:i];F.append((mul(a,(-2,-2)),1));F.append((mul(a,(-2,-2,-2)),-1));w=mul(a,(1,1,1,2),w[i+4:]);hit=True;break
        if not hit:break
    if w!=():return None
    chk=();v=()
    for u,e in F:
        chk=mul(chk,cj(u,p if e>0 else inv(p)))
        v=mul(v,cj(th(mu(u)),r if e>0 else inv(r)))
    assert chk==n
    assert phi(v,0)==() and toE(phi(v,1))==n
    return v
a=mul(x,y);b=mul(y,x);al=mul(y,inv(t),inv(y))
X1=cj(inv(x),al);X2=cj(pw(x,-2),al)
T=mul(cj(inv(a),mul(al,X1,X2)),cj(inv(b),mul(X1,al,cj(inv(a),X2))))
out=[]
def triv(w,d):
    if w==():return True
    if d==0:return False
    return triv(toE(phi(w,0)),d-1) and triv(toE(phi(w,1)),d-1)
W1=[com(cj(g,r),cj(h,T)) for g in [(),x,y] for h in [(),x]]
for n in W1:
    assert triv(n,1)
    v=lift(n)
    if v is not None:
        assert triv(v,2) and not triv(v,1); out.append(v)
if __name__=="__main__":
    def g(w):
        return '['+','.join(','.join(map(str,(abs(k),(1 if k>0 else -1)*len(list(q))))) for k,q in itertools.groupby(w))+']'
    print('extra:=['+',\n'.join(g(w) for w in out)+'];;')
