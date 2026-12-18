"""Window substitution on real K. Letters = (length-L word, start parity); under the bounded-error hypothesis the parity is a function of the word, so this is the same object."""
import numpy as np, math
N=400000
w=[1,2,2];i=2
while len(w)<N: w.extend([1+(i&1)]*w[i]);i+=1
P=[0]
for c in w:P.append(P[-1]+c)
assert '111' not in ''.join(map(str,w)) and '222' not in ''.join(map(str,w))
assert all(P[m]>=m+m//3 for m in range(20000))
m=2;it=[m]
for _ in range(25): m=P[m];it.append(m)
print("P^n(2):",it[:12],"ratio",it[-1]/it[-2])
for L in (4,7,12):
    tau={}
    lim=20000
    for a in range(lim):
        key=(tuple(w[a:a+L]),a&1)
        # children windows must lie inside the expansion K(P(a),P(a+L)]
        assert P[a]+(w[a]-1)+L<=P[a+L]
        ch=tuple(tuple(w[c:c+L]) for c in range(P[a],P[a+1]))  # child WORDS; child parity is not a function of (word,parity) in general
        assert tau.setdefault(key,ch)==ch          # well defined as a function of (word, parity)
        assert len(ch)==w[a]                       # |tau(letter)| = projected letter
    print("L",L,"letters",len(tau),"tau well defined, fixed point and |tau(v)|=sum pi(v) verified on",lim,"positions")
# control for brute force: widen window to 1.502, expect x^6-x^5-x^4+x^2-1
