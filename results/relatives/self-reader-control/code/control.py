# Deterministic small tests for the three-letter construction.
# Checks for NOTE.md section 6: (i) lengths and numbers of ones of the mark words V_1, V_2;
# (ii) for all 2^14 choices of the first fourteen colour bits after the first (rest zero, 256 runs):
#      runs are maximal and have the prescribed lengths and letters, and P^3(i) = P^2(i) mod 2 at every
#      cut where it can be evaluated; (iii) the greedy mark rule of section 3 for 64 blocks, with V_1
#      as cyclic approximant: the potential bound after every block and the cut identities.
# Standard-library Python 3. Run: python3 -I control.py
from itertools import product
def letter(i,y):
    return ((5,15)[y],10,5,15,10)[i%5]
def check(Y):
    X=[5]*5
    pos=[0,5]
    for i in range(1,len(Y)):
        X.extend([letter(i,Y[i])]*X[i]);pos.append(len(X))
    assert all(X[pos[i]:pos[i+1]]==[letter(i,y)]*X[i] for i,y in enumerate(Y))
    assert all(X[pos[i]-1]!=X[pos[i]] for i in range(1,len(Y)))
    # P^3(i) may be evaluated even when it lies outside the source prefix.
    c=0
    for i in range(len(Y)+1):
        if pos[i]>len(Y) or pos[pos[i]]>len(Y):break
        j=pos[pos[i]]
        assert (pos[j]-j)%2==0
        c+=1
    return len(X),c
V='0'
for m in range(2):
    M=2**(m+8)
    W=V*M+(V+'0')*M+V.translate(str.maketrans('01','10'))+'01'*(m+1)
    assert V+V in W and '01'*(m+1) in W
    print('V',m+1,len(W),W.count('1'))
    if m==0:first=W
    V=W
print('parity samples',sum(check((0,)+ys+(0,)*241)[1] for ys in product(range(2),repeat=14)))
# Direct finite construction with cyclic approximant V_1 for 64 blocks.
# Tests ordered by R+k (k>=1), R, source word, residue, mark word.
def tests():
    a=1
    while True:
        for R in range(a):
            k=a-R
            for x in product([5,10,15],repeat=2*R+1):
                for t in range(10):
                    for z in product('01',repeat=k):
                        yield R,list(x),t,''.join(z)
        a+=1
T=tests();H=64
data=[next(T) for _ in range(H)]
A=len(first);assert A>2*H+1
X=[5]*5;Y=[0];S=[0]*H
for s in range(1,H+1):
    left=s*s;w=2*s+1
    assert len(X)>=left+w
    opt={}
    for i in range(A):
        block=(first*2)[i:i+w];opt[block]=opt.get(block,0)+1
    rules=[]
    for R,x,t,z in data[:s]:
        idx=[j for j in range(w-len(z)+1) if (j+left)%10==t and j+left>=R and
             j+left+R<len(X) and X[left+j-R:left+j+R+1]==x]
        freq=sum(c for b,c in opt.items() if b.startswith(z))
        rules.append((idx,z,freq))
    def score(b):
        vals=[S[q]+A*sum(b.startswith(z,j) for j in idx)-freq*len(idx)
              for q,(idx,z,freq) in enumerate(rules)]
        return sum(v*v<<(s-1-j) for j,v in enumerate(vals)),b,vals
    value,b,S[:s]=min(map(score,opt))
    assert value <= (1<<s)*A*A*sum((2*j+1)**2 for j in range(1,s+1))
    for i,d in enumerate(b,left):
        Y.append((i&1)^int(d));X.extend([letter(i,Y[i])]*X[i])
print('online runs, sites, cut checks',len(Y),*check(Y))
