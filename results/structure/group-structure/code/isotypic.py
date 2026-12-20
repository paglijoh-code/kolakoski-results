import numpy as np
from scipy.linalg import null_space
def level(n):
    A=B=np.array([0])
    for k in range(n):
        a=len(A); A,B=np.r_[a+A,B],np.r_[a+A[A],B[B]]
    return A,B
def P(perm):
    m=len(perm); M=np.zeros((m,m)); M[perm,np.arange(m)]=1; return M
def oddrep(n):
    A,B=level(n); PA,PB=P(A),P(B); m=2**n
    # basis e_{t0}-e_{t1} for tail... last bit odd: f(u0)=-f(u1)
    Q=np.zeros((m,m//2))
    for j in range(m//2): Q[2*j,j]=1/np.sqrt(2); Q[2*j+1,j]=-1/np.sqrt(2)
    return Q.T@PA@Q, Q.T@PB@Q
def comm_dim(gens):
    m=gens[0].shape[0]; I=np.eye(m)
    rows=[np.kron(I,g)-np.kron(g.T,I) for g in gens]
    return null_space(np.vstack(rows)).shape[1]
S=np.array([[0,1],[1,0]],float); X=np.diag([-1.,1.])
for n in range(3,10):
    A=S@X; B=A@X
    oA,oB=oddrep(n)
    # check odd space invariant (Q^T P Q orthogonal)
    assert np.allclose(oA@oA.T,np.eye(len(oA)))
    sp1=np.sort(np.linalg.eigvalsh((A+A.T+B+B.T)/4)); sp2=np.sort(np.linalg.eigvalsh((oA+oA.T+oB+oB.T)/4))
    ok=np.allclose(np.sort(np.r_[sp1,sp1]),sp2)
    cs=comm_dim([A,B]) if n<=7 else None; cv=comm_dim([oA,oB]) if n<=6 else None
    # also check traces of random words agree (character): tr V = 2 tr sigma
    rng=np.random.default_rng(n); okc=True
    for _ in range(200):
        w=rng.integers(0,4,size=rng.integers(1,12))
        M1=np.eye(len(A)); M2=np.eye(len(oA))
        for c in w:
            M1=M1@[A,B,A.T,B.T][c]; M2=M2@[oA,oB,oA.T,oB.T][c]
        okc&=abs(np.trace(M2)-2*np.trace(M1))<1e-8
    print(n,"spectrum doubled",ok,"char V=2 char sigma",okc,"comm(sigma)",cs,"comm(V)",cv)
    m=len(A); J=np.eye(m); Z=np.zeros((m,m))
    S=np.block([[Z,J],[J,Z]]); X=np.block([[A,Z],[Z,B]])
