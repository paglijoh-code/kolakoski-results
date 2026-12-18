"""A literal self-reading construction with a changeable core and sparse errors.
This stress test uses finite histories only. No asymptotic conclusion from data.
"""
from itertools import groupby,product
from random import Random

def expand(x,bit):
    out=bytearray()
    for a in x:
        out.append(1+bit)
        if a==2:out.append(1+bit)
        bit^=1
    return out

def prepare(rest,num,den):
    y=bytearray(rest)
    budget=len(y)*num//den
    for i,c in enumerate(y):
        if budget==0:break
        if c==2:
            y[i]=1;budget-=1
    return y

class Engine:
    def __init__(self,phase,initial=40,second=0):
        self.Y=bytearray([2])*(initial+(phase-initial)%2)
        self.Y[-1]-=second
        self.W=expand(self.Y,0)
        self.ends=[]
    def epoch(self,seed,ph,num,den):
        r,s=len(self.Y),len(self.W)
        assert len(seed)>=3 and s-r>len(seed)+1 and (r&1)==ph[0]
        tail=1;gap=1
        core=bytearray(seed)
        bg=self.W[r+len(core)+gap:s-tail]
        errors=0
        for j,(bit,nxt) in enumerate(zip(ph,ph[1:])):
            assert bit==r%2
            y=prepare(bg,num,den)
            new=expand(y,(r+len(core)+gap)%2)
            g=(s+sum(core)+gap)%2
            future=expand(prepare(new,num,den),g)
            # Set the upcoming background orientation to make the row after it light.
            delta=int(2*sum(future)>3*len(future))
            row=core+bytearray([1+delta])+bytearray([1])*(gap-1)+y+bytearray([1])*tail
            assert len(row)==s-r and s%2==nxt
            nxt2=ph[j+2] if j+2<len(ph) else 0
            adjust=(nxt2-s-sum(row))%2
            row[-1]+=adjust
            err=sum(a!=b for a,b in zip(row,self.W[r:s]))
            assert err<=gap+tail+len(bg)*num//den+(len(core) if j==0 else 0)
            errors+=err
            if j>1:
                assert 2*sum(bg)<=3*len(bg)+2
                assert (len(new)*den <= (1.5*den-num)*len(bg)+6*den)
            core=expand(core,bit)
            out=expand(row,bit)
            gap+=delta
            assert out[:len(core)]==core and out[len(core)+gap:len(core)+gap+len(new)]==new
            self.Y.extend(row);self.W.extend(out)
            bg=new;tail+=adjust
            r,s=s,s+len(out)
            assert r==len(self.Y) and s==len(self.W)
        self.ends.append((r,s,len(core),len(bg),gap,tail,errors))
    def check(self):
        runs=bytearray(sum(1 for _ in g) for _,g in groupby(self.W))
        assert runs==self.Y
        assert sum(a!=b for a,b in zip(self.W,self.Y))==sum(s[-1] for s in self.ends)+self.initial_errors
    def start(self):
        self.initial_errors=sum(a!=b for a,b in zip(self.W,self.Y))

def stress():
    cnt=0
    for bits in product(range(2),repeat=7):
        for seed in product((1,2),repeat=3):
            e=Engine(bits[0],10,bits[1]);e.start()
            e.epoch(seed,bits,1,8)
            e.check();cnt+=1
    print('short histories checked',cnt)
    rand=Random(1046)
    e=Engine(1,12);e.start()
    for k,n in enumerate((10,9,8)):
        ph=[len(e.Y)%2,len(e.W)%2]+[rand.randrange(2) for _ in range(n-1)]
        e.epoch([1,2,2,1,2],ph,1,8+k)
        print('start end core other gap tail edits',*e.ends[-1])
    e.check()
    print('verified exact run lengths',len(e.Y))
if __name__=='__main__':stress()
