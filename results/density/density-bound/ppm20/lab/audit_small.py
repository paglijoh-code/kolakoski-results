"""Exhaustive small cases. Explore from BEFORE the historical word, without reversing.
Use only the run definition and literal expansions for each transition. No shared code.
Run from the top directory after compiling lab/bin/guard.
"""
import itertools, functools, os, subprocess, re
from pathlib import Path

def runs(w):
    return [len(list(g)) for _,g in itertools.groupby(w)]

@functools.cache
def smooth(w):
    while w:
        d=runs(w)
        if max(d)>2:return False
        if d[-1]==1:d.pop()
        if d and d[0]==1:d.pop(0)
        w=d
    return True

def slow(d,r,q,sign,t,h,cap):
    @functools.cache
    def read(s,a):
        w=[a]
        dest=[]
        value=0
        for depth,b in enumerate(s):
            v=[]
            for x in w:
                v.extend([b]*x)
                b=3-b
            w=v
            dest.append(b)
            if depth>=d-r:
                value+=sign*q*(w.count(2)-w.count(1))-len(w)
        return tuple(dest),value
    gate=live=longest=best=bad=0
    def push(s,w,v,k):
        nonlocal gate,live,longest,best,bad
        if k==t:gate+=1
        if k>t:
            live+=1
            longest=max(longest,k)
            best=max(best,v)
        if k==cap:
            bad+=1
            return
        for a in (1,2):
            sn,cost=read(s,a)
            if cost+v>0 and smooth(w+(a,)):
                push(sn,w+(a,),v+cost,k+1)
    for hist in itertools.product((1,2),repeat=h):
        if not smooth(hist):continue
        for start in itertools.product((1,2),repeat=d):
            state=start
            sums=[0]
            for x in hist:
                state,c=read(state,x)
                sums.append(sums[-1]+c)
            if sums[-1]==min(sums):
                push(state,hist,0,0)
    k=[1,2,2]; j=2
    while len(k)<10000:
        k.extend([1+j%2]*k[j]);j+=1
    state=(1,)*d
    z=[0]
    for i,x in enumerate(k,1):
        state,c=read(state,x)
        z.append(z[-1]+c)
        if i>=h and z[-1]==min(z[-h-1:]):
            state_id=int(''.join(str(bit-1) for bit in state),2)
            seed=(i,state_id,z[-1],int(''.join(map(str,k[i-h:i]))))
            break
    else:
        raise AssertionError("no seed")
    return (gate,live,longest,best,bad),seed

def compare(case):
    counts,seed=slow(*case)
    res=subprocess.run(['lab/bin/guard',*map(str,case)],env=dict(os.environ,OMP_NUM_THREADS='2'),text=True,capture_output=True)
    assert res.returncode==(2 if counts[-1] else 0), (res.stdout,res.stderr)
    def fields(tag):
        line=next(line for line in res.stdout.splitlines() if line.startswith(tag))
        return tuple(map(int,re.findall('=(-?[0-9]+)',line.split(' seconds=')[0])))
    assert fields('total ')==counts,(case,res.stdout,counts)
    assert fields('seed=')==seed,(case,res.stdout,seed)
    print('ok',*case,'|',*counts,'|',*seed,flush=True)

if __name__=='__main__':
    for case in [(4,4,5,0,4,10),(4,2,31,3,3,12),(6,6,7,5,6,16),
                 (7,7,20,5,6,20),(8,8,12,5,6,40),(9,8,25,5,4,21),
                 (10,10,25000,5,6,11),(11,11,128,5,6,36), (12,12,180,5,6,80), (13,13,255,5,6,100)]:
        d,r,q,t,h,last=case
        for s in (1,-1):compare((d,r,q,s,t,h,last))
