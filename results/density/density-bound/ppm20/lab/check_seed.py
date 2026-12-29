"""Compute two starting cuts by counting letters directly, without a phase machine."""
from array import array

k=bytearray([1,2,2])
P=array('I',[0,1,3,5])
run=2
def grow(target):
    global run
    while len(k)<target:
        x=1+run%2
        for j in range(k[run]):
            k.append(x)
            P.append(P[-1]+x)
        run+=1

def check(d,q,h):
    values={1:[0],-1:[0]}
    found=set()
    for n in range(1,201):
        length=excess=state=0
        x=n
        for j in range(d):
            state=state*2 + x%2
            grow(x)
            x=P[x]
            grow(x)
            length+=x
            excess+=2*P[x]-3*x
        for s in values:
            z=values[s]
            z.append(q*s*excess-length)
            if s in found or n<h or z[-1]!=min(z[-h-1:]):continue
            old=''.join(str(x) for x in k[n-h:n])
            print('sign',s,'cut',n,'state',state,'left',old,'length',length,'excess',excess,'score',z[-1])
            print('suffix scores',*[z[-1]-z[-1-i] for i in range(1,h+1)])
            found.add(s)
        if len(found)==2:return
    raise AssertionError('insufficient cuts')
if __name__=='__main__':check(29,25000,6)
