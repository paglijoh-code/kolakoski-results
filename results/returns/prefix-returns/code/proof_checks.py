"""Run after return_bound.cpp. Uses the archived scan outputs (anchor.log, cross91.log) and return_bound.log."""
from fractions import Fraction as Q
from pathlib import Path
from array import array
from re import findall
s = Path('return_bound.log').read_text()
assert list(map(int,findall(r'=(\d+)',s))) == [8388608,547812125,270,0,752253,167273,919526]
for f in ('anchor.log','cross91.log'):
    assert Path(f).read_text().splitlines()[-1] == 'N=700000000 d=26 first0=262641228 firststar=675612269 firstseed=0 number=0'
assert 'P^48(2)=556582010' in Path('anchor.log').read_text()
assert 675612269>556582010
w=bytearray([1,2,2])
for i in range(2,400000):
    w.extend([1+(i%2)]*w[i])
p=array('I',[0])
for a in w:p.append(p[-1]+a)
r=[w.find(w[:i],1) for i in range(1,12)]
assert r==[3,4,6,6,9,9,9,36,36,36,36]
assert p[p[14]]==32
assert max(1+Q(n,r[n-1]) for n in range(1,8))==Q(16,9)
assert min(t for t in range(1,17) if w[t:16]==w[:16-t])==9
print('R(1)..R(11)',r,'least period at L=16 is 9')
u=h=2
for j in range(29):
    if j==25:assert h==99667
    if j==26:assert h==149531
    if j==28:assert u==167388
    u=p[u];h=1+p[h]
assert 167388-149531==17857
g=Q(7499,5000)
assert g*400-184>=400
assert 919526<184*5000
assert g**46>125179746 and 1/g**46<Q(8,10**9)
assert 125179747*99667==12476289844249
print('g^46',float(g**46),'reciprocal',float(1/g**46))
print('all comparisons passed')
