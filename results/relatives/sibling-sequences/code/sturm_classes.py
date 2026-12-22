# sturm_classes.py: exact classes of the 42 Sturmian rules (Lemma 5.2).
# Input: output of params.py; c(m+h) = ((A m + B) + (C m + E) sqrt d)/F.
import sys
from fractions import Fraction as Fr
classes=[]
for line in open(sys.argv[1]):
    if line.startswith('#'): continue
    f=line.split(); tag=f[0]; A,B,C,E,F,d=map(int,f[6:12])
    c=(Fr(A,F),Fr(C,F)); ch=(Fr(B,F),Fr(E,F))
    for k in classes:
        if (k['d'],k['c'])!=(d,c): continue
        dx=(ch[0]-k['ch'][0],ch[1]-k['ch'][1])   # is dx = s*c + integer?
        s=dx[1]/c[1]
        if s.denominator==1 and (dx[0]-s*c[0]).denominator==1:
            k['m'].append(tag); break
    else: classes.append(dict(d=d,c=c,ch=ch,m=[tag]))
print("rules",sum(len(k['m']) for k in classes),"classes",len(classes))
for k in sorted(classes,key=lambda k:(k['d'],k['m'])):
    print(f"sqrt{k['d']} c={k['c'][0]}+({k['c'][1]})r size={len(k['m'])}:",*k['m'])
