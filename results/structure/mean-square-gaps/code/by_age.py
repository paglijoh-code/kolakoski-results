"""Table by age b from the CSV output of split_ratio. Usage: by_age.py FILE
root_ratio: E G(V_0,b)^2 divided by the mean of E G(V_j,b)^2 over j = 10..14 (- if one of these depths does not fit).
For L = 8, 10, 12: the largest quotient tau for j <= 5 and for 8 <= j <= 14; the largest positive part of E G^2 - 0.3 E xi^2
over all depths j <= 14 that fit; and this excess divided by 0.64^b. The last lines print the largest tau for every L."""
import csv,sys
rows=list(csv.DictReader(open(sys.argv[1])))
a={(int(r["L"]),int(r["j"]),int(r["b"])):tuple(float(r[k]) for k in ("G","X","tau","weighted")) for r in rows}
print("b root_ratio",*(f"L{L}_shallow deep excess excess/.64^b" for L in (8,10,12)))
for b in range(12,max(i[2] for i in a)+1):
 ratio=a[8,0,b][0]*5/sum(a[8,j,b][0] for j in range(10,15)) if (8,14,b) in a else None
 out=[str(b),"-" if ratio is None else "%.6f"%ratio]
 for L in (8,10,12):
  v=[a[L,j,b] for j in range(15) if (L,j,b) in a]
  e=max([0]+[g-.3*x for g,x,t,w in v])
  out.extend(["%.6f"%max(t[2] for t in v[:6]),"%.6f"%max(t[2] for t in v[8:]) if v[8:] else "-","%.5g"%e,"%.5g"%(e/.64**b)])
 print(*out)
for L in sorted({i[0] for i in a}):
 for name,js in (("j<=5",range(6)),("j>=8",range(8,15))):
  t,j,b=max((a[i][2],i[1],i[2]) for i in a if i[0]==L and i[1] in js)
  print("max L=%d %s: %.6f at j=%d b=%d, needed below %.6f"%(L,name,t,j,b,4/(L+1)))
