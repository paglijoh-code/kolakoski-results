SizeScreen([250,24]);
Read("defs.g");
Embed := function(g,v,n)
  local m,off,img,i;
  m:=n-Length(v); off:=0; for i in v do off:=2*off+i; od; off:=off*2^m;
  img:=[1..2^n];
  for i in [1..2^m] do img[off+i]:=off+i^g; od;
  return PermList(img);
end;
for n in [8,9,10] do
  d:=Data(n); K:=d.K; Kd:=DerivedSubgroup(K);
  for h in [1..4] do
    res:=[];
    for v in Tuples([0,1],h) do
      dd:=Data(n-h);
      C:=Group(List(GeneratorsOfGroup(dd.K),g->Embed(g,v,n)));
      Add(res,[IsSubgroup(K,C), IsSubgroup(Kd,C)]);
    od;
    Print("n=",n," depth ",h," rigid copies in K: ",Set(List(res,r->r[1]))," in K': ",Set(List(res,r->r[2])),"\n");
  od;
  Print("n=",n," N orbits: ",Length(Orbits(d.N,[1..2^n])),"\n");
od;
QUIT;
