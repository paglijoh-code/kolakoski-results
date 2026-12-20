SizeScreen([250,24]);
Read("defs.g");
prev:=0;
for n in [1..10] do
  d:=Data(n);
  lg:=Log(Size(d.G),2);
  Print("n=",n," log2|G_n|=",lg);
  if n>1 then Print(" recursion=",2*prev-QuoInt(n-1,2)); fi;
  Print(" |G_n/N_n|=",Size(d.G)/Size(d.N), " dihedral=", IdGroup(d.G/d.N)=IdGroup(DihedralGroup(Size(d.G)/Size(d.N))) or Size(d.G)/Size(d.N)<=4);
  Print(" H'<=N: ",IsSubgroup(d.N,d.K));
  if n>=3 then Print(" Kab=",AbelianInvariants(d.K)," d(K)=",RankPGroup(d.K)); fi;
  Print("\n");
  prev:=lg;
od;
QUIT;
