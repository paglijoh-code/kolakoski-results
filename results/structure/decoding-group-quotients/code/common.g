# P = <s,x | s^2>, E = <X,Y> free with X = x, Y = sxs.  Composition right to left (words act on the left).
F:=FreeGroup("s","x");; s:=F.1;; x:=F.2;;
E2:=FreeGroup("X","Y");; X1:=E2.1;; Y1:=E2.2;;
val:=GroupHomomorphismByImagesNC(E2,F,[X1,Y1],[x,s*x*s]);;
th:=GroupHomomorphismByImagesNC(E2,E2,[X1,Y1],[X1^-1*Y1,Y1*X1^-1]);;
R:=(X1*Y1^-1*X1)^2;; T:=(Y1*X1^-1*Y1)^2;;
base:=[X1^0,X1,X1^-1,Y1,Y1^-1];;
# ten elements of W_2: five commutators [g^-1 r g, t] of W_1 and their images under theta;
# the five of W_1 lie in W_2 as well, because W_1 is contained in W_2
rels:=Concatenation(List(base,g->Comm(R^g,T)),List(base,g->Image(th,Comm(R^g,T))));;
Fp:=F/Concatenation([s^2],List(rels,w->Image(val,w)));;
# levsx(n) = images of s, x acting on the 2^n strings of length n (inverted, since GAP multiplies left to right)
levsx:=function(n) local a,b,l,m,i; a:=();; b:=();;
 for m in [1..n] do i:=2^(m-1);
  l:=[ListPerm(a,i),ListPerm(b,i),ListPerm(a^2,i),ListPerm(b^2,i)];
  a:=PermList(Concatenation(l[1]+i,l[2])); b:=PermList(Concatenation(l[3]+i,l[4]));
 od; return [a^-1*b*a^-1, a*b^-1]; end;;
# all normal subgroups of index 2^k, k <= K, of the 2-group L, one layer after the other
layers:=function(L,K) local lay,new,M,J,nh,U,out,k; lay:=[L]; out:=[];
 for k in [1..K] do new:=[];
  for M in lay do   # hyperplanes of M/[M,L]M^2
   J:=ClosureGroup(CommutatorSubgroup(M,L),List(GeneratorsOfGroup(M),u->u^2));
   nh:=NaturalHomomorphismByNormalSubgroup(M,J);
   for U in MaximalSubgroups(Image(nh)) do Add(new,PreImage(nh,U)); od;
  od; lay:=Set(new); Add(out,lay); od;
 return out; end;;
