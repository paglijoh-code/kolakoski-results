# Section 6.4: the level groups of G and of the comparison group G' = <s, A'>,
# A' = flip with sections (A', s), have equal orders for n <= 9, although x is not in G'_n for n >= 5.
Read("defs.g");
LevelPrime := function(n)
  local Ap,S,a,k,Apn;
  Ap:=[0]; S:=[0];
  for k in [1..n] do
    a:=Length(Ap);
    Apn:=Concatenation(List(Ap,i->a+i), S);
    S:=Concatenation([a..2*a-1],[0..a-1]);
    Ap:=Apn;
  od;
  return [PermList(Ap+1),PermList(S+1)];
end;
for n in [2..9] do
  d:=Data(n); q:=LevelPrime(n);
  Print("n=",n," log2|G_n|=",Log(Size(d.G),2)," log2|G'_n|=",Log(Size(Group(q)),2),
        " s equal: ",q[2]=d.s," x in G'_n: ",d.x in Group(q),"\n");
od;
QUIT;
