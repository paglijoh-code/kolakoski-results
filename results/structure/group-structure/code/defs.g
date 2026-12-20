Level := function(n)
  local A,B,a,An,Bn,k;
  A:=[0];B:=[0];
  for k in [1..n] do
    a:=Length(A);
    An:=Concatenation(List(A,i->a+i), B);
    Bn:=Concatenation(List(A,i->a+A[i+1]), List(B,i->B[i+1]));
    A:=An;B:=Bn;
  od;
  return [PermList(A+1),PermList(B+1)];
end;
W := l -> Product(Reversed(l));   # right-to-left word
Data := function(n)
  local AB,A,B,s,x,y,G,H,p,N,K,r,t,m,R,ok;
  AB:=Level(n); A:=AB[1]; B:=AB[2];
  s:=W([A,B^-1,A]); x:=W([s,A]); y:=W([s,x,s]);
  G:=Group(s,x); H:=Group(x,y);
  p:=W([s,x^3,s,x^3]);
  N:=NormalClosure(G,Group(p));
  K:=DerivedSubgroup(H);
  return rec(G:=G,H:=H,N:=N,K:=K,s:=s,x:=x,y:=y,p:=p);
end;
