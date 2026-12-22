# Theorem D(b) in the level-8 group.  About 5 seconds.
# Permutations of the 2^m strings, first bit most significant.  The product ab (b first) is GAP's b*a.
mul:=function(arg) local r,i; r:=(); for i in arg do r:=i*r; od; return r; end;;
com:=function(a,b) return mul(a,b,a^-1,b^-1); end;;
pr:=function(u,v,m) local h; h:=2^(m-1); return PermList(Concatenation(ListPerm(u,h),h+ListPerm(v,h))); end;;
fl:=function(m) local h; h:=2^(m-1); return PermList(Concatenation([1..h]+h,[1..h])); end;;
xx:=[()];; yy:=[()];; a:=0;; b:=0;;        # xx[m+1], yy[m+1]: x and y on level m
for m in [1..9] do
 if m=1 then a:=(); b:=(); else a:=mul(fl(m-1),xx[m]); b:=mul(fl(m-1),xx[m],xx[m]); fi;
 Add(xx,pr(a,b,m)); Add(yy,pr(b,a,m)); od;
N:=8;; G:=Group(fl(N),xx[N+1]);;
fixes:=function(g,n) local q; q:=2^(N-n); return ForAll([0..2^n-1],i->QuoInt((i*q+1)^g-1,q)=i); end;;
place:=function(u,path,m) local i;          # section u at the end of path (read upwards), trivial elsewhere
 for i in path do m:=m+1; if i=0 then u:=pr(u,(),m); else u:=pr((),u,m); fi; od; return u; end;;
lift:=function(u,path,m) local i;           # the lifting (6)
 for i in path do m:=m+1; if i=0 then u:=pr(u,u^-1,m); else u:=pr(u^-1,u,m); fi; od; return u; end;;
swp:=function(e,u,v,m) if e=0 then return pr(u,v,m); else return pr(v,u,m); fi; end;;
U:=0;; Y:=0;; U1:=0;; Y1:=0;; ok:=0;; x:=0;; y:=0;; q:=0;; K:=0;;
for n in [2..6] do ok:=true;;
 for path in Tuples([0,1],n-1) do           # path[1] is the last letter of the vertex v
  m:=N-n+1;; x:=xx[m+1];; y:=yy[m+1];; q:=com(x,y);;
  U:=swp(path[1],x,x^-1,m+1);; Y:=swp(path[1],mul(y,x),(),m+1);;
  if n>=3 then U1:=swp(path[2],U,U^-1,m+2);; Y1:=swp(path[2],Y,U^-1,m+2);;
   U:=place(U1,path{[3..n-1]},m+2);; Y:=lift(Y1,path{[3..n-1]},m+2);; fi;
  ok:=ok and U in G and Y in G and fixes(U,n) and fixes(Y,n) and com(U,Y)=place(q,path,m);
 od; Print("n=",n,"  step 2 at all ",2^(n-1)," vertices: ",ok,"\n"); od;
ker:=function(n) return Kernel(ActionHomomorphism(G,List([0..2^n-1],i->[i*2^(N-n)+1..(i+1)*2^(N-n)]),OnSets)); end;;
for n in [2..5] do m:=N-n+1;; K:=DerivedSubgroup(Group(xx[m+1],yy[m+1]));;
 gens:=Concatenation(List(Tuples([0,1],n-1),p->List(GeneratorsOfGroup(K),k->place(k,p,m))));;
 Print("n=",n,"  [S_n,S_n] is the product of the copies of [H,H]: ",DerivedSubgroup(ker(n))=Group(gens),"\n"); od;
