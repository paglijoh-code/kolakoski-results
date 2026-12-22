# Level kernels of finite level groups (Theorems D, E, F).  About 25 seconds.
# In GAP indexing S[n+1] is the kernel of the level-N group on strings of length n.
Read("common.g");
lg:=n->LogInt(n,2);;
kernels:=function(N) local G,g; g:=levsx(N); G:=Group(g);
 return [G,List([0..N],m->Kernel(GroupHomomorphismByImagesNC(G,Group(levsx(m)),g,levsx(m))))]; end;;

# 1. Theorem D(a), (c) in the level-9 group: squares and commutators of S_n generate S_(n+2); generator number.
N:=9;; r:=kernels(N);; S:=r[2];; U:=0;; V:=0;;
Print("order of G_9: 2^",lg(Size(r[1])),"\n");
for n in [0..N-2] do
 U:=ClosureGroup(DerivedSubgroup(S[n+1]),List(GeneratorsOfGroup(S[n+1]),g->g^2));;
 Print("n=",n,"  Phi(S_n)=S_(n+2): ",U=S[n+3],"  rank ",lg(Index(S[n+1],S[n+3])),"\n");
od;

# 2. Theorem E: all subgroups of index 2^k, k<=3, of the level-7 group, normal or not.
N:=7;; r:=kernels(N);; iso:=IsomorphismPcGroup(r[1]);; L:=Image(iso);; K:=List(r[2],U->Image(iso,U));;
dep:=function(U) local m; m:=0; while not IsSubset(U,K[m+1]) do m:=m+1; od; return m; end;;
cur:=[L];; a:=();; b:=();; g:=[];; q:=0;;
for k in [1..3] do
 nx:=[];; for U in cur do for V in MaximalSubgroups(U) do AddSet(nx,V); od; od; cur:=nx;
 Print("k=",k,"  subgroups of index 2^k: ",Size(cur),"\n");
 Print("  [depth, number], all:      ",Collected(List(cur,dep)),"\n");
 Print("  [depth, number], inside H: ",Collected(List(Filtered(cur,U->IsSubset(K[2],U)),dep)),"\n");
 Print("  depth 2k, [order of the permutation image, number]: ",
   Collected(List(Filtered(cur,U->dep(U)=2*k),U->Index(L,Core(L,U)))),"\n");
od;

# 3. Theorem F(c): the dihedral action s: t -> -t, x: t -> t+1 on Z/2^k; least level through which it factors.
for k in [2..4] do
 q:=2^k;; a:=PermList(List([0..q-1],t->(-t mod q)+1));; b:=PermList(List([0..q-1],t->((t+1) mod q)+1));;
 for m in [1..2*k] do g:=levsx(m);; big:=Size(Group(g));;
  j:=Group(List([1,2],i->g[i]*([a,b^-1][i])^MappingPermListList([1..q],[2^m+1..2^m+q])));;
  if Size(j)=big then Print("k=",k,"  dihedral action factors first through level ",m,"\n"); break; fi; od;
od;
