# Depth of every normal subgroup of index 2^k, k <= K, in P/<<rels>> (MODE "G") or E/<<rels>> (MODE "H").
Read("common.g");
run:=function(MODE,K,NMAX) local Src,q,ep,L,lg,D,n,g,Gn,pc,Im,ps,nat,im,h,depth,k,M,Q,d,tab,lay;
 Print("mode ",MODE,", index <= 2^",K,", levels <= ",NMAX,"\n");
 if MODE="G" then Src:=Fp; else Src:=E2/rels; fi;
 q:=PQuotient(Src,2,K); ep:=EpimorphismQuotientSystem(q); L:=Image(ep);
 lg:=List(GeneratorsOfGroup(Src),g->Image(ep,g)); D:=[];
 # D[n] = image of the level-n kernel in L
 for n in [1..NMAX] do
  g:=levsx(n); if MODE="H" then g:=[g[2],g[1]*g[2]*g[1]]; fi;
  Gn:=Group(g); pc:=IsomorphismPcGroup(Gn); Im:=Image(pc); ps:=PCentralSeries(Im,2);
  if Length(ps)>K then nat:=NaturalHomomorphismByNormalSubgroup(Im,ps[K+1]); else nat:=IdentityMapping(Im); fi;
  im:=List(List(g,u->Image(pc,u)),v->Image(nat,v));
  h:=GroupHomomorphismByImages(L,Group(im),lg,im);
  if h=fail then Error("relators fail at level ",n); fi;
  D[n]:=Kernel(h);
 od;
 depth:=function(M) local n; for n in [1..NMAX] do if IsSubset(M,D[n]) then return n; fi; od; return "deeper"; end;
 lay:=layers(L,K);
 for k in [1..K] do tab:=[[],[]];
  for M in lay[k] do Q:=L/M; d:=depth(M); if IsCyclic(Q) then Add(tab[1],d); else Add(tab[2],d); fi; od;
  Print("k=",k,"  cyclic ",Collected(tab[1]),"  noncyclic ",Collected(tab[2]),"\n");
 od; end;;
run("G",5,9); run("H",4,9);
# Without the relators: normal subgroups of P = C2 * Z, and how many of them contain the relators.
q:=PQuotient(F/[s^2],2,7);; ep:=EpimorphismQuotientSystem(q);; L:=Image(ep);;
im:=List(GeneratorsOfGroup(Source(ep)),g->Image(ep,g));;
rl:=List(rels,w->MappedWord(Image(val,w),[s,x],im));;
Print("C2*Z, k=1..7: [normal subgroups of index 2^k, those containing the relators]\n",
 List(layers(L,7),l->[Length(l),Number(l,M->ForAll(rl,w->w in M))]),"\n");
