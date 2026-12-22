# Checks formula (4), eta(u) = eta(th(a0)) * l1(mu(a0))^-1 * l1(a1), on random even words u,
# in the class-4 2-quotient of E/rels, and that l1 kills the ten relators.
Read("common.g");
q:=PQuotient(E2/rels,2,4);; ep:=EpimorphismQuotientSystem(q);; L:=Image(ep);;
im:=List(GeneratorsOfGroup(Source(ep)),g->Image(ep,g));;
eta:=w->MappedWord(w,[X1,Y1],im);;
Print("order 2^",LogInt(Size(L),2),"\n");
A:=s*x;; B:=s*x^2;;
# rewrite a word of P with an even number of s as a word of E
toE:=function(w) local e,l,st,res; l:=LetterRepAssocWord(w); st:=0; res:=X1^0;
 for e in l do if AbsInt(e)=1 then st:=1-st; elif st=0 then res:=res*X1^SignInt(e); else res:=res*Y1^SignInt(e); fi; od;
 if st<>0 then Error("odd"); fi; return res; end;;
d:=eta(X1^-1*Y1);; lx:=d^-1;; c3:=eta(R)*d^3;;
o:=Order(c3);; ly:=c3^First([1..3*o],m->(3*m-1) mod o=0);;
l1:=w->MappedWord(w,[X1,Y1],[lx,ly]);; mu:=w->MappedWord(w,[X1,Y1],[X1^-1,Y1^-1]);;
Print("cube root ok: ",ly^3=c3,"; l1(p)=eta(r): ",l1(Y1^3*X1^3)=eta(R),"; l1 kills relators: ",ForAll(rels,w->IsOne(l1(w))),"\n");
ok:=0;; N:=3000;;
for i in [1..N] do
  u:=X1^0; for j in [1..2*Random([1..12])] do u:=u*Random([X1,Y1,X1^-1,Y1^-1]); od;
  a0:=toE(MappedWord(u,[X1,Y1],[A,B])); a1:=toE(MappedWord(u,[X1,Y1],[B,A]));
  if eta(u)=eta(Image(th,a0))*l1(mu(a0))^-1*l1(a1) then ok:=ok+1; fi;
od;
Print("formula (4): ",ok," of ",N,"\n");
