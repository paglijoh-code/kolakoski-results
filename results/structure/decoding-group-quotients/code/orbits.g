# Subgroups of index at most 8 in G: the action on the cosets of a subgroup of index 2, 4 or 8 is through a 2-group.
# Run from check.sh with the argument "all" (about one minute); `words` is the file written by words.py.
# Qq is defined by relations that hold in G: commutators [r, h^-1 t h], images under theta, and the six words of W_2.
# So G is a quotient of Qq, and every subgroup of G of index m is the image of one of index m in Qq, with the same action.
# The relators are abstract words, so the order in which GAP multiplies permutations does not matter.
F:=FreeGroup("s","x");; s:=F.1;; x:=F.2;; y:=s*x*s^-1;;
r:=(x*y^-1*x)^2;; t:=(y*x^-1*y)^2;;
a1:=0;; b1:=0;;
th:=function(w) return MappedWord(w,[a1,b1],[a1^-1*b1,b1*a1^-1]); end;;
Fr:=FreeGroup("a","b");; a1:=Fr.1;; b1:=Fr.2;; Rr:=(a1*b1^-1*a1)^2;; Tt:=(b1*a1^-1*b1)^2;;
con:=[One(Fr),a1,b1,a1^-1,b1^-1,a1*b1,b1*a1,a1^2,b1^2,a1*b1^-1,a1^-1*b1];;
rel:=List(con,h->Comm(Rr,Tt^h));; w:=Comm(Rr,Tt);; for i in [1..3] do w:=th(w); Add(rel,w); od;
extra:=0;; Read(words);
ex:=List(extra,l->Product(List([1..Length(l)/2],i->[a1,b1][l[2*i-1]]^l[2*i])));;
rel:=Concatenation(rel,ex);;
rels:=Concatenation([s^2],List(rel,w->MappedWord(w,[a1,b1],[x,y])));;
Qq:=F/rels;;
Lo:=LowIndexSubgroupsFpGroup(Qq,8);;
res:=List(Lo,function(U) local g; g:=Action(Qq,RightTransversal(Qq,U),OnRight); return [Index(Qq,U),Size(g)]; end);;
Print("conjugacy classes [index, order of image]: ",Collected(res),"\n");
Print("2-power index, image not a 2-group: ",Filtered(Collected(res),c->c[1][1] in [2,4,8] and Set(Factors(c[1][2]))<>[2]),"\n");
