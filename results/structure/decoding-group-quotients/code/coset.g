# The group E/<<x^3, y^3, rels>> has order dividing 3 * [index of <x>]; the index is a power of 3 (Lemma 6).
Read("common.g");
tb:=CosetTableFromGensAndRels([X1,Y1],Concatenation([X1^3,Y1^3],rels),[X1]:max:=8000000,silent:=true);;
Print("index of <x>: ",Length(tb[1]),"\n");
