import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cBk : List (List Bool × List Stp) := [
  ([false,false,false,false,false,false,false,true],[(7,482677,false,1),
    (7,30889429,true,1),(5,30167,false,0),(3,7541,true,0),(8,234702075426165,false,1),
    (8,3497335,false,0),(5,126523104629,true,0),(6,1930613,true,0),(2,7541,true,0),
    (8,15020932827274613,true,0),(4,126523104629,true,0),(5,120181,true,0),(1,7541,true,0),
    (6,1976948085,true,0),(4,95605,true,0),(5,7691637,true,0),(3,0,false,0),(2,11,false,0),
    (1,11,false,0),(0,11,false,0),(2,2795,false,0),(4,46903519979,false,0)])]
theorem chkBk : cBk.all (chk hB) = true := by decide +kernel

def cBl : List (List Bool × List Stp) := [
  ([false,false,true,true,true,false,true,false],[(7,3587659223,true,1),
    (6,3,true,1),(6,3,false,0),(5,0,false,0),(8,23925,true,0),(8,747,false,0),(6,373,true,1),
    (3,3445,true,0),(6,43,false,0),(6,401402584437,true,0),(5,3563,false,0),(5,13685,true,0),
    (8,715499,false,0),(4,1909,true,0),(3,59,false,0),(6,117,true,0),(3,43,false,0),
    (8,6118773,true,0),(4,683,false,0),(5,373,true,0),(2,43,false,0),(3,683,false,0),
    (2,44405,true,0),(3,185717,true,0),(1,171,false,0),(7,206626770392197427561736939,false,0),
    (1,2848117,true,0),(2,2841973,true,0),(0,10,false,0)])]
theorem chkBl : cBl.all (chk hB) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkBk
#print axioms Kol.Lc.Ck.chkBl
