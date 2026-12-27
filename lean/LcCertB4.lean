import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cBg : List (List Bool × List Stp) := [
  ([true,true,true,true,true,true,true,false],[(7,0,false,0),
    (7,63555760996496719568247,false,0),(6,3879135803008832983,false,0),
    (8,508838227057158387242499810358090434174443,false,0),(4,3612726645,true,0),
    (2,54645,true,0),(3,903206261,true,0),(1,30069,true,0),(2,3497333,true,0),(0,2,false,0)]),
  ([false,true,false,false,false,true,true],[(7,0,false,0),
    (6,57300311413,true,0),(6,3497335,false,0),(4,7541,true,0),(6,3445,true,0),(5,7543,false,0),
    (5,7722357,true,0),(4,11,false,0),(3,7541,true,0),(3,11,false,0),(3,373,true,0),
    (4,171,false,0),(4,120181,true,0),(5,44725,false,1),(2,13685,true,0),(4,7691637,true,0),
    (2,11,false,0),(4,2795,false,0),(1,43,false,0),(3,715499,false,0),(0,171,false,0)])]
theorem chkBg : cBg.all (chk hB) = true := by decide +kernel

def cBh : List (List Bool × List Stp) := [
  ([false,false,false,false,false,false,true],[(6,482677,false,1),
    (5,30167,false,0),(3,7541,true,0),(7,3497335,false,0),(6,123557749,false,1),
    (5,126523104629,true,0),(6,1976923509,false,1),(5,1930613,true,0),(2,7541,true,0),
    (7,234702075426165,false,1),(7,15020932827274613,true,0),(4,126523104629,true,0),
    (4,120181,true,0),(1,7541,true,0),(5,1976948085,true,0),(3,95605,true,0),(4,7691637,true,0),
    (2,0,false,0),(1,11,false,0),(0,11,false,0),(2,2795,false,0),(4,46903519979,false,0)])]
theorem chkBh : cBh.all (chk hB) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkBg
#print axioms Kol.Lc.Ck.chkBh
