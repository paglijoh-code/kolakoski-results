import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cBm : List (List Bool × List Stp) := [
  ([false,false,false,false,false,false,false,false],[(7,132669090959940981,false,1),
    (3,7541,true,0),(8,139113624722411042987383,false,0),(5,126523104629,true,0),
    (5,7907693941,true,0),(2,7541,true,0),(4,126523104629,true,0),(3,120181,true,0),
    (5,129559657536885,true,0),(1,7541,true,0),(2,95605,true,0),(4,126524677493,true,0),
    (1,0,false,0),(0,11,false,0),(2,2795,false,0),(4,46903519979,false,0)])]
theorem chkBm : cBm.all (chk hB) = true := by decide +kernel

def cBn : List (List Bool × List Stp) := [
  ([false,false,true,true,true,false,true,true],[(7,55,true,1),
    (7,3503575,false,0),(6,23925,false,1),(6,3,false,0),(5,0,false,0),(8,220533,true,0),
    (8,225801687,false,0),(7,3445,true,0),(5,13685,true,0),(4,882037,true,0),(3,3445,true,0),
    (7,59,false,0),(6,382325,true,0),(6,102759061609845,true,0),(6,43,false,0),
    (7,896914903,true,1),(5,3563,false,0),(4,43,false,0),(3,54645,true,0),(4,1909,true,0),
    (3,43,false,0),(4,683,false,0),(1,373,true,0),(3,895311221,true,0),(2,43,false,0),
    (2,44405,true,0),(0,13685,true,0),(3,185717,true,0),(0,0,false,0),
    (8,912741754552641119422423967919659264747,false,0),(1,2848117,true,0),(0,10,false,0)])]
theorem chkBn : cBn.all (chk hB) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkBm
#print axioms Kol.Lc.Ck.chkBn
