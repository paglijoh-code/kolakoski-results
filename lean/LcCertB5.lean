import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cBi : List (List Bool × List Stp) := [
  ([false,true,false,false,false,true,false],[(6,215,true,1),
    (5,482677,false,1),(7,23925,true,0),(7,24475095,false,0),(6,0,false,0),(5,7722357,true,0),
    (4,11,false,0),(3,7541,true,0),(5,181,false,1),(3,11,false,0),(3,373,true,0),
    (7,2795,false,0),(4,171,false,0),(6,175029,false,1),(4,373,true,0),(2,11,false,0),
    (7,45791979,true,1),(2,11637,true,0),(7,732671669,true,0),(5,2862763,false,0),
    (3,2795,false,0),(2,171,false,0),(1,117,true,0),(3,44715,false,0),(2,215,true,1),
    (4,7691637,true,0),(1,699,false,0),(0,171,false,0)])]
theorem chkBi : cBi.all (chk hB) = true := by decide +kernel

def cBj : List (List Bool × List Stp) := [
  ([false,false,true,true,true,false,false],[(6,23927,false,0),
    (5,0,false,0),(7,2795,false,0),(4,882037,true,0),(7,2165003475003089706357,true,0),
    (4,43,false,0),(3,54645,true,0),(3,43,false,0),(1,373,true,0),(4,57805200757,true,0),
    (3,895311221,true,0),(1,11,false,0),(0,13685,true,0),(6,46887791339,true,1),(4,181,true,0),
    (2,7691637,true,0),(7,196727827623242677,false,1),(0,0,false,0),
    (6,12291353172946613,false,1),(6,786646603068582635,false,0),(2,11179,false,0),
    (7,51571019644467325676267,false,0),(5,188766743145195,false,0),(3,700085,true,0),
    (4,180006261,true,0),(5,737370101109,true,0),(3,2867557749,true,0),(4,11520400757,true,0),
    (2,11182,false,0)])]
theorem chkBj : cBj.all (chk hB) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkBi
#print axioms Kol.Lc.Ck.chkBj
