import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cS1_1c : List (List Bool × List Stp) := [
  ([false,true,false,true,false,true,false],[(5,3,true,1),
    (3,0,false,0),(4,2,false,0),(2,2,false,0),(6,44804843,false,0),(1,10,false,0),
    (3,44718,false,0),(1,2798,false,0),(5,12004092521195,false,0),
    (6,49263446596548209589,false,1),(7,216246506421511120496327572203,true,1),
    (6,49263446596548209582,false,0),(4,716877499,false,0),(3,11447995,false,0),
    (4,11470039982,false,0),(6,3228529236151383463210677,false,1),(2,10939,false,0)]),
  ([false,true,false,false,true,false,false],[(5,215,true,1),
    (4,0,false,0),(6,43,false,0),(3,2,false,0),(2,213,true,0),(4,120181,true,0),(1,21,true,0),
    (1,0,false,0),(4,2795,false,0),(0,2,false,0),(2,683,false,0),(5,12027467160808171,false,0)]),
  ([false,true,false,false,true,false,true],[(6,3,true,1),
    (4,0,false,0),(5,2,false,0),(3,2,false,0),(5,693,false,1),(2,213,true,0),(4,120181,true,0),
    (1,21,true,0),(1,0,false,0),(4,2795,false,0),(0,2,false,0),(2,683,false,0),
    (6,824914953366047474559723,false,0)]),
  ([false,false,true,true,true,true],[(5,0,false,0),
    (5,225795445,false,1),(3,853,true,0),(4,3528149,true,0),(2,469,true,0),(4,903206261,true,0),
    (1,85,true,0),(0,3,false,0),(2,174,false,0),(0,46,false,0),(4,11250411,false,0),
    (5,737370090421,false,1),(6,12081068336921323,true,1),(5,737370090414,false,0),
    (3,700091,false,0),(2,44731,false,0),(3,11201454,false,0),(5,48324286245416629,false,1),
    (1,699,false,0)]),
  ([false,false,false,true,true,true,true],[(6,0,false,0),
    (1,3,false,0),(3,174,false,0),(1,46,false,0),(5,11250411,false,0),(6,737370090421,false,1),
    (7,12081068336921323,true,1),(6,737370090414,false,0),(4,700091,false,0),(3,44731,false,0),
    (4,11201454,false,0),(6,48324286245416629,false,1),(2,699,false,0),(1,43,false,0),
    (2,11182,false,0)]),
  ([false,true,false,false,false,true,true],[(6,0,false,0),
    (2,213,true,0),(3,1493,true,0),(1,21,true,0),(1,0,false,0),(3,43,false,0),(0,2,false,0),
    (6,12027467145067243,true,1),(2,683,false,0),(3,2861998,false,0)]),
  ([false,true,false,true,false,false],[(4,875893,true,0),
    (5,1495,true,1),(2,55,false,0),(3,0,false,0),(4,885,false,1),(5,43,false,0),(2,3541,true,0),
    (5,382327,true,1),(2,2,false,0),(6,126019394933,false,1),(4,683,false,0),(5,97875413,true,0),
    (1,10,false,0),(3,6005,true,0),(4,43755,true,1),(0,2,false,0),(4,44804843,false,0),
    (2,682,false,0),(5,48016370084789,false,1),(6,50362324902339066603,true,1),
    (5,48016370084782,false,0),(3,11447995,false,0),(2,10939,false,0),(3,183167918,false,0),
    (5,3146800829876317877,false,1)])]
theorem chkS1_1c : cS1_1c.all (chk hS1_1) = true := by decide +kernel

def cS1_1d : List (List Bool × List Stp) := [
  ([false,true,false,false,true,true,true],[(6,0,false,0),
    (6,903206261,true,0),(5,3445,false,1),(3,85,true,0),(2,3,false,0),(2,213,true,0),
    (5,895311221,true,0),(1,21,true,0),(1,0,false,0),(6,11250411,false,0),(0,2,false,0),
    (2,683,false,0),(4,46903570091,false,0)]),
  ([false,true,false,false,true,true,false],[(5,0,false,0),
    (6,56450421,false,1),(5,218581,true,0),(3,85,true,0),(5,218583,true,1),(2,3,false,0),
    (2,213,true,0),(5,895311221,true,0),(1,21,true,0),(1,0,false,0),(5,43755,false,0),
    (0,2,false,0),(2,683,false,0),(4,46903570091,false,0)]),
  ([false,false,false,true,true,true,false],[(5,0,false,0),
    (1,3,false,0),(2,2,false,0),(3,174,false,0),(6,180021995,true,1),(1,46,false,0),
    (5,45001643,true,1),(5,180006581,false,1),(2,42,false,0),(7,12291353172946613,false,1),
    (6,184342522603,false,0),(3,2862005,true,0),(4,44805589,true,0),(6,737370101109,true,0),
    (3,45804885,true,0),(2,11181,false,0),(1,43,false,0),(2,11182,false,0)]),
  ([false,false,false,false,false,false,false],[(2,117,true,0),
    (5,494230901,false,1),(4,7722453,true,0),(2,1493,true,0),(4,1976948085,true,0),
    (1,3413,true,0),(0,45,false,0),(2,43,false,0),(4,2862763,false,0),(1,43,false,0),
    (3,2862763,false,0)]),
  ([false,true,true,true,true,true,true],[(6,0,false,0),
    (6,225795445,false,1),(4,853,true,0),(4,3528053,true,0),(5,3528149,true,0),(3,469,true,0),
    (5,903206261,true,0),(2,11605,true,0),(1,173,false,0),(0,2,false,0),(1,174,false,0),
    (2,2734,false,0),(0,42,false,0)])]
theorem chkS1_1d : cS1_1d.all (chk hS1_1) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkS1_1c
#print axioms Kol.Lc.Ck.chkS1_1d
