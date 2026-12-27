import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cBc : List (List Bool × List Stp) := [
  ([false,false,true,false,false,false,true],[(6,123559285,false,1),
    (6,7543,false,0),(5,120181,true,0),(7,57300311415,false,0),(6,1976948085,true,0),
    (4,95605,true,0),(5,480727,true,1),(6,126524677493,true,0),(3,0,false,0),(5,2795,false,0),
    (2,43,false,0),(4,715499,false,0),(1,171,false,0),(3,43755,false,0),
    (7,54166896552735717712648263674603,false,0),(2,178923,false,0)]),
  ([false,false,true,false,false,true,false],[(6,215,true,1),
    (6,3497333,true,0),(6,895311221,true,0),(7,23925,true,0),(6,0,false,0),(4,11,false,0),
    (5,181,false,1),(5,43,false,0),(7,2795,false,0),(7,715499,false,0),(4,171,false,0),
    (3,13685,true,0),(6,43755,false,0),(5,7691637,true,0),(2,43,false,0),(4,715499,false,0),
    (7,824914953366047474559723,false,0),(3,43755,false,0),(5,768468092381931,false,0),
    (2,178923,false,0)]),
  ([true,true,true,true,true,true,false],[(6,220533,false,1),
    (6,14112213,true,1),(6,0,false,0),(4,13783,false,0),(7,1605610337653,false,1),
    (7,23927,false,0),(5,882037,true,0),(7,102759061609845,true,0),(4,54645,true,0),
    (5,903206261,true,0),(3,30069,true,0),(4,3497333,true,0),(2,2,false,0),(1,43,false,0)]),
  ([false,false,false,true,false],[(4,215,true,1),
    (4,3497333,true,0),(5,23925,true,0),(4,0,false,0),(2,11,false,0),(3,181,false,1),
    (3,43,false,0),(5,2795,false,0),(5,715499,false,0),(2,373,true,0),(2,171,false,0),
    (4,54647,true,1),(4,175029,false,1),(4,11201259,false,0),(5,391601525,false,1),
    (5,45791979,true,1),(1,2987,false,0),(2,10987,false,0),(0,885,true,0),(5,24475095,false,0),
    (3,7722357,true,0),(1,7541,true,0),(0,11,false,0),(5,732671669,true,0),(3,2862763,false,0)]),
  ([false,true,false,false,true,false,false],[(5,215,true,1),
    (7,7691637,true,0),(5,0,false,0),(7,2795,false,0),(4,43,false,0),(6,2795,false,0),
    (6,715499,false,0),(3,373,true,0),(3,171,false,0),(5,895311221,true,0),(5,43755,false,0),
    (2,13685,true,0),(4,7691637,true,0),(1,43,false,0),(3,715499,false,0),
    (6,824914953366047474559723,false,0)])]
theorem chkBc : cBc.all (chk hB) = true := by decide +kernel

def cBd : List (List Bool × List Stp) := [
  ([false,true,false,false,true,false,true],[(6,3,true,1),
    (6,23925,true,0),(5,0,false,0),(7,3445,true,0),(6,43,false,0),(4,43,false,0),
    (7,44804843,false,0),(5,693,false,1),(7,43755,false,0),(3,171,false,0),(5,43755,false,0),
    (3,373,true,0),(5,895311221,true,0),(2,13685,true,0),(4,7691637,true,0),(1,43,false,0),
    (3,715499,false,0),(7,55465709933729099315936538777070315,false,0)]),
  ([false,true,false,false,false,false],[(4,7541,false,1),
    (4,7541,true,0),(6,30167,false,0),(5,30167,true,1),(6,494230901,true,0),(4,123,false,0),
    (6,7915,false,0),(3,1963,false,0),(5,31467,false,0),(3,21,true,0),(4,120181,true,0),
    (6,129559657536885,true,0),(3,95605,true,0),(5,126524677493,true,0),(2,0,false,0),
    (4,2795,false,0),(1,43,false,0),(3,715499,false,0),(0,171,false,0)]),
  ([false,false,false,true,true],[(5,0,false,0),
    (5,57805200757,true,0),(4,3445,true,0),(2,11,false,0),(4,43,true,1),(3,43,false,0),
    (5,181,true,0),(4,683,false,0),(2,171,false,0),(4,11201259,false,0),(3,44725,false,1),
    (1,2987,false,0),(2,10987,false,0),(0,885,true,0),(4,3497335,false,0),(2,7541,true,0),
    (3,7722357,true,0),(1,7541,true,0),(0,11,false,0),(4,11201461,true,0),(2,2795,false,0),
    (3,2862763,false,0)]),
  ([false,true,false,false,true,true,false],[(6,56450421,false,1),
    (6,0,false,0),(6,3447,false,0),(7,391994743,false,0),(5,3445,true,0),(6,903206261,true,0),
    (4,30069,true,0),(5,218583,true,1),(7,6576580448312693,true,0),(3,11,false,0),(5,43,true,1),
    (5,43,false,0),(7,53,true,0),(3,373,true,0),(5,683,false,0),(5,895311221,true,0),
    (3,171,false,0),(2,13685,true,0),(6,11250411,false,0),(1,43,false,0),(3,715499,false,0),
    (5,12027467160808171,false,0)])]
theorem chkBd : cBd.all (chk hB) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkBc
#print axioms Kol.Lc.Ck.chkBd
