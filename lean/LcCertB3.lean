import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

def cBe : List (List Bool × List Stp) := [
  ([false,true,false,false,true,true,true],[(7,0,false,0),
    (7,59190913359221,true,0),(5,3445,false,1),(7,13783,false,0),(5,3445,true,0),
    (4,30069,true,0),(6,57805200757,true,0),(3,11,false,0),(6,181,true,0),(5,43,false,0),
    (4,43,false,0),(5,683,false,0),(3,373,true,0),(5,895311221,true,0),(3,171,false,0),
    (6,180006581,false,1),(2,13685,true,0),(7,184342522603,false,0),(4,7691637,true,0),
    (1,43,false,0),(3,715499,false,0),(5,12027467160808171,false,0)]),
  ([false,false,false,false,false,true],[(5,482677,false,1),
    (3,7541,true,0),(6,3497335,false,0),(6,60083731309092213,true,0),(4,1930613,false,1),
    (5,1976923509,false,1),(4,1930613,true,0),(2,7541,true,0),(6,234702075426165,false,1),
    (6,15020932827274613,true,0),(4,126523104629,true,0),(3,120181,true,0),(1,7541,true,0),
    (4,1976948085,true,0),(2,95605,true,0),(3,7691637,true,0),(1,0,false,0),(0,11,false,0),
    (2,2795,false,0),(4,46903519979,false,0)]),
  ([false,true,true,true,true],[(5,0,false,0),
    (5,57803627893,true,0),(3,3445,false,1),(5,13783,true,1),(4,13783,false,0),(2,3445,true,0),
    (5,53,true,1),(4,225795445,false,1),(4,225795445,true,0),(3,882037,true,0),
    (5,57803627895,false,0),(2,59,false,0),(5,15083,false,0),(4,3612726645,true,0),
    (2,54645,true,0),(1,939,false,0),(3,3528151,true,1),(3,15083,false,0),
    (4,231214505333,true,0),(2,55,false,0),(0,14197,true,0),(3,56450423,false,0),
    (2,14013813,true,0),(0,226677,true,0),(1,89461,true,0),(0,13,false,0),(2,43,false,0),
    (1,43,false,0),(2,683,false,0),(0,171,false,0)])]
theorem chkBe : cBe.all (chk hB) = true := by decide +kernel

def cBf : List (List Bool × List Stp) := [
  ([false,false,true,true,true,true],[(6,0,false,0),
    (5,225795445,false,1),(5,13783,false,0),(4,3445,false,1),(6,13783,true,1),(4,882037,true,0),
    (3,3445,true,0),(6,53,true,1),(6,57803627895,false,0),(5,3612726645,true,0),(3,54645,true,0),
    (5,59190913359221,true,0),(2,30069,true,0),(4,57805200757,true,0),(1,11,false,0),
    (5,10987,true,1),(3,683,false,0),(3,43,false,0),(6,2812853,false,1),(1,171,false,0),
    (5,2880351925,false,1),(5,184342522603,false,0),(4,11520420587,false,0),
    (6,737369893611,false,0),(2,44725,true,0),(3,699765,true,0),(4,45012341,true,0),
    (2,183203189,true,0),(3,44785013,true,0),(1,174,false,0)]),
  ([true,true,true,true,true,true,true,true],[(8,0,false,0),
    (7,16660761410665636054498137463,true,1),(6,60611496922013045,false,1),
    (6,3879135803008832983,false,0),(8,300133595523129991265446156157098494017363317,true,0),
    (8,1091879659809383124467589936674263,false,0),(7,16660761410665636054498137467,false,0),
    (4,3612726645,true,0),(2,54645,true,0),(3,903206261,true,0),(1,30069,true,0),(0,2,false,0)])]
theorem chkBf : cBf.all (chk hB) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkBe
#print axioms Kol.Lc.Ck.chkBf
