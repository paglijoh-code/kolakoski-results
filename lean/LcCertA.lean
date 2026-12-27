import LcDefs

/-! local-comparison, Theorem 4: pruned certificates, replayed by the kernel. -/
namespace Kol.Lc.Ck

/-- Hypothesis P1. -/
def hP1 : Hy := ⟨[([],[(false,false),(false,false)])],([],[(true,false),(true,false)]),[]⟩
def cP1 : List (List Bool × List Stp) := [
  ([true],[(0,0,false,0)]),
  ([false,false],[(1,0,false,0),
    (1,5,true,0),(0,181,true,0),(1,13,false,0),(0,885,true,0),(1,7,true,1),(0,0,false,0),
    (2,11182,false,0)]),
  ([false,true],[(1,0,false,0),
    (1,5,true,0),(0,2,false,0),(0,55,false,0),(1,13,true,0),(0,171,true,1),(0,171,false,0),
    (1,44725,false,1)])]
theorem covP1 : cov 9 (cP1.map Prod.fst) = true := by decide +kernel
theorem chkP1 : cP1.all (chk hP1) = true := by decide +kernel

/-- Hypothesis P2. -/
def hP2 : Hy := ⟨[([],[(false,true),(false,true)])],([],[(true,true),(true,true)]),[]⟩
def cP2 : List (List Bool × List Stp) := [
  ([true],[(1,0,false,0),
    (1,0,false,1)]),
  ([false,false,false],[(3,1,false,0),
    (3,11,false,0),(3,11,false,1),(2,5,true,0),(1,0,false,0)]),
  ([false,true,true],[(3,0,false,0),
    (3,0,false,1),(2,53,true,0),(1,0,false,0)]),
  ([false,false,true,true],[(3,3445,true,0),
    (2,0,false,0),(1,43,false,0)]),
  ([false,true,false,true],[(3,373,true,0),
    (2,0,false,0),(1,43,false,0)]),
  ([false,false,true,false,true],[(4,373,true,0),
    (3,0,false,0),(2,43,false,0),(3,683,false,0)]),
  ([false,true,false,false,false],[(4,1,false,0),
    (3,373,true,0),(2,3445,true,0),(1,0,false,0)]),
  ([false,false,true,false,false,false],[(5,7541,false,1),
    (5,120181,true,0),(3,0,false,0),(2,43,false,0),(2,178923,false,0)]),
  ([false,false,true,false,false,true],[(5,120181,true,0),
    (3,0,false,0),(2,43,false,0),(4,732671659,false,0)]),
  ([false,true,false,false,true,false],[(5,215,true,1),
    (5,0,false,0),(4,43,false,0),(3,373,true,0),(1,43,false,0)]),
  ([false,true,false,false,true,true],[(5,3445,true,0),
    (4,0,false,0),(3,373,true,0),(6,11250411,false,0),(1,43,false,0)])]
theorem covP2 : cov 9 (cP2.map Prod.fst) = true := by decide +kernel
theorem chkP2 : cP2.all (chk hP2) = true := by decide +kernel

/-- Hypothesis P3. -/
def hP3 : Hy := ⟨[([],[(false,true),(false,true)])],([],[(true,true)]),[]⟩
def cP3 : List (List Bool × List Stp) := [
  ([true],[(1,0,false,0),
    (1,43,false,0),(1,0,false,1)]),
  ([false,false,false],[(3,1,false,0),
    (3,7541,true,0),(3,11,false,0),(3,482677,true,0),(3,1,false,1),(3,7541,true,1),
    (2,7541,true,0),(2,117,true,1),(1,373,true,0),(0,0,false,0)]),
  ([false,true,true],[(3,0,false,0),
    (3,3445,true,0),(3,43,false,0),(3,220533,true,0),(3,0,false,1),(3,3445,true,1),
    (2,43,false,0),(2,0,false,1),(1,43,false,0)]),
  ([false,false,true,true],[(3,3445,true,0),
    (2,0,false,0),(2,43,false,0),(1,43,false,0)]),
  ([false,true,false,true],[(3,373,true,0),
    (2,0,false,0),(1,43,false,0)]),
  ([false,false,true,false,true],[(4,373,true,0),
    (3,0,false,0),(2,43,false,0),(3,43755,false,0)]),
  ([false,true,false,false,false],[(4,1,false,0),
    (3,373,true,0),(2,0,false,0),(1,43,false,0)]),
  ([false,false,true,false,false,false],[(5,7541,false,1),
    (5,120181,true,0),(3,0,false,0),(2,43,false,0),(1,43,false,0)]),
  ([false,false,true,false,false,true],[(5,120181,true,0),
    (3,0,false,0),(2,43,false,0),(1,43,false,0)]),
  ([false,true,false,false,true,false],[(5,215,true,1),
    (5,0,false,0),(4,43,false,0),(3,373,true,0),(5,43755,false,0),(1,43,false,0)]),
  ([false,true,false,false,true,true],[(5,0,false,0),
    (3,373,true,0),(2,0,false,0),(1,43,false,0)])]
theorem covP3 : cov 9 (cP3.map Prod.fst) = true := by decide +kernel
theorem chkP3 : cP3.all (chk hP3) = true := by decide +kernel

/-- Hypothesis N1. -/
def hN1 : Hy := ⟨[([],[(true,false),(true,true)])],([(true,false),(true,false)],[(true,true),(true,true)]),[]⟩
def cN1 : List (List Bool × List Stp) := [
  ([false,false],[(2,0,true,0),
    (1,213,false,0),(2,5,false,0),(1,5,false,0)]),
  ([false,true],[(2,213,false,0),
    (1,14,true,0),(2,13,true,0),(1,21,false,0),(0,5,false,0)]),
  ([true,false],[(1,213,false,0),
    (2,5,false,0)]),
  ([true,true],[(1,13,true,0),
    (1,853,false,0),(1,1,false,0)])]
theorem covN1 : cov 9 (cN1.map Prod.fst) = true := by decide +kernel
theorem chkN1 : cN1.all (chk hN1) = true := by decide +kernel

/-- Hypothesis FC_1. -/
def hFC_1 : Hy := ⟨[([],[(true,false),(true,false)])],([],[(true,true),(true,true)]),[false]⟩
def cFC_1 : List (List Bool × List Stp) := [
  ([true,false],[(0,5,false,0),
    (1,53,false,0)]),
  ([true,true],[(0,3,true,0),
    (0,117,false,0),(0,181,false,0)]),
  ([false,false,true],[(1,0,true,0),
    (2,1,true,0),(1,21,false,0),(2,117,false,0),(0,53,false,0)]),
  ([false,true,false],[(1,5,false,0),
    (2,53,false,0),(0,53,false,0)]),
  ([false,false,false,false],[(2,7,true,0),
    (2,373,false,0),(2,53,false,0),(0,53,false,0)]),
  ([false,false,false,true],[(2,21,false,0),
    (3,117,false,0),(1,53,false,0),(1,11125,false,0)]),
  ([false,true,true,false],[(2,5,false,0),
    (3,53,false,0),(0,53,false,0)]),
  ([false,true,true,true],[(2,3,true,0),
    (2,117,false,0),(2,181,false,0),(1,0,false,0)])]
theorem covFC_1 : cov 9 (cFC_1.map Prod.fst) = true := by decide +kernel
theorem chkFC_1 : cFC_1.all (chk hFC_1) = true := by decide +kernel

/-- Hypothesis FC_2. -/
def hFC_2 : Hy := ⟨[([],[(true,false),(true,false)])],([],[(true,true),(true,true)]),[true]⟩
def cFC_2 : List (List Bool × List Stp) := [
  ([true],[(0,53,false,0)]),
  ([false,false],[(1,5,false,0),
    (1,3,true,0),(1,1,true,0),(0,117,false,0),(0,181,false,0)]),
  ([false,true],[(1,0,true,0),
    (1,53,false,0),(0,181,false,0),(1,43,false,0)])]
theorem covFC_2 : cov 9 (cFC_2.map Prod.fst) = true := by decide +kernel
theorem chkFC_2 : cFC_2.all (chk hFC_2) = true := by decide +kernel

/-- Hypothesis CH_21. -/
def hCH_21 : Hy := ⟨[([],[(true,false)]),([],[(false,true)])],([],[(true,true)]),[true,false]⟩
def cCH_21 : List (List Bool × List Stp) := [
  ([true,false],[(0,1,false,0)]),
  ([false,false,false,false],[(2,29,true,0),
    (3,117,true,1),(1,53,true,0),(0,181,false,0),(1,173,false,0)]),
  ([false,false,false,true],[(1,53,true,0),
    (0,181,false,0),(1,173,false,0)]),
  ([false,true,false,false],[(2,53,true,0),
    (1,1,false,0),(0,0,false,0)]),
  ([false,true,true,false],[(2,1,false,0),
    (1,45,false,0),(0,0,false,0)]),
  ([false,true,true,true],[(2,13,true,0),
    (1,3,false,0),(2,59,true,1),(0,55,true,0),(4,53,true,1),(1,117,true,0),(0,5,false,0),
    (2,181,true,0),(1,693,false,0),(0,0,false,0)]),
  ([true,true,false,false],[(1,1,false,0),
    (2,173,false,0),(3,43,false,1)]),
  ([true,true,false,true],[(1,1,false,0)]),
  ([true,true,true,false],[(2,1,false,0),
    (1,45,false,0),(2,2,false,0)]),
  ([false,false,true,false,false],[(2,1,false,0),
    (1,0,false,0),(2,11181,false,0),(3,11201453,false,0),(4,732671659,false,1)]),
  ([false,false,true,false,true],[(2,1,false,0),
    (1,0,false,0),(2,11181,false,0)]),
  ([false,false,true,true,false],[(3,1,false,0),
    (2,45,false,0),(1,0,false,0),(3,175021,false,0),(2,178925,false,0),(3,175022,false,0)]),
  ([false,true,false,true,false],[(3,1,false,0),
    (2,0,false,0),(0,0,false,0)]),
  ([false,true,false,true,true],[(3,93,true,0),
    (1,1,false,0),(0,0,false,0)]),
  ([true,true,true,true,false],[(3,1,false,0),
    (2,181,true,0),(1,693,false,0)]),
  ([true,true,true,true,true],[(3,213,true,0),
    (2,117,true,0),(1,725,false,0),(0,693,false,0)]),
  ([false,false,true,true,true,false],[(4,1,false,0),
    (3,213,true,0),(0,13,false,0),(1,0,false,0),(4,703149,true,0),(3,11201397,true,0),
    (2,2862805,false,0),(1,44725,false,0)]),
  ([false,false,true,true,true,true],[(3,213,true,0),
    (2,117,true,0),(1,5,false,0),(0,13,false,0),(2,43,false,0),(4,45001645,false,0),
    (3,11201461,true,0),(2,2862773,false,0)])]
theorem covCH_21 : cov 9 (cCH_21.map Prod.fst) = true := by decide +kernel
theorem chkCH_21 : cCH_21.all (chk hCH_21) = true := by decide +kernel

/-- Hypothesis S1_22. -/
def hS1_22 : Hy := ⟨[([],[(false,true)])],([],[(true,false)]),[true,true]⟩
def cS1_22 : List (List Bool × List Stp) := [
  ([false,false],[(0,0,false,0),
    (0,11125,true,0),(0,2781,false,0),(0,10,false,0)]),
  ([false,true],[(0,53,true,0),
    (0,13,false,0),(1,3,true,1),(0,11,false,0),(1,43,true,1),(0,173,false,0)]),
  ([true,false],[(1,0,true,1),
    (0,45,false,0)]),
  ([true,true,false],[(2,0,true,1),
    (1,45,false,0),(1,43,false,0)]),
  ([true,true,true,false],[(3,0,true,1),
    (2,45,false,0),(1,2,false,0)]),
  ([true,true,true,true],[(2,2933,true,0),
    (1,695,false,0),(1,2,false,0)])]
theorem covS1_22 : cov 9 (cS1_22.map Prod.fst) = true := by decide +kernel
theorem chkS1_22 : cS1_22.all (chk hS1_22) = true := by decide +kernel

/-- Hypothesis S1_21. -/
def hS1_21 : Hy := ⟨[([],[(false,true)])],([],[(true,false)]),[true,false]⟩
def cS1_21 : List (List Bool × List Stp) := [
  ([false,false,false],[(1,29,true,0),
    (0,13,false,0),(2,11,true,1),(1,11,false,0),(0,14,false,0),(1,2987,true,1),(3,44725,false,1),
    (1,173,false,0),(0,173,false,0)]),
  ([true,false,true],[(1,0,false,0),
    (0,2,false,0)]),
  ([true,true,false],[(0,45,false,0),
    (1,2,false,0)]),
  ([true,true,true],[(0,45,false,0),
    (1,43,false,0),(2,43,true,1),(0,46,false,0),(1,11179,true,1),(3,175797,false,1)]),
  ([false,false,true,false],[(1,0,false,0),
    (0,11,false,0),(2,11181,false,0),(0,173,false,0)]),
  ([false,true,false,false],[(0,0,false,0),
    (1,2781,true,0),(0,2781,false,0),(2,2733,false,0),(1,11181,false,0)]),
  ([false,true,true,false],[(0,0,false,0),
    (1,43,false,0),(0,10,false,0),(2,175021,false,0)]),
  ([false,true,true,true],[(0,0,false,0),
    (1,43,false,0),(2,683,false,0),(3,10987,true,1),(3,175787,true,1),(2,11201397,true,0),
    (0,44725,false,0)]),
  ([true,false,false,false],[(1,13,false,0),
    (3,11,true,1),(0,59,false,0),(2,186,false,0),(2,2987,true,1),(4,44725,false,1),
    (2,173,false,0),(1,173,false,0)]),
  ([true,false,false,true],[(2,0,false,0),
    (3,471,true,1),(2,11,true,1),(3,43,true,1),(2,11125,true,0),(0,11189,false,0)]),
  ([false,false,true,true,false],[(1,0,false,0),
    (0,11,false,0),(3,175021,false,0),(0,173,false,0)]),
  ([false,false,true,true,true],[(1,0,false,0),
    (0,11,false,0),(4,10987,true,1),(4,175787,true,1),(3,11201397,true,0),(1,44725,false,0),
    (0,173,false,0)]),
  ([false,true,false,true,true],[(0,0,false,0),
    (2,10,false,0),(1,699,false,0),(3,2861997,false,0),(1,11181,false,0)]),
  ([false,true,false,true,false,false],[(0,0,false,0),
    (2,10,false,0),(1,699,false,0),(4,179219373,false,0),(1,11181,false,0)]),
  ([false,true,false,true,false,true],[(0,0,false,0),
    (2,10,false,0),(1,699,false,0),(5,11722746603,true,1),(5,187563945643,true,1),
    (4,11470039925,true,0),(2,700085,false,0),(1,11181,false,0)])]
theorem covS1_21 : cov 9 (cS1_21.map Prod.fst) = true := by decide +kernel
theorem chkS1_21 : cS1_21.all (chk hS1_21) = true := by decide +kernel

end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkP1
#print axioms Kol.Lc.Ck.chkP2
#print axioms Kol.Lc.Ck.chkP3
#print axioms Kol.Lc.Ck.chkN1
#print axioms Kol.Lc.Ck.chkFC_1
#print axioms Kol.Lc.Ck.chkFC_2
#print axioms Kol.Lc.Ck.chkCH_21
#print axioms Kol.Lc.Ck.chkS1_22
#print axioms Kol.Lc.Ck.chkS1_21
