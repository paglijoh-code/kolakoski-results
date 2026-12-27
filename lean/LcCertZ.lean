import LcCertS1
import LcCertS2
import LcCertS3
import LcCertB1
import LcCertB2
import LcCertB3
import LcCertB4
import LcCertB5
import LcCertB6
import LcCertB7

/-! The two large certificates of Theorem 4, put together. -/
namespace Kol.Lc.Ck
def cS1_1 : List (List Bool × List Stp) := cS1_1a++(cS1_1b++(cS1_1c++(cS1_1d++(cS1_1e++cS1_1f))))
theorem covS1_1 : cov 9 (cS1_1.map Prod.fst) = true := by decide +kernel
theorem chkS1_1 : cS1_1.all (chk hS1_1) = true := by
  simp only [cS1_1,List.all_append,chkS1_1a,chkS1_1b,chkS1_1c,chkS1_1d,chkS1_1e,chkS1_1f,
    Bool.and_true]
def cB : List (List Bool × List Stp) := cBa++(cBb++(cBc++(cBd++(cBe++(cBf++(cBg++(cBh++(cBi++
  (cBj++(cBk++(cBl++(cBm++cBn))))))))))))
theorem covB : cov 9 (cB.map Prod.fst) = true := by decide +kernel
theorem chkB : cB.all (chk hB) = true := by
  simp only [cB,List.all_append,chkBa,chkBb,chkBc,chkBd,chkBe,chkBf,chkBg,chkBh,chkBi,chkBj,chkBk,
    chkBl,chkBm,chkBn,Bool.and_true]
end Kol.Lc.Ck
#print axioms Kol.Lc.Ck.chkS1_1
#print axioms Kol.Lc.Ck.chkB
#print axioms Kol.Lc.Ck.covB
