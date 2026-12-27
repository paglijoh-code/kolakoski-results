import CxRows
import DensityRun.Main

/-! complexity-exponent, Theorem 6(b) without a hypothesis: the two searches of density-bound are
run in `DensityRun` (`native_decide`). -/
namespace Kol.CX

/-- Theorem 6(b). -/
theorem theorem_six_b (h : ¬ (0 < dK ∧ dK < 1/12000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c*(n : ℝ)^(1+dK) ≤ pp n :=
  six_b DS.thmA_pos DS.thmA_neg h
end Kol.CX
#print axioms Kol.CX.theorem_six_b
