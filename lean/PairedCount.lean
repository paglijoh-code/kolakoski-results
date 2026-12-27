import PairedSigns
import LossRows

/-! paired-signs: consequences for the count of minimal losses. -/
namespace Kol.Pairs.Paired

/-- A finite list and a finite lower limit of M(n)/log n give M(n) = O(log n). -/
theorem losses {L : NNReal} (hL : lossLimit = L) (T : FiniteType) :
    ∃ C : ℝ, ∀ n : ℕ, n ≥ 2 → (M n : ℝ) ≤ C*Real.log n := by
  refine upper_log (claim (B := ⌊12+7*(L : ℝ)*Real.log 2⌋₊) ?_ T)
  exact fun i _ s => row_strong hL i s

/-- If the zero sequence belongs to B there is at most one minimal loss. -/
theorem zero_losses (h : InB zero) (n : ℕ) : M n ≤ 1 := at_most_one (zero_mem h) n

#print axioms losses
#print axioms zero_losses
end Kol.Pairs.Paired
