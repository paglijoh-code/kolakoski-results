import ParityGap
import BlockDiscRun

/-! The growth gap with exponent 0.9997 and no hypothesis (native density certificates). -/
namespace Kol.Pairs

theorem growth_gap_run : (∃ n₀, ∀ n ≥ n₀, EP n = 0) ∨
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C*(n : ℝ)^(0.9997 : ℝ) < EP n := by
  obtain ⟨C,h⟩ := Kol.BDK.every_block
  exact gap_weak h

#print axioms growth_gap_run
end Kol.Pairs
