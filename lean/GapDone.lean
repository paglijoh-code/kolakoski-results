import SmoothFinal
import ParityGap
import MovingRun

/-! parity-trimming and moving-depth with the published constants: the depth-26 search behind
Theorem C of density-bound is complete, so its hypothesis is gone. -/
namespace Kol.Pairs
open Filter Topology

/-- parity-trimming, the growth gap with the exponent 0.9998. -/
theorem growth_gap_9998 : (∃ n₀, ∀ n ≥ n₀, EP n = 0) ∨
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C*(n : ℝ)^(0.9998 : ℝ) < EP n :=
  (gap_of_disc fun _ _ h => Serial.block_run h).2.2

/-- moving-depth, the claim of the note with 7999s bits. -/
theorem moving_depth_run :
    (∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun k => (F (φ k) : ℝ)/(φ k*Real.log (φ k))) atTop (𝓝 0) →
      ∀ᶠ k in atTop, ∀ J, FirstRow J (φ k) → ∀ s : ℕ, ⌈(J : ℝ)/(8000 : ℕ)⌉₊ ≤ s → s ≤ J →
        Row (1/250) s (J-s)) ∧
    (Tendsto (fun n : ℕ => (F n : ℝ)/(n*Real.log n)) atTop (𝓝 0) →
      ∀ᶠ s : ℕ in atTop, Row (1/250) s (7999*s)) :=
  moving_depth Serial.live

end Kol.Pairs
#print axioms Kol.Pairs.growth_gap_9998
#print axioms Kol.Pairs.moving_depth_run
