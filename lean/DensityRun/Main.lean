import KolakoskiCore.DensitySearch
import DensityRun.P00
import DensityRun.P01
import DensityRun.P02
import DensityRun.P03
import DensityRun.P04
import DensityRun.P05
import DensityRun.P06
import DensityRun.P07
import DensityRun.P08
import DensityRun.P09
import DensityRun.P10
import DensityRun.P11
import DensityRun.P12
import DensityRun.P13
import DensityRun.P14
import DensityRun.P15
import DensityRun.M00
import DensityRun.M01
import DensityRun.M02
import DensityRun.M03
import DensityRun.M04
import DensityRun.M05
import DensityRun.M06
import DensityRun.M07
import DensityRun.M08
import DensityRun.M09
import DensityRun.M10
import DensityRun.M11
import DensityRun.M12
import DensityRun.M13
import DensityRun.M14
import DensityRun.M15

/-!
# The density bound, unconditional

The 32 chunk theorems are proved by `native_decide`,
so this file trusts the Lean compiler (public note: `results/density/density-bound`).
-/

namespace Kol.DS
open Kol

theorem chunks_p : ∀ k < 16, chunk false k ≠ 0 := by
  intro k hk
  interval_cases k
  · rw [p00]; decide
  · rw [p01]; decide
  · rw [p02]; decide
  · rw [p03]; decide
  · rw [p04]; decide
  · rw [p05]; decide
  · rw [p06]; decide
  · rw [p07]; decide
  · rw [p08]; decide
  · rw [p09]; decide
  · rw [p10]; decide
  · rw [p11]; decide
  · rw [p12]; decide
  · rw [p13]; decide
  · rw [p14]; decide
  · rw [p15]; decide

theorem chunks_m : ∀ k < 16, chunk true k ≠ 0 := by
  intro k hk
  interval_cases k
  · rw [m00]; decide
  · rw [m01]; decide
  · rw [m02]; decide
  · rw [m03]; decide
  · rw [m04]; decide
  · rw [m05]; decide
  · rw [m06]; decide
  · rw [m07]; decide
  · rw [m08]; decide
  · rw [m09]; decide
  · rw [m10]; decide
  · rw [m11]; decide
  · rw [m12]; decide
  · rw [m13]; decide
  · rw [m14]; decide
  · rw [m15]; decide

/-- **Theorem A**, both signs. -/
theorem thmA_pos : DB.ThmA 1 (50 * (2048 * 2 ^ 36)) := by simpa using thmA_of_chunks false chunks_p
theorem thmA_neg : DB.ThmA (-1) (50 * (2048 * 2 ^ 36)) := by simpa using thmA_of_chunks true chunks_m

/-- The totals of the published search (live words, `σ = +1` and `σ = -1`). -/
theorem total_p : (∑ k ∈ Finset.range 16, ((chunk false k).toNat - 1)) = 351263364217 :=
  have key : ∀ f : ℕ → UInt64, f 0 = 19057794652 → f 1 = 20177919184 → f 2 = 18985907042 → f 3 = 20941218847 → f 4 = 19588752204 → f 5 = 20454891689 → f 6 = 21796382904 → f 7 = 22103009711 → f 8 = 23037246551 → f 9 = 22346974600 → f 10 = 22285350730 → f 11 = 23004544717 → f 12 = 24551265066 → f 13 = 24238576482 → f 14 = 24179194293 → f 15 = 24514335561 →
      (∑ k ∈ Finset.range 16, ((f k).toNat - 1)) = 351263364217 := by
    intro f h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      UInt64.toNat_ofNat]
  key _ p00 p01 p02 p03 p04 p05 p06 p07 p08 p09 p10 p11 p12 p13 p14 p15

theorem total_m : (∑ k ∈ Finset.range 16, ((chunk true k).toNat - 1)) = 349509639175 :=
  have key : ∀ f : ℕ → UInt64, f 0 = 19098768785 → f 1 = 20137596495 → f 2 = 18968181674 → f 3 = 20872612394 → f 4 = 19573656903 → f 5 = 20387813806 → f 6 = 21703933510 → f 7 = 21975541368 → f 8 = 22896822930 → f 9 = 22206941054 → f 10 = 22169555818 → f 11 = 22827689931 → f 12 = 24334206827 → f 13 = 24051820967 → f 14 = 24002837170 → f 15 = 24301659559 →
      (∑ k ∈ Finset.range 16, ((f k).toNat - 1)) = 349509639175 := by
    intro f h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      UInt64.toNat_ofNat]
  key _ m00 m01 m02 m03 m04 m05 m06 m07 m08 m09 m10 m11 m12 m13 m14 m15

open Filter in
/-- **Density bound**: `0.499975 ≤ liminf q(N) ≤ limsup q(N) ≤ 0.500025`, where `q N` is the
frequency of the letter 2 among the first `N` terms of the Kolakoski sequence. No hypothesis. -/
theorem density_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (499975 / 1000000 : ℝ) - ε ≤ DB.q N ∧ DB.q N ≤ 500025 / 1000000 + ε :=
  DB.density_bound thmA_pos thmA_neg hε

#print axioms density_bound

end Kol.DS
