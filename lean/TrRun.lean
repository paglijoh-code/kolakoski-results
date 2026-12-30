import TrNine
import FrNat
import DensityRun.Main

/-! first-repeats, Theorem 9 with r = 1.49995 (compiled code, through the search of density-bound). -/
namespace Kol.Tr
open List Filter Function Topology Kol.Hist Kol.Fr

/-- first-repeats, Theorem 9 with r = 1.49995. -/
theorem nine_run {lam : ℝ} (lr : 1.49995 < lam) (hp : Pre lam (Real.log 1.49995/Real.log lam)) :
    FarL ∧
    [DC, Tendsto (fun n : ℕ => (R n:ℝ)/n) atTop atTop, ∃ᶠ n in atTop, (R n:ℕ∞) = Fr.L n,
      ∃ᶠ n in atTop, bn n = 0, ∃ b0 : ℕ, ∃ᶠ n in atTop, Fr.L n ≠ ⊤ ∧ bn n ≤ b0].TFAE ∧
    (¬DC → (∃ D : ℝ, ∀ n : ℕ, 1 ≤ n → (R n:ℝ) ≤ D*n) ∧ ∀ B : ℕ, ∀ᶠ n in atTop, Fr.L n ≠ ⊤ → B < bn n) :=
  theorem_nine rate_run lr hp

/-- If P(N)/N converges, the limit is at least 1.499975, so more than 1.49995. -/
theorem lam_big {lam : ℝ} (h : Tendsto (fun N : ℕ => (P N:ℝ)/N) atTop (𝓝 lam)) : 1.499975 ≤ lam := by
  refine le_of_forall_sub_le fun ε he => ge_of_tendsto h ?_
  filter_upwards [DS.density_bound he,eventually_ge_atTop 1] with x v l
  have hx : (0:ℝ) < x := by exact_mod_cast l
  unfold DB.q at v
  have p := BDK.P_h x
  unfold BDK.h at p
  rw [le_div_iff₀ hx]
  linarith only [(le_div_iff₀ (show 0 < 2*(x:ℝ) by linarith)).mp v.1,p]

end Kol.Tr
