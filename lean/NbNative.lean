import NbMain
import SmoothFinal

/-!
# extreme-neighbours: the second row of the table

These constants use Theorem C of density-bound, which is proved with `native_decide`.
-/

namespace Kol.Nb
open List Kol.Lc Kol.Lc.Cut Kol.FS Kol.Oh Filter Topology

variable {θ : ℝ}

/-- **The second row of the table**: λ = 1.49995, Λ = 1.50005, C₊ = 2771. -/
theorem gr_C : Gr 1.49995 1.50005 2771 := by
  have B : Bd (1/10000) 2769 := fun u hu => by
    have := Serial.density_run hu; linarith
  have G := B.gr (by norm_num) (by norm_num)
  norm_num at G ⊢
  exact ⟨G.low,G.high,fun n a y => (G.up n a y).trans (by gcongr; norm_num)⟩

lemma lp : 0 < Real.log (1.49995/rho) :=
  Real.log_pos (by rw [one_lt_div rho_pos]; linarith [rho_high])

theorem bet_C : 0.3015 < bet 1.49995 := by
  have a := log_div_lt (a := 2) (b := 1.49995) (by norm_num) 60 139 (by norm_num)
  unfold bet
  have sp : 0 < Real.log (2/rho) := Real.log_pos sig_one
  rw [lt_div_iff₀ sp]
  push_cast at a
  linarith

theorem kap_C : kap 1.49995 1.50005 < 0.00054 := by
  have a : Real.log (1.50005/1.49995) ≤ 1.50005/1.49995-1 := Real.log_le_sub_one_of_pos (by norm_num)
  have b := log_ratio (l := 1.49995) (y := 1.0031) (by norm_num) (by norm_num) 40 1 (by norm_num)
  have c := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.0031 by norm_num)
  unfold kap
  rw [div_lt_iff₀ lp]
  norm_num at a b c ⊢
  linarith

theorem CC_C : CC 1.49995 2771 < 79 := by
  have r := rho_pos
  have a := log_ratio (l := 1.49995) (y := 4*1.324718*2771) (by norm_num) (by norm_num) 1 78
    (by norm_num)
  have b : Real.log (4*rho*2771) ≤ Real.log (4*1.324718*2771) :=
    Real.log_le_log (by positivity) (by gcongr; exact rho_high)
  have : Real.log (4*rho*2771)/Real.log (1.49995/rho) < 78 := by
    rw [div_lt_iff₀ lp]; push_cast at a; linarith
  unfold CC; linarith

/-- **Theorem 1 [C]**: the lower density is greater than .3015. -/
theorem theorem_one_C (h0 : 0 < θ) (h1 : θ < 1) (hd : DX ≠ 0) :
    0.3015 < liminf (fun n : ℕ => (BB θ n : ℝ)/n) atTop :=
  bet_C.trans_le (theorem_one gr_C (by norm_num) (by norm_num) h0 h1 hd)

/-- **Theorem 2 [C]**: a block [H, 1.00054H+79] without a paired height, at arbitrarily high H,
gives balance. -/
theorem theorem_two_C (h0 : 0 < θ) (h1 : θ < 1) (F : ∀ N : ℕ, ∃ H, N ≤ H ∧
    ∀ h : ℕ, H ≤ h → (h : ℝ) ≤ 1.00054*H+79 → ¬Pair θ h) : DX = 0 := by
  refine theorem_two_balance gr_C (by linarith [rho_high]) (by norm_num) h0 h1 fun N => ?_
  obtain ⟨H,a,b⟩ := F N
  refine ⟨H,a,fun h x y => b h x (y.trans ?_)⟩
  have := mul_le_mul_of_nonneg_right kap_C.le (Nat.cast_nonneg (α := ℝ) H)
  linarith [CC_C]

end Kol.Nb
