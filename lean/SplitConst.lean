import SplitReturn
import KolakoskiCore.BlockDiscK
import DensityRun.Main

/-! results/returns/split-return-jumps, "Optional constants". The numerical input is the depth-28 run
(native_decide). -/
namespace Kol.Jump
open Kol.Breaks Kol.Near Kol.Seeds Kol.ReturnGaps Filter Topology

/-- Bounds on P(x)/x give the growth bases of the right endpoints. -/
theorem growth_of {a b : ℝ} (bounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (a-ε)*x ≤ (P x : ℝ) ∧ (P x : ℝ) ≤ (b+ε)*x) : Growth a b := by
  intro α β ha hb
  obtain ⟨N1,h1⟩ := eventually_atTop.mp (bounds (a-α) (by linarith))
  obtain ⟨N2,h2⟩ := eventually_atTop.mp (bounds ((β-b)/2) (by linarith))
  obtain ⟨N3,h3⟩ := exists_nat_gt (2/(β-b))
  refine ⟨N1+N2+N3,fun i hi => ?_⟩
  have g := B_ge i
  have x1 := (h1 (Breaks.B i) (by omega)).1
  have x2 := (h2 (Breaks.B i) (by omega)).2
  have e : (Breaks.B (i+1):ℝ) = P (Breaks.B i)+1 := by
    change ((right^[i+1] 3 : ℕ):ℝ) = _
    rw [Function.iterate_succ_apply']
    change ((P (right^[i] 3)+1 : ℕ):ℝ) = _
    push_cast; rfl
  have x3 : (N3:ℝ) ≤ Breaks.B i := by exact_mod_cast (show N3 ≤ Breaks.B i by omega)
  rw [div_lt_iff₀ (by linarith)] at h3
  rw [e]
  constructor <;> nlinarith

/-- If the mean letter converges, the exponent gap is at least one. -/
theorem gap_mean {m : ℝ} (lim : Tendsto (fun n : ℕ => (P n:ℝ)/n) atTop (𝓝 m)) (r : Returns)
    (ub : Unbounded) (o : ¬Universal) (bd : BddAbove (Set.range ex)) :
    1 ≤ limsup ex atTop-liminf ex atTop := by
  have m1 : 1 < m := by
    have : 4/3 ≤ m := by
      have t := lim.add ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)))
      rw [add_zero] at t
      refine ge_of_tendsto t ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have np : (0:ℝ) < n := by exact_mod_cast hn
      have g := P_growth (Nat.zero_le n)
      rw [P_zero] at g
      have g : (4*n:ℝ) ≤ 3*P n+2 := by exact_mod_cast (show 4*n ≤ 3*P n+2 by omega)
      rw [← add_div,le_div_iff₀ np]; linarith
    linarith
  have gr : Growth m m := by
    apply growth_of
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp lim ε he,eventually_gt_atTop 0] with n h hn
    have np : (0:ℝ) < n := by exact_mod_cast hn
    rw [Real.dist_eq,abs_lt] at h
    constructor
    · exact (le_div_iff₀ np).mp (by linarith)
    · exact (div_le_iff₀ np).mp (by linarith)
  have := gap_growth m1 m1 gr r (diverges_of_ratio r ub) o bd
  rwa [div_self (Real.log_pos m1).ne'] at this

theorem growth_run : Growth 1.499975 1.500025 := by
  apply growth_of
  intro ε he
  filter_upwards [DS.density_bound he,eventually_ge_atTop 1] with x v l
  have hx : 0 < 2*(x : ℝ) := by
    have : (0 : ℝ) < x := by exact_mod_cast l
    positivity
  unfold DB.q at v
  have p := BDK.P_h x
  unfold BDK.h at p
  constructor <;> linarith only [(le_div_iff₀ hx).mp v.1,(div_le_iff₀ hx).mp v.2,p]

theorem constant : (0.9999:ℝ) < Real.log 1.499975/Real.log 1.500025 := by
  have b := Real.log_pos (show (1:ℝ) < 1.500025 by norm_num)
  have h1 : (0.33334:ℝ) ≤ Real.log 1.500025 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.500025 by norm_num)
    refine le_trans ?_ this
    norm_num
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.499975/1.500025 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at h2
  have h3 : (-0.0000333339:ℝ) ≤ 1-(1.499975/1.500025:ℝ)⁻¹ := by norm_num
  rw [lt_div_iff₀ b]
  linarith

/-- The exponent gap with the depth-28 density bound. -/
theorem gap_run (r : Returns) (ub : Unbounded) (o : ¬Universal) :
    ¬BddAbove (Set.range ex) ∨ 0.9999 < limsup ex atTop-liminf ex atTop := by
  by_cases bd : BddAbove (Set.range ex)
  · exact .inr (constant.trans_le (gap_growth (by norm_num) (by norm_num) growth_run r
      (diverges_of_ratio r ub) o bd))
  · exact .inl bd

theorem threshold_run (r : Returns) (ub : Unbounded) (bd : BddAbove (Set.range ex))
    (h : limsup ex atTop ≤ 1.9999) : Universal := by
  apply threshold_growth (by norm_num) (by norm_num) growth_run r ub bd
  have := constant
  linarith

#print axioms gap_mean
#print axioms gap_run
#print axioms threshold_run
end Kol.Jump
