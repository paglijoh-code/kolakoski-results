import TailPairs

/-! Bounds and the unique positive root in Theorem D3(b). -/
namespace Kol.TailTwo
open Filter
open scoped Topology

variable {d x y : ℝ}

lemma freq_range (h : Freq A d) (k : Freq B d) : 0 ≤ d ∧ 2*d ≤ 1/2 := by
  unfold Freq Rate at h k
  have t : Tendsto (fun r => P (P r)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun r : ℕ => r) _ tendsto_id
    exact fun r => (le_P r).trans (le_P _)
  constructor
  · apply ge_of_tendsto h
    exact Eventually.of_forall (fun n => by unfold total; positivity)
  rw [two_mul]
  apply le_of_tendsto ((h.add k).comp t)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
  change total A (P (P r)) / (P (P r) : ℝ) + total B (P (P r)) / (P (P r) : ℝ) ≤ _
  have pr := le_P r
  have pp := le_P (P r)
  have pos : 0 < (P (P r) : ℝ) := by exact_mod_cast (show 0 < P (P r) by omega)
  rw [← add_div,div_le_iff₀ pos]
  have j := joint r
  unfold pair at j
  have q := PR.P_le_two (P r)
  unfold total
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  exact_mod_cast (by omega : 2*(cnt A (pre (P (P r))) + cnt B (pre (P (P r)))) ≤ P (P r))

def Root (d x : ℝ) := 0 < x ∧ (1-2*d)*x^2 = x+1/2

lemma unique_root (a : Root d x) (b : Root d y) : x = y := by
  have t : (x-y)*(x*y+(x+y)/2) = 0 := by
    linear_combination y^2 * a.2 - x^2 * b.2
  have := a.1
  have := b.1
  exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right (by positivity))

lemma get_root (l : 0 ≤ d) (u : 2*d ≤ 1/2) : ∃ x, 1 ≤ x ∧ x ≤ 3 ∧ Root d x := by
  let f (t : ℝ) := (1-2*d)*t^2 - t - 1/2
  have c : Continuous f := by unfold f; fun_prop
  obtain ⟨x,⟨a,b⟩,z⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 3 by norm_num)
    c.continuousOn (show (0:ℝ) ∈ Set.Icc (f 1) (f 3) by
      unfold f; constructor <;> linarith)
  unfold f at z
  exact ⟨x,a,b,by linarith,by linarith⟩

lemma half_iff (h : Root d x) : x-1 = 1/2 ↔ d = 1/18 := by
  constructor
  · intro e
    have t := h.2
    rw [show x = 3/2 by linarith] at t
    linarith
  · rintro rfl
    rw [unique_root h (show Root (1/18) (3/2) by constructor <;> norm_num)]
    norm_num

#print axioms freq_range
#print axioms get_root
end Kol.TailTwo
