import FLBand

/-! free-levels, Lemma 4: the numerical band, for every law on X. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
variable {ξ η μ : Law}

/-- One step of the fixed point iteration. -/
lemma band_step {D E : ℝ} (h0 : 0 ≤ D) (h3 : D ≤ 1/3) (h : ∀ η, Gd η → |2*mb η-3| ≤ D)
    (e : (1-8/(3+D)^2)/(3-D) ≤ E) : ∀ η, Gd η → |2*mb η-3| ≤ E := by
  intro η g
  refine (band_ineq g).trans (le_trans ?_ e)
  have a1 := abs_le.1 (h _ g.palm)
  have a2 := abs_le.1 (h _ g.palm.palm)
  have a3 := abs_le.1 (h _ g.palm.palm.palm)
  generalize mb (Palm η) = e1 at *
  generalize mb (Palm (Palm η)) = e2 at *
  generalize mb (Palm (Palm (Palm η))) = e3 at *
  have p1 : 0 < e1 := by linarith
  have p2 : 0 < e2 := by linarith
  have p3 : 0 < e3 := by linarith
  have u : 4/(3+D)^2 ≤ 1/(e2*e3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : e2*e3 ≤ ((3+D)/2)*((3+D)/2) := mul_le_mul (by linarith) (by linarith) p3.le (by linarith)
    nlinarith
  have k : 0 ≤ 1/2-4/(3+D)^2 := by
    rw [sub_nonneg,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have l : 1/e1 ≤ 2/(3-D) := by
    rw [div_le_div_iff₀ p1 (by linarith)]; linarith
  calc 1/(2*e1)-1/(e1*e2*e3) = 1/e1*(1/2-1/(e2*e3)) := by field_simp
    _ ≤ 1/e1*(1/2-4/(3+D)^2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2/(3-D)*(1/2-4/(3+D)^2) := mul_le_mul_of_nonneg_right l k
    _ = (1-8/(3+D)^2)/(3-D) := by ring

theorem band_num : ∀ η, Gd η → |2*mb η-3| ≤ 468/10000 := by
  have h0 : ∀ η, Gd η → |2*mb η-3| ≤ 1/3 := fun η g => by
    have := mb_bounds g.1
    rw [abs_le]; constructor <;> linarith
  have h1 := band_step (E := 21/200) (by norm_num) (by norm_num) h0 (by norm_num)
  have h2 := band_step (E := 14699/250000) (by norm_num) (by norm_num) h1 (by norm_num)
  have h3 := band_step (E := 9857/200000) (by norm_num) (by norm_num) h2 (by norm_num)
  have h4 := band_step (E := 9463/200000) (by norm_num) (by norm_num) h3 (by norm_num)
  have h5 := band_step (E := 46907/1000000) (by norm_num) (by norm_num) h4 (by norm_num)
  have h6 := band_step (E := 23411/500000) (by norm_num) (by norm_num) h5 (by norm_num)
  have h7 := band_step (E := 9361/200000) (by norm_num) (by norm_num) h6 (by norm_num)
  have h8 := band_step (E := 46801/1000000) (by norm_num) (by norm_num) h7 (by norm_num)
  have h9 := band_step (E := 117/2500) (by norm_num) (by norm_num) h8 (by norm_num)
  exact fun η g => (h9 η g).trans (by norm_num)

/-- **Lemma 4** for ergodic laws: the mean letter lies in [1.4766, 1.5234]. -/
theorem band_mb {η : Law} (g : Gd η) : 14766/10000 ≤ mb η ∧ mb η ≤ 15234/10000 := by
  have := abs_le.1 (band_num η g)
  constructor <;> linarith

/-- **Lemma 4** in letter frequencies. -/
theorem band_freq {η : Law} (g : Gd η) : 4766/10000 ≤ freq η ∧ freq η ≤ 5234/10000 := by
  have := band_mb g
  unfold mb at this
  constructor <;> linarith

#print axioms band_freq
end Kol.FL
