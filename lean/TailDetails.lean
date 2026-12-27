import TailSum

/-! Ancillary statements around (12d). The external numerical bound is a hypothesis. -/
namespace Kol.TailTwo
open Filter
noncomputable section

variable {d x : ℝ}

lemma root_sqrt (t : Root d x) (h : 2*d ≤ 1/2) : x ≤ 1 + Real.sqrt 2 := by
  have q := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  have k : (x-1)^2 ≤ (Real.sqrt 2)^2 := by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith [t.2]
  by_contra! z
  nlinarith [Real.sqrt_nonneg 2]

def value (x : ℝ) := 1/2 - 1/(2*x) - 1/(4*x^2)

lemma value_eq (t : Root d x) : d = value x := by
  have hx := t.1
  unfold value
  field_simp
  nlinarith [t.2]

lemma increasing : StrictMonoOn value (Set.Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  unfold value
  have a : 1/(2*y) < 1/(2*x) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have b : 1/(4*y^2) < 1/(4*x^2) := one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  linarith

theorem recurrence12d (t : Root d x) (r : ℕ) :
    delta x (P r) = -(x/(2*x+1))*delta x r + residual d r/(1-2*d) := by
  have hx := t.1
  have hd : 0 < 1-2*d := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg x), t.2]
  have q : (1-2*d)*delta x (P r) = residual d r - delta x r / (2*x) := by
    unfold delta residual
    field_simp
    linear_combination -(2*(P r : ℝ)) * t.2
  have g : 2*x+1 = 2*x*x*(1-2*d) := by linarith [t.2]
  rw [g]
  field_simp at q ⊢
  linarith

theorem numerical_consequence (e : ExactTwo) (h : Freq A d ∨ Freq B d)
    (ext : ∀ κ : ℝ, Rate together κ → |κ - 1/9| < 0.00001852) :
    |d - 1/18| < 0.00001 := by
  have p : Freq A d ∧ Freq B d := by
    rcases h with a|b
    · exact ⟨a,reversal_freq e A a⟩
    · exact ⟨reversal_freq e B b,b⟩
  have q : Rate together (d+d) := by
    unfold Freq Rate at p
    apply (p.1.add p.2).congr
    exact fun n => by simp [together,add_div]
  have z := ext _ q
  rw [abs_lt] at z ⊢
  constructor <;> linarith

#print axioms increasing
#print axioms recurrence12d
#print axioms numerical_consequence
end
end Kol.TailTwo
