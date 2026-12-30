import Mathlib

/-! equal-types-phases, Section 2: the finite inequality behind Lemma M. A finite set A carries maps
f (the type and the place in the cell) and e (the phase). Refining f does not lower the mean share
of the points with the same f that also have the same e. -/
namespace Kol.Eb
open Finset
variable {α β γ δ : Type*} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- Among the points of A with the same f as z, the share of those with e = a. -/
noncomputable def rat (A : Finset α) (f : α → β) (e : α → δ) (z : α) (a : δ) : ℝ :=
  ((A.filter fun w => f w = f z ∧ e w = a).card : ℝ)/(A.filter fun w => f w = f z).card

variable {A : Finset α} {f : α → β} {f' : α → γ} {e : α → δ}

lemma rat_nonneg (z : α) (a : δ) : 0 ≤ rat A f e z a := by unfold rat; positivity
lemma rat_le (z : α) (a : δ) : rat A f e z a ≤ 1 := by
  unfold rat
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun w hw => by
    obtain ⟨a,b,-⟩ := mem_filter.1 hw
    exact mem_filter.2 ⟨a,b⟩

lemma rat_congr {z w : α} (h : f z = f w) (a : δ) : rat A f e z a = rat A f e w a := by
  unfold rat; rw [h]

/-- The share is a projection: it can be replaced by the value at e(z). -/
lemma project [Fintype δ] (G : α → δ → ℝ) (hG : ∀ z ∈ A, ∀ w ∈ A, f' w = f' z → ∀ a, G w a = G z a) :
    ∑ z ∈ A, ∑ a, rat A f' e z a*G z a = ∑ z ∈ A, G z (e z) := by
  have s : ∀ z ∈ A, ∑ a, rat A f' e z a*G z a =
      ∑ w ∈ A, if f' w = f' z then G w (e w)/(A.filter fun u => f' u = f' w).card else 0 := fun z hz => by
    have t : ∀ a, rat A f' e z a*G z a =
        ∑ w ∈ A, if f' w = f' z ∧ e w = a then G w (e w)/(A.filter fun u => f' u = f' w).card else 0 :=
      fun a => by
        rw [← sum_filter,rat,div_mul_eq_mul_div,mul_div_assoc,← nsmul_eq_mul,← sum_const]
        refine sum_congr rfl fun w hw => ?_
        obtain ⟨h1,h2,h3⟩ := mem_filter.1 hw
        rw [h3,h2,hG z hz w h1 h2]
    rw [sum_congr rfl fun a _ => t a,sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases h : f' w = f' z
    · simp [h]
    · simp [h]
  rw [sum_congr rfl s,sum_comm]
  refine sum_congr rfl fun w hw => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [filter_congr (q := fun u => f' u = f' w) fun u _ => eq_comm]
  have p : ((A.filter fun u => f' u = f' w).card : ℝ) ≠ 0 := by
    have : w ∈ A.filter fun u => f' u = f' w := mem_filter.2 ⟨hw,rfl⟩
    exact_mod_cast (card_pos.2 ⟨w,this⟩).ne'
  field_simp

/-- Refining f does not lower the sum of the shares. -/
theorem refine_le [Fintype δ] (h : ∀ z ∈ A, ∀ w ∈ A, f' w = f' z → f w = f z) :
    ∑ z ∈ A, rat A f e z (e z) ≤ ∑ z ∈ A, rat A f' e z (e z) := by
  have a := project (f' := f') (e := e) (A := A) (rat A f' e) fun z _ w _ q a => rat_congr q a
  have b := project (f' := f') (e := e) (A := A) (rat A f e) fun z hz w hw q a => rat_congr (h z hz w hw q) a
  have c := project (f' := f) (e := e) (A := A) (rat A f e) fun z _ w _ q a => rat_congr q a
  have p : 0 ≤ ∑ z ∈ A, ∑ a, (rat A f' e z a-rat A f e z a)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have q : ∑ z ∈ A, ∑ a, (rat A f' e z a-rat A f e z a)^2 =
      ∑ z ∈ A, ∑ a, rat A f' e z a*rat A f' e z a-2*(∑ z ∈ A, ∑ a, rat A f' e z a*rat A f e z a)+
        ∑ z ∈ A, ∑ a, rat A f e z a*rat A f e z a := by
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [a,b,c] at q
  linarith

#print axioms refine_le
end Kol.Eb
