/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KcWalk

/-!
# A positive cancellation needs two walks with opposite signs

`results/measures/keane-criteria`, Appendix B.4, first sentence: if `η_n(A) > 0`, two walks of
length `n` from `A` have the same end and opposite signs.
-/

namespace Kol
namespace Kc
namespace Web

open Finset

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (G : Web κ ι)

/-- One step of the walk, with its sign (`true` is `−1`). -/
def Step (A B : ι) (b : Bool) : Prop :=
  (∃ e ∈ G.E, G.par e.1 = A ∧ G.par e.2 = B ∧ b = G.s e) ∨
  (∃ e ∈ G.E, G.par e.2 = A ∧ G.par e.1 = B ∧ b = G.s e) ∨ (A = B ∧ b = false)

/-- `B` is reached from `A` by a walk of `n` steps with sign product `b`. -/
def Rch : ℕ → ι → ι → Bool → Prop
  | 0, A, B, b => A = B ∧ b = false
  | n + 1, A, B, b => ∃ C c, G.Step A C c ∧ Rch n C B (c ^^ b)

/-- If the end of a walk determines its sign, no mass is cancelled. -/
lemma pow_sum (hM : ∀ A, 0 < G.M A) (n : ℕ) : ∀ (A : ι) (f : ι → ℝ) (a : Bool),
    (∀ B b, G.Rch n A B b → f B = si (a ^^ b)) → ∑ B, (G.T ^ n) A B * f B = si a := by
  induction n with
  | zero =>
    intro A f a h
    have := h A false ⟨rfl, rfl⟩
    simp only [pow_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [this, Bool.xor_false]
  | succ n ih =>
    intro A f a h
    set g : ι → ℝ := fun C => ∑ B, (G.T ^ n) C B * f B with hg
    have hs : ∀ C c, G.Step A C c → g C = si a * si c := by
      intro C c hC
      rw [← si_xor]
      refine ih C f (a ^^ c) fun B b hB => ?_
      rw [h B (c ^^ b) ⟨C, c, hC, by
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]; exact hB⟩, Bool.xor_assoc]
    have e1 : ∑ B, (G.T ^ (n + 1)) A B * f B = ∑ C, G.T A C * g C := by
      simp only [pow_succ', Matrix.mul_apply, Finset.sum_mul, hg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun B _ => mul_assoc _ _ _
    have e2 : ∑ C, G.T A C * g C = ∑ i with G.par i = A, G.w i / G.M A *
        (1 / 2 * ∑ C, G.nxt i C * g C + 1 / 2 * ∑ C, G.prv i C * g C) := by
      simp only [T, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun C _ => by ring
    have hsq : ∀ b, si b * si b = 1 := fun b => by rw [← sq, si_sq]
    have e3 : ∀ i ∈ Finset.univ.filter fun i => G.par i = A, G.w i / G.M A *
        (1 / 2 * ∑ C, G.nxt i C * g C + 1 / 2 * ∑ C, G.prv i C * g C) =
        G.w i / G.M A * si a := by
      intro i hi
      have hi := (Finset.mem_filter.1 hi).2
      have hA : g (G.par i) = si a := by
        rw [hi, hs A false (Or.inr (Or.inr ⟨rfl, rfl⟩))]; simp [si]
      have a1 : ∑ e ∈ G.E with e.1 = i, si (G.s e) * g (G.par e.2) =
          si a * ∑ e ∈ G.E with e.1 = i, (1 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨m1, m2⟩ := Finset.mem_filter.1 he
        rw [hs _ (G.s e) (Or.inl ⟨e, m1, by rw [m2, hi], rfl, rfl⟩)]
        linear_combination si a * hsq (G.s e)
      have a2 : ∑ e ∈ G.E with e.2 = i, si (G.s e) * g (G.par e.1) =
          si a * ∑ e ∈ G.E with e.2 = i, (1 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨m1, m2⟩ := Finset.mem_filter.1 he
        rw [hs _ (G.s e) (Or.inr (Or.inl ⟨e, m1, by rw [m2, hi], rfl, rfl⟩))]
        linear_combination si a * hsq (G.s e)
      rw [sum_nxt, sum_prv, a1, a2, hA]
      linear_combination G.w i / G.M A * si a * (1 / 2 * G.one1 i + 1 / 2 * G.one2 i)
    rw [e1, e2, Finset.sum_congr rfl e3, ← Finset.sum_mul, ← Finset.sum_div]
    change G.M A / G.M A * si a = si a
    rw [div_self (hM A).ne', one_mul]

/-- **If `η_n(A) > 0`, two walks of length `n` from `A` have the same end and opposite signs.** -/
theorem conflict (hM : ∀ A, 0 < G.M A) {n : ℕ} {A : ι} (h : 0 < G.eta n A) :
    ∃ B, G.Rch n A B false ∧ G.Rch n A B true := by
  classical
  by_contra hc
  push Not at hc
  set f : ι → ℝ := fun B => if G.Rch n A B true then -1 else 1 with hf
  have h1 := G.pow_sum hM n A f false (by
    intro B b hB
    cases b with
    | false => simp only [hf]; rw [ite_eq_right (hc B hB)]; simp [si]
    | true => simp only [hf]; rw [ite_eq_left hB]; simp [si])
  have h2 : (1 : ℝ) ≤ ∑ B, |(G.T ^ n) A B| := by
    calc (1 : ℝ) = ∑ B, (G.T ^ n) A B * f B := by rw [h1]; simp [si]
      _ ≤ ∑ B, |(G.T ^ n) A B| := by
        refine Finset.sum_le_sum fun B _ => ?_
        simp only [hf]
        split_ifs
        · rw [mul_neg_one]; exact neg_le_abs _
        · rw [mul_one]; exact le_abs_self _
  rw [eta] at h
  linarith

end Web
end Kc
end Kol
