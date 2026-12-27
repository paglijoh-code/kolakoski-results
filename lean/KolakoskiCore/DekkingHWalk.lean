/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Signed walks given by an involution of half-edges

The block walk of `TargetsWalk.lean` picks a uniform cut of a block and a uniform direction, moves to
the next or previous same-type cut, and holds if there is none. A pair (cut, direction) is a
*half-edge*. Moving along it and reversing the direction is an involution `μ` of the half-edges
(holds are its fixed points), and the sign is `μ`-invariant. All that the proofs use of the walk
follows from this:

* `HWalk.rev`: `M_a T_ab = M_b T_ba`; also for the unsigned majorant `HWalk.uns`;
* `HWalk.abs_T_le`: `|T| ≤ U`; `HWalk.uns_rowsum`: `U` has row sums 1;
* `HWalk.displacement`: `Σ_a M_a Σ_b U_ab |x_b − x_a| = Σ_e |x(μ e) − x(e)|`;
* `HWalk.dirichlet`: `2 Σ_a M_a ⟨W_a, W_a − (TW)_a⟩ = Σ_e ‖W(e) − s_e W(μ e)‖²`.
-/

namespace Kol.Dek

open Finset

/-- A signed walk on the blocks `0, …, n-1`, given by half-edges `S`, the involution `μ`, the
`μ`-invariant signs `s = ±1` and the block map `β`. -/
structure HWalk (ε : Type*) (n : ℕ) where
  S : Finset ε
  μ : ε → ε
  s : ε → ℝ
  β : ε → ℕ
  μ_mem : ∀ e ∈ S, μ e ∈ S
  μ_μ : ∀ e ∈ S, μ (μ e) = e
  s_μ : ∀ e ∈ S, s (μ e) = s e
  s_sq : ∀ e ∈ S, s e * s e = 1
  β_lt : ∀ e ∈ S, β e < n

namespace HWalk

variable {ε : Type*} {n : ℕ} (w : HWalk ε n)

/-- The number of half-edges at block `a`. -/
def mass (a : Fin n) : ℝ := ((w.S.filter fun e => w.β e = a).card : ℝ)

/-- The signed flux from `a` to `b`. -/
def fl (a b : Fin n) : ℝ := ∑ e ∈ w.S, if w.β e = a ∧ w.β (w.μ e) = b then w.s e else 0

/-- The signed transition matrix. -/
noncomputable def T : Matrix (Fin n) (Fin n) ℝ := fun a b => w.fl a b / w.mass a

/-- The same walk with all signs `+1`. -/
def uns : HWalk ε n where
  S := w.S
  μ := w.μ
  s := fun _ => 1
  β := w.β
  μ_mem := w.μ_mem
  μ_μ := w.μ_μ
  s_μ := fun _ _ => rfl
  s_sq := fun _ _ => one_mul 1
  β_lt := w.β_lt

@[simp] lemma uns_mass (a : Fin n) : w.uns.mass a = w.mass a := rfl

/-- Reindexing a sum over half-edges by the involution. -/
lemma sum_μ {V : Type*} [AddCommMonoid V] (f : ε → V) :
    ∑ e ∈ w.S, f (w.μ e) = ∑ e ∈ w.S, f e :=
  sum_nbij' w.μ w.μ w.μ_mem w.μ_mem w.μ_μ w.μ_μ fun _ _ => rfl

lemma abs_s {e : ε} (he : e ∈ w.S) : |w.s e| = 1 := by
  have h := w.s_sq e he
  have h2 : |w.s e| * |w.s e| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (w.s e)]

lemma mass_nonneg (a : Fin n) : 0 ≤ w.mass a := Nat.cast_nonneg _

lemma fl_symm (a b : Fin n) : w.fl a b = w.fl b a := by
  unfold fl
  rw [← w.sum_μ]
  refine sum_congr rfl fun e he => ?_
  rw [w.μ_μ e he, w.s_μ e he]
  exact if_congr and_comm rfl rfl

lemma mass_mul_T (a b : Fin n) : w.mass a * w.T a b = w.fl a b := by
  unfold T
  rcases eq_or_ne (w.mass a) 0 with h | h
  · rw [h, zero_mul, fl]
    symm
    refine sum_eq_zero fun e he => ite_eq_right fun hc => ?_
    have h0 : (w.S.filter fun e => w.β e = a).card = 0 := by
      unfold mass at h; exact_mod_cast h
    rw [card_eq_zero] at h0
    exact absurd (mem_filter.2 ⟨he, hc.1⟩) (by rw [h0]; simp)
  · field_simp

/-- **Reversibility.** -/
theorem rev (a b : Fin n) : w.mass a * w.T a b = w.mass b * w.T b a := by
  rw [mass_mul_T, mass_mul_T, fl_symm]

lemma uns_nonneg (a b : Fin n) : 0 ≤ w.uns.T a b := by
  refine div_nonneg (sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem abs_T_le (a b : Fin n) : |w.T a b| ≤ w.uns.T a b := by
  unfold T
  rw [abs_div, uns_mass, abs_of_nonneg (w.mass_nonneg a)]
  refine div_le_div_of_nonneg_right ?_ (w.mass_nonneg a)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  show |if w.β e = a ∧ w.β (w.μ e) = b then w.s e else 0| ≤
    if w.β e = a ∧ w.β (w.μ e) = b then 1 else 0
  split_ifs
  · exact (w.abs_s he).le
  · simp

/-- Sums over target blocks. -/
lemma sum_fl_mul (a : Fin n) (f : Fin n → ℝ) (F : ℕ → ℝ) (hF : ∀ b : Fin n, F b = f b) :
    ∑ b, w.fl a b * f b = ∑ e ∈ w.S, if w.β e = a then w.s e * F (w.β (w.μ e)) else 0 := by
  simp only [fl, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hlt := w.β_lt _ (w.μ_mem e he)
  rw [sum_eq_single (⟨_, hlt⟩ : Fin n)]
  · by_cases h : w.β e = a
    · simp [h, ← hF]
    · simp [h]
  · intro b _ hb
    have : w.β (w.μ e) ≠ b := fun h => hb (Fin.ext h.symm)
    simp [this]
  · simp

lemma mass_eq_sum (a : Fin n) : w.mass a = ∑ e ∈ w.S, if w.β e = a then (1 : ℝ) else 0 := by
  simp [mass]

theorem uns_rowsum (a : Fin n) (ha : 0 < w.mass a) : ∑ b, w.uns.T a b = 1 := by
  have h := w.uns.sum_fl_mul a (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  simp only [mul_one] at h
  unfold T
  rw [← sum_div, h, uns_mass, div_eq_one_iff_eq ha.ne', mass_eq_sum]
  rfl

/-- Summing over source blocks. -/
lemma sum_blocks {V : Type*} [AddCommMonoid V] (f : ε → V) :
    ∑ a : Fin n, ∑ e ∈ w.S, (if w.β e = a then f e else 0) = ∑ e ∈ w.S, f e := by
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_eq_single (⟨_, w.β_lt e he⟩ : Fin n)]
  · simp
  · intro b _ hb
    exact ite_eq_right fun h => hb (Fin.ext h.symm)
  · simp

theorem sum_mass : ∑ a, w.mass a = (w.S.card : ℝ) := by
  simp_rw [mass_eq_sum]
  rw [w.sum_blocks]; simp

theorem displacement (x : ℕ → ℝ) :
    ∑ a, w.mass a * ∑ b, w.uns.T a b * |x b - x a| =
      ∑ e ∈ w.S, |x (w.β (w.μ e)) - x (w.β e)| := by
  rw [← w.sum_blocks]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  simp_rw [← mul_assoc]
  rw [sum_congr rfl fun b _ => by rw [← uns_mass, mass_mul_T],
    w.uns.sum_fl_mul a (fun b => |x b - x a|) (fun b => |x b - x a|) fun _ => rfl]
  refine sum_congr rfl fun e _ => ?_
  show (if w.β e = a then 1 * |x (w.β (w.μ e)) - x a| else 0) = _
  split_ifs with h
  · rw [one_mul, h]
  · rfl

/-- **Dirichlet identity** for a real field `f` on blocks. -/
theorem dirichlet (F : ℕ → ℝ) :
    2 * ∑ a : Fin n, w.mass a * (F a * (F a - ∑ b, w.T a b * F b)) =
      ∑ e ∈ w.S, (F (w.β e) - w.s e * F (w.β (w.μ e))) ^ 2 := by
  have h1 : ∑ a : Fin n, w.mass a * (F a * (F a - ∑ b, w.T a b * F b)) =
      ∑ e ∈ w.S, (F (w.β e) ^ 2 - F (w.β e) * (w.s e * F (w.β (w.μ e)))) := by
    rw [← w.sum_blocks]
    refine sum_congr rfl fun a _ => ?_
    have e1 : w.mass a * (F a * (F a - ∑ b, w.T a b * F b)) =
        w.mass a * F a ^ 2 - F a * ∑ b, w.fl a b * F b := by
      have : ∑ b, w.fl a b * F b = w.mass a * ∑ b, w.T a b * F b := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by rw [← mass_mul_T, mul_assoc]
      rw [this]; ring
    rw [e1, w.sum_fl_mul a (fun b => F b) F fun _ => rfl, mass_eq_sum, sum_mul, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    split_ifs with h
    · rw [h]; ring
    · ring
  have h2 : ∑ e ∈ w.S, F (w.β (w.μ e)) ^ 2 = ∑ e ∈ w.S, F (w.β e) ^ 2 :=
    w.sum_μ fun e => F (w.β e) ^ 2
  rw [h1, sum_sub_distrib]
  have h3 : ∑ e ∈ w.S, (F (w.β e) - w.s e * F (w.β (w.μ e))) ^ 2 =
      ∑ e ∈ w.S, (F (w.β e) ^ 2 + F (w.β (w.μ e)) ^ 2 -
        2 * (F (w.β e) * (w.s e * F (w.β (w.μ e))))) := by
    refine sum_congr rfl fun e he => ?_
    linear_combination F (w.β (w.μ e)) ^ 2 * w.s_sq e he
  rw [h3, sum_sub_distrib, sum_add_distrib, h2, ← mul_sum]; ring

end HWalk

end Kol.Dek
