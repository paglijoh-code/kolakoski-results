/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingReturn

/-!
# The localization inequality (17)

* `cs_sum`: Cauchy–Schwarz for a sum of values of one nonnegative symmetric form.
* `moment_pow`: if `T` is self-adjoint, the even moments of a finite family satisfy
  `(μ₁/μ₀)^{2n} μ₀ ≤ μ_{2n}`. The proof is by log-convexity.
* `HWalk.local_trace`: a unit field `F` on blocks, cut along a grouping `gr` of the blocks, bounds
  the trace from below: `(1 − x)^{2n} μ ≤ G tr T^{2n}`, where `μ` is the mass of `F`, `G` bounds the
  mass of a group, and `2xμ` bounds the energy of `F` plus twice the number of crossing half-edges.
-/

namespace Kol.Dek

open Finset

section Moments

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

lemma cs_sum (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x) (h0 : ∀ x, 0 ≤ B x x)
    (S : Finset ι) (x y : ι → E) :
    (∑ i ∈ S, B (x i) (y i)) ^ 2 ≤ (∑ i ∈ S, B (x i) (x i)) * ∑ i ∈ S, B (y i) (y i) := by
  have h : ∀ t : ℝ, 0 ≤ (∑ i ∈ S, B (y i) (y i)) * (t * t) +
      (2 * ∑ i ∈ S, B (x i) (y i)) * t + ∑ i ∈ S, B (x i) (x i) := by
    intro t
    have h1 : 0 ≤ ∑ i ∈ S, B (x i + t • y i) (x i + t • y i) := sum_nonneg fun i _ => h0 _
    refine h1.trans (le_of_eq ?_)
    rw [sum_mul, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hs (y i) (x i)]; ring
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

theorem moment_pow (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (hs : ∀ x y, B x y = B y x)
    (hT : ∀ x y, B (T x) y = B x (T y)) (h0 : ∀ x, 0 ≤ B x x) (S : Finset ι) (x : ι → E)
    {r : ℝ} (hr : 0 ≤ r) (h1 : r * ∑ i ∈ S, B (x i) (x i) ≤ ∑ i ∈ S, B (T (x i)) (x i)) (n : ℕ) :
    r ^ (2 * n) * ∑ i ∈ S, B (x i) (x i) ≤ ∑ i ∈ S, B ((T ^ n) (x i)) ((T ^ n) (x i)) := by
  set a : ℕ → ℝ := fun n => ∑ i ∈ S, B ((T ^ n) (x i)) ((T ^ n) (x i)) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => sum_nonneg fun i _ => h0 _
  have e0 : a 0 = ∑ i ∈ S, B (x i) (x i) := by simp [ha]
  rw [← e0] at h1 ⊢
  have hlog : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := by
    intro n
    have h := cs_sum B hs h0 S (fun i => (T ^ n) (x i)) fun i => (T ^ (n + 2)) (x i)
    have e : ∑ i ∈ S, B ((T ^ n) (x i)) ((T ^ (n + 2)) (x i)) = a (n + 1) := by
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ' T (n + 1), mul_apply_eq_comp, ← hT, pow_succ' T n, mul_apply_eq_comp]
    rwa [e] at h
  have h2 : r ^ 2 * a 0 ≤ a 1 := by
    have h := cs_sum B hs h0 S (fun i => T (x i)) x
    have e : ∑ i ∈ S, B (T (x i)) (T (x i)) = a 1 := by simp [ha]
    rw [e, ← e0] at h
    have h3 : (r * a 0) ^ 2 ≤ a 1 * a 0 :=
      (pow_le_pow_left₀ (mul_nonneg hr (ha0 0)) h1 2).trans h
    rcases (ha0 0).eq_or_lt with h4 | h4
    · rw [← h4, mul_zero]; exact ha0 1
    · refine le_of_mul_le_mul_right ?_ h4
      calc r ^ 2 * a 0 * a 0 = (r * a 0) ^ 2 := by ring
        _ ≤ _ := h3
  have hstep : ∀ n, r ^ 2 * a n ≤ a (n + 1) := by
    intro n
    induction n with
    | zero => exact h2
    | succ n ih =>
      rcases (ha0 n).eq_or_lt with h4 | h4
      · have h5 := hlog n
        rw [← h4, zero_mul] at h5
        have h6 : a (n + 1) = 0 := by nlinarith [sq_nonneg (a (n + 1))]
        rw [h6, mul_zero]; exact ha0 _
      · refine le_of_mul_le_mul_left ?_ h4
        calc a n * (r ^ 2 * a (n + 1)) = r ^ 2 * a n * a (n + 1) := by ring
          _ ≤ a (n + 1) * a (n + 1) := mul_le_mul_of_nonneg_right ih (ha0 _)
          _ = a (n + 1) ^ 2 := by ring
          _ ≤ _ := hlog n
  change r ^ (2 * n) * a 0 ≤ a n
  induction n with
  | zero => simp
  | succ n ih =>
    calc r ^ (2 * (n + 1)) * a 0 = r ^ 2 * (r ^ (2 * n) * a 0) := by ring
      _ ≤ r ^ 2 * a n := mul_le_mul_of_nonneg_left ih (sq_nonneg r)
      _ ≤ _ := hstep n

end Moments

namespace HWalk

variable {ε κ : Type*} {n : ℕ} (w : HWalk ε n)

lemma form_nonneg (x : Fin n → ℝ) : 0 ≤ w.form x x := by
  rw [form_apply]
  exact sum_nonneg fun a _ => mul_nonneg (w.mass_nonneg a) (mul_self_nonneg _)

/-- One coordinate cut into groups, at one half-edge. -/
lemma cut_edge (Ts : Finset ℕ) {p q : ℕ} (hp : p ∈ Ts) (hq : q ∈ Ts) (x y s : ℝ) (hs : s * s = 1) :
    ∑ t ∈ Ts, ((if p = t then x else 0) - s * (if q = t then y else 0)) ^ 2 ≤
      (x - s * y) ^ 2 + if p ≠ q then x ^ 2 + y ^ 2 else 0 := by
  by_cases h : p = q
  · subst h
    have e : ∀ t, ((if p = t then x else 0) - s * (if p = t then y else 0)) ^ 2 =
        if p = t then (x - s * y) ^ 2 else 0 := fun t => by split_ifs <;> simp
    simp only [e, sum_ite_eq, hp, ite_true, ne_eq, not_true_eq_false, ite_false, add_zero, le_refl]
  · have e : ∀ t, ((if p = t then x else 0) - s * (if q = t then y else 0)) ^ 2 =
        (if p = t then x ^ 2 else 0) + if q = t then y ^ 2 else 0 := fun t => by
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) h
      · ring
      · linear_combination y ^ 2 * hs
      · ring
    simp only [e, sum_add_distrib, sum_ite_eq, hp, hq, ite_true, ne_eq, h, not_false_eq_true]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- **(17), abstract form.** -/
theorem local_trace (hM : ∀ a, 0 < w.mass a) (A : Finset κ) (F : κ → ℕ → ℝ) (gr : ℕ → ℕ)
    (hF : ∀ a < n, ∑ O ∈ A, F O a ^ 2 ≤ 1) (G : ℝ)
    (hG : ∀ t, ∑ b ∈ univ.filter (fun b : Fin n => gr b = t), w.mass b ≤ G) {x : ℝ} (hx : x ≤ 1)
    (hE : ∑ e ∈ w.S, ∑ O ∈ A, (F O (w.β e) - w.s e * F O (w.β (w.μ e))) ^ 2 +
      2 * ((w.S.filter fun e => gr (w.β e) ≠ gr (w.β (w.μ e))).card : ℝ) ≤
        2 * x * ∑ a : Fin n, w.mass a * ∑ O ∈ A, F O a ^ 2) (N : ℕ) :
    (1 - x) ^ (2 * N) * ∑ a : Fin n, w.mass a * ∑ O ∈ A, F O a ^ 2 ≤
      G * Matrix.trace (w.T ^ (2 * N)) := by
  set Ts := (range n).image gr with hTs
  have hmem : ∀ a < n, gr a ∈ Ts := fun a ha => mem_image_of_mem _ (mem_range.2 ha)
  set f : κ × ℕ → ℕ → ℝ := fun p a => if gr a = p.2 then F p.1 a else 0 with hf
  set X : κ × ℕ → Fin n → ℝ := fun p a => f p a with hX
  set μ := ∑ a : Fin n, w.mass a * ∑ O ∈ A, F O a ^ 2 with hμ
  -- the mass
  have m0 : ∑ p ∈ A ×ˢ Ts, w.form (X p) (X p) = μ := by
    simp only [form_apply]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, sum_product]
    congr 1
    refine sum_congr rfl fun O _ => ?_
    have e : ∀ t, X (O, t) a * X (O, t) a = if gr a = t then F O a ^ 2 else 0 := fun t => by
      simp only [hX, hf]; split_ifs <;> ring
    simp only [e, sum_ite_eq, hmem a a.2, ite_true]
  -- the energy
  have m1 : 2 * (∑ p ∈ A ×ˢ Ts, w.form (X p) (X p) -
      ∑ p ∈ A ×ˢ Ts, w.form (Matrix.mulVecLin w.T (X p)) (X p)) ≤ 2 * x * μ := by
    refine le_trans ?_ hE
    rw [← sum_sub_distrib, mul_sum, sum_congr rfl fun p _ => w.form_dirichlet (f p), sum_comm,
      card_filter]
    push_cast
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    rw [sum_product]
    have b1 := w.β_lt e he
    have b2 := w.β_lt _ (w.μ_mem e he)
    refine (sum_le_sum fun O _ => cut_edge Ts (hmem _ b1) (hmem _ b2) (F O (w.β e))
      (F O (w.β (w.μ e))) (w.s e) (w.s_sq e he)).trans ?_
    rw [sum_add_distrib]
    refine add_le_add_right ?_ _
    split_ifs with h
    · rw [sum_add_distrib]; have := hF _ b1; have := hF _ b2; linarith
    · simp
  rw [m0] at m1
  have hr : (1 - x) * ∑ p ∈ A ×ˢ Ts, w.form (X p) (X p) ≤
      ∑ p ∈ A ×ˢ Ts, w.form (Matrix.mulVecLin w.T (X p)) (X p) := by rw [m0]; linarith
  have h2 := moment_pow w.form (Matrix.mulVecLin w.T) w.form_symm w.form_T w.form_nonneg
    (A ×ˢ Ts) X (by linarith) hr N
  rw [m0] at h2
  refine h2.trans ?_
  have epow : Matrix.mulVecLin w.T ^ N = Matrix.mulVecLin (w.T ^ N) := by
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply', Matrix.toLin'_pow]
  rw [epow]
  simp only [form_apply]
  rw [sum_comm, Matrix.trace, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [Matrix.diag_apply, ← mul_sum]
  have hsq := sq_sum_eq w.mass hM w.T w.rev N a
  have key : ∑ p ∈ A ×ˢ Ts, Matrix.mulVecLin (w.T ^ N) (X p) a * Matrix.mulVecLin (w.T ^ N) (X p) a ≤
      G * ∑ b, ((w.T ^ N) a b) ^ 2 / w.mass b := by
    rw [sum_product_right, ← sum_fiberwise_of_maps_to (s := univ) (t := Ts)
      (g := fun b : Fin n => gr b) (fun b _ => hmem b b.2), mul_sum]
    refine sum_le_sum fun t _ => ?_
    set Q := ∑ b ∈ univ.filter (fun b : Fin n => gr b = t), ((w.T ^ N) a b) ^ 2 / w.mass b
    have hQ : 0 ≤ Q := sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hM b).le
    have hO : ∀ O ∈ A, Matrix.mulVecLin (w.T ^ N) (X (O, t)) a *
        Matrix.mulVecLin (w.T ^ N) (X (O, t)) a ≤
          Q * ∑ b ∈ univ.filter (fun b : Fin n => gr b = t), w.mass b * F O b ^ 2 := by
      intro O _
      have e : Matrix.mulVecLin (w.T ^ N) (X (O, t)) a =
          ∑ b ∈ univ.filter (fun b : Fin n => gr b = t), (w.T ^ N) a b * F O b := by
        rw [mulVec_apply, sum_filter]
        exact sum_congr rfl fun b _ => by simp only [hX, hf]; split_ifs <;> simp
      rw [e, ← pow_two]
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun b _ => div_nonneg (sq_nonneg _) (hM b).le)
        (fun b _ => mul_nonneg (hM b).le (sq_nonneg _)) fun b _ => ?_
      have := (hM b).ne'
      exact le_of_eq (by field_simp)
    refine (sum_le_sum hO).trans ?_
    rw [← mul_sum, sum_comm, mul_comm G]
    refine mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun b _ => ?_) (hG t)) hQ
    rw [← mul_sum]
    exact mul_le_of_le_one_right (hM b).le (hF b b.2)
  refine (mul_le_mul_of_nonneg_left key (hM a).le).trans (le_of_eq ?_)
  rw [hsq]
  have := (hM a).ne'
  field_simp

end HWalk

end Kol.Dek
