/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.DekkingTraceK

/-!
# The return estimate (6)

* `pow_form`: for a self-adjoint contraction `T`, `⟨c,c⟩ − ⟨T^n c,c⟩ ≤ n(⟨c,c⟩ − ⟨Tc,c⟩)`.
  Proved without the spectral theorem: the form `q = ⟨(1−T)·,·⟩` is nonnegative and `T` contracts it.
* `HWalk.return_ineq`: `Σ_a M_a (1 − Σ_b |T^N_ab|) c_a² ≤ N/2 · Σ_e (c(β e) − s_e c(β μe))²`.
* `rc g m k i`: the conditional overlap `r_{g,m}(i)` as a function of the cut; `Rgm_eq_rc`.
* `return_est`: if `F` is carried with the sign along the returns of `I_g`, then
  `Σ_i r(i) F(i)² ≤ 6 (m+1) Σ_i (F(i) − c(block i))²` for any block constants `c`. (A sharper form has 3
  with `c` the block mean; only finiteness of the constant is used.)
-/

namespace Kol.Dek

open Finset Kol.Tgt

section Form

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem pow_form (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (hs : ∀ x y, B x y = B y x)
    (hT : ∀ x y, B (T x) y = B x (T y)) (h1 : ∀ x, B (T x) x ≤ B x x)
    (h2 : ∀ x, -B (T x) x ≤ B x x) (c : E) (n : ℕ) :
    B c c - B ((T ^ n) c) c ≤ n * (B c c - B (T c) c) := by
  have hq : ∀ x, B (T x) (T x) - B (T (T x)) (T x) ≤ B x x - B (T x) x := by
    intro x
    have a1 := h2 (x - T x)
    simp only [map_sub, LinearMap.sub_apply] at a1
    have e1 := hT (T x) x
    have e2 := hT x (T x)
    have e3 := hs x (T x)
    have e4 := hT (T (T x)) x
    have e5 := hs (T x) (T (T x))
    have e6 := hT x x
    have e7 := hs x (T (T x))
    linarith
  have hk : ∀ k, B ((T ^ k) c) ((T ^ k) c) - B (T ((T ^ k) c)) ((T ^ k) c) ≤ B c c - B (T c) c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact (hq _).trans ih
  have hc : ∀ k, B ((T ^ k) c) c - B ((T ^ (k + 1)) c) c ≤ B c c - B (T c) c := by
    intro k
    rw [pow_succ', mul_apply_eq_comp]
    set y := (T ^ k) c with hy
    have a1 := h1 (y - c)
    simp only [map_sub, LinearMap.sub_apply] at a1
    have a2 := hk k
    rw [← hy] at a2
    have e1 := hs y c
    have e2 := hT y c
    have e3 := hs y (T c)
    linarith
  induction n with
  | zero => simp
  | succ n ih => have := hc n; push_cast; linarith

end Form

namespace HWalk

variable {ε : Type*} {n : ℕ} (w : HWalk ε n)

/-- The walk with all signs reversed. -/
def neg : HWalk ε n where
  S := w.S
  μ := w.μ
  s := fun e => -w.s e
  β := w.β
  μ_mem := w.μ_mem
  μ_μ := w.μ_μ
  s_μ := fun e he => by rw [w.s_μ e he]
  s_sq := fun e he => by rw [neg_mul_neg]; exact w.s_sq e he
  β_lt := w.β_lt

lemma neg_T (a b : Fin n) : w.neg.T a b = -w.T a b := by
  unfold T fl
  rw [← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  show (if w.β e = a ∧ w.β (w.μ e) = b then -w.s e else 0) = _
  split_ifs <;> simp

/-- The mass-weighted form. -/
noncomputable def form : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => ∑ a, w.mass a * (x a * y a))
    (by
      intro x x' y
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.add_apply]
      ring)
    (by
      intro r x y
      rw [smul_eq_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (by
      intro x y y'
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.add_apply]
      ring)
    (by
      intro r x y
      rw [smul_eq_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

lemma form_apply (x y : Fin n → ℝ) : w.form x y = ∑ a, w.mass a * (x a * y a) := rfl

lemma mulVec_apply (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : Fin n) :
    Matrix.mulVecLin A x a = ∑ b, A a b * x b := rfl

lemma form_symm (x y : Fin n → ℝ) : w.form x y = w.form y x := by
  simp only [form_apply]; exact sum_congr rfl fun a _ => by ring

lemma form_T (x y : Fin n → ℝ) :
    w.form (Matrix.mulVecLin w.T x) y = w.form x (Matrix.mulVecLin w.T y) := by
  simp only [form_apply, mulVec_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  linear_combination (x b * y a) * w.rev a b

lemma form_dirichlet (F : ℕ → ℝ) :
    2 * (w.form (fun a => F a) (fun a => F a) -
      w.form (Matrix.mulVecLin w.T fun a => F a) (fun a => F a)) =
        ∑ e ∈ w.S, (F (w.β e) - w.s e * F (w.β (w.μ e))) ^ 2 := by
  rw [← w.dirichlet F, form_apply, form_apply, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun a _ => by rw [mulVec_apply]; ring

/-- Extend a block function to `ℕ`. -/
def ext (x : Fin n → ℝ) (a : ℕ) : ℝ := if h : a < n then x ⟨a, h⟩ else 0

lemma ext_coe (x : Fin n → ℝ) : (fun a : Fin n => ext x a) = x := by funext a; simp [ext]

lemma form_le (x : Fin n → ℝ) : w.form (Matrix.mulVecLin w.T x) x ≤ w.form x x := by
  have h := w.form_dirichlet (ext x)
  rw [ext_coe] at h
  have : 0 ≤ ∑ e ∈ w.S, (ext x (w.β e) - w.s e * ext x (w.β (w.μ e))) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

lemma neg_form_le (x : Fin n → ℝ) : -w.form (Matrix.mulVecLin w.T x) x ≤ w.form x x := by
  have h := w.neg.form_le x
  have h1 : w.neg.form x x = w.form x x := rfl
  have h2 : w.neg.form (Matrix.mulVecLin w.neg.T x) x = -w.form (Matrix.mulVecLin w.T x) x := by
    show ∑ a, w.mass a * _ = _
    rw [form_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [mulVec_apply, neg_T, neg_mul, sum_neg_distrib]; ring
  rwa [h1, h2] at h

/-- **The spectral step of (6).** -/
theorem return_ineq (F : ℕ → ℝ) (N : ℕ) :
    2 * ∑ a : Fin n, w.mass a * ((1 - ∑ b, |(w.T ^ N) a b|) * F a ^ 2) ≤
      N * ∑ e ∈ w.S, (F (w.β e) - w.s e * F (w.β (w.μ e))) ^ 2 := by
  set c : Fin n → ℝ := fun a => F a
  have h1 := pow_form w.form (Matrix.mulVecLin w.T) w.form_symm w.form_T w.form_le w.neg_form_le c N
  have h2 : (Matrix.mulVecLin w.T ^ N) c = Matrix.mulVecLin (w.T ^ N) c := by
    rw [← Matrix.toLin'_apply', ← Matrix.toLin'_apply', Matrix.toLin'_pow]
  rw [h2] at h1
  have h3 : w.form (Matrix.mulVecLin (w.T ^ N) c) c ≤
      ∑ a : Fin n, w.mass a * ((∑ b, |(w.T ^ N) a b|) * F a ^ 2) := by
    have hrev : ∀ a b, w.mass a * |(w.T ^ N) a b| = w.mass b * |(w.T ^ N) b a| := by
      intro a b
      have := congrArg abs (pow_rev w.mass w.T w.rev N a b)
      rwa [abs_mul, abs_mul, abs_of_nonneg (w.mass_nonneg a), abs_of_nonneg (w.mass_nonneg b)]
        at this
    have e1 : ∑ a : Fin n, w.mass a * ((∑ b, |(w.T ^ N) a b|) * F a ^ 2) =
        ∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * ((F a ^ 2 + F b ^ 2) / 2) := by
      have s1 : ∑ a : Fin n, w.mass a * ((∑ b, |(w.T ^ N) a b|) * F a ^ 2) =
          ∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * F a ^ 2 :=
        sum_congr rfl fun a _ => by
          rw [sum_mul, mul_sum]; exact sum_congr rfl fun b _ => by ring
      have s2 : ∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * F a ^ 2 =
          ∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * F b ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hrev]
      have s3 : ∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * ((F a ^ 2 + F b ^ 2) / 2) =
          (∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * F a ^ 2 +
            ∑ a : Fin n, ∑ b : Fin n, w.mass a * |(w.T ^ N) a b| * F b ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
        refine sum_congr rfl fun a _ => ?_
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun b _ => by ring
      rw [s1, s3, ← s2]; ring
    rw [e1, form_apply]
    refine sum_le_sum fun a _ => ?_
    rw [mulVec_apply, sum_mul, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [mul_assoc (w.mass a) |(w.T ^ N) a b|]
    refine mul_le_mul_of_nonneg_left ?_ (w.mass_nonneg a)
    show (w.T ^ N) a b * F b * F a ≤ _
    have hF : |F b * F a| ≤ (F a ^ 2 + F b ^ 2) / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (F a + F b), sq_nonneg (F a - F b)]
    calc (w.T ^ N) a b * F b * F a ≤ |(w.T ^ N) a b * (F b * F a)| := by
          rw [mul_assoc]; exact le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)
  have h4 := w.form_dirichlet F
  have e2 : ∑ a : Fin n, w.mass a * ((1 - ∑ b, |(w.T ^ N) a b|) * F a ^ 2) =
      w.form c c - ∑ a : Fin n, w.mass a * ((∑ b, |(w.T ^ N) a b|) * F a ^ 2) := by
    rw [form_apply, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by simp only [c]; ring
  rw [e2, ← h4]
  linarith

end HWalk

/-! ### On K -/

/-- `r_{g,m}(i)`, constant on blocks. -/
noncomputable def rc (g m k : ℕ) (i : ℕ) : ℝ :=
  if h : k ≤ g then HWalk.ext (rb g m k h) (blockOf g k i) else 0

lemma rc_nonneg (g m k i : ℕ) : 0 ≤ rc g m k i := by
  unfold rc HWalk.ext; split_ifs
  · exact rb_nonneg _ _
  · exact le_rfl
  · exact le_rfl

lemma rc_le_one (g m k i : ℕ) : rc g m k i ≤ 1 := by
  unfold rc HWalk.ext; split_ifs
  · exact rb_le_one _ _
  · exact zero_le_one
  · exact zero_le_one

/-- Sum over blocks as a sum over cuts. -/
lemma sum_mass_mul {g m k : ℕ} (hk : k ≤ g) (G : ℕ → ℝ) :
    ∑ a : Fin (N (g - k)), (kw g m k hk).mass a * G a = 2 * ∑ i ∈ row g, G (blockOf g k i) := by
  have h : ∀ a : Fin (N (g - k)), (kw g m k hk).mass a * G a =
      ∑ e ∈ (kw g m k hk).S, if (kw g m k hk).β e = a then G ((kw g m k hk).β e) else 0 := by
    intro a
    rw [HWalk.mass_eq_sum, sum_mul]
    exact sum_congr rfl fun e _ => by split_ifs with h <;> simp [h]
  rw [sum_congr rfl fun a _ => h a, HWalk.sum_blocks]
  show ∑ e ∈ hedges g, G (blockOf g k e.1) = _
  rw [sum_hedges, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma Rgm_eq_rc {g m k : ℕ} (hk : k ≤ g) : (Rgm g m k : ℝ) = (∑ i ∈ row g, rc g m k i) / N g := by
  rw [Rgm_eq hk]
  congr 1
  have h := sum_mass_mul (m := m) hk (HWalk.ext (rb g m k hk))
  have h2 : ∀ a : Fin (N (g - k)), HWalk.ext (rb g m k hk) a = rb g m k hk a := fun a =>
    congrFun (HWalk.ext_coe (rb g m k hk)) a
  simp_rw [h2, kw_mass] at h
  have h3 : ∑ i ∈ row g, rc g m k i = ∑ i ∈ row g, HWalk.ext (rb g m k hk) (blockOf g k i) :=
    sum_congr rfl fun i _ => by rw [rc, dite_eq_left hk]
  rw [h3]
  have h4 : ∑ a : Fin (N (g - k)), 2 * ((cutsOf g k a).length : ℝ) * rb g m k hk a =
      2 * ∑ a : Fin (N (g - k)), ((cutsOf g k a).length : ℝ) * rb g m k hk a := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h4] at h
  linarith

/-- **(6) on K.** -/
theorem return_est {g m k : ℕ} (hk : k ≤ g) (F c : ℕ → ℝ)
    (hF : ∀ e ∈ hedges g, F e.1 = (esgn g m e : ℝ) * F (mate g m e).1) :
    ∑ i ∈ row g, rc g m k i * F i ^ 2 ≤
      6 * (m + 1) * ∑ i ∈ row g, (F i - c (blockOf g k i)) ^ 2 := by
  set w := kw g m k hk
  set D := ∑ i ∈ row g, (F i - c (blockOf g k i)) ^ 2 with hD
  have hD0 : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := w.return_ineq c (m + 1)
  have h2 : 2 * ∑ a : Fin (N (g - k)), w.mass a *
      ((1 - ∑ b, |(w.T ^ (m + 1)) a b|) * c a ^ 2) =
        4 * ∑ i ∈ row g, rc g m k i * c (blockOf g k i) ^ 2 := by
    have h := sum_mass_mul (m := m) hk fun a => HWalk.ext (rb g m k hk) a * c a ^ 2
    have h3 : ∀ a : Fin (N (g - k)), HWalk.ext (rb g m k hk) a =
        1 - ∑ b, |(w.T ^ (m + 1)) a b| := fun a => congrFun (HWalk.ext_coe (rb g m k hk)) a
    simp_rw [h3] at h
    rw [h, ← mul_assoc]
    norm_num
    exact sum_congr rfl fun i _ => by rw [rc, dite_eq_left hk]
  have h3 : ∑ e ∈ w.S, (c (w.β e) - w.s e * c (w.β (w.μ e))) ^ 2 ≤ 8 * D := by
    set d : ℕ × Bool → ℝ := fun e => (F e.1 - c (blockOf g k e.1)) ^ 2
    calc _ ≤ ∑ e ∈ w.S, (2 * d e + 2 * d (w.μ e)) := by
          refine sum_le_sum fun e he => ?_
          have a1 := hF e he
          have a2 := w.s_sq e he
          show (c (blockOf g k e.1) - w.s e * c (blockOf g k (mate g m e).1)) ^ 2 ≤
            2 * (F e.1 - c (blockOf g k e.1)) ^ 2 +
              2 * (F (mate g m e).1 - c (blockOf g k (mate g m e).1)) ^ 2
          have a3 : F e.1 = w.s e * F (mate g m e).1 := a1
          set s := w.s e
          set x := F e.1; set y := F (mate g m e).1
          set p := c (blockOf g k e.1); set q := c (blockOf g k (mate g m e).1)
          have e1 : p - s * q = -(x - p) + s * (y - q) := by rw [a3]; ring
          have e2 : (s * (y - q)) ^ 2 = (y - q) ^ 2 := by
            rw [mul_pow, pow_two s, a2, one_mul]
          rw [e1]
          nlinarith [sq_nonneg ((x - p) + s * (y - q))]
      _ = 4 * ∑ e ∈ w.S, d e := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, w.sum_μ d]; ring
      _ = 8 * D := by
          show 4 * ∑ e ∈ hedges g, d e = _
          rw [sum_hedges, ← sum_congr rfl fun i _ => two_mul (d (i, true)), ← mul_sum]
          simp only [d, hD]; ring
  rw [h2] at h1
  have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hm)
  have h5 : ∑ i ∈ row g, rc g m k i * F i ^ 2 ≤
      2 * ∑ i ∈ row g, rc g m k i * c (blockOf g k i) ^ 2 + 2 * D := by
    rw [hD, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have r0 := rc_nonneg g m k i
    have r1 := rc_le_one g m k i
    set r := rc g m k i; set x := F i; set y := c (blockOf g k i)
    have a1 : x ^ 2 ≤ 2 * y ^ 2 + 2 * (x - y) ^ 2 := by nlinarith [sq_nonneg (x - 2 * y)]
    have a2 := mul_le_mul_of_nonneg_left a1 r0
    have a3 : r * (x - y) ^ 2 ≤ (x - y) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) r1
    linarith
  push_cast at h4
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  nlinarith [mul_nonneg hm' hD0]

end Kol.Dek
