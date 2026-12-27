/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# Weighted Hellinger variation: the exact identities and deterministic steps

Published note `results/probability/hellinger-markov/NOTE.md`.

For a finite state space with all laws of full support (the finite form of "all `p_s` are
equivalent to `p_0`"):

* §2.1 (`backward_one`): `E[v² | F] = 1` (and `E[h² | F] = h'²`), from the backward kernel.
* §2.1 (2) (`defect_identity`): `D_a − D_{aP} = E[h h' (v' − v)²]` exactly, hence
  `D` is nonincreasing (`hell_push_le`).
* §2.2 (`abel_identity`, `abel_bound`, `nsq_bound`): the summation by parts
  `Σ r² d_r ≤ n² D_n + 2 Σ_{r>n} r D_r` and `n² D_n ≤ 4 Σ_{⌊n/2⌋ ≤ r ≤ n} r D_r`.
* §2.4 (`log_one_add_near`, `mask_arith`): `|log(1+u) − u| ≤ 2u²` for `|u| ≤ 1/2`, and the
  `ε` bookkeeping.
* §1 example (`two_state`): the absorbing two-state chain.
* §3 (`not_summable_sq`): `c_i = c/√(i+1)` has `Σ c_i² = ∞`.
-/

open Finset Real

namespace Kol.HM

variable {α : Type*} [Fintype α]

/-- The push-forward `(aP)(y) = Σ_x a(x) P(x,y)`. -/
def push (a : α → ℝ) (P : α → α → ℝ) (y : α) : ℝ := ∑ x, a x * P x y

/-- Squared Hellinger distance in counting form: `Σ (√a − √b)²` (with densities against `p₀`
this is `∫ (√(a/p₀) − √(b/p₀))² dp₀`). -/
noncomputable def hell (a b : α → ℝ) : ℝ := ∑ x, (√(a x) - √(b x)) ^ 2

/-- **§2.1, backward kernel.** Given `X_{s+1} = y`, the law of `X_s` is `q(x)P(x,y)/Q(y)`. Testing
`h² = (b/q)/(B/Q)` against it gives `1`: `E[v² | F_{s+1}] = 1`. -/
theorem backward_one (q b : α → ℝ) (P : α → α → ℝ) (hq : ∀ x, 0 < q x) (y : α)
    (hQ : 0 < push q P y) (hB : 0 < push b P y) :
    ∑ x, (q x * P x y / push q P y) * ((b x / q x) / (push b P y / push q P y)) = 1 := by
  have : ∀ x, (q x * P x y / push q P y) * ((b x / q x) / (push b P y / push q P y)) =
      b x * P x y / push b P y := fun x => by
    have := (hq x).ne'; field_simp
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_div]
  exact div_self hB.ne'

/-- The algebra of one `(x, y)` term of (2), in square-root variables. -/
lemma term_alg {sq sa sb sQ sA sB p : ℝ} (hq : 0 < sq) (hA : 0 < sA) (hB : 0 < sB) (hQ : 0 < sQ) :
    sq ^ 2 * p * (sA / sQ) * (sB / sQ) * ((sb / sq) / (sB / sQ) - (sa / sq) / (sA / sQ)) ^ 2 =
      p * (sb ^ 2 * (sA / sB) + sa ^ 2 * (sB / sA) - 2 * (sa * sb)) := by
  field_simp; ring

lemma push_sum (a : α → ℝ) (P : α → α → ℝ) (hP : ∀ x, ∑ y, P x y = 1) :
    ∑ y, push a P y = ∑ x, a x := by
  unfold push; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum, hP, mul_one]

/-- **§2.1, the defect identity (2).** For `P` with rows summing to `1` (nonnegativity is not needed) and laws `q, a, b` with `q, a, b`
and their push-forwards `Q, A, B` positive everywhere,
`Σ (√a − √b)² − Σ (√A − √B)² = Σ_{y} Σ_{x} q(x) P(x,y) · h h' · (v' − v)²`
with `h = √(A/Q)`, `h' = √(B/Q)`, `v = √(a/q)/h`, `v' = √(b/q)/h'`. -/
theorem defect_identity (q a b : α → ℝ) (P : α → α → ℝ)
    (hP : ∀ x, ∑ y, P x y = 1) (hq : ∀ x, 0 < q x) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (hQ : ∀ y, 0 < push q P y) (hA : ∀ y, 0 < push a P y) (hB : ∀ y, 0 < push b P y) :
    hell a b - hell (push a P) (push b P) =
      ∑ y, ∑ x, q x * P x y * √(push a P y / push q P y) * √(push b P y / push q P y) *
        (√(b x / q x) / √(push b P y / push q P y) -
          √(a x / q x) / √(push a P y / push q P y)) ^ 2 := by
  -- each term
  have hterm : ∀ y x, q x * P x y * √(push a P y / push q P y) * √(push b P y / push q P y) *
        (√(b x / q x) / √(push b P y / push q P y) -
          √(a x / q x) / √(push a P y / push q P y)) ^ 2 =
      P x y * (b x * (√(push a P y) / √(push b P y)) + a x * (√(push b P y) / √(push a P y)) -
        2 * (√(a x) * √(b x))) := by
    intro y x
    simp only [Real.sqrt_div' _ (hQ y).le, Real.sqrt_div' _ (hq x).le]
    have := term_alg (p := P x y) (sa := √(a x)) (sb := √(b x)) (Real.sqrt_pos.2 (hq x))
      (Real.sqrt_pos.2 (hA y)) (Real.sqrt_pos.2 (hB y)) (Real.sqrt_pos.2 (hQ y))
    rw [Real.sq_sqrt (hq x).le, Real.sq_sqrt (ha x).le, Real.sq_sqrt (hb x).le] at this
    rw [← this]
  simp_rw [hterm]
  -- sum over x for fixed y
  have hy : ∀ y, ∑ x, P x y * (b x * (√(push a P y) / √(push b P y)) +
      a x * (√(push b P y) / √(push a P y)) - 2 * (√(a x) * √(b x))) =
      2 * (√(push a P y) * √(push b P y)) - 2 * ∑ x, P x y * (√(a x) * √(b x)) := by
    intro y
    have e1 : ∑ x, P x y * (b x * (√(push a P y) / √(push b P y))) =
        push b P y * (√(push a P y) / √(push b P y)) := by
      unfold push; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, P x y * (a x * (√(push b P y) / √(push a P y))) =
        push a P y * (√(push b P y) / √(push a P y)) := by
      unfold push; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    have f1 : push b P y * (√(push a P y) / √(push b P y)) = √(push a P y) * √(push b P y) := by
      have h := Real.sq_sqrt (hB y).le
      have hs := Real.sqrt_pos.2 (hB y)
      set sB := √(push b P y)
      rw [← h]; field_simp
    have f2 : push a P y * (√(push b P y) / √(push a P y)) = √(push a P y) * √(push b P y) := by
      have h := Real.sq_sqrt (hA y).le
      have hs := Real.sqrt_pos.2 (hA y)
      set sA := √(push a P y)
      rw [← h]; field_simp
    rw [show ∑ x, P x y * (b x * (√(push a P y) / √(push b P y)) +
        a x * (√(push b P y) / √(push a P y)) - 2 * (√(a x) * √(b x))) =
        ∑ x, P x y * (b x * (√(push a P y) / √(push b P y))) +
        ∑ x, P x y * (a x * (√(push b P y) / √(push a P y))) -
        2 * ∑ x, P x y * (√(a x) * √(b x)) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring, e1, e2, f1, f2]
    ring
  simp_rw [hy]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm,
    show ∑ x, ∑ y, P x y * (√(a x) * √(b x)) = ∑ x, √(a x) * √(b x) from
      Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hP, one_mul]]
  -- expand the Hellinger sums
  have hexp : ∀ (u v : α → ℝ), (∀ x, 0 < u x) → (∀ x, 0 < v x) →
      hell u v = ∑ x, u x + ∑ x, v x - 2 * ∑ x, √(u x) * √(v x) := by
    intro u v hu hv
    unfold hell
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by
      rw [sub_sq, Real.sq_sqrt (hu x).le, Real.sq_sqrt (hv x).le]; ring
  rw [hexp a b ha hb, hexp _ _ hA hB, push_sum a P hP, push_sum b P hP]
  ring

/-- **(2) ⇒ `D` nonincreasing** (data processing): `hell (aP) (bP) ≤ hell a b`. -/
theorem hell_push_le (q a b : α → ℝ) (P : α → α → ℝ) (hP0 : ∀ x y, 0 ≤ P x y)
    (hP : ∀ x, ∑ y, P x y = 1) (hq : ∀ x, 0 < q x) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x)
    (hQ : ∀ y, 0 < push q P y) (hA : ∀ y, 0 < push a P y) (hB : ∀ y, 0 < push b P y) :
    hell (push a P) (push b P) ≤ hell a b := by
  have := defect_identity q a b P hP hq ha hb hQ hA hB
  have h0 : 0 ≤ ∑ y, ∑ x, q x * P x y * √(push a P y / push q P y) *
      √(push b P y / push q P y) * (√(b x / q x) / √(push b P y / push q P y) -
        √(a x / q x) / √(push a P y / push q P y)) ^ 2 :=
    Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => by
      have := (hq x).le; have := hP0 x y; positivity
  linarith

/-! ### §2.2: summation by parts -/

/-- **§2.2, Abel summation.** For `n ≤ N`:
`Σ_{n ≤ r < N} r² (D_r − D_{r+1}) + N² D_N = n² D_n + Σ_{n < r ≤ N} (2r − 1) D_r`. -/
theorem abel_identity (D : ℕ → ℝ) (n : ℕ) :
    ∀ N, n ≤ N → ∑ r ∈ Ico n N, (r : ℝ) ^ 2 * (D r - D (r + 1)) + (N : ℝ) ^ 2 * D N =
      (n : ℝ) ^ 2 * D n + ∑ r ∈ Ioc n N, (2 * (r : ℝ) - 1) * D r := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, Finset.sum_Ioc_succ_top hN]
    push_cast
    linarith [ih]

/-- **§2.2.** For `D ≥ 0`: `Σ_{n ≤ r < N} r² d_r ≤ n² D_n + 2 Σ_{n < r ≤ N} r D_r`. -/
theorem abel_bound (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (n N : ℕ) (hN : n ≤ N) :
    ∑ r ∈ Ico n N, (r : ℝ) ^ 2 * (D r - D (r + 1)) ≤
      (n : ℝ) ^ 2 * D n + 2 * ∑ r ∈ Ioc n N, (r : ℝ) * D r := by
  have := abel_identity D n N hN
  have h1 : 0 ≤ (N : ℝ) ^ 2 * D N := mul_nonneg (by positivity) (hD N)
  have h2 : ∑ r ∈ Ioc n N, (2 * (r : ℝ) - 1) * D r ≤ 2 * ∑ r ∈ Ioc n N, (r : ℝ) * D r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => by nlinarith [hD r]
  linarith

/-- **§2.2.** For `D` nonincreasing and nonnegative, `n² D_n ≤ 4 Σ_{⌊n/2⌋ ≤ r ≤ n} r D_r`. -/
theorem nsq_bound (D : ℕ → ℝ) (hD : ∀ r, 0 ≤ D r) (hmono : Antitone D) (n : ℕ) :
    (n : ℝ) ^ 2 * D n ≤ 4 * ∑ r ∈ Icc (n / 2) n, (r : ℝ) * D r := by
  have hsub : Icc ((n + 1) / 2) n ⊆ Icc (n / 2) n := Finset.Icc_subset_Icc (by omega) le_rfl
  have h1 : ∑ r ∈ Icc ((n + 1) / 2) n, (r : ℝ) * D r ≤ ∑ r ∈ Icc (n / 2) n, (r : ℝ) * D r :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => mul_nonneg (by positivity) (hD r)
  have h2 : ((Icc ((n + 1) / 2) n).card : ℝ) * ((n : ℝ) / 2 * D n) ≤
      ∑ r ∈ Icc ((n + 1) / 2) n, (r : ℝ) * D r := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun r hr => ?_
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.1 hr
    have : (n : ℝ) / 2 ≤ r := by
      have : n ≤ 2 * r := by omega
      have : (n : ℝ) ≤ 2 * r := by exact_mod_cast this
      linarith
    exact mul_le_mul this (hmono hr2) (hD n) (by positivity)
  have hc : (n : ℝ) / 2 ≤ (Icc ((n + 1) / 2) n).card := by
    rw [Nat.card_Icc]
    have : n ≤ 2 * (n + 1 - (n + 1) / 2) := by omega
    have : (n : ℝ) ≤ 2 * ((n + 1 - (n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h3 : (n : ℝ) / 2 * ((n : ℝ) / 2 * D n) ≤ ((Icc ((n + 1) / 2) n).card : ℝ) * ((n : ℝ) / 2 * D n) :=
    mul_le_mul_of_nonneg_right hc (mul_nonneg (by positivity) (hD n))
  nlinarith

/-- `1/((m+1)√(m+1)) ≤ 2 (1/√m − 1/√(m+1))` for `m ≥ 1`. -/
lemma tail_step {m : ℕ} (hm : 1 ≤ m) :
    1 / (((m + 1 : ℕ) : ℝ) * √((m + 1 : ℕ) : ℝ)) ≤ 2 * (1 / √(m : ℝ) - 1 / √((m + 1 : ℕ) : ℝ)) := by
  have ha : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hb : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have sa := Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
  have sb := Real.sq_sqrt (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity)
  set a := √(m : ℝ); set b := √((m + 1 : ℕ) : ℝ)
  have hab : b ^ 2 = a ^ 2 + 1 := by rw [sa, sb]; push_cast; ring
  have hle : a ≤ b := by nlinarith
  rw [← sb, show 2 * (1 / a - 1 / b) = 2 * (b - a) / (a * b) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hb, sq_nonneg (b - a)]

/-- `Σ_{s ≤ r ≤ N} r^{−3/2} ≤ 3/√s − 2/√N` for `1 ≤ s ≤ N`. -/
lemma tail_sum_aux (s : ℕ) (hs : 1 ≤ s) : ∀ N, s ≤ N →
    ∑ r ∈ Icc s N, 1 / ((r : ℝ) * √(r : ℝ)) ≤ 3 / √(s : ℝ) - 2 / √(N : ℝ) := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hp : 0 < √(s : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [show 3 / √(s : ℝ) - 2 / √(s : ℝ) = 1 / √(s : ℝ) by ring]
    exact one_div_le_one_div_of_le hp (le_mul_of_one_le_left hp.le h1)
  | succ N hN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := tail_step (m := N) (by omega)
    have e1 : (2 : ℝ) / √(N : ℝ) = 2 * (1 / √(N : ℝ)) := by ring
    have e2 : (2 : ℝ) / √((N + 1 : ℕ) : ℝ) = 2 * (1 / √((N + 1 : ℕ) : ℝ)) := by ring
    linarith

/-- `Σ_{r ≥ s} r^{−3/2} ≤ 3/√s` (finite form). -/
lemma tail_sum (s N : ℕ) (hs : 1 ≤ s) : ∑ r ∈ Icc s N, 1 / ((r : ℝ) * √(r : ℝ)) ≤ 3 / √(s : ℝ) := by
  rcases le_or_gt s N with h | h
  · have := tail_sum_aux s hs N h
    have : 0 ≤ 2 / √(N : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- `Σ_{1 ≤ s ≤ r} 1/√s ≤ 2√r`. -/
lemma head_sum : ∀ r : ℕ, ∑ s ∈ Icc 1 r, 1 / √(s : ℝ) ≤ 2 * √(r : ℝ)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega)]
    have ih := head_sum r
    have hb : 0 < √((r + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have ha : 0 ≤ √(r : ℝ) := Real.sqrt_nonneg _
    have sa := Real.sq_sqrt (show (0 : ℝ) ≤ r by positivity)
    have sb := Real.sq_sqrt (show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by positivity)
    have hab : √((r + 1 : ℕ) : ℝ) ^ 2 = √(r : ℝ) ^ 2 + 1 := by rw [sa, sb]; push_cast; ring
    have hle : √(r : ℝ) ≤ √((r + 1 : ℕ) : ℝ) := by nlinarith
    have : 1 / √((r + 1 : ℕ) : ℝ) ≤ 2 * (√((r + 1 : ℕ) : ℝ) - √(r : ℝ)) := by
      rw [div_le_iff₀ hb]; nlinarith
    linarith

/-- **§2.2, the middle inequality of (5)** (finite horizon): for `d ≥ 0` and `1 ≤ n`,
`Σ_{n ≤ s ≤ N} (Σ_{s ≤ r ≤ N} √d_r)² ≤ 6 Σ_{n ≤ r ≤ N} r² d_r`
(Cauchy–Schwarz with weights `r^{−3/2}`, then `Σ_{s ≤ r} s^{−1/2} ≤ 2√r`). With the factor `4`
of (4) this is the constant `24`. -/
theorem cs_weighted (d : ℕ → ℝ) (hd : ∀ r, 0 ≤ d r) (n N : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Icc n N, (∑ r ∈ Icc s N, √(d r)) ^ 2 ≤ 6 * ∑ r ∈ Icc n N, (r : ℝ) ^ 2 * d r := by
  -- Step A: Cauchy–Schwarz for each s
  have hA : ∀ s ∈ Icc n N, (∑ r ∈ Icc s N, √(d r)) ^ 2 ≤
      3 / √(s : ℝ) * ∑ r ∈ Icc s N, (r : ℝ) * √(r : ℝ) * d r := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans hn (Finset.mem_Icc.1 hs).1
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc s N) (fun r => √(1 / ((r : ℝ) * √(r : ℝ))))
      (fun r => √((r : ℝ) * √(r : ℝ) * d r))
    have e : ∀ r ∈ Icc s N, √(1 / ((r : ℝ) * √(r : ℝ))) * √((r : ℝ) * √(r : ℝ) * d r) = √(d r) := by
      intro r hr
      have hr1 : (0 : ℝ) < r := by have := (Finset.mem_Icc.1 hr).1; exact_mod_cast (by omega : 0 < r)
      have : 0 < (r : ℝ) * √(r : ℝ) := mul_pos hr1 (Real.sqrt_pos.2 hr1)
      rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    rw [Finset.sum_congr rfl e] at hcs
    have e1 : ∀ r ∈ Icc s N, √(1 / ((r : ℝ) * √(r : ℝ))) ^ 2 = 1 / ((r : ℝ) * √(r : ℝ)) :=
      fun r _ => Real.sq_sqrt (by positivity)
    have e2 : ∀ r ∈ Icc s N, √((r : ℝ) * √(r : ℝ) * d r) ^ 2 = (r : ℝ) * √(r : ℝ) * d r :=
      fun r _ => Real.sq_sqrt (by have := hd r; positivity)
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_right (tail_sum s N hs1) ?_)
    exact Finset.sum_nonneg fun r _ => by have := hd r; positivity
  refine (Finset.sum_le_sum hA).trans ?_
  -- Step B: swap the order of summation
  have hswap : ∑ s ∈ Icc n N, 3 / √(s : ℝ) * ∑ r ∈ Icc s N, (r : ℝ) * √(r : ℝ) * d r =
      ∑ r ∈ Icc n N, (r : ℝ) * √(r : ℝ) * d r * (3 * ∑ s ∈ Icc n r, 1 / √(s : ℝ)) := by
    have : ∀ s ∈ Icc n N, 3 / √(s : ℝ) * ∑ r ∈ Icc s N, (r : ℝ) * √(r : ℝ) * d r =
        ∑ r ∈ Icc n N, if s ≤ r then 3 / √(s : ℝ) * ((r : ℝ) * √(r : ℝ) * d r) else 0 := by
      intro s hs
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_filter] at hs ⊢; omega
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    have hf : (Icc n N).filter (fun s => s ≤ r) = Icc n r := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_filter] at hr ⊢; omega
    rw [hf]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hsub : ∑ s ∈ Icc n r, 1 / √(s : ℝ) ≤ ∑ s ∈ Icc 1 r, 1 / √(s : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hn le_rfl)
      (fun _ _ _ => by positivity)
  have h2 := (hsub.trans (head_sum r))
  have hr0 : 0 ≤ (r : ℝ) * √(r : ℝ) * d r := by have := hd r; positivity
  calc (r : ℝ) * √(r : ℝ) * d r * (3 * ∑ s ∈ Icc n r, 1 / √(s : ℝ))
      ≤ (r : ℝ) * √(r : ℝ) * d r * (3 * (2 * √(r : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0
    _ = 6 * ((r : ℝ) ^ 2 * d r) := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ r by positivity)
        rw [show (r : ℝ) * √(r : ℝ) * d r * (3 * (2 * √(r : ℝ))) =
          6 * ((r : ℝ) * √(r : ℝ) ^ 2 * d r) by ring, this]; ring

/-! ### §2.4: removing the mask -/

/-- **§2.4.** `|log(1+u) − u| ≤ 2u²` for `|u| ≤ 1/2`. -/
theorem log_one_add_near {u : ℝ} (hu : |u| ≤ 1 / 2) : |log (1 + u) - u| ≤ 2 * u ^ 2 := by
  rw [abs_le] at hu
  have hpos : 0 < 1 + u := by linarith
  have hup : log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlow : u - 2 * u ^ 2 ≤ log (1 + u) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have : u - 2 * u ^ 2 ≤ 1 - (1 + u)⁻¹ := by
      rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp; ring, le_div_iff₀ hpos]
      nlinarith [sq_nonneg u]
    linarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg u]

/-- **§2.4, bookkeeping.** For `0 < ε ≤ 1/2`: `√(ε/32) < 1/2`; the suffix bound is
`ε/16 + ε/16 + 2(ε/32) = 3ε/16`; with the terminal `ε/16` it is `ε/4`; then `h ∈ [1/2, 2]`
whenever `|log h| ≤ ε/4`, and `2 · ε/4 = ε/2`. -/
theorem mask_arith {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    √(ε / 32) < 1 / 2 ∧ ε / 16 + ε / 16 + 2 * (ε / 32) = 3 * ε / 16 ∧
      3 * ε / 16 + ε / 16 = ε / 4 ∧
      (∀ h : ℝ, 0 < h → |log h| ≤ ε / 4 → 1 / 2 ≤ h ∧ h ≤ 2) := by
  refine ⟨?_, by ring, by ring, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]; linarith
  · intro h hh hl
    rw [abs_le] at hl
    have hl2 := Real.log_two_gt_d9
    constructor
    · rw [← Real.log_le_log_iff (by norm_num) hh, one_div, Real.log_inv]; linarith
    · rw [← Real.log_le_log_iff hh (by norm_num)]; linarith

/-! ### §1: the absorbing example -/

/-- **§1 example.** `A` stays with probability `1/2`, `B` absorbing, from `(1/2, 1/2)`:
`p_s = (2^{−(s+1)}, 1 − 2^{−(s+1)})`, all of full support, `p_s(A) → 0` (limit `δ_B`), and
`D_s ≤ 2^{−(s+1)}` (geometric). -/
theorem two_state (s : ℕ) :
    let a : ℕ → ℝ := fun s => 1 / 2 ^ (s + 1)
    a (s + 1) = a s / 2 ∧ 1 - a (s + 1) = (1 - a s) + a s / 2 ∧ 0 < a s ∧ 0 < 1 - a s ∧
      (√(a s) - √(a (s + 1))) ^ 2 + (√(1 - a s) - √(1 - a (s + 1))) ^ 2 ≤ a s := by
  intro a
  have hsq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (√x - √y) ^ 2 ≤ |x - y| := by
    intro x y hx hy
    have sx := Real.sq_sqrt hx; have sy := Real.sq_sqrt hy
    have nx := Real.sqrt_nonneg x; have ny := Real.sqrt_nonneg y
    rcases le_total x y with h | h
    · have := Real.sqrt_le_sqrt h
      rw [abs_of_nonpos (by linarith)]; nlinarith
    · have := Real.sqrt_le_sqrt h
      rw [abs_of_nonneg (by linarith)]; nlinarith
  have h1 : a (s + 1) = a s / 2 := by simp only [a]; rw [pow_succ]; field_simp
  have hpos : 0 < a s := by simp only [a]; positivity
  have hlt : a s < 1 := by
    simp only [a]; rw [div_lt_one (by positivity)]; exact one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨h1, by rw [h1]; ring, hpos, by linarith, ?_⟩
  have e1 := hsq (a s) (a (s + 1)) hpos.le (by rw [h1]; linarith)
  have e2 := hsq (1 - a s) (1 - a (s + 1)) (by linarith) (by rw [h1]; linarith)
  rw [h1] at e1 e2
  rw [abs_of_nonneg (by linarith)] at e1
  rw [abs_of_nonpos (by linarith)] at e2
  rw [h1]; linarith

/-! ### §3: the counterexample's divergence -/

/-- **§3.** With `c_i = c/√(i+1)`, `c ≠ 0`: `Σ c_i² = ∞`, so `p₀` is singular to the fair product
(Kakutani) and there is no limit. -/
theorem not_summable_sq {c : ℝ} (hc : c ≠ 0) : ¬ Summable fun i : ℕ => (c / √(i + 1)) ^ 2 := by
  intro h
  have e : (fun i : ℕ => (c / √(i + 1)) ^ 2) = fun i : ℕ => c ^ 2 * (1 / ((i + 1 : ℕ) : ℝ)) := by
    funext i; rw [div_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [e] at h
  have h2 := (h.mul_left (c ^ 2)⁻¹)
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul] at h2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h2)

end Kol.HM
