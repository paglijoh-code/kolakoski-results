import Mathlib

/-!
# Abstract inequalities for the tests for Dekking's conjecture

Finite, measure-free inequalities used by Theorem A (a single age suffices, `DekkingSingle.lean`) and by the
trace route (`DekkingChain.lean`). None of them mentions K; the K-specific objects (the fields `Y^I_m`, the
signed walk `T`, the scores `r`, `s`) are defined in `TargetsWalk.lean`.

* `hell_le_kl`: squared Hellinger distance in the square-root convention is at most relative
  entropy.
* `telescope_le`: the information telescope in `H` progressions, (4).
* `normalize_dist_sq`: `‖a/‖a‖ − b/‖b‖‖² ≤ ‖a−b‖²/(‖a‖‖b‖)`.
* `one_sub_pow_le`: the signed contraction `1 − λⁿ ≤ n(1 − λ)` on `[−1, 1]`, used for (6).
* `min_le_mix`, `add_sub_one_le_mix`: `s u² + s' v² ≥ min(s,s') ≥ s + s' − 1`, used for (12).
* `inter_ge`: `Pr(X>t, Y>t) ≥ Pr(X>t) + Pr(Y>t) − 1` on finite weights.
* `corollary_10'`: the scale-free corollary (10′), from the trace
  estimate (9).

No `sorry`, no `native_decide`.
-/

open Finset Real

namespace Kol.Dek

/-! ### Hellinger ≤ KL -/

lemma log_le_two_sqrt_sub (y : ℝ) (hy : 0 < y) : Real.log y ≤ 2 * (√y - 1) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  have : Real.log y = 2 * Real.log √y := by
    rw [← Real.log_rpow (Real.sqrt_pos.2 hy)]; congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hy.le]
  linarith

/-- **Squared Hellinger distance ≤ relative entropy** for finite probability vectors, in the
square-root convention `Σ (√p − √q)²` and natural logarithms. Terms with `p a = 0` contribute
`0` to the divergence (Lean's `0 * log _ = 0`). -/
theorem hell_le_kl {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (hp1 : ∑ a, p a = 1) (hq1 : ∑ a, q a = 1) (hac : ∀ a, 0 < p a → 0 < q a) :
    ∑ a, (√(p a) - √(q a)) ^ 2 ≤ ∑ a, p a * Real.log (p a / q a) := by
  have hexp : ∀ a, (√(p a) - √(q a)) ^ 2 = p a + q a - 2 * √(p a * q a) := by
    intro a
    rw [sub_sq, Real.sq_sqrt (hp a), Real.sq_sqrt (hq a), Real.sqrt_mul (hp a)]; ring
  have hterm : ∀ a, 2 * (p a - √(p a * q a)) ≤ p a * Real.log (p a / q a) := by
    intro a
    rcases (hp a).lt_or_eq with hpa | hpa
    · have hqa := hac a hpa
      have hl := log_le_two_sqrt_sub (q a / p a) (div_pos hqa hpa)
      have hlog : Real.log (p a / q a) = - Real.log (q a / p a) := by
        rw [← Real.log_inv, inv_div]
      have hs : p a * √(q a / p a) = √(p a * q a) := by
        rw [Real.sqrt_div (hq a), mul_div_assoc', Real.sqrt_mul (hp a)]
        field_simp
        rw [Real.sq_sqrt (hp a)]
      rw [hlog]
      have := mul_le_mul_of_nonneg_left hl hpa.le
      nlinarith
    · rw [← hpa]; simp
  calc ∑ a, (√(p a) - √(q a)) ^ 2 = ∑ a, (p a + q a - 2 * √(p a * q a)) := sum_congr rfl fun a _ => hexp a
    _ = 2 * ∑ a, (p a - √(p a * q a)) := by
        rw [mul_sum]; simp only [sum_sub_distrib, sum_add_distrib, mul_sub, ← mul_sum, hp1, hq1]
        ring
    _ ≤ ∑ a, p a * Real.log (p a / q a) := by rw [mul_sum]; exact sum_le_sum fun a _ => hterm a

/-! ### The information telescope -/

/-- **Information telescope in `H` progressions**, (4). If `a` is antitone and
nonnegative (e.g. `a m = Ent(J | X_m)`), the costs `a m − a (m + H)` have total at most `H · a 0`
(`≤ H · Ent(J)`). -/
theorem telescope_le (a : ℕ → ℝ) (ha : Antitone a) (h0 : ∀ m, 0 ≤ a m) (H M : ℕ) :
    ∑ m ∈ range M, (a m - a (m + H)) ≤ H * a 0 := by
  have key : ∀ M, ∑ m ∈ range M, (a m - a (m + H)) = ∑ m ∈ range H, a m - ∑ m ∈ range H, a (m + M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih]
      have e1 : ∑ m ∈ range H, a (m + (M + 1)) = ∑ m ∈ range H, a (m + 1 + M) := by
        refine sum_congr rfl fun m _ => by ring_nf
      have e2 := sum_range_succ (fun m => a (m + M)) H
      have e3 := sum_range_succ' (fun m => a (m + M)) H
      simp only [zero_add] at e3
      rw [e1]
      have : ∑ m ∈ range H, a (m + 1 + M) = ∑ m ∈ range H, a (m + M + 1) := by
        refine sum_congr rfl fun m _ => by ring_nf
      rw [this]
      rw [add_comm H M] at e2
      linarith
  rw [key]
  have hle : ∑ m ∈ range H, a m ≤ ∑ m ∈ range H, a 0 := sum_le_sum fun m _ => ha (Nat.zero_le m)
  have hnn : 0 ≤ ∑ m ∈ range H, a (m + M) := sum_nonneg fun m _ => h0 _
  simp only [sum_const, card_range, nsmul_eq_mul] at hle
  linarith

/-! ### Normalization -/

/-- **Normalization is Lipschitz away from zero**:
`‖a/‖a‖ − b/‖b‖‖² · (‖a‖‖b‖) ≤ ‖a − b‖²`. -/
theorem normalize_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖(‖a‖⁻¹) • a - (‖b‖⁻¹) • b‖ ^ 2 * (‖a‖ * ‖b‖) ≤ ‖a - b‖ ^ 2 := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hl : ‖(‖a‖⁻¹) • a - (‖b‖⁻¹) • b‖ ^ 2 = 2 - 2 * (inner ℝ a b / (‖a‖ * ‖b‖)) := by
    rw [@norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right]
    simp only [norm_inv, norm_norm]
    field_simp
    ring
  have hr : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b := by
    rw [@norm_sub_sq_real]; ring
  rw [hl, hr, sub_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-! ### The signed contraction -/

/-- **Signed contraction**, used for (6): `1 − λⁿ ≤ n(1 − λ)` for `λ ∈ [−1, 1]`. -/
theorem one_sub_pow_le (l : ℝ) (h1 : -1 ≤ l) (h2 : l ≤ 1) (n : ℕ) : 1 - l ^ n ≤ n * (1 - l) := by
  have hgeom : 1 - l ^ n = (1 - l) * ∑ k ∈ range n, l ^ k := by
    rw [mul_comm, geom_sum_mul_neg]
  rw [hgeom, mul_comm (n : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc ∑ k ∈ range n, l ^ k ≤ ∑ k ∈ range n, (1 : ℝ) :=
        sum_le_sum fun k _ => (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨h1, h2⟩))
    _ = n := by simp

/-! ### Mixing two scores -/

/-- `s u² + s' v² ≥ min(s, s')` when `u² + v² = 1`, used for (12). -/
theorem min_le_mix (s s' u v : ℝ) (huv : u ^ 2 + v ^ 2 = 1) :
    min s s' ≤ s * u ^ 2 + s' * v ^ 2 := by
  have hu := sq_nonneg u; have hv := sq_nonneg v
  have h1 : min s s' * u ^ 2 ≤ s * u ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hu
  have h2 : min s s' * v ^ 2 ≤ s' * v ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hv
  have : min s s' = min s s' * u ^ 2 + min s s' * v ^ 2 := by rw [← mul_add, huv, mul_one]
  linarith

/-- `min(s, s') ≥ s + s' − 1` for scores in `[0, 1]`, hence `s u² + s' v² ≥ s + s' − 1`. -/
theorem add_sub_one_le_mix (s s' u v : ℝ) (hs : s ≤ 1) (hs' : s' ≤ 1) (huv : u ^ 2 + v ^ 2 = 1) :
    s + s' - 1 ≤ s * u ^ 2 + s' * v ^ 2 := by
  have := min_le_mix s s' u v huv
  rcases le_total s s' with h | h
  · rw [min_eq_left h] at this; linarith
  · rw [min_eq_right h] at this; linarith

/-- **Union bound for two events** on finite weights:
`Pr(X ∧ Y) ≥ Pr(X) + Pr(Y) − 1`. -/
theorem inter_ge {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (h1 : ∑ i, μ i = 1)
    (X Y : ι → Prop) [DecidablePred X] [DecidablePred Y] :
    ∑ i ∈ univ.filter X, μ i + ∑ i ∈ univ.filter Y, μ i - 1 ≤
      ∑ i ∈ univ.filter (fun i => X i ∧ Y i), μ i := by
  have hU : ∑ i ∈ univ.filter X ∪ univ.filter Y, μ i ≤ 1 := by
    rw [← h1]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hμ i
  have hIE := sum_union_inter (s₁ := univ.filter X) (s₂ := univ.filter Y) (f := μ)
  rw [← filter_and] at hIE
  linarith

/-! ### Corollary (10′) -/

/-- **Corollary (10′)**. Suppose the trace estimate (9),
`1 − R ≤ √((2w + L) h) + X/w` with `X = n(K_m + L)`, holds for every `w > 0`. If `L ≤ X` and
`X h ≤ 0.004`, then `1 − R ≤ 0.445`; with the threshold `θ = √5/(2+√5) ≈ 0.528` of
the raw threshold (3) this leaves margin `1 − θ − 0.445 > 0.02`. -/
theorem corollary_10' (oneR h X L : ℝ) (hh : 0 ≤ h) (hX : 0 < X) (hLX : L ≤ X)
    (h9 : ∀ w > 0, oneR ≤ √((2 * w + L) * h) + X / w) (hXh : X * h ≤ 0.004) :
    oneR ≤ 0.445 := by
  have hw : (0 : ℝ) < X / 0.2 := by positivity
  have := h9 (X / 0.2) hw
  have hb : X / (X / 0.2) = 0.2 := by field_simp
  rw [hb] at this
  have hs : (2 * (X / 0.2) + L) * h ≤ 0.06 := by
    have hLh : L * h ≤ X * h := mul_le_mul_of_nonneg_right hLX hh
    have : (2 * (X / 0.2) + L) * h = 10 * (X * h) + L * h := by ring
    linarith
  have hsq : √((2 * (X / 0.2) + L) * h) ≤ 0.245 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  linarith

/-- The margin in (10′): `0.445 < 1 − √5/(2+√5)`. -/
theorem margin_10' : (0.445 : ℝ) < 1 - √5 / (2 + √5) - 0.02 := by
  have h5 : √5 < 2.2361 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5' : 0 ≤ √5 := Real.sqrt_nonneg 5
  rw [div_eq_mul_inv]
  have hpos : (0 : ℝ) < 2 + √5 := by positivity
  have : √5 / (2 + √5) < 0.5280 := by
    rw [div_lt_iff₀ hpos]; nlinarith
  rw [← div_eq_mul_inv]; linarith

end Kol.Dek
