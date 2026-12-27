/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.TargetsBridge
import KolakoskiCore.SingleAgeIneq

/-!
# The raw threshold (3), for `RawScore` of `TargetsWalk.lean`

The threshold (3) follows from the pair inequality (13),
`R_{g,m} + R_{g+1,m} ≤ 1 + E_g θ − E_g(c θ)/λ_g + E_{g,m}`, in two steps, both proved here.

* `tilt_le` (the cell step): for cell weights `p`, cell mean letters `l ∈ [a, b]`, `λ = E l`, and
  any `θ ∈ [0, 1]`, `E θ − E(l θ)/λ ≤ (√b − √a)/(√b + √a)`. It goes through the total variation
  between the law and its tilt, then the chord bound and `chord_max` (SingleAgeIneq).
* `raw_three_unif` (the limit step): if the excesses `[R_g + R_{g+1} − 1 − τ − ε]_+` have harmonic
  mass over ages bounded uniformly in `g`, then `Σ [liminf_g R_{g,m} − (1+τ)/2 − ε]_+/(m+2) < ∞` for every
  `ε > 0`. (`raw_three` is the version with one error sequence `E_m`.) With the band `[4/3, 5/3]`, `(1+τ)/2 = √5/(2+√5)`, the threshold of `RawScore` (`tau_band`).

`PairBoundU` is (13) after the cell step: the K-specific input. `dekking_of_rawScore`: if omission implies `PairBoundU`, then
`RawScore → Dekking`.
-/

namespace Kol.Dek

open Kol Filter Topology Finset

/-- **Cell step.** Difference of the two means of `θ ∈ [0,1]` (law `p` and its tilt by `l/λ`). -/
theorem tilt_le {ι : Type} (s : Finset ι) (p l θ : ι → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hl : ∀ i ∈ s, a ≤ l i ∧ l i ≤ b)
    (hθ : ∀ i ∈ s, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∑ i ∈ s, p i * θ i - (∑ i ∈ s, p i * l i * θ i) / (∑ j ∈ s, p j * l j) ≤
      (√b - √a) / (√b + √a) := by
  set μ := ∑ j ∈ s, p j * l j with hμdef
  have hμa : a ≤ μ := by
    calc a = ∑ i ∈ s, p i * a := by rw [← sum_mul, hp1, one_mul]
      _ ≤ μ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hl i hi).1 (hp i hi)
  have hμ : 0 < μ := ha.trans_le hμa
  have step : ∑ i ∈ s, p i * θ i - (∑ i ∈ s, p i * l i * θ i) / μ =
      (∑ i ∈ s, p i * (θ i * (μ - l i))) / μ := by
    rw [eq_div_iff hμ.ne', sub_mul, div_mul_cancel₀ _ hμ.ne', sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [step]
  have h1 : ∑ i ∈ s, p i * (θ i * (μ - l i)) ≤ ∑ i ∈ s, p i * max (μ - l i) 0 := by
    apply sum_le_sum; intro i hi
    apply mul_le_mul_of_nonneg_left _ (hp i hi)
    rcases le_total 0 (μ - l i) with h | h
    · rw [max_eq_left h]; nlinarith [(hθ i hi).2]
    · rw [max_eq_right h]; nlinarith [(hθ i hi).1]
  have h2 := chord_bound s p l hab hp hp1 hl
  have h3 := chord_max ha hab hμ
  calc (∑ i ∈ s, p i * (θ i * (μ - l i))) / μ
      ≤ ((μ - a) * (b - μ) / (b - a)) / μ := by
        apply div_le_div_of_nonneg_right _ hμ.le; exact h1.trans h2
    _ = (μ - a) * (b - μ) / (μ * (b - a)) := by rw [div_div, mul_comm (b - a)]
    _ ≤ _ := h3

/-- The band `[4/3, 5/3]`: `(1 + τ)/2 = √5/(2+√5)` for `τ = (√5−2)/(√5+2)`. -/
theorem tau_band : (1 + (√5 - 2) / (√5 + 2)) / 2 = √5 / (2 + √5) ∧
    (√(5 / 3 : ℝ) - √(4 / 3)) / (√(5 / 3) + √(4 / 3)) = (√5 - 2) / (√5 + 2) := by
  have s3 : (0 : ℝ) < √3 := by positivity
  have s5 : (0 : ℝ) < √5 := by positivity
  have e4 : √(4 / 3 : ℝ) = 2 / √3 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have e5 : √(5 / 3 : ℝ) = √5 / √3 := Real.sqrt_div (by norm_num) _
  refine ⟨?_, ?_⟩
  · field_simp; ring
  · rw [e4, e5]; field_simp

/-- **Limit step, one age.** If `R_g + R_{g+1} ≤ X` eventually and `R` is bounded below, then
`liminf R ≤ X/2`. -/
theorem liminf_pair_le (R : ℕ → ℝ) (X : ℝ) (hb : IsBoundedUnder (· ≥ ·) atTop R)
    (h : ∀ᶠ g in atTop, R g + R (g + 1) ≤ X) : liminf R atTop ≤ X / 2 := by
  refine le_of_forall_lt fun c hc => ?_
  have e1 := eventually_lt_of_lt_liminf hc hb
  have e2 : ∀ᶠ g in atTop, c < R (g + 1) := (tendsto_add_atTop_nat 1).eventually e1
  obtain ⟨g, hg1, hg2, hg3⟩ := (e1.and (e2.and h)).exists
  linarith

/-- **(13) ⇒ (3)**, abstract. -/
theorem raw_three (R : ℕ → ℕ → ℝ) (τ : ℝ) (E : ℕ → ℝ) (hE0 : ∀ m, 0 ≤ E m)
    (hE : Summable fun m : ℕ => E m / (m + 2))
    (hb : ∀ m, IsBoundedUnder (· ≥ ·) atTop fun g => R g m)
    (hpair : ∀ m, ∀ᶠ g in atTop, R g m + R (g + 1) m ≤ 1 + τ + E m) (ε : ℝ) (hε : 0 ≤ ε) :
    Summable fun m : ℕ =>
      max 0 (liminf (fun g => R g m) atTop - (1 + τ) / 2 - ε) / (m + 2) := by
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) (hE.div_const 2)
  have hl := liminf_pair_le (fun g => R g m) _ (hb m) (hpair m)
  have hm : (0 : ℝ) < m + 2 := by positivity
  calc max 0 (liminf (fun g => R g m) atTop - (1 + τ) / 2 - ε) / (m + 2)
      ≤ (E m / 2) / (m + 2) := by
        apply div_le_div_of_nonneg_right _ hm.le
        exact max_le (by linarith [hE0 m]) (by linarith)
    _ = _ := by ring

/-- `τ₀ = (√5−2)/(√5+2)`, the tilt bound of the band `[4/3, 5/3]`. -/
noncomputable def tau0 : ℝ := (√5 - 2) / (√5 + 2)

/-- **(13) after the cell step**, at block depth `k`: for every `ε > 0` the harmonic mass over ages
of the excess of `R_{g,m} + R_{g+1,m}` over `1 + τ₀ + ε` is bounded, uniformly in the generation
`g`. This is the K-specific input ((13) with (5)), and `pairBoundU`
(`DekkingPair`) proves it from an omission.

The bound is on the sum over ages at one generation. A bound by one error sequence `E m`
independent of `g` would be stronger than what (13) with (5) gives. -/
def PairBoundU (k : ℕ) : Prop :=
  (∀ m, IsBoundedUnder (· ≥ ·) atTop fun g => (Tgt.Rgm g (m + 1) k : ℝ)) ∧
  ∀ ε > 0, ∃ C : ℝ, ∀ᶠ g in atTop, ∀ D : ℕ, ∑ m ∈ range D,
    max 0 ((Tgt.Rgm g (m + 1) k : ℝ) + Tgt.Rgm (g + 1) (m + 1) k - 1 - tau0 - ε) / (m + 2) ≤ C

/-- **(13) ⇒ (3)**, uniform form: a Fatou argument over finitely many ages at a time. -/
theorem raw_three_unif (R : ℕ → ℕ → ℝ) (τ ε C : ℝ) (hε : 0 < ε)
    (hb : ∀ m, IsBoundedUnder (· ≥ ·) atTop fun g => R g m)
    (h : ∀ᶠ g in atTop, ∀ D : ℕ, ∑ m ∈ range D,
      max 0 (R g m + R (g + 1) m - 1 - τ - ε) / (m + 2) ≤ C) :
    Summable fun m : ℕ =>
      max 0 (liminf (fun g => R g m) atTop - (1 + τ) / 2 - ε) / (m + 2) := by
  refine summable_of_sum_range_le (c := C) (fun m => by positivity) fun D => ?_
  have h1 : ∀ m, ∀ᶠ g in atTop, liminf (fun g => R g m) atTop - ε / 2 < R g m ∧
      liminf (fun g => R g m) atTop - ε / 2 < R (g + 1) m := fun m => by
    have e1 := eventually_lt_of_lt_liminf
      (show liminf (fun g => R g m) atTop - ε / 2 < liminf (fun g => R g m) atTop by linarith) (hb m)
    exact e1.and ((tendsto_add_atTop_nat 1).eventually e1)
  have h2 : ∀ᶠ g in atTop, ∀ m ∈ range D, liminf (fun g => R g m) atTop - ε / 2 < R g m ∧
      liminf (fun g => R g m) atTop - ε / 2 < R (g + 1) m :=
    (eventually_all_finset _).2 fun m _ => h1 m
  obtain ⟨g, hg1, hg2⟩ := (h2.and h).exists
  refine le_trans (sum_le_sum fun m hm => ?_) (hg2 D)
  obtain ⟨a1, a2⟩ := hg1 m hm
  have hm : (0 : ℝ) < m + 2 := by positivity
  refine div_le_div_of_nonneg_right (max_le (le_max_left _ _) ?_) hm.le
  rcases le_total (liminf (fun g => R g m) atTop - (1 + τ) / 2 - ε) 0 with h0 | h0
  · exact h0.trans (le_max_left _ _)
  · exact le_max_of_le_right (by linarith)

/-- **(3) on K, given (13).** The `RawScore` sum is finite for every `ε > 0`. -/
theorem rawScore_sum_finite (k : ℕ) (h : PairBoundU k) (ε : ℝ) (hε : 0 < ε) :
    Summable fun m : ℕ =>
      max 0 (liminf (fun g => (Tgt.Rgm g (m + 1) k : ℝ)) atTop - √5 / (2 + √5) - ε) / (m + 2) := by
  obtain ⟨hb, h2⟩ := h
  obtain ⟨C, hC⟩ := h2 ε hε
  have := raw_three_unif (fun g m => (Tgt.Rgm g (m + 1) k : ℝ)) tau0 ε C hε hb hC
  simpa only [tau0, tau_band.1] using this

/-- If every omission gives (13) at every block depth, `RawScore` proves
Dekking. -/
theorem dekking_of_rawScore (h13 : ∀ h, Omitted h → ∀ k, PairBoundU k) (hS : Tgt.RawScore) :
    Tgt.Dekking := by
  rw [Tgt.dekking_iff_B]
  by_contra hD
  obtain ⟨h, hh⟩ := omitted_of_not_dekking hD
  obtain ⟨k, ε, hε, hns⟩ := hS
  exact hns (rawScore_sum_finite k (h13 h hh k) ε hε)

end Kol.Dek
