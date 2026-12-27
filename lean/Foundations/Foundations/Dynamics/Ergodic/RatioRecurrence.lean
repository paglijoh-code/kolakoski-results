/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Int.Interval

/-!
# Ratio recurrence for a nonsingular action of the integers

Let `φ : ℤ → Ω → Ω` be a measurable action of `ℤ` on a space with a finite measure `P`, and let
`w j` be its Radon-Nikodym cocycle: `P (φ j '' E) = ∫_E w j`, written here as
`∫ f (φ j x) * w j x = ∫ f`.

* `NonsingularFlow.ae_summable_or_recurrent`: almost every point has either a summable cocycle
  `∑ j, w j x < ∞` (the dissipative part), or returns to every given set `E ∋ x` at arbitrarily late
  times `j` with `w j x` arbitrarily close to `1`.

The proof counts the visits by the size of their weight; no aperiodicity is assumed, and neither the
Halmos recurrence theorem nor the Maharam extension is used.
-/

open MeasureTheory Set Filter
open scoped ENNReal

public section

namespace MeasureTheory

/-- A measurable action of `ℤ` with its Radon-Nikodym cocycle `w` for the measure `P`. -/
structure NonsingularFlow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (φ : ℤ → Ω → Ω)
    (w : ℤ → Ω → ℝ) : Prop where
  add : ∀ i j x, φ (i + j) x = φ j (φ i x)
  zero : ∀ x, φ 0 x = x
  measurable : ∀ j, Measurable (φ j)
  measurable_weight : ∀ j, Measurable (w j)
  pos : ∀ j x, 0 < w j x
  cocycle : ∀ i j x, w (i + j) x = w i x * w j (φ i x)
  lintegral : ∀ j (f : Ω → ℝ≥0∞), Measurable f →
    ∫⁻ x, f (φ j x) * ENNReal.ofReal (w j x) ∂P = ∫⁻ x, f x ∂P

namespace NonsingularFlow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {φ : ℤ → Ω → Ω} {w : ℤ → Ω → ℝ}

lemma weight_zero (H : NonsingularFlow P φ w) (x : Ω) : w 0 x = 1 := by
  have h := H.cocycle 0 0 x
  rw [H.zero, add_zero] at h
  have := H.pos 0 x
  nlinarith [mul_self_eq_zero.1 (show (w 0 x - 1) * (w 0 x - 1) = 0 by nlinarith)]

lemma weight_neg (H : NonsingularFlow P φ w) (j : ℤ) (x : Ω) : w j (φ (-j) x) = (w (-j) x)⁻¹ := by
  have h := H.cocycle (-j) j x
  rw [neg_add_cancel, H.weight_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma ae_comp (H : NonsingularFlow P φ w) {p : Ω → Prop} (h : ∀ᵐ x ∂P, p x) (j : ℤ) :
    ∀ᵐ x ∂P, p (φ j x) := by
  obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h4 := H.lintegral j (t.indicator 1) (measurable_one.indicator h2)
  rw [lintegral_indicator_one h2, h3, lintegral_eq_zero_iff (by
    have := H.measurable j; have := H.measurable_weight j
    exact ((measurable_one.indicator h2).comp (H.measurable j)).mul
      (H.measurable_weight j).ennreal_ofReal)] at h4
  filter_upwards [h4] with x hx
  by_contra hc
  have h5 : φ j x ∈ t := h1 hc
  have h6 : (1 : ℝ≥0∞) * ENNReal.ofReal (w j x) = 0 := by
    simpa [Set.indicator_of_mem h5] using hx
  rw [one_mul, ENNReal.ofReal_eq_zero] at h6
  exact absurd (H.pos j x) (not_lt.2 h6)

/-- The points of `E` with no return after time `N` whose weight lies in `(r⁻¹, r)`. -/
def exceptional (φ : ℤ → Ω → Ω) (w : ℤ → Ω → ℝ) (E : Set Ω) (N : ℕ) (r : ℝ) : Set Ω :=
  {x | x ∈ E ∧ ∀ j : ℤ, N ≤ j → φ j x ∈ E → ¬(r⁻¹ < w j x ∧ w j x < r)}

lemma measurableSet_exceptional (H : NonsingularFlow P φ w) {E : Set Ω} (hE : MeasurableSet E)
    (N : ℕ) (r : ℝ) : MeasurableSet (exceptional φ w E N r) := by
  have : exceptional φ w E N r = E ∩ ⋂ j : ℤ, ⋂ _ : (N : ℤ) ≤ j,
      (φ j ⁻¹' E ∩ w j ⁻¹' Ioo r⁻¹ r)ᶜ := by
    ext x
    simp only [exceptional, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage,
      mem_Ioo, not_and]
  rw [this]
  exact hE.inter (.iInter fun j => .iInter fun _ =>
    ((H.measurable j hE).inter (H.measurable_weight j measurableSet_Ioo)).compl)

/-- Few visits to the exceptional set have weights in one layer. -/
lemma layer (H : NonsingularFlow P φ w) {E : Set Ω} {N : ℕ} {r : ℝ} (hr : 1 < r) (y : Ω) (s : ℝ) : ∃ a : ℤ, {j | φ j y ∈ exceptional φ w E N r ∧ r⁻¹ * s < w j y ∧ w j y ≤ s} ⊆
      Finset.Ioo (a - N) (a + N) := by
  set S := {j | φ j y ∈ exceptional φ w E N r ∧ r⁻¹ * s < w j y ∧ w j y ≤ s}
  have hr0 : 0 < r := by linarith
  have key : ∀ i ∈ S, ∀ j ∈ S, j < i + N := by
    intro i hi j hj
    by_contra hc
    refine hi.1.2 (j - i) (by omega) ?_ ?_
    · rw [← H.add, add_sub_cancel]; exact hj.1.1
    · have h1 := H.cocycle i (j - i) y
      rw [add_sub_cancel] at h1
      have h2 := H.pos i y
      have h3 : w (j - i) (φ i y) = w j y / w i y := by rw [h1]; field_simp
      have h4 : r⁻¹ * w i y ≤ r⁻¹ * s := mul_le_mul_of_nonneg_left hi.2.2 (inv_pos.2 hr0).le
      have h5 : s < r * w i y := by
        have := mul_lt_mul_of_pos_left hi.2.1 hr0
        rwa [← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul] at this
      rw [h3, lt_div_iff₀ h2, div_lt_iff₀ h2]
      exact ⟨h4.trans_lt hj.2.1, hj.2.2.trans_lt h5⟩
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact ⟨0, by rw [h]; exact empty_subset _⟩
  · refine ⟨a, fun j hj => ?_⟩
    have h1 := key a ha j hj
    have h2 := key j hj a ha
    simp only [Finset.coe_Ioo, mem_Ioo]; omega

/-- The total weight of the visits of weight less than `R` to the exceptional set is bounded. -/
lemma tsum_le (H : NonsingularFlow P φ w) {E : Set Ω} {N : ℕ} {r : ℝ} (hr : 1 < r) {R : ℝ}
    (hR : 0 < R) (y : Ω) :
    ∑' j, {j | φ j y ∈ exceptional φ w E N r ∧ w j y < R}.indicator
      (fun j => ENNReal.ofReal (w j y)) j ≤
      ∑' k : ℕ, ((2 * N : ℕ) : ℝ≥0∞) * ENNReal.ofReal (R * r⁻¹ ^ k) := by
  classical
  have hr0 : 0 < r := by linarith
  have hr1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  let S : ℕ → Set ℤ := fun k => {j | φ j y ∈ exceptional φ w E N r ∧
    r⁻¹ * (R * r⁻¹ ^ k) < w j y ∧ w j y ≤ R * r⁻¹ ^ k}
  calc _ ≤ ∑' j, ∑' k, (S k).indicator (fun j => ENNReal.ofReal (w j y)) j := by
        refine tsum_le_tsum fun j => ?_
        by_cases hj : φ j y ∈ exceptional φ w E N r ∧ w j y < R
        · have h1 : 0 < w j y / R := div_pos (H.pos j y) hR
          obtain ⟨k, h2, h3⟩ := exists_nat_pow_near_of_lt_one h1
            ((div_lt_one hR).2 hj.2).le (inv_pos.2 hr0) hr1
          have h4 : j ∈ S k := by
            refine ⟨hj.1, ?_, ?_⟩
            · have := (lt_div_iff₀ hR).1 h2
              rw [pow_succ] at this; nlinarith
            · have := (div_le_iff₀ hR).1 h3; linarith
          refine le_trans ?_ (le_tsum _ k)
          rw [Set.indicator_of_mem h4]
          exact Set.indicator_le_self _ _ _
        · rw [Set.indicator_of_notMem (by exact hj)]; exact zero_le
    _ = ∑' k, ∑' j, (S k).indicator (fun j => ENNReal.ofReal (w j y)) j := tsum_comm
    _ ≤ _ := by
        refine tsum_le_tsum fun k => ?_
        obtain ⟨a, ha⟩ := H.layer (E := E) (N := N) hr y (R * r⁻¹ ^ k)
        rw [tsum_eq_sum (s := Finset.Ioo (a - N) (a + N)) fun j hj =>
          Set.indicator_of_notMem (fun h => hj (ha h)) _]
        calc _ ≤ ∑ _j ∈ Finset.Ioo (a - N) (a + N), ENNReal.ofReal (R * r⁻¹ ^ k) := by
              refine Finset.sum_le_sum fun j _ => ?_
              by_cases hj : j ∈ S k
              · rw [Set.indicator_of_mem hj]; exact ENNReal.ofReal_le_ofReal hj.2.2
              · rw [Set.indicator_of_notMem hj]; exact zero_le
          _ ≤ _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_left ?_ _
              rw [Int.card_Ioo]
              exact_mod_cast (by omega : (a + N - (a - N) - 1).toNat ≤ 2 * N)

/-- Almost every exceptional point has only finitely many weights above any level. -/
lemma ae_finite [IsFiniteMeasure P] (H : NonsingularFlow P φ w) {E : Set Ω} (hE : MeasurableSet E)
    (N : ℕ) {r : ℝ} (hr : 1 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂P, x ∈ exceptional φ w E N r → {j : ℤ | ε < w j x}.Finite := by
  classical
  set A := exceptional φ w E N r with hA
  have hAm : MeasurableSet A := H.measurableSet_exceptional hE N r
  let f : ℤ → Ω → ℝ≥0∞ := fun j => (A ∩ w j ⁻¹' Ioi ε).indicator 1
  have hfm : ∀ j, Measurable (f j) := fun j =>
    measurable_one.indicator (hAm.inter (H.measurable_weight j measurableSet_Ioi))
  have h1 : ∫⁻ x, ∑' j, f j x ∂P ≠ ∞ := by
    have e1 : ∫⁻ x, ∑' j, f j x ∂P =
        ∫⁻ y, ∑' j, f (-j) (φ j y) * ENNReal.ofReal (w j y) ∂P := by
      rw [lintegral_tsum fun j => (hfm j).aemeasurable,
        lintegral_tsum (f := fun j y => f (-j) (φ j y) * ENNReal.ofReal (w j y)) fun j =>
          (((hfm (-j)).comp (H.measurable j)).mul
            (H.measurable_weight j).ennreal_ofReal).aemeasurable, ← (Equiv.neg ℤ).tsum_eq]
      exact tsum_congr fun j => (H.lintegral j _ (hfm (-j))).symm
    rw [e1]
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun y => le_trans (tsum_le_tsum fun j => ?_)
      (H.tsum_le (E := E) (N := N) hr (inv_pos.2 hε) y))
    · rw [lintegral_const, ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_)
        (measure_ne_top _ _)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)).mul_left _)]
      exact ENNReal.ofReal_ne_top
    · by_cases hj : φ j y ∈ A ∩ w (-j) ⁻¹' Ioi ε
      · have h2 : ε < w (-j) (φ j y) := hj.2
        have h3 := H.weight_neg (-j) y
        rw [neg_neg] at h3
        rw [h3, lt_inv_comm₀ hε (H.pos j y)] at h2
        rw [Set.indicator_of_mem (by exact ⟨hj.1, h2⟩)]
        simp only [f, Set.indicator_of_mem hj, Pi.one_apply, one_mul, le_refl]
      · simp only [f, Set.indicator_of_notMem hj, zero_mul, zero_le]
  filter_upwards [ae_lt_top (Measurable.tsum hfm) h1] with x hx hxA
  refine (ENNReal.finite_const_le_of_tsum_ne_top hx.ne one_ne_zero).subset fun j hj => ?_
  change 1 ≤ f j x
  simp only [f, Set.indicator_of_mem (show x ∈ A ∩ w j ⁻¹' Ioi ε from ⟨hxA, hj⟩), Pi.one_apply, le_refl]

/-- If only finitely many weights exceed each level, the cocycle is summable almost surely. -/
lemma ae_summable_of_finite [IsFiniteMeasure P] (H : NonsingularFlow P φ w) :
    ∀ᵐ x ∂P, (∀ ε > 0, {j : ℤ | ε < w j x}.Finite) → Summable fun j => w j x := by
  classical
  set M : Set Ω := {x | (∀ j, w j x ≤ 1) ∧ ∀ j < 0, w j x < 1}
  have hM : MeasurableSet M := by
    have : M = (⋂ j, w j ⁻¹' Iic 1) ∩ ⋂ j : ℤ, ⋂ _ : j < 0, w j ⁻¹' Iio 1 := by
      ext x; simp [M]
    rw [this]
    exact (MeasurableSet.iInter fun j => H.measurable_weight j measurableSet_Iic).inter
      (.iInter fun j => .iInter fun _ => H.measurable_weight j measurableSet_Iio)
  have hone : ∀ y i j, φ i y ∈ M → φ j y ∈ M → i = j := by
    have key : ∀ y i j, φ i y ∈ M → φ j y ∈ M → ¬ i < j := fun y i j hi hj h => by
      have h1 := hi.1 (j - i)
      have h2 := hj.2 (i - j) (by omega)
      have h3 := H.cocycle (j - i) (i - j) (φ i y)
      rw [show j - i + (i - j) = 0 by ring, H.weight_zero, ← H.add, add_sub_cancel] at h3
      nlinarith [H.pos (j - i) (φ i y), H.pos (i - j) (φ j y)]
    exact fun y i j hi hj => le_antisymm (not_lt.1 (key y j i hj hi)) (not_lt.1 (key y i j hi hj))
  let f : Ω → ℝ≥0∞ := M.indicator 1
  have hfm : Measurable f := measurable_one.indicator hM
  have h1 : ∫⁻ x, f x * ∑' j, ENNReal.ofReal (w j x) ∂P ≠ ∞ := by
    have e1 : ∫⁻ x, f x * ∑' j, ENNReal.ofReal (w j x) ∂P = ∫⁻ y, ∑' j, f (φ j y) ∂P := by
      simp only [← ENNReal.tsum_mul_left]
      rw [lintegral_tsum (f := fun j x => f x * ENNReal.ofReal (w j x)) fun j =>
          (hfm.mul (H.measurable_weight j).ennreal_ofReal).aemeasurable,
        lintegral_tsum (f := fun j y => f (φ j y)) fun j => (hfm.comp (H.measurable j)).aemeasurable, ← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun j => ?_
      have := H.lintegral j (fun x => f x * ENNReal.ofReal (w (-j) x))
        (hfm.mul (H.measurable_weight (-j)).ennreal_ofReal)
      rw [Equiv.neg_apply, ← this]
      refine lintegral_congr fun x => ?_
      have h3 := H.weight_neg (-j) x
      rw [neg_neg] at h3
      rw [h3, mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 (H.pos j x)).le,
        inv_mul_cancel₀ (H.pos j x).ne', ENNReal.ofReal_one, mul_one]
    rw [e1]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, 1 ∂P) (by simp) (lintegral_mono fun y => ?_)
    by_cases h : ∃ i, φ i y ∈ M
    · obtain ⟨i, hi⟩ := h
      rw [tsum_eq_single i fun j hj => Set.indicator_of_notMem (fun h => hj (hone y j i h hi)) _]
      simp only [Set.indicator_of_mem hi, Pi.one_apply, le_refl]
    · push Not at h
      simp only [f, Set.indicator_of_notMem (h _), tsum_zero, zero_le]
  have h2 := ae_lt_top (hfm.mul (Measurable.tsum fun j =>
    (H.measurable_weight j).ennreal_ofReal)) h1
  have h3 : ∀ᵐ x ∂P, x ∈ M → Summable fun j => w j x := by
    filter_upwards [h2] with x hx hxM
    have h4 : ∑' j, ENNReal.ofReal (w j x) ≠ ∞ := by
      have : f x = 1 := Set.indicator_of_mem hxM _
      simpa [this] using hx.ne
    exact (ENNReal.summable_toReal h4).congr fun j => ENNReal.toReal_ofReal (H.pos j x).le
  filter_upwards [ae_all_iff.2 fun j => H.ae_comp h3 j] with x hx hfin
  -- the first index of largest weight
  have hF := hfin (1 / 2) (by norm_num)
  obtain ⟨m, hm1, hm2⟩ := Set.exists_max_image _ (fun j => w j x) hF
    ⟨0, by change (1 / 2 : ℝ) < w 0 x; rw [H.weight_zero]; norm_num⟩
  have hmax : ∀ j, w j x ≤ w m x := fun j => by
    by_cases hj : (1 / 2 : ℝ) < w j x
    · exact hm2 j hj
    · exact (not_lt.1 hj).trans (le_of_lt hm1)
  have hG : {j | w j x = w m x}.Finite := hF.subset fun j (hj : w j x = w m x) => by
    change _ < _; rw [hj]; exact hm1
  obtain ⟨n, hn1, hn2⟩ := Set.exists_min_image _ id hG ⟨m, rfl⟩
  have hn1 : w n x = w m x := hn1
  have hs := hx n ⟨fun j => ?_, fun j hj => ?_⟩
  · have : Summable fun j => w n x * w j (φ n x) := hs.mul_left _
    refine ((Equiv.addLeft n).summable_iff (f := fun j => w j x)).1 (this.congr fun j => ?_)
    exact (H.cocycle n j x).symm
  · have := hmax (n + j)
    rw [H.cocycle, ← hn1] at this
    exact (mul_le_iff_le_one_right (H.pos n x)).1 this
  · have := hmax (n + j)
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [H.cocycle, ← hn1] at this
      exact (mul_le_iff_le_one_right (H.pos n x)).1 this
    · have h5 := hn2 (n + j) (by
        change w (n + j) x = _; rw [H.cocycle, h, mul_one, hn1])
      simp only [id] at h5; omega

/-- **Ratio recurrence.** Almost every point has a summable cocycle, or returns to the given set at
arbitrarily late times with cocycle in `(r⁻¹, r)`. -/
theorem ae_summable_or_recurrent [IsFiniteMeasure P] (H : NonsingularFlow P φ w) {E : Set Ω}
    (hE : MeasurableSet E) {r : ℝ} (hr : 1 < r) :
    ∀ᵐ x ∂P, (Summable fun j => w j x) ∨
      (x ∈ E → ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ φ j x ∈ E ∧ r⁻¹ < w j x ∧ w j x < r) := by
  have h1 : ∀ᵐ x ∂P, ∀ (N k : ℕ), x ∈ exceptional φ w E N r →
      {j : ℤ | 1 / ((k : ℝ) + 1) < w j x}.Finite :=
    ae_all_iff.2 fun N => ae_all_iff.2 fun k => H.ae_finite hE N hr (by positivity)
  filter_upwards [h1, H.ae_summable_of_finite] with x h2 h3
  by_cases h : ∃ N, x ∈ exceptional φ w E N r
  · obtain ⟨N, hN⟩ := h
    refine .inl (h3 fun ε hε => ?_)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (h2 N k hN).subset fun j (hj : ε < w j x) => hk.trans hj
  · refine .inr fun hx N => ?_
    by_contra hc
    refine h ⟨N, hx, fun j hj h4 h5 => hc ⟨j.toNat, by omega, ?_⟩⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact ⟨h4, h5⟩

end NonsingularFlow

end MeasureTheory
