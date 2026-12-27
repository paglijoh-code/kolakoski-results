/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# `L¹` distance of decreasing functions through their distribution functions

Let `f, F : ℝ → ℝ` be nonnegative on `[0, ∞)` and inverse to each other in the sense that
`t < f x ↔ x < F t` for `x, t ≥ 0` (`IsRearr f F`). Then `f` is the decreasing rearrangement of any
function with distribution function `F`. For two such pairs

`∫₀^∞ |f - g| dx = ∫₀^∞ |F - G| dt` (`lintegral_enorm_sub_eq`),

because both sides are the area of the region between the graphs. The inequality
`‖f* - g*‖₁ ≤ ‖f - g‖₁` for rearrangements follows by integrating
`|μ{f > t} - μ{g > t}| ≤ μ({f > t} ∆ {g > t})`.
-/

open MeasureTheory Set
open scoped ENNReal

public section

namespace MeasureTheory

/-- `f` is nonnegative on `[0, ∞)`, measurable, and `t < f x ↔ x < F t` there. -/
structure IsRearr (f F : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  nonneg' : ∀ t, 0 ≤ t → 0 ≤ F t
  lt_iff : ∀ x t, 0 ≤ x → 0 ≤ t → (t < f x ↔ x < F t)

lemma volume_between {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume {t : ℝ | 0 ≤ t ∧ ¬ (t < a ↔ t < b)} = ‖a - b‖ₑ := by
  wlog h : a ≤ b generalizing a b
  · have := this hb ha (le_of_not_ge h)
    rw [eNorm_sub_rev, ← this]; congr 1; ext t
    simp only [mem_ofPred_eq]; tauto
  have : {t : ℝ | 0 ≤ t ∧ ¬ (t < a ↔ t < b)} = Ico a b := by
    ext t; simp only [mem_ofPred_eq, mem_Ico]
    constructor
    · rintro ⟨-, h2⟩
      by_cases h3 : t < a
      · exact absurd ⟨fun _ => h3.trans_le h, fun _ => h3⟩ h2
      · refine ⟨not_lt.mp h3, ?_⟩
        by_contra h4; exact h2 ⟨fun h5 => absurd h5 h3, fun h5 => absurd h5 h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨ha.trans h1, fun h3 => absurd (h3.mpr h2) (not_lt.mpr h1)⟩
  rw [this, Real.volume_Ico, Real.eNorm_eq_ofReal_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr h)]

/-- The area between two graphs, computed in the two directions. -/
theorem lintegral_enorm_sub_eq {f g F G : ℝ → ℝ} (hf : IsRearr f F) (hg : IsRearr g G) :
    ∫⁻ x in Ici (0 : ℝ), ‖f x - g x‖ₑ = ∫⁻ t in Ici (0 : ℝ), ‖F t - G t‖ₑ := by
  let R : Set (ℝ × ℝ) := {p | (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ ¬ (p.2 < f p.1 ↔ p.2 < g p.1)}
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 < f p.1} :=
    measurableSet_lt measurable_snd (hf.meas.comp measurable_fst)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < g p.1} :=
    measurableSet_lt measurable_snd (hg.meas.comp measurable_fst)
  have hR : MeasurableSet R :=
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)).inter (h1.iff h2).compl
  have e1 := Measure.prod_apply (μ := volume) (ν := volume) hR
  have e2 := Measure.prod_apply_symm (μ := volume) (ν := volume) hR
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
  trans (volume.prod volume) R
  · rw [e1]; refine lintegral_congr fun x => ?_
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (mem_Ici.mpr hx), ← volume_between (hf.nonneg x hx) (hg.nonneg x hx)]
      congr 1; ext t; simp [R, hx]
    · rw [indicator_of_notMem (by simpa using hx)]
      symm; convert measure_empty (μ := (volume : Measure ℝ)); ext t; simp [R, hx]
  · rw [e2]; refine lintegral_congr fun t => ?_
    by_cases ht : 0 ≤ t
    · rw [indicator_of_mem (mem_Ici.mpr ht), ← volume_between (hf.nonneg' t ht) (hg.nonneg' t ht)]
      congr 1; ext x
      simp only [R, mem_preimage, mem_ofPred_eq, ht, and_true]
      refine and_congr_right fun hx => ?_
      rw [hf.lt_iff x t hx ht, hg.lt_iff x t hx ht]
    · rw [indicator_of_notMem (by simpa using ht)]
      convert measure_empty (μ := (volume : Measure ℝ)); ext x; simp [R, ht]

/-- Dilation: if `f` rearranges `F`, then `x ↦ s⁻¹ f (x / s)` rearranges `t ↦ s F (s t)`. -/
theorem IsRearr.dilate {f F : ℝ → ℝ} (hf : IsRearr f F) {s : ℝ} (hs : 0 < s) :
    IsRearr (fun x => s⁻¹ * f (x / s)) (fun t => s * F (s * t)) where
  meas := (hf.meas.comp (measurable_id.div_const s)).const_mul _
  nonneg x hx := mul_nonneg (inv_nonneg.mpr hs.le) (hf.nonneg _ (by positivity))
  nonneg' t ht := mul_nonneg hs.le (hf.nonneg' _ (by positivity))
  lt_iff x t hx ht := by
    rw [lt_inv_mul_iff₀ hs, hf.lt_iff _ _ (by positivity) (by positivity), div_lt_iff₀' hs]

end MeasureTheory
