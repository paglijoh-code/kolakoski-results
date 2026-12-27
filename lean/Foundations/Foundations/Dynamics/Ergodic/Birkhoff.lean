/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Birkhoff's pointwise ergodic theorem for ergodic maps

* `Ergodic.ae_tendsto_birkhoffAverage`: for an ergodic measure-preserving map of a probability
  space and an integrable real function `g`, the Birkhoff averages of `g` converge almost
  everywhere to `∫ g`.

The proof applies Mathlib's maximal ergodic theorem (`setIntegral_birkhoffSumSup_nonneg`) to
`g - b` for `b > ∫ g`. The set where some `c > b` is exceeded infinitely often by the averages is
invariant, so it is null or conull, and it cannot be conull.
-/

public section

open MeasureTheory Filter Topology Set

namespace Ergodic

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → α} {g : α → ℝ}

/-- Points whose Birkhoff averages exceed some rational `c > b` infinitely often. -/
private def exceed (f : α → α) (g : α → ℝ) (b : ℝ) : Set α :=
  {x | ∃ c : ℚ, b < c ∧ ∃ᶠ n : ℕ in atTop, (c : ℝ) * n < birkhoffSum f g n x}

private lemma exceed_invariant (f : α → α) (g : α → ℝ) (b : ℝ) :
    f ⁻¹' exceed f g b = exceed f g b := by
  ext x
  have key : ∀ (c c' : ℝ) (d : ℝ), c' < c → ∀ᶠ n : ℕ in atTop, c' * n + d ≤ c * n := by
    intro c c' d h
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (d / (c - c'))]
      with n hn
    rw [div_le_iff₀ (sub_pos.2 h)] at hn; linarith
  constructor
  · rintro ⟨c, hbc, hc⟩
    obtain ⟨c', h1, h2⟩ := exists_rat_btwn hbc
    refine ⟨c', h1, ?_⟩
    have : ∃ᶠ n : ℕ in atTop, (c' : ℝ) * (n + 1 : ℕ) < birkhoffSum f g (n + 1) x := by
      refine (hc.and_eventually (key c c' (c' - g x) h2)).mono fun n ⟨h3, h4⟩ => ?_
      rw [birkhoffSum_succ', Pi.add_apply, Function.comp_apply]; push_cast; linarith
    exact (tendsto_add_atTop_nat 1).frequently this
  · rintro ⟨c, hbc, hc⟩
    obtain ⟨c', h1, h2⟩ := exists_rat_btwn hbc
    refine ⟨c', h1, ?_⟩
    have : ∃ᶠ n : ℕ in atTop, (c : ℝ) * (n + 1 : ℕ) < birkhoffSum f g (n + 1) x := by
      rw [frequently_atTop] at hc ⊢
      intro a
      obtain ⟨m, hm, h⟩ := hc (a + 1)
      exact ⟨m - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
    refine (this.and_eventually (key c c' (g x - c) h2)).mono fun n ⟨h3, h4⟩ => ?_
    rw [birkhoffSum_succ', Pi.add_apply, Function.comp_apply] at h3; push_cast at h3; linarith

variable [IsProbabilityMeasure μ]

/-- Almost surely the Birkhoff averages are eventually at most `b`, for every `b > ∫ g`. -/
private lemma ae_not_exceed (hf : Ergodic f μ) (hg : Integrable g μ) {b : ℝ}
    (hb : ∫ x, g x ∂μ < b) : ∀ᵐ x ∂μ, x ∉ exceed f g b := by
  have hm : NullMeasurableSet (exceed f g b) μ := by
    have e : exceed f g b = ⋃ c : ℚ, ⋃ _ : b < c, ⋂ N : ℕ, ⋃ n : ℕ, ⋃ _ : N ≤ n,
        {x | (c : ℝ) * n < birkhoffSum f g n x} := by
      ext x; simp [exceed, frequently_atTop]
    rw [e]
    refine .iUnion fun c => .iUnion fun _ => .iInter fun N => .iUnion fun n => .iUnion fun _ => ?_
    exact nullMeasurableSet_lt aemeasurable_const
      (integrable_birkhoffSum hf.toMeasurePreserving hg).aemeasurable
  rcases hf.ae_empty_or_univ hm (by rw [exceed_invariant]) with h | h
  · filter_upwards [h] with x hx hx'
    exact hx.1 hx'
  · exfalso
    have hsub : exceed f g b ⊆ {x | 0 < birkhoffSumSup f (g - fun _ => b) x} := by
      rintro x ⟨c, hbc, hc⟩
      obtain ⟨n, hn1, hn⟩ := (hc.and_eventually (eventually_ge_atTop 0)).exists
      rw [Set.mem_ofPred_eq, birkhoffSumSup, lt_iSup_iff]
      refine ⟨n, ?_⟩
      have h2 : birkhoffSum f (g - fun _ => b) n x = birkhoffSum f g n x - n * b := by
        simp [birkhoffSum, Finset.sum_sub_distrib]
      rw [h2]
      have h3 : b * n ≤ c * n := mul_le_mul_of_nonneg_right hbc.le (Nat.cast_nonneg n)
      exact_mod_cast (by linarith : (0 : ℝ) < birkhoffSum f g n x - n * b)
    have h1 := setIntegral_birkhoffSumSup_nonneg μ hf.toMeasurePreserving
      (hg.sub (integrable_const b))
    have h2 : ({x | 0 < birkhoffSumSup f (g - fun _ => b) x} : Set α) =ᵐ[μ] univ :=
      eventuallyEqSet_univ.2 (mem_of_superset (eventuallyEqSet_univ.1 h) hsub)
    rw [setIntegral_congr_set h2, setIntegral_univ, integral_sub' hg (integrable_const b)] at h1
    simp at h1; linarith

/-- **Birkhoff's pointwise ergodic theorem**, for ergodic maps: the Birkhoff averages of an
integrable function converge almost everywhere to its integral. -/
theorem ae_tendsto_birkhoffAverage (hf : Ergodic f μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have h1 : ∀ᵐ x ∂μ, ∀ q : ℚ, ∫ y, g y ∂μ < q → x ∉ exceed f g q :=
    ae_all_iff.2 fun q => by
      by_cases h : ∫ y, g y ∂μ < q
      · filter_upwards [ae_not_exceed hf hg h] with x hx _ using hx
      · exact .of_forall fun x h' => absurd h' h
  have h2 : ∀ᵐ x ∂μ, ∀ q : ℚ, ∫ y, (-g) y ∂μ < q → x ∉ exceed f (-g) q :=
    ae_all_iff.2 fun q => by
      by_cases h : ∫ y, (-g) y ∂μ < q
      · filter_upwards [ae_not_exceed hf hg.neg h] with x hx _ using hx
      · exact .of_forall fun x h' => absurd h' h
  -- a one-sided bound from the exceedance sets
  have key : ∀ (u : α → ℝ) (x : α), (∀ q : ℚ, ∫ y, u y ∂μ < q → x ∉ exceed f u q) →
      ∀ b, ∫ y, u y ∂μ < b → ∀ᶠ n in atTop, birkhoffAverage ℝ f u n x < b := by
    intro u x h b hb
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hb
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn hq2
    have h3 : ¬ ∃ᶠ n : ℕ in atTop, (c : ℝ) * n < birkhoffSum f u n x := fun h4 =>
      h q hq1 ⟨c, hc1, h4⟩
    rw [not_frequently] at h3
    filter_upwards [h3, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    refine lt_of_le_of_lt ?_ hc2
    rw [birkhoffAverage, smul_eq_mul, inv_mul_le_iff₀ hn']
    linarith [not_lt.1 hn]
  filter_upwards [h1, h2] with x hx1 hx2
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => key g x hx1 b hb⟩
  have := key (-g) x hx2 (-a) (by simpa [integral_neg] using ha)
  filter_upwards [this] with n hn
  have h4 : birkhoffAverage ℝ f (-g) n x = -birkhoffAverage ℝ f g n x := by
    simp [birkhoffAverage, birkhoffSum]
  rw [h4] at hn; linarith

end Ergodic
