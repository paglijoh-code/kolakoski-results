/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Doob's `L²` maximal inequality for reverse martingale differences

Let `𝓕 0 ≥ 𝓕 1 ≥ …` be a decreasing sequence of σ-algebras, and let `ξ t ∈ L²` be
`𝓕 t`-measurable with `μ[ξ t | 𝓕 (t + 1)] = 0`. Then the tail sums `S a = ∑_{a ≤ t < M} ξ t`
satisfy

* `integral_sum_sq_eq`: `∫ (S n)² = ∑_{n ≤ t < M} ∫ (ξ t)²`;
* `integral_sup_sq_le`: `∫ (max_{n ≤ a ≤ M} |S a|)² ≤ 4 ∑_{n ≤ t < M} ∫ (ξ t)²`.

The proof of the maximal inequality is pathwise. With `s = |S a|`, `s' = |S (a + 1)|` and the
running maxima `m`, `m'`, one has `2 m s - m² ≥ 2 m' s' - m'² + 2 m' (s - s')`, and the last term
has nonnegative integral. Compare Acciaio, Beiglböck, Penkner, Schachermayer and Temme, *A
trajectorial interpretation of Doob's martingale inequalities*, Ann. Appl. Probab. 23 (2013).
-/

open MeasureTheory Finset

public section

namespace MeasureTheory.ReverseMaximal

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓕 : ℕ → MeasurableSpace Ω} {ξ : ℕ → Ω → ℝ} {M : ℕ}

/-- `ξ` is orthogonal to square integrable functions of the smaller σ-algebra. -/
lemma integral_mul_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ m0) {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (h0 : μ[f | m] =ᵐ[μ] 0) (hg : StronglyMeasurable[m] g)
    (hg2 : MemLp g 2 μ) : ∫ ω, g ω * f ω ∂μ = 0 := by
  have hint : Integrable (g * f) μ := hg2.integrable_mul hf
  have h1 := condExp_mul_of_stronglyMeasurable_left hg hint (hf.integrable one_le_two)
  have h2 : ∫ ω, (g * f) ω ∂μ = ∫ ω, (μ[g * f | m]) ω ∂μ := (integral_condExp hm).symm
  change ∫ ω, (g * f) ω ∂μ = 0
  rw [h2, integral_congr_ae h1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0] with ω h
  simp [h]

/-- Hypotheses: `ξ t`, `t < M`, are square integrable reverse martingale differences. -/
structure IsReverseDiff (μ : Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (ξ : ℕ → Ω → ℝ) (M : ℕ) :
    Prop where
  anti : Antitone 𝓕
  le : ∀ t, 𝓕 t ≤ m0
  meas : ∀ t < M, StronglyMeasurable[𝓕 t] (ξ t)
  memLp : ∀ t < M, MemLp (ξ t) 2 μ
  condExp_eq : ∀ t < M, μ[ξ t | 𝓕 (t + 1)] =ᵐ[μ] 0

namespace IsReverseDiff

omit [IsFiniteMeasure μ] in
lemma meas_sum (h : IsReverseDiff μ 𝓕 ξ M) (a : ℕ) :
    StronglyMeasurable[𝓕 a] fun ω => ∑ t ∈ Ico a M, ξ t ω := by
  refine Finset.stronglyMeasurable_fun_sum _ fun t ht => ?_
  rw [mem_Ico] at ht
  exact (h.meas t ht.2).mono (h.anti ht.1)

omit [IsFiniteMeasure μ] in
lemma memLp_sum (h : IsReverseDiff μ 𝓕 ξ M) (a : ℕ) :
    MemLp (fun ω => ∑ t ∈ Ico a M, ξ t ω) 2 μ :=
  memLp_finsetSum _ fun t ht => h.memLp t (mem_Ico.1 ht).2

/-- **Orthogonality.** The second moment of a tail sum is the sum of the second moments. -/
theorem integral_sum_sq_eq (h : IsReverseDiff μ 𝓕 ξ M) {n : ℕ} (hn : n ≤ M) :
    ∫ ω, (∑ t ∈ Ico n M, ξ t ω) ^ 2 ∂μ = ∑ t ∈ Ico n M, ∫ ω, ξ t ω ^ 2 ∂μ := by
  induction hn using Nat.decreasingInduction with
  | self => simp
  | of_succ a ha ih =>
      have e : ∀ ω, (∑ t ∈ Ico a M, ξ t ω) ^ 2 = ξ a ω ^ 2 +
          2 * ((∑ t ∈ Ico (a + 1) M, ξ t ω) * ξ a ω) + (∑ t ∈ Ico (a + 1) M, ξ t ω) ^ 2 := by
        intro ω; rw [sum_eq_sum_Ico_succ_bot ha]; ring
      have i1 := (h.memLp a ha).integrable_sq
      have i2 := (h.memLp_sum (a + 1)).integrable_sq
      have i3 : Integrable (fun ω => (∑ t ∈ Ico (a + 1) M, ξ t ω) * ξ a ω) μ :=
        (h.memLp_sum (a + 1)).integrable_mul (h.memLp a ha)
      simp_rw [e]
      rw [integral_add (f := fun ω => ξ a ω ^ 2 + 2 * ((∑ t ∈ Ico (a + 1) M, ξ t ω) * ξ a ω))
        (i1.add (i3.const_mul 2)) i2, integral_add i1 (i3.const_mul 2),
        integral_const_mul, integral_mul_eq_zero (h.le _) (h.memLp a ha) (h.condExp_eq a ha)
          (h.meas_sum (a + 1)) (h.memLp_sum (a + 1)), ih, sum_eq_sum_Ico_succ_bot ha]
      ring

/-- A square integrable majorant of the running maximum with the pathwise potential bound. -/
lemma exists_majorant (h : IsReverseDiff μ 𝓕 ξ M) {n : ℕ} (hn : n ≤ M) :
    ∃ m : Ω → ℝ, StronglyMeasurable[𝓕 n] m ∧ MemLp m 2 μ ∧ (∀ ω, 0 ≤ m ω) ∧
      (∀ a ∈ Icc n M, ∀ ω, |∑ t ∈ Ico a M, ξ t ω| ≤ m ω) ∧
      0 ≤ ∫ ω, (2 * (m ω * |∑ t ∈ Ico n M, ξ t ω|) - m ω ^ 2) ∂μ := by
  induction hn using Nat.decreasingInduction with
  | self =>
      refine ⟨fun _ => 0, stronglyMeasurable_const, MemLp.zero, fun _ => le_rfl, ?_, by simp⟩
      intro a ha ω
      rw [Icc_self, mem_singleton] at ha
      simp [ha]
  | of_succ a ha ih =>
      obtain ⟨m, hm, hm2, hm0, hmax, hint⟩ := ih
      set S : Ω → ℝ := fun ω => ∑ t ∈ Ico a M, ξ t ω with hS
      set S' : Ω → ℝ := fun ω => ∑ t ∈ Ico (a + 1) M, ξ t ω with hS'
      have hSS : ∀ ω, S ω = S' ω + ξ a ω := fun ω => by
        simp only [hS, hS']; rw [sum_eq_sum_Ico_succ_bot ha, add_comm]
      have mS : StronglyMeasurable[𝓕 a] S := h.meas_sum a
      have mS' : StronglyMeasurable[𝓕 (a + 1)] S' := h.meas_sum (a + 1)
      have LS : MemLp S 2 μ := h.memLp_sum a
      have LS' : MemLp S' 2 μ := h.memLp_sum (a + 1)
      have aS : MemLp (fun ω => |S ω|) 2 μ := LS.abs
      have aS' : MemLp (fun ω => |S' ω|) 2 μ := LS'.abs
      -- the sign of `S'`
      set σ : Ω → ℝ := fun ω => if 0 ≤ S' ω then 1 else -1 with hσ
      have mσ : StronglyMeasurable[𝓕 (a + 1)] σ :=
        StronglyMeasurable.ite (measurableSet_le measurable_const mS'.measurable)
          stronglyMeasurable_const stronglyMeasurable_const
      have bσ : ∀ ω, |σ ω| = 1 := fun ω => by simp only [hσ]; split_ifs <;> simp
      have mg : StronglyMeasurable[𝓕 (a + 1)] fun ω => m ω * σ ω := hm.mul mσ
      have Lg : MemLp (fun ω => m ω * σ ω) 2 μ :=
        hm2.of_le (mg.mono (h.le _)).aestronglyMeasurable (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul, bσ, mul_one, Real.norm_eq_abs])
      have key := integral_mul_eq_zero (h.le _) (h.memLp a ha) (h.condExp_eq a ha) mg Lg
      have hm2' : MemLp (fun ω => max (m ω) |S ω|) 2 μ := hm2.sup aS
      refine ⟨fun ω => max (m ω) |S ω|, ?_, hm2', fun ω => le_max_of_le_left (hm0 ω),
        ?_, ?_⟩
      · let _ : MeasurableSpace Ω := 𝓕 a
        exact StronglyMeasurable.sup (hm.mono (h.anti a.le_succ))
          (continuous_abs.comp_stronglyMeasurable mS)
      · intro b hb ω
        rw [mem_Icc] at hb
        rcases hb.1.eq_or_lt with rfl | hlt
        · exact le_max_right _ _
        · exact (hmax b (mem_Icc.2 ⟨hlt, hb.2⟩) ω).trans (le_max_left _ _)
      · have i1 : Integrable (fun ω => 2 * (m ω * |S' ω|) - m ω ^ 2) μ :=
          ((hm2.integrable_mul aS').const_mul 2).sub hm2.integrable_sq
        have i2 : Integrable (fun ω => 2 * (m ω * σ ω * ξ a ω)) μ :=
          (Lg.integrable_mul (h.memLp a ha)).const_mul 2
        have i3 : Integrable (fun ω => 2 * (max (m ω) |S ω| * |S ω|) - max (m ω) |S ω| ^ 2) μ :=
          ((hm2'.integrable_mul aS).const_mul 2).sub hm2'.integrable_sq
        have hle : ∀ ω, (2 * (m ω * |S' ω|) - m ω ^ 2) + 2 * (m ω * σ ω * ξ a ω) ≤
            2 * (max (m ω) |S ω| * |S ω|) - max (m ω) |S ω| ^ 2 := by
          intro ω
          have h1 : |S' ω| + σ ω * ξ a ω ≤ |S ω| := by
            have : |S' ω| = σ ω * S' ω := by
              simp only [hσ]; split_ifs with h0
              · rw [abs_of_nonneg h0, one_mul]
              · rw [abs_of_neg (not_le.1 h0)]; ring
            rw [this, ← mul_add, ← hSS]
            calc σ ω * S ω ≤ |σ ω * S ω| := le_abs_self _
              _ = |S ω| := by rw [abs_mul, bσ, one_mul]
          have h2 := mul_le_mul_of_nonneg_left h1 (hm0 ω)
          rcases le_total (|S ω|) (m ω) with h3 | h3
          · rw [max_eq_left h3]; nlinarith
          · rw [max_eq_right h3]; nlinarith [sq_nonneg (|S ω| - m ω)]
        have := integral_mono (i1.add i2) i3 hle
        simp only [Pi.add_apply] at this
        rw [integral_add i1 i2, integral_const_mul, key] at this
        linarith

/-- **Doob's `L²` maximal inequality for reverse martingale differences**, with a square integrable
majorant of the maximum. -/
theorem exists_max_bound (h : IsReverseDiff μ 𝓕 ξ M) {n : ℕ} (hn : n ≤ M) :
    ∃ m : Ω → ℝ, MemLp m 2 μ ∧ (∀ ω, 0 ≤ m ω) ∧
      (∀ a ∈ Icc n M, ∀ ω, |∑ t ∈ Ico a M, ξ t ω| ≤ m ω) ∧
      ∫ ω, m ω ^ 2 ∂μ ≤ 4 * ∑ t ∈ Ico n M, ∫ ω, ξ t ω ^ 2 ∂μ := by
  obtain ⟨m, -, hm2, hm0, hmax, hint⟩ := h.exists_majorant hn
  refine ⟨m, hm2, hm0, hmax, ?_⟩
  rw [← h.integral_sum_sq_eq hn]
  have LS := h.memLp_sum n
  have i1 := hm2.integrable_sq
  have i2 := LS.integrable_sq
  have i3 : Integrable (fun ω => 2 * (m ω * |∑ t ∈ Ico n M, ξ t ω|) - m ω ^ 2) μ :=
    ((hm2.integrable_mul LS.abs).const_mul 2).sub i1
  have hle : ∀ ω, (2 * (m ω * |∑ t ∈ Ico n M, ξ t ω|) - m ω ^ 2) ≤
      2 * (∑ t ∈ Ico n M, ξ t ω) ^ 2 - m ω ^ 2 / 2 := by
    intro ω
    have := sq_abs (∑ t ∈ Ico n M, ξ t ω)
    nlinarith [sq_nonneg (m ω - 2 * |∑ t ∈ Ico n M, ξ t ω|)]
  have := integral_mono i3 ((i2.const_mul 2).sub (i1.div_const 2)) hle
  simp only [Pi.sub_apply] at this
  rw [integral_sub (i2.const_mul 2) (i1.div_const 2), integral_const_mul, integral_div] at this
  linarith

/-- **Doob's `L²` maximal inequality for reverse martingale differences.** -/
theorem integral_sup_sq_le (h : IsReverseDiff μ 𝓕 ξ M) {n : ℕ} (hn : n ≤ M) :
    ∫ ω, ((Icc n M).sup' (nonempty_Icc.2 hn) fun a => |∑ t ∈ Ico a M, ξ t ω|) ^ 2 ∂μ ≤
      4 * ∑ t ∈ Ico n M, ∫ ω, ξ t ω ^ 2 ∂μ := by
  obtain ⟨m, hm2, hm0, hmax, hint⟩ := h.exists_max_bound hn
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hm2.integrable_sq
    (ae_of_all _ fun ω => ?_)).trans hint
  refine pow_le_pow_left₀ ?_ (sup'_le _ _ fun a ha => hmax a ha ω) 2
  exact (abs_nonneg _).trans (le_sup' (fun a => |∑ t ∈ Ico a M, ξ t ω|) (left_mem_Icc.2 hn))

end IsReverseDiff

end MeasureTheory.ReverseMaximal

end
