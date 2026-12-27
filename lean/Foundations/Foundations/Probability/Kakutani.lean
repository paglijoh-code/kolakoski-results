/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Kakutani's dichotomy for products of measures on a finite alphabet

Let `μ i` and `ν i` be probability measures on a finite type `α` that charge every point, and let
`ρ i = ∑ a, √(μ i {a} ν i {a})` be their Hellinger affinities. For the infinite products
`P = ⨂ μ i` and `Q = ⨂ ν i` on `ℕ → α` (Kakutani 1948):

* if `∑ (1 - ρ i) < ∞`, then `Q ≪ P` (`absolutelyContinuous_of_summable`);
* if `∑ (1 - ρ i) = ∞`, then `P ⟂ₘ Q` (`mutuallySingular_of_not_summable`).

`∑ (1 - ρ i) < ∞` is the same as `∏ ρ i > 0`. The proof works with finite sums over words on
finitely many coordinates. Write `w`, `f` and `g` for the word weight under `P`, the likelihood
ratio `√(dQ/dP)` on a finite window, and the ratio on its first coordinates.

* For the singular half, the sets `{f ≥ 1}` have `P`-mass and complementary `Q`-mass at most the
  finite affinity `∏ ρ i`. Borel–Cantelli finishes.
* For the absolutely continuous half, `√Q(C) ≤ K √P(C) + √(2 - 2 ∏_{i ≥ m} ρ i)` for every cylinder
  `C`, by Minkowski's inequality for `f = g + (f - g)`. Then approximate a measurable set by
  cylinders (`exists_measure_symmDiff_lt_of_generateFrom_isSetRing`).

No Radon–Nikodym derivatives and no martingales are needed.
-/

@[expose] public section

open Finset Real MeasureTheory
open scoped symmDiff

namespace Kakutani

section Algebra

variable {ι : Type*}

/-- Minkowski's inequality for a weighted finite sum. -/
theorem sqrt_sum_add_sq_le (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    √(∑ i ∈ s, w i * (a i + b i) ^ 2) ≤
      √(∑ i ∈ s, w i * a i ^ 2) + √(∑ i ∈ s, w i * b i ^ 2) := by
  set A := ∑ i ∈ s, w i * a i ^ 2
  set B := ∑ i ∈ s, w i * b i ^ 2
  have hA : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hB : 0 ≤ B := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs : (∑ i ∈ s, w i * a i * b i) ^ 2 ≤ A * B := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * a i) (fun i => √(w i) * b i)
    have e : ∀ i ∈ s, √(w i) * a i * (√(w i) * b i) = w i * a i * b i := fun i hi => by
      have := Real.mul_self_sqrt (hw i hi)
      linear_combination a i * b i * this
    have ea : ∀ i ∈ s, (√(w i) * a i) ^ 2 = w i * a i ^ 2 := fun i hi => by
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have eb : ∀ i ∈ s, (√(w i) * b i) ^ 2 = w i * b i ^ 2 := fun i hi => by
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [sum_congr rfl e, sum_congr rfl ea, sum_congr rfl eb] at h
  have hab : ∑ i ∈ s, w i * a i * b i ≤ √A * √B := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ i ∈ s, w i * (a i + b i) ^ 2 = A + 2 * ∑ i ∈ s, w i * a i * b i + B := by
    simp only [A, B, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hexp]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hA
  have h2 := Real.sq_sqrt hB
  nlinarith

/-- `1 - ∏ (1 - x i) ≤ ∑ x i` for `x i ∈ [0, 1]`. -/
theorem one_sub_prod_le_sum (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∏ i ∈ s, (1 - x i) ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have hp0 : 0 ≤ ∏ i ∈ s, (1 - x i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hp1 : ∏ i ∈ s, (1 - x i) ≤ 1 :=
      prod_le_one₀ (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
        fun i hi => by linarith [h0 i (mem_insert_of_mem hi)]
    have := h0 j (mem_insert_self j s)
    nlinarith

end Algebra

section Words

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α]

/-- The Hellinger affinity `∑ a, √(m a v a)` of two weight vectors. -/
noncomputable def affinity (m v : α → ℝ) : ℝ := ∑ a, √(m a * v a)

/-- The likelihood ratio `√(v a / m a)`. -/
noncomputable def ratio (m v : α → ℝ) (a : α) : ℝ := √(v a / m a)

variable {m v : α → ℝ}

omit [Fintype α] in
theorem mul_ratio (hm : ∀ a, 0 < m a) (a : α) : m a * ratio m v a = √(m a * v a) := by
  unfold ratio
  rw [← Real.sqrt_sq (hm a).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hm a).le]
  congr 1
  field_simp [(hm a).ne']

omit [Fintype α] in
theorem mul_ratio_sq (hm : ∀ a, 0 < m a) (hv : ∀ a, 0 ≤ v a) (a : α) :
    m a * ratio m v a ^ 2 = v a := by
  unfold ratio
  rw [Real.sq_sqrt (div_nonneg (hv a) (hm a).le)]
  field_simp [(hm a).ne']

theorem affinity_nonneg : 0 ≤ affinity m v := sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem affinity_le_one (hm : ∀ a, 0 ≤ m a) (hv : ∀ a, 0 ≤ v a) (hm1 : ∑ a, m a = 1)
    (hv1 : ∑ a, v a = 1) : affinity m v ≤ 1 := by
  have h : ∀ a, √(m a * v a) ≤ (m a + v a) / 2 := fun a => by
    rw [Real.sqrt_le_left (by linarith [hm a, hv a])]
    nlinarith [sq_nonneg (m a - v a)]
  calc affinity m v ≤ ∑ a, (m a + v a) / 2 := sum_le_sum fun a _ => h a
    _ = 1 := by rw [← sum_div, sum_add_distrib, hm1, hv1]; norm_num

end Words

section Product

variable {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α]
variable {m v : J → α → ℝ}

/-- The likelihood ratio of a word, `∏ j, √(v j (y j) / m j (y j))`. -/
noncomputable def wordRatio (m v : J → α → ℝ) (y : J → α) : ℝ :=
  ∏ j, ratio (m j) (v j) (y j)

omit [DecidableEq J] [Fintype α] in
theorem wordRatio_nonneg (y : J → α) : 0 ≤ wordRatio m v y :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

omit [DecidableEq J] [Fintype α] in
theorem prod_v_eq (hm : ∀ j a, 0 < m j a) (hv : ∀ j a, 0 ≤ v j a) (y : J → α) :
    ∏ j, v j (y j) = (∏ j, m j (y j)) * wordRatio m v y ^ 2 := by
  unfold wordRatio
  rw [← prod_pow, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => (mul_ratio_sq (hm j) (hv j) (y j)).symm

theorem sum_weight_mul_wordRatio (hm : ∀ j a, 0 < m j a) :
    ∑ y : J → α, (∏ j, m j (y j)) * wordRatio m v y = ∏ j, affinity (m j) (v j) := by
  unfold wordRatio affinity
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => mul_ratio (hm j) (y j)

/-- The singular half on a finite window: `{f ≥ 1}` has weight at most `∏ ρ j`. -/
theorem sum_weight_ge_one_le (hm : ∀ j a, 0 < m j a) :
    ∑ y ∈ univ.filter (fun y => 1 ≤ wordRatio m v y), ∏ j, m j (y j) ≤
      ∏ j, affinity (m j) (v j) := by
  rw [← sum_weight_mul_wordRatio hm, sum_filter]
  refine sum_le_sum fun y _ => ?_
  have hw : 0 ≤ ∏ j, m j (y j) := prod_nonneg fun j _ => (hm j _).le
  split_ifs with h
  · exact le_mul_of_one_le_right hw h
  · exact mul_nonneg hw (wordRatio_nonneg y)

/-- The singular half on a finite window: `{f < 1}` has `Q`-weight at most `∏ ρ j`. -/
theorem sum_v_lt_one_le (hm : ∀ j a, 0 < m j a) (hv : ∀ j a, 0 ≤ v j a) :
    ∑ y ∈ univ.filter (fun y => ¬ 1 ≤ wordRatio m v y), ∏ j, v j (y j) ≤
      ∏ j, affinity (m j) (v j) := by
  rw [← sum_weight_mul_wordRatio hm, sum_filter]
  refine sum_le_sum fun y _ => ?_
  have hw : 0 ≤ ∏ j, m j (y j) := prod_nonneg fun j _ => (hm j _).le
  have hf := wordRatio_nonneg (m := m) (v := v) y
  rw [prod_v_eq hm hv]
  split_ifs with h
  · exact mul_nonneg hw hf
  · push Not at h
    exact mul_le_mul_of_nonneg_left (by nlinarith) hw

/-- The absolutely continuous half on a finite window. For any set `S` of words and any set `E`
of early coordinates, `√Q(S) ≤ K √P(S) + √(2 - 2 ∏_{j ∉ E} ρ j)`, where
`K = ∏_{j ∈ E} (1 + ∑ a, ratio)` bounds the ratio on the early coordinates. -/
theorem sqrt_sum_v_le (hm : ∀ j a, 0 < m j a) (hv : ∀ j a, 0 ≤ v j a)
    (hm1 : ∀ j, ∑ a, m j a = 1) (hv1 : ∀ j, ∑ a, v j a = 1) (E : J → Prop) [DecidablePred E]
    (S : Finset (J → α)) :
    √(∑ y ∈ S, ∏ j, v j (y j)) ≤
      (∏ j ∈ univ.filter E, (1 + ∑ a, ratio (m j) (v j) a)) * √(∑ y ∈ S, ∏ j, m j (y j)) +
        √(2 - 2 * ∏ j ∈ univ.filter (fun j => ¬ E j), affinity (m j) (v j)) := by
  set w : (J → α) → ℝ := fun y => ∏ j, m j (y j) with hwdef
  set f := wordRatio m v
  set g : (J → α) → ℝ := fun y => ∏ j, if E j then ratio (m j) (v j) (y j) else 1 with hgdef
  set K := ∏ j ∈ univ.filter E, (1 + ∑ a, ratio (m j) (v j) a)
  have hw : ∀ y, 0 ≤ w y := fun y => prod_nonneg fun j _ => (hm j _).le
  have hg0 : ∀ y, 0 ≤ g y := fun y => prod_nonneg fun j _ => by
    split_ifs
    · exact Real.sqrt_nonneg _
    · exact zero_le_one
  have hgK : ∀ y, g y ≤ K := fun y => by
    simp only [g, K]
    rw [prod_filter]
    refine prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
    · split_ifs
      · exact Real.sqrt_nonneg _
      · exact zero_le_one
    · split_ifs
      · have := single_le_sum (f := fun a => ratio (m j) (v j) a)
          (fun a _ => Real.sqrt_nonneg _) (mem_univ (y j))
        linarith
      · exact le_rfl
  -- the three global sums
  have hff : ∑ y, w y * f y ^ 2 = 1 := by
    have : ∀ y, w y * f y ^ 2 = ∏ j, v j (y j) := fun y => (prod_v_eq hm hv y).symm
    simp_rw [this]
    rw [← Fintype.prod_sum (fun j a => v j a)]
    simp [hv1]
  have hgg : ∑ y, w y * g y ^ 2 = 1 := by
    have : ∀ y, w y * g y ^ 2 =
        ∏ j, (m j (y j) * (if E j then ratio (m j) (v j) (y j) else 1) ^ 2) := fun y => by
      rw [prod_mul_distrib, prod_pow]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun j a => m j a * (if E j then ratio (m j) (v j) a else 1) ^ 2)]
    refine prod_eq_one fun j _ => ?_
    split_ifs
    · simp_rw [mul_ratio_sq (hm j) (hv j)]
      exact hv1 j
    · simpa using hm1 j
  have hfg : ∑ y, w y * f y * g y = ∏ j ∈ univ.filter (fun j => ¬ E j), affinity (m j) (v j) := by
    have : ∀ y, w y * f y * g y = ∏ j, (m j (y j) * ratio (m j) (v j) (y j) *
        (if E j then ratio (m j) (v j) (y j) else 1)) := fun y => by
      simp only [w, f, g, wordRatio]
      rw [prod_mul_distrib, prod_mul_distrib]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun j a => m j a * ratio (m j) (v j) a *
      (if E j then ratio (m j) (v j) a else 1)), prod_filter]
    refine prod_congr rfl fun j _ => ?_
    split_ifs
    · simp_rw [mul_assoc, ← sq, mul_ratio_sq (hm j) (hv j)]
      exact hv1 j
    · simp_rw [mul_one, mul_ratio (hm j)]
      rfl
  -- Minkowski on `S` for `f = g + (f - g)`
  have hmink := sqrt_sum_add_sq_le S w g (fun y => f y - g y) fun y _ => hw y
  simp only [add_sub_cancel] at hmink
  have hv' : ∑ y ∈ S, ∏ j, v j (y j) = ∑ y ∈ S, w y * f y ^ 2 :=
    sum_congr rfl fun y _ => prod_v_eq hm hv y
  rw [hv']
  refine hmink.trans (add_le_add ?_ ?_)
  · have : ∑ y ∈ S, w y * g y ^ 2 ≤ K ^ 2 * ∑ y ∈ S, w y := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      have := pow_le_pow_left₀ (hg0 y) (hgK y) 2
      nlinarith [hw y]
    have hK : 0 ≤ K := prod_nonneg fun j _ =>
      add_nonneg zero_le_one (sum_nonneg fun a _ => Real.sqrt_nonneg _)
    calc √(∑ y ∈ S, w y * g y ^ 2) ≤ √(K ^ 2 * ∑ y ∈ S, w y) := Real.sqrt_le_sqrt this
      _ = K * √(∑ y ∈ S, w y) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
  · refine Real.sqrt_le_sqrt ?_
    calc ∑ y ∈ S, w y * (f y - g y) ^ 2 ≤ ∑ y, w y * (f y - g y) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ =>
            mul_nonneg (hw y) (sq_nonneg _)
      _ = ∑ y, w y * f y ^ 2 - 2 * ∑ y, w y * f y * g y + ∑ y, w y * g y ^ 2 := by
          simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          ring
      _ = _ := by rw [hff, hgg, hfg]; ring

end Product

section Measure

open Filter Topology

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The mass of a point, as a real number. -/
noncomputable def mass (μ : Measure α) (a : α) : ℝ := (μ {a}).toReal

/-- The Hellinger affinity `∑ a, √(μ {a} ν {a})` of two measures on a finite type. -/
noncomputable def hellinger (μ ν : Measure α) : ℝ := affinity (mass μ) (mass ν)

omit [Fintype α] [MeasurableSingletonClass α] in
theorem mass_nonneg (μ : Measure α) (a : α) : 0 ≤ mass μ a := ENNReal.toReal_nonneg

omit [Fintype α] [MeasurableSingletonClass α] in
theorem mass_pos (μ : Measure α) [IsFiniteMeasure μ] {a : α} (h : μ {a} ≠ 0) :
    0 < mass μ a :=
  ENNReal.toReal_pos h (measure_ne_top μ _)

theorem sum_mass (μ : Measure α) [IsProbabilityMeasure μ] : ∑ a, mass μ a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum fun a _ => measure_ne_top μ _, sum_measure_singleton]
  simp

omit [MeasurableSingletonClass α] in
theorem hellinger_nonneg (μ ν : Measure α) : 0 ≤ hellinger μ ν := affinity_nonneg

theorem hellinger_le_one (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellinger μ ν ≤ 1 :=
  affinity_le_one (mass_nonneg μ) (mass_nonneg ν) (sum_mass μ) (sum_mass ν)

variable (μ ν : ℕ → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

omit [Fintype α] in
/-- The mass of a cylinder over a set of words, as a finite sum. -/
theorem infinitePi_cylinder_toReal (s : Finset ℕ) (T : Finset (s → α)) :
    (Measure.infinitePi μ (cylinder s (T : Set (s → α)))).toReal =
      ∑ y ∈ T, ∏ j : s, mass (μ j) (y j) := by
  rw [Measure.infinitePi_cylinder _ T.measurableSet, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
  refine sum_congr rfl fun y _ => ?_
  rw [← Set.univ_pi_singleton, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- If `∑ (1 - ρ i) = ∞`, the finite affinities `∏_{i < n} ρ i` tend to zero. -/
theorem tendsto_prod_hellinger (h : ¬ Summable fun i => 1 - hellinger (μ i) (ν i)) :
    Tendsto (fun n => ∏ i ∈ range n, hellinger (μ i) (ν i)) atTop (𝓝 0) := by
  have hx : ∀ i, 0 ≤ 1 - hellinger (μ i) (ν i) := fun i => by
    linarith [hellinger_le_one (μ i) (ν i)]
  have hS := (not_summable_iff_tendsto_nat_atTop_of_nonneg hx).1 h
  have hexp : Tendsto (fun n => Real.exp (-∑ i ∈ range n, (1 - hellinger (μ i) (ν i))))
      atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hS
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp
    (fun n => prod_nonneg fun i _ => hellinger_nonneg _ _) fun n => ?_
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => hellinger_nonneg _ _) fun i _ => ?_
  have := Real.add_one_le_exp (-(1 - hellinger (μ i) (ν i)))
  linarith

/-- **Kakutani's dichotomy, singular half.** If `∑ (1 - ρ i) = ∞`, the product measures are
mutually singular. -/
theorem mutuallySingular_of_not_summable (hμ : ∀ i a, μ i {a} ≠ 0)
    (h : ¬ Summable fun i => 1 - hellinger (μ i) (ν i)) :
    Measure.infinitePi μ ⟂ₘ Measure.infinitePi ν := by
  classical
  have ht := tendsto_prod_hellinger μ ν h
  have hN : ∀ k : ℕ, ∃ n, ∏ i ∈ range n, hellinger (μ i) (ν i) ≤ (1 / 2 : ℝ) ^ k := fun k =>
    (ht.eventually (ge_mem_nhds (by positivity))).exists
  choose N hN using hN
  set T : ∀ k, Finset (range (N k) → α) := fun k =>
    univ.filter fun y => 1 ≤ wordRatio (fun j : range (N k) => mass (μ j))
      (fun j => mass (ν j)) y with hT
  set A : ℕ → Set (ℕ → α) := fun k => cylinder (range (N k)) (T k : Set (range (N k) → α))
  have hpos : ∀ (k : ℕ) (j : range (N k)) a, 0 < mass (μ j) a := fun k j a =>
    mass_pos _ (hμ j a)
  have hnn : ∀ (k : ℕ) (j : range (N k)) a, 0 ≤ mass (ν j) a := fun k j a => mass_nonneg _ a
  have hρ : ∀ k, ∏ j : range (N k), affinity (mass (μ j)) (mass (ν j)) ≤ (1 / 2 : ℝ) ^ k :=
    fun k => by
      exact (prod_coe_sort (range (N k)) fun i => hellinger (μ i) (ν i)).trans_le (hN k)
  have hPA : ∀ k, Measure.infinitePi μ (A k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity),
      infinitePi_cylinder_toReal]
    exact (sum_weight_ge_one_le (hpos k)).trans (hρ k)
  have hQA : ∀ k, Measure.infinitePi ν (A k)ᶜ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), compl_cylinder,
      ← Finset.coe_compl, infinitePi_cylinder_toReal, hT, compl_filter]
    exact (sum_v_lt_one_le (hpos k) (hnn k)).trans (hρ k)
  have hgeo : ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  refine Measure.MutuallySingular.mk (s := limsup A atTop) (t := limsup (fun k => (A k)ᶜ) atTop)
    (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hgeo (tsum_le_tsum hPA)))
    (measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hgeo (tsum_le_tsum hQA)))
    fun x _ => ?_
  by_cases hx : x ∈ limsup A atTop
  · exact Or.inl hx
  · right
    rw [mem_limsup_iff_frequently_mem] at hx ⊢
    exact (not_frequently.1 hx).frequently

/-- The tail sum `∑_{i ≥ m} (1 - ρ i)`. -/
noncomputable def tail (m : ℕ) : ℝ := ∑' k, (1 - hellinger (μ (k + m)) (ν (k + m)))

/-- A bound for the likelihood ratio on the first `m` coordinates. -/
noncomputable def early (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 + ∑ a, ratio (mass (μ i)) (mass (ν i)) a)

omit [MeasurableSingletonClass α] [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)] in
theorem early_nonneg (m : ℕ) : 0 ≤ early μ ν m :=
  prod_nonneg fun _ _ => add_nonneg zero_le_one (sum_nonneg fun _ _ => Real.sqrt_nonneg _)

theorem tail_nonneg (m : ℕ) : 0 ≤ tail μ ν m :=
  tsum_nonneg fun _ => sub_nonneg.2 (hellinger_le_one _ _)

omit [MeasurableSingletonClass α] [∀ i, IsProbabilityMeasure (μ i)]
  [∀ i, IsProbabilityMeasure (ν i)] in
theorem tendsto_tail : Tendsto (tail μ ν) atTop (𝓝 0) :=
  tendsto_sum_nat_add fun i => 1 - hellinger (μ i) (ν i)

/-- The coordinates of a finite window at or after `m` contribute at most the tail sum. -/
theorem sum_filter_le_tail (h : Summable fun i => 1 - hellinger (μ i) (ν i)) (m : ℕ)
    (s : Finset ℕ) :
    ∑ j ∈ univ.filter (fun j : s => ¬ (j : ℕ) < m), (1 - hellinger (μ j) (ν j)) ≤
      tail μ ν m := by
  set g : ℕ → ℝ := fun i => 1 - hellinger (μ i) (ν i)
  have hg : ∀ i, 0 ≤ g i := fun i => sub_nonneg.2 (hellinger_le_one _ _)
  set g' : ℕ → ℝ := fun i => if ¬ i < m then g i else 0 with hg'def
  have hg' : ∀ i, 0 ≤ g' i := fun i => by
    simp only [g']
    split_ifs <;> first | exact hg i | exact le_rfl
  have hs' : Summable g' := h.of_nonneg_of_le hg' fun i => by
    simp only [g']
    split_ifs <;> first | exact hg i | exact le_rfl
  rw [sum_filter]
  calc ∑ j : s, (if ¬ (j : ℕ) < m then g j else 0) = ∑ i ∈ s, g' i := sum_coe_sort s g'
    _ ≤ ∑' i, g' i := hs'.sum_le_tsum s fun i _ => hg' i
    _ = tail μ ν m := by
      rw [← hs'.sum_add_tsum_nat_add m]
      have h1 : ∑ i ∈ range m, g' i = 0 :=
        sum_eq_zero fun i hi => by simp [g', mem_range.1 hi]
      rw [h1, zero_add]
      exact tsum_congr fun k => by simp [g', g]

/-- The cylinder bound `√Q(C) ≤ K_m √P(C) + √(2 ∑_{i ≥ m} (1 - ρ i))`. -/
theorem sqrt_cylinder_le (hμ : ∀ i a, μ i {a} ≠ 0)
    (h : Summable fun i => 1 - hellinger (μ i) (ν i)) (m : ℕ) (s : Finset ℕ)
    (T : Finset (s → α)) :
    √((Measure.infinitePi ν (cylinder s (T : Set (s → α)))).toReal) ≤
      early μ ν m * √((Measure.infinitePi μ (cylinder s (T : Set (s → α)))).toReal) +
        √(2 * tail μ ν m) := by
  classical
  rw [infinitePi_cylinder_toReal, infinitePi_cylinder_toReal]
  have key := sqrt_sum_v_le (m := fun j : s => mass (μ j)) (v := fun j : s => mass (ν j))
    (fun j a => mass_pos _ (hμ j a)) (fun j a => mass_nonneg _ a) (fun j => sum_mass _)
    (fun j => sum_mass _) (fun j : s => (j : ℕ) < m) T
  refine key.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    rw [prod_filter]
    refine (prod_coe_sort s fun i =>
      if i < m then (1 + ∑ a, ratio (mass (μ i)) (mass (ν i)) a) else 1).trans_le ?_
    rw [← prod_filter]
    refine prod_le_prod_of_subset_of_one_le₀ (fun i hi => ?_) (fun i _ => ?_) fun i _ _ => ?_
    · exact mem_range.2 (mem_filter.1 hi).2
    · exact add_nonneg zero_le_one (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
  · refine Real.sqrt_le_sqrt ?_
    have h1 := one_sub_prod_le_sum (univ.filter fun j : s => ¬ (j : ℕ) < m)
      (fun j => 1 - hellinger (μ j) (ν j))
      (fun j _ => sub_nonneg.2 (hellinger_le_one _ _))
      (fun j _ => by linarith [hellinger_nonneg (μ j) (ν j)])
    simp only [sub_sub_cancel] at h1
    have h2 := sum_filter_le_tail μ ν h m s
    change 2 - 2 * ∏ j ∈ univ.filter (fun j : s => ¬ (j : ℕ) < m), hellinger (μ j) (ν j) ≤ _
    linarith

/-- **Kakutani's dichotomy, absolutely continuous half.** If `∑ (1 - ρ i) < ∞` and every `μ i`
charges every point, then `⨂ ν i ≪ ⨂ μ i`. -/
theorem absolutelyContinuous_of_summable (hμ : ∀ i a, μ i {a} ≠ 0)
    (h : Summable fun i => 1 - hellinger (μ i) (ν i)) :
    Measure.infinitePi ν ≪ Measure.infinitePi μ := by
  classical
  set P := Measure.infinitePi μ
  set Q := Measure.infinitePi ν
  refine Measure.AbsolutelyContinuous.mk fun B hB hPB => ?_
  have step : ∀ m : ℕ, ∀ δ > 0,
      Q.real B ≤ δ + (early μ ν m * √δ + √(2 * tail μ ν m)) ^ 2 := by
    intro m δ hδ
    obtain ⟨t, ht, htB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P + Q)
      isSetRing_measurableCylinders ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
      generateFrom_measurableCylinders.symm hB (ENNReal.ofReal_pos.2 hδ)
    obtain ⟨s, S, -, rfl⟩ := (mem_measurableCylinders _).1 ht
    set T := (Set.toFinite S).toFinset
    have hST : (T : Set (s → α)) = S := Set.Finite.coe_toFinset _
    have hP : P.real (cylinder s S ∆ B) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le
      ((show P _ ≤ (P + Q) _ by rw [add_apply]; exact le_self_add).trans htB.le)
    have hQ : Q.real (cylinder s S ∆ B) ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le
      ((show Q _ ≤ (P + Q) _ by rw [add_apply]; exact le_add_self).trans htB.le)
    have hPt : P.real (cylinder s S) ≤ δ := by
      calc P.real (cylinder s S) ≤ P.real (B ∪ cylinder s S ∆ B) := by
            refine measureReal_mono fun x hx => ?_
            by_cases hxB : x ∈ B
            · exact Or.inl hxB
            · exact Or.inr (Or.inl ⟨hx, hxB⟩)
        _ ≤ P.real B + P.real (cylinder s S ∆ B) := measureReal_union_le _ _
        _ ≤ δ := by rw [(measureReal_eq_zero_iff (by finiteness)).2 hPB]; linarith
    have hQB : Q.real B ≤ Q.real (cylinder s S) + δ := by
      calc Q.real B ≤ Q.real (cylinder s S ∪ cylinder s S ∆ B) := by
            refine measureReal_mono fun x hx => ?_
            by_cases hxt : x ∈ cylinder s S
            · exact Or.inl hxt
            · exact Or.inr (Or.inr ⟨hx, hxt⟩)
        _ ≤ Q.real (cylinder s S) + Q.real (cylinder s S ∆ B) := measureReal_union_le _ _
        _ ≤ _ := by linarith
    have hb := sqrt_cylinder_le μ ν hμ h m s T
    rw [hST] at hb
    have hb' : √(Q.real (cylinder s S)) ≤ early μ ν m * √δ + √(2 * tail μ ν m) :=
      hb.trans (by gcongr; exacts [early_nonneg μ ν m, hPt])
    have hsq : Q.real (cylinder s S) ≤ (early μ ν m * √δ + √(2 * tail μ ν m)) ^ 2 :=
      calc Q.real (cylinder s S) = √(Q.real (cylinder s S)) ^ 2 :=
            (Real.sq_sqrt measureReal_nonneg).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb' 2
    linarith
  have step2 : ∀ m, Q.real B ≤ 2 * tail μ ν m := by
    intro m
    have hc : Continuous fun δ : ℝ => δ + (early μ ν m * √δ + √(2 * tail μ ν m)) ^ 2 := by
      fun_prop
    have hlim := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    simp only [Real.sqrt_zero, mul_zero, zero_add,
      Real.sq_sqrt (by linarith [tail_nonneg μ ν m] : 0 ≤ 2 * tail μ ν m)] at hlim
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ => step m δ hδ)
  have hlim : Tendsto (fun m => 2 * tail μ ν m) atTop (𝓝 0) := by
    simpa using (tendsto_tail μ ν).const_mul 2
  have h0 : Q.real B ≤ 0 := ge_of_tendsto' hlim step2
  exact (measureReal_eq_zero_iff (by finiteness)).1 (le_antisymm h0 measureReal_nonneg)

end Measure

end Kakutani
