/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Foundations.Dynamics.Ergodic.MeanErgodicL1
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Kernel.Condexp

/-!
# The ergodic decomposition

Let `f` preserve a probability measure `μ` on a standard Borel space, and let
`κ = condExpKernel μ (invariants f)` be the conditional law given the `σ`-algebra of invariant sets.

* `MeasurePreserving.exists_seq_tendsto_birkhoffAverage`: the Birkhoff averages of a bounded
  function converge almost everywhere, along a subsequence, to a function measurable with respect
  to the invariant sets.
* `MeasurePreserving.ae_measurePreserving_condExpKernel`: almost every `κ ω` is `f`-invariant.
* `MeasurePreserving.ae_ergodic_condExpKernel`: almost every `κ ω` is **ergodic**.
* `bind_condExpKernel_invariants`: `μ` is the average of the `κ ω`.
* `MeasurePreserving.exists_ergodic_decomposition`: the existence form.
* `MeasurePreserving.ae_condExpKernel_eq_of_ergodic`, `MeasurePreserving.ae_of_ae_condExpKernel`:
  **uniqueness**, any average of ergodic laws is this decomposition.
-/

open MeasureTheory Filter Topology ProbabilityTheory Set
open MeasurableSpace (invariants invariants_le measurableSet_invariants)

public section

namespace MeasureTheory

variable {X : Type*} [mX : MeasurableSpace X] {μ : Measure X} {f : X → X}

omit mX in
lemma abs_birkhoffAverage_le {g : X → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (N : ℕ) (x : X) :
    |birkhoffAverage ℝ f g N x| ≤ C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using h0
  · rw [inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ ∑ k ∈ Finset.range N, |g (f^[k] x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, C := Finset.sum_le_sum fun k _ => hC _
      _ = N * C := by simp

lemma measurable_birkhoffAverage (hf : Measurable f) {g : X → ℝ} (hg : Measurable g) (N : ℕ) :
    Measurable (birkhoffAverage ℝ f g N) := by
  have : birkhoffAverage ℝ f g N = fun x => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (f^[k] x) := rfl
  rw [this]
  exact (Finset.measurable_fun_sum _ fun k _ => hg.comp (hf.iterate k)).const_mul _

/-- The integral of a bounded function over an invariant set is that of its Birkhoff averages. -/
lemma MeasurePreserving.setIntegral_birkhoffAverage [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    {B : Set X} (hB : MeasurableSet B) (hfB : f ⁻¹' B = B) {N : ℕ} (hN : N ≠ 0) :
    ∫ x in B, birkhoffAverage ℝ f g N x ∂μ = ∫ x in B, g x ∂μ := by
  have hr : MeasurePreserving f (μ.restrict B) (μ.restrict B) := by
    have := hf.restrict_preimage hB; rwa [hfB] at this
  have hgi : Integrable g (μ.restrict B) :=
    .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  have h1 : ∀ n, ∫ x in B, g (f^[n] x) ∂μ = ∫ x in B, g x ∂μ := fun n => by
    have hm := hr.iterate n
    conv_rhs => rw [← hm.map_eq]
    rw [integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable]
  have hi : ∀ n, Integrable (fun x => g (f^[n] x)) (μ.restrict B) := fun n =>
    (hr.iterate n).integrable_comp_of_integrable hgi
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun n _ => hi n]
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- Along a subsequence, the Birkhoff averages of a bounded function converge almost everywhere to
a function measurable with respect to the invariant sets. -/
theorem MeasurePreserving.exists_seq_tendsto_birkhoffAverage [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    ∃ (ns : ℕ → ℕ) (h : X → ℝ), StrictMono ns ∧ Measurable[invariants f] h ∧ (∀ x, |h x| ≤ C) ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => birkhoffAverage ℝ f g (ns k) x) atTop (𝓝 (h x)) := by
  classical
  have hg2 : MemLp g 2 μ := .of_bound hg.aestronglyMeasurable C (.of_forall hC)
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (Lp.compMeasurePreservingₗᵢ ℝ f hf).toContinuousLinearMap
  have hU : ‖U‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hlim := U.tendsto_birkhoffAverage_orthogonalProjection hU (hg2.toLp g)
  obtain ⟨ns, hns, h1⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  set A : ℕ → X → ℝ := fun k => birkhoffAverage ℝ f g (ns k)
  have hA : ∀ k, Measurable (A k) := fun k => measurable_birkhoffAverage hf.measurable hg _
  set E : Set X := {x | ∃ l, Tendsto (fun k => A k x) atTop (𝓝 l)}
  have hE : MeasurableSet E := measurableSet_exists_tendsto hA
  -- the averages at `x` and at `f x` have the same limits
  have hsh : ∀ x l, Tendsto (fun k => A k (f x)) atTop (𝓝 l) ↔
      Tendsto (fun k => A k x) atTop (𝓝 l) := by
    intro x l
    have h0 : Tendsto (fun N => birkhoffAverage ℝ f g N (f x) - birkhoffAverage ℝ f g N x)
        atTop (𝓝 0) := by
      refine tendsto_birkhoffAverage_apply_sub_birkhoffAverage ℝ ?_
      rw [isBounded_iff_forall_norm_le]
      exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC _⟩
    have h0 := h0.comp hns.tendsto_atTop
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa [A] using h.sub h0
    · simpa [A] using h.add h0
  have hC0 : ∀ x : X, 0 ≤ C := fun x => (abs_nonneg _).trans (hC x)
  let h : X → ℝ := fun x => if hx : x ∈ E then hx.choose else 0
  have hlimh : ∀ x ∈ E, Tendsto (fun k => A k x) atTop (𝓝 (h x)) := fun x hx => by
    have : h x = hx.choose := dite_eq_left hx
    rw [this]; exact hx.choose_spec
  have hm : Measurable h := by
    have : ∀ x, Tendsto (fun k => E.indicator (A k) x) atTop (𝓝 (h x)) := fun x => by
      by_cases hx : x ∈ E
      · simpa [indicator_of_mem hx] using hlimh x hx
      · have : h x = 0 := dite_eq_right hx
        simp [indicator_of_notMem hx, this]
    exact measurable_of_tendsto_metrizable (fun k => (hA k).indicator hE) (tendsto_pi_nhds.2 this)
  have hinv : ∀ x, h (f x) = h x := fun x => by
    have hEx : f x ∈ E ↔ x ∈ E := exists_congr fun l => hsh x l
    by_cases hx : x ∈ E
    · exact tendsto_nhds_unique ((hsh x _).1 (hlimh _ (hEx.2 hx))) (hlimh x hx)
    · have a : h x = 0 := dite_eq_right hx
      have b : h (f x) = 0 := dite_eq_right fun h' => hx (hEx.1 h')
      rw [a, b]
  refine ⟨ns, h, hns, ?_, fun x => ?_, ?_⟩
  · refine MeasurableSpace.measurable_invariants_dom.2 ⟨hm, fun s _ => ?_⟩
    ext x; simp [hinv x]
  · by_cases hx : x ∈ E
    · exact le_of_tendsto (hlimh x hx).abs (.of_forall fun k => abs_birkhoffAverage_le hC _ x)
    · have : h x = 0 := dite_eq_right hx
      rw [this, abs_zero]; exact hC0 x
  · filter_upwards [h1, ae_all_iff.2 fun k => hf.coeFn_birkhoffAverage_toLp hg2 (ns k)] with x a b
    refine hlimh x ⟨_, a.congr fun k => ?_⟩
    exact b k

/-- A function measurable with respect to `m` is constant for almost every conditional law
given `m`. -/
theorem ae_ae_eq_condExpKernel {X : Type*} {m mX : MeasurableSpace X} [StandardBorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (hm : m ≤ mX)
    {h : X → ℝ} (hh : Measurable[m] h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ m ω, h x = h ω := by
  have hh' : Measurable h := hh.mono hm le_rfl
  have hC2 : ∀ x, |h x ^ 2| ≤ C ^ 2 := fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have i1 : Integrable h μ := .of_bound hh'.aestronglyMeasurable C (.of_forall hC)
  have i2 : Integrable (fun x => h x ^ 2) μ :=
    .of_bound (hh'.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall hC2)
  have e1 := condExp_ae_eq_integral_condExpKernel hm i1
  have e2 := condExp_ae_eq_integral_condExpKernel hm i2
  rw [condExp_of_stronglyMeasurable hm hh.stronglyMeasurable i1] at e1
  rw [condExp_of_stronglyMeasurable hm (hh.pow_const 2).stronglyMeasurable i2] at e2
  filter_upwards [e1, e2] with ω h1 h2
  have j1 : Integrable h (condExpKernel μ m ω) :=
    .of_bound hh'.aestronglyMeasurable C (.of_forall hC)
  have j2 : Integrable (fun x => h x ^ 2) (condExpKernel μ m ω) :=
    .of_bound (hh'.pow_const 2).aestronglyMeasurable (C ^ 2) (.of_forall hC2)
  have hz : ∫ x, (h x - h ω) ^ 2 ∂condExpKernel μ m ω = 0 := by
    have : ∀ x, (h x - h ω) ^ 2 = h x ^ 2 - 2 * h ω * h x + h ω ^ 2 := fun x => by ring
    simp_rw [this]
    have a1 := integral_add (j2.sub (j1.const_mul (2 * h ω))) (integrable_const (h ω ^ 2))
    have a2 := integral_sub j2 (j1.const_mul (2 * h ω))
    simp only [Pi.sub_apply] at a1
    rw [a1, a2, integral_const_mul, ← h1, ← h2]
    simp; ring
  have j3 : Integrable (fun x => (h x - h ω) ^ 2) (condExpKernel μ m ω) := by
    refine .of_bound ((hh'.sub_const _).pow_const 2).aestronglyMeasurable ((C + C) ^ 2)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC x) (hC ω))) 2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) j3).1 hz] with x hx
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hx)

variable [StandardBorelSpace X]

/-- Almost every conditional law given the invariant sets is invariant. -/
theorem MeasurePreserving.ae_measurePreserving_condExpKernel [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    ∀ᵐ ω ∂μ, MeasurePreserving f (condExpKernel μ (invariants f) ω)
      (condExpKernel μ (invariants f) ω) := by
  have hm := invariants_le f
  have key : ∀ s, MeasurableSet s → ∀ᵐ ω ∂μ, condExpKernel μ (invariants f) ω (f ⁻¹' s) =
      condExpKernel μ (invariants f) ω s := by
    intro s hs
    have h0 : μ⟦f ⁻¹' s | invariants f⟧ =ᵐ[μ] μ⟦s | invariants f⟧ := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq hm
        ((integrable_const (1 : ℝ)).indicator (hf.measurable hs))
        (fun _ _ _ => integrable_condExp.integrableOn) (fun B hB _ => ?_)
        stronglyMeasurable_condExp.aestronglyMeasurable).symm
      obtain ⟨hB', hfB⟩ := measurableSet_invariants.1 hB
      rw [setIntegral_condExp hm ((integrable_const (1 : ℝ)).indicator hs) hB]
      rw [setIntegral_indicator hs, setIntegral_indicator (hf.measurable hs)]
      simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
      have : B ∩ f ⁻¹' s = f ⁻¹' (B ∩ s) := by rw [preimage_inter, hfB]
      rw [this, measureReal_def, measureReal_def, hf.measure_preimage (hB'.inter hs).nullMeasurableSet]
    filter_upwards [condExpKernel_ae_eq_condExp hm (hf.measurable hs),
      condExpKernel_ae_eq_condExp hm hs, h0] with ω h1 h2 h3
    rw [← measureReal_eq_measureReal_iff, h1, h2, h3]
  have hc := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hg := generateFrom_generateSetAlgebra_eq (𝒜 := MeasurableSpace.countableGeneratingSet X)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
  have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      MeasurableSet s := fun s h => by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
  filter_upwards [(ae_ball_iff hc).2 fun s h => key s (hs s h)] with ω hω
  refine ⟨hf.measurable, ?_⟩
  refine ext_of_generate_finite _ hg.symm
    (fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht)
    (fun s h => ?_) ?_
  · rw [Measure.map_apply hf.measurable (hs s h)]; exact hω s h
  · rw [Measure.map_apply hf.measurable .univ, preimage_univ]

/-- **Ergodic decomposition.** Almost every conditional law given the invariant sets is
ergodic. -/
theorem MeasurePreserving.ae_ergodic_condExpKernel [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    ∀ᵐ ω ∂μ, Ergodic f (condExpKernel μ (invariants f) ω) := by
  have hm := invariants_le f
  have hc := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hg := generateFrom_generateSetAlgebra_eq (𝒜 := MeasurableSpace.countableGeneratingSet X)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
  have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      MeasurableSet s := fun s h => by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
  have hpi : IsPiSystem (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)) :=
    fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  -- for each set of the algebra, the averages converge to a constant for almost every law
  have key : ∀ s, MeasurableSet s → ∀ᵐ ω ∂μ, ∃ (ns : ℕ → ℕ) (c : ℝ), StrictMono ns ∧
      ∀ᵐ x ∂condExpKernel μ (invariants f) ω,
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 c) := by
    intro s hs
    obtain ⟨ns, h, h1, h2, h3, h4⟩ := hf.exists_seq_tendsto_birkhoffAverage
      (g := s.indicator 1) (measurable_one.indicator hs) (C := 1) (fun x => by
        by_cases hx : x ∈ s <;> simp [hx])
    have h5 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ (invariants f) ω,
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)) := by
      rw [← condExpKernel_comp_trim (μ := μ) hm] at h4
      exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h4)
    filter_upwards [ae_ae_eq_condExpKernel hm h2 h3, h5] with ω a b
    exact ⟨ns, h ω, h1, by filter_upwards [a, b] with x a b; rwa [a] at b⟩
  filter_upwards [(ae_ball_iff hc).2 fun s h => key s (hs s h),
    hf.ae_measurePreserving_condExpKernel] with ω hω hinv
  set ν := condExpKernel μ (invariants f) ω with hν
  refine .of_preimage_eq hinv fun B hB hfB => ?_
  -- `B` is independent of every set of the algebra
  have ind : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      ν (s ∩ B) = (ν B • ν) s := by
    intro s h
    obtain ⟨ns, c, hns, hl⟩ := hω s h
    have hmi : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator (hs s h)
    have hb : ∀ x, |s.indicator (1 : X → ℝ) x| ≤ 1 := fun x => by by_cases hx : x ∈ s <;> simp [hx]
    have lim : ∀ D, MeasurableSet D → f ⁻¹' D = D → ν.real (s ∩ D) = c * ν.real D := by
      intro D hD hfD
      have t1 : Tendsto (fun k => ∫ x in D, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν)
          atTop (𝓝 (∫ _x in D, c ∂ν)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun k => (measurable_birkhoffAverage hf.measurable hmi _).aestronglyMeasurable)
          (integrable_const _) (fun k => .of_forall fun x => abs_birkhoffAverage_le hb _ x)
          (ae_restrict_of_ae hl)
      have t2 : ∀ᶠ k in atTop, ∫ x in D, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν =
          ν.real (s ∩ D) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [hinv.setIntegral_birkhoffAverage hmi hb hD hfD (by have := hns.le_apply (x := k); omega),
          integral_indicator_one (hs s h), measureReal_restrict_apply (hs s h)]
      have := tendsto_nhds_unique (t1.congr' t2) tendsto_const_nhds
      rw [← this]; simp [mul_comm]
    have e1 := lim B hB hfB
    have e2 := lim univ .univ rfl
    simp only [inter_univ, probReal_univ, mul_one] at e2
    rw [← e2] at e1
    rw [smul_apply, smul_eq_mul, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul, mul_comm]
    exact e1
  have all : ν.restrict B = ν B • ν := by
    refine ext_of_generate_finite _ hg.symm hpi (fun s h => ?_) ?_
    · rw [Measure.restrict_apply (hs s h)]; exact ind s h
    · simp
  have := congrArg (fun m : Measure X => m Bᶜ) all
  simp only [Measure.restrict_apply hB.compl, compl_inter_self, measure_empty, smul_apply,
    smul_eq_mul, zero_eq_mul] at this
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases this with h | h
  · exact .inl (ae_eq_empty.2 h)
  · exact .inr (ae_eq_univ.2 h)

/-- `μ` is the average of its ergodic components. -/
theorem bind_condExpKernel_invariants [IsFiniteMeasure μ] (f : X → X) :
    μ.bind (fun ω => condExpKernel μ (invariants f) ω) = μ := by
  refine Measure.ext fun s hs => ?_
  have hm := invariants_le f
  have := congrArg (fun m : Measure X => m s) (condExpKernel_comp_trim (μ := μ) hm)
  rw [Measure.bind_apply hs ((condExpKernel μ (invariants f)).measurable.mono hm le_rfl).aemeasurable]
  conv_rhs => rw [← this]
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  exact (lintegral_trim hm (Kernel.measurable_coe _ hs)).symm

/-- **Ergodic decomposition**, existence form: an invariant probability measure on a standard Borel
space is an average of ergodic ones. -/
theorem MeasurePreserving.exists_ergodic_decomposition [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) :
    ∃ κ : Kernel X X, IsMarkovKernel κ ∧ μ.bind κ = μ ∧ ∀ᵐ ω ∂μ, Ergodic f (κ ω) :=
  ⟨⟨fun ω => condExpKernel μ (invariants f) ω,
      (condExpKernel μ (invariants f)).measurable.mono (invariants_le f) le_rfl⟩,
    ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (condExpKernel μ (invariants f) ω))⟩,
    bind_condExpKernel_invariants f, hf.ae_ergodic_condExpKernel⟩

omit [StandardBorelSpace X] in
/-- An invariant law whose Birkhoff averages of the indicator of `s` converge to a constant gives
`s` that constant as mass. -/
private lemma measureReal_eq_of_tendsto_birkhoffAverage {ν : Measure X} [IsProbabilityMeasure ν]
    (hinv : MeasurePreserving f ν ν) {s : Set X} (hs : MeasurableSet s) {ns : ℕ → ℕ}
    (hns : StrictMono ns) {h : X → ℝ} {c : ℝ}
    (hl : ∀ᵐ x ∂ν, Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)))
    (hc : ∀ᵐ x ∂ν, h x = c) : ν.real s = c := by
  have hmi : Measurable (s.indicator (1 : X → ℝ)) := measurable_one.indicator hs
  have hb : ∀ x, |s.indicator (1 : X → ℝ) x| ≤ 1 := fun x => by by_cases hx : x ∈ s <;> simp [hx]
  have t1 : Tendsto (fun k => ∫ x, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν)
      atTop (𝓝 (∫ _x, c ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (measurable_birkhoffAverage hinv.measurable hmi _).aestronglyMeasurable)
      (integrable_const _) (fun k => .of_forall fun x => abs_birkhoffAverage_le hb _ x)
      (by filter_upwards [hl, hc] with x a b; rwa [b] at a)
  have t2 : ∀ᶠ k in atTop, ∫ x, birkhoffAverage ℝ f (s.indicator 1) (ns k) x ∂ν = ν.real s := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have := hinv.setIntegral_birkhoffAverage hmi hb .univ rfl (N := ns k)
      (by have := hns.le_apply (x := k); omega)
    rwa [setIntegral_univ, setIntegral_univ, integral_indicator_one hs] at this
  have := tendsto_nhds_unique (t1.congr' t2) tendsto_const_nhds
  rw [← this]; simp

/-- **Uniqueness of the ergodic decomposition.** If `μ` is an average of ergodic laws `κ a`, then for
almost every `a` the ergodic component of `μ` at `κ a`-almost every point is `κ a`. -/
theorem MeasurePreserving.ae_condExpKernel_eq_of_ergodic {α : Type*} [MeasurableSpace α]
    {π : Measure α} [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) {κ : Kernel α X}
    [IsMarkovKernel κ] (hμ : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic f (κ a)) :
    ∀ᵐ a ∂π, ∀ᵐ x ∂κ a, condExpKernel μ (invariants f) x = κ a := by
  have hm := invariants_le f
  have hc := countable_generateSetAlgebra (MeasurableSpace.countable_countableGeneratingSet (α := X))
  have hg := generateFrom_generateSetAlgebra_eq (𝒜 := MeasurableSpace.countableGeneratingSet X)
  rw [MeasurableSpace.generateFrom_countableGeneratingSet] at hg
  have hs : ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet X),
      MeasurableSet s := fun s h => by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [hg] at this
  have hpi : IsPiSystem (generateSetAlgebra (MeasurableSpace.countableGeneratingSet X)) :=
    fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht
  have key : ∀ s, MeasurableSet s → ∀ᵐ a ∂π, ∀ᵐ x ∂κ a,
      (condExpKernel μ (invariants f) x).real s = (κ a).real s := by
    intro s hs
    obtain ⟨ns, h, h1, h2, h3, h4⟩ := hf.exists_seq_tendsto_birkhoffAverage
      (g := s.indicator 1) (measurable_one.indicator hs) (C := 1) (fun x => by
        by_cases hx : x ∈ s <;> simp [hx])
    have h5 : ∀ᵐ ω ∂μ, ∀ᵐ x ∂condExpKernel μ (invariants f) ω,
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)) := by
      have h4 := h4
      rw [← condExpKernel_comp_trim (μ := μ) hm] at h4
      exact ae_of_ae_trim hm (Measure.ae_ae_of_ae_comp h4)
    have h6 : ∀ᵐ ω ∂μ, (condExpKernel μ (invariants f) ω).real s = h ω := by
      filter_upwards [ae_ae_eq_condExpKernel hm h2 h3, h5,
        hf.ae_measurePreserving_condExpKernel] with ω a b c
      exact measureReal_eq_of_tendsto_birkhoffAverage c hs h1 b a
    have h4' : ∀ᵐ x ∂(π.bind κ),
        Tendsto (fun k => birkhoffAverage ℝ f (s.indicator 1) (ns k) x) atTop (𝓝 (h x)) := by
      rwa [hμ]
    have h6' : ∀ᵐ x ∂(π.bind κ), (condExpKernel μ (invariants f) x).real s = h x := by rwa [hμ]
    filter_upwards [he, Measure.ae_ae_of_ae_comp h4', Measure.ae_ae_of_ae_comp h6'] with a e1 e2 e3
    obtain ⟨c, hc⟩ := e1.quasiErgodic.ae_eq_const_of_ae_eq_comp (g := h) (h2.mono hm le_rfl)
      (MeasurableSpace.comp_eq_of_measurable_invariants h2)
    have hc' := measureReal_eq_of_tendsto_birkhoffAverage e1.toMeasurePreserving hs h1 e2 hc
    filter_upwards [e3, hc] with x a b
    rw [a, b, hc']; rfl
  filter_upwards [(ae_ball_iff hc).2 fun s h => key s (hs s h)] with a ha
  filter_upwards [(ae_ball_iff hc).2 ha] with x hx
  refine ext_of_generate_finite _ hg.symm hpi (fun s h => ?_) (by simp)
  exact (measureReal_eq_measureReal_iff).1 (hx s h)

/-- A property of almost every ergodic component of `μ` holds for almost every law of any
decomposition of `μ` into ergodic laws. -/
theorem MeasurePreserving.ae_of_ae_condExpKernel {α : Type*} [MeasurableSpace α]
    {π : Measure α} [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ) {κ : Kernel α X}
    [IsMarkovKernel κ] (hμ : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic f (κ a)) {p : Measure X → Prop}
    (hp : ∀ᵐ x ∂μ, p (condExpKernel μ (invariants f) x)) : ∀ᵐ a ∂π, p (κ a) := by
  have h1 : ∀ᵐ a ∂π, ∀ᵐ x ∂κ a, p (condExpKernel μ (invariants f) x) := by
    have h2 : ∀ᵐ x ∂(π.bind κ), p (condExpKernel μ (invariants f) x) := by rwa [hμ]
    exact Measure.ae_ae_of_ae_comp h2
  filter_upwards [h1, hf.ae_condExpKernel_eq_of_ergodic hμ he] with a h2 h3
  obtain ⟨x, hx, hx'⟩ := (h2.and h3).exists
  rwa [hx'] at hx

end MeasureTheory
