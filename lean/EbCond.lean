import Mathlib

/-! Conditional shares for a discrete key F and a finite label u: used in equal-types-phases, Lemma 4. -/
namespace Kol.Eb
open Set MeasureTheory Filter Topology
variable {α ι γ : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {F : α → ι} {u : α → γ}

/-- The share of the label c in the class of the key i. -/
noncomputable def cs (μ : Measure α) (F : α → ι) (u : α → γ) (i : ι) (c : γ) : ℝ :=
  μ.real {x | F x = i ∧ u x = c}/μ.real {x | F x = i}

omit [IsProbabilityMeasure μ] in
lemma cs_nonneg (i : ι) (c : γ) : 0 ≤ cs μ F u i c := div_nonneg measureReal_nonneg measureReal_nonneg

lemma cs_le (i : ι) (c : γ) : cs μ F u i c ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono (fun _ h => h.1) (measure_ne_top _ _)) measureReal_nonneg

lemma cs_mul (i : ι) (c : γ) : cs μ F u i c*μ.real {x | F x = i} = μ.real {x | F x = i ∧ u x = c} := by
  by_cases h : μ.real {x | F x = i} = 0
  · rw [h,mul_zero]
    have s : {x | F x = i ∧ u x = c} ⊆ {x | F x = i} := fun _ k => k.1
    exact (le_antisymm ((measureReal_mono s (measure_ne_top _ _)).trans_eq h) measureReal_nonneg).symm
  · exact div_mul_cancel₀ _ h

/-- Almost surely the class of the key has positive mass. -/
lemma key_pos [Countable ι] : ∀ᵐ x ∂μ, 0 < μ.real {y | F y = F x} := by
  have : ∀ᵐ x ∂μ, ∀ i, μ {y | F y = i} = 0 → F x ≠ i := ae_all_iff.2 fun i => by
    by_cases h : μ {y | F y = i} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x a _ using a
    · exact .of_forall fun x k => absurd k h
  filter_upwards [this] with x a
  exact ENNReal.toReal_pos (fun h => a _ h rfl) (measure_ne_top _ _)

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Countable ι]
  [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ]

/-- The label of a chosen kind, averaged over the classes of the key. -/
lemma cond_int (mF : Measurable F) (mu : Measurable u) (W : ι → γ) {a : ι → ℝ} (ha : ∀ i, |a i| ≤ 1) :
    ∫ x, {x | u x = W (F x)}.indicator (fun x => a (F x)) x ∂μ = ∫ x, a (F x)*cs μ F u (F x) (W (F x)) ∂μ := by
  have mE : MeasurableSet {x | u x = W (F x)} :=
    (mF.prodMk mu) (MeasurableSet.of_discrete (s := {p : ι × γ | p.2 = W p.1}))
  have ma : Measurable fun x => a (F x) := (Measurable.of_discrete (f := a)).comp mF
  have i1 : Integrable ({x | u x = W (F x)}.indicator fun x => a (F x)) μ :=
    (Integrable.of_bound ma.aestronglyMeasurable 1 (.of_forall fun x => ha _)).indicator mE
  have i2 : Integrable (fun x => a (F x)*cs μ F u (F x) (W (F x))) μ :=
    .of_bound ((Measurable.of_discrete (f := fun i => a i*cs μ F u i (W i))).comp mF).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (cs_nonneg _ _)]
        exact (mul_le_of_le_one_left (cs_nonneg _ _) (ha _)).trans (cs_le _ _))
  have m : ∀ i, MeasurableSet (F ⁻¹' {i}) := fun i => mF .of_discrete
  have d : Pairwise (Function.onFun Disjoint fun i => F ⁻¹' {i}) := fun i j h =>
    Disjoint.preimage _ (disjoint_singleton.2 h)
  have U : ⋃ i, F ⁻¹' {i} = univ := by rw [← preimage_iUnion,iUnion_of_singleton,preimage_univ]
  rw [← setIntegral_univ,← setIntegral_univ (f := fun x => a (F x)*cs μ F u (F x) (W (F x))),← U,
    integral_iUnion m d i1.integrableOn,integral_iUnion m d i2.integrableOn]
  refine tsum_congr fun i => ?_
  have q1 : ∫ x in F ⁻¹' {i}, a (F x)*cs μ F u (F x) (W (F x)) ∂μ = ∫ x in F ⁻¹' {i}, a i*cs μ F u i (W i) ∂μ :=
    setIntegral_congr_fun (m i) fun x hx => by rw [show F x = i from hx]
  have q2 : ∫ x in F ⁻¹' {i}, {x | u x = W (F x)}.indicator (fun x => a (F x)) x ∂μ =
      ∫ x in F ⁻¹' {i}, {x | u x = W i}.indicator (fun _ => a i) x ∂μ :=
    setIntegral_congr_fun (m i) fun x hx => by
      have hx : F x = i := hx
      by_cases c : u x = W i
      · rw [indicator_of_mem (s := {x | u x = W i}) c,indicator_of_mem (s := {x | u x = W (F x)}) (show u x = W (F x) by rw [hx]; exact c),hx]
      · rw [indicator_of_notMem (s := {x | u x = W i}) c,
          indicator_of_notMem (s := {x | u x = W (F x)}) (show ¬ u x = W (F x) by rw [hx]; exact c)]
  rw [q1,q2,setIntegral_const,setIntegral_indicator (show MeasurableSet {x | u x = W i} from mu (.of_discrete (s := {W i}))),setIntegral_const,
    smul_eq_mul,smul_eq_mul]
  change μ.real {x | F x = i ∧ u x = W i}*a i = μ.real {x | F x = i}*_
  rw [← cs_mul]; ring

/-- The mean share of the own label is the mean of the sum of the squares of the shares. -/
lemma own_eq [Fintype γ] (mF : Measurable F) (mu : Measurable u) :
    ∫ x, cs μ F u (F x) (u x) ∂μ = ∫ x, ∑ c, cs μ F u (F x) c^2 ∂μ := by
  classical
  have b : ∀ c i, |cs μ F u i c| ≤ 1 := fun c i => by rw [abs_of_nonneg (cs_nonneg _ _)]; exact cs_le _ _
  have ms : ∀ c, Measurable fun x => cs μ F u (F x) c := fun c =>
    (Measurable.of_discrete (f := fun i => cs μ F u i c)).comp mF
  have e : (fun x => cs μ F u (F x) (u x)) =
      fun x => ∑ c, {x | u x = c}.indicator (fun x => cs μ F u (F x) c) x := by
    funext x
    rw [Finset.sum_eq_single (u x) (fun c _ h => indicator_of_notMem (s := {x | u x = c}) (fun k => h k.symm) _)
      (fun h => absurd (Finset.mem_univ _) h),indicator_of_mem (s := {y | u y = u x}) rfl]
  rw [e,integral_finsetSum _ fun c _ => (Integrable.of_bound (ms c).aestronglyMeasurable 1
      (.of_forall fun x => b c _)).indicator (show MeasurableSet {x | u x = c} from mu (.of_discrete (s := {c}))),
    integral_finsetSum _ fun c _ => Integrable.of_bound ((ms c).pow_const 2).aestronglyMeasurable 1
      (.of_forall fun x => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (b c _))]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (cond_int mF mu (fun _ => c) (a := fun i => cs μ F u i c) (b c)).trans (integral_congr_ae (.of_forall fun x => ?_))
  exact (sq _).symm

lemma own_int [Fintype γ] (mF : Measurable F) (mu : Measurable u) :
    Integrable (fun x => cs μ F u (F x) (u x)) μ :=
  .of_bound ((Measurable.of_discrete (f := fun p : ι × γ => cs μ F u p.1 p.2)).comp (mF.prodMk mu)).aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (cs_nonneg _ _)]; exact cs_le _ _)

/-- If the key almost tells the label, the mean share of the own label is almost 1. -/
lemma own_ge [Fintype γ] (mF : Measurable F) (mu : Measurable u) (W : ι → γ) :
    1-2*μ.real {x | u x ≠ W (F x)} ≤ ∫ x, cs μ F u (F x) (u x) ∂μ := by
  have mE : MeasurableSet {x | u x = W (F x)} :=
    (mF.prodMk mu) (MeasurableSet.of_discrete (s := {p : ι × γ | p.2 = W p.1}))
  have ms : Measurable fun x => cs μ F u (F x) (W (F x)) := (Measurable.of_discrete (f := fun i => cs μ F u i (W i))).comp mF
  have b : ∀ i, |cs μ F u i (W i)| ≤ 1 := fun i => by rw [abs_of_nonneg (cs_nonneg _ _)]; exact cs_le _ _
  have i0 : Integrable (fun x => cs μ F u (F x) (W (F x))) μ := .of_bound ms.aestronglyMeasurable 1 (.of_forall fun x => b _)
  have i2 : Integrable (fun x => cs μ F u (F x) (W (F x))*cs μ F u (F x) (W (F x))) μ :=
    .of_bound (ms.mul ms).aestronglyMeasurable 1 (.of_forall fun x => by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (b _)).trans (b _))
  have p1 := cond_int (μ := μ) mF mu W (a := fun _ => 1) (fun _ => by norm_num)
  have p2 := cond_int (μ := μ) mF mu W (a := fun i => cs μ F u i (W i)) b
  simp only [one_mul] at p1
  rw [integral_indicator_const _ mE,smul_eq_mul,mul_one] at p1
  have p3 : μ.real {x | u x = W (F x)} = 1-μ.real {x | u x ≠ W (F x)} := by
    have := probReal_compl_eq_one_sub (μ := μ) mE
    rw [show {x | u x ≠ W (F x)} = {x | u x = W (F x)}ᶜ from rfl,this]; ring
  have p4 : ∫ x, {x | u x = W (F x)}.indicator (fun x => cs μ F u (F x) (W (F x))) x ∂μ ≤
      ∫ x, cs μ F u (F x) (u x) ∂μ := integral_mono (i0.indicator mE) (own_int mF mu) fun x => by
    by_cases k : u x = W (F x)
    · rw [indicator_of_mem (s := {x | u x = W (F x)}) k,k]
    · rw [indicator_of_notMem (s := {x | u x = W (F x)}) k]; exact cs_nonneg _ _
  have p5 : ∫ x, (2*cs μ F u (F x) (W (F x))-1) ∂μ ≤ ∫ x, cs μ F u (F x) (W (F x))*cs μ F u (F x) (W (F x)) ∂μ :=
    integral_mono ((i0.const_mul 2).sub (integrable_const 1)) i2 fun x => by
      nlinarith [sq_nonneg (cs μ F u (F x) (W (F x))-1)]
  rw [integral_sub (i0.const_mul 2) (integrable_const 1),integral_const_mul,integral_const,probReal_univ,one_smul] at p5
  linarith

#print axioms own_eq
#print axioms own_ge
end Kol.Eb
