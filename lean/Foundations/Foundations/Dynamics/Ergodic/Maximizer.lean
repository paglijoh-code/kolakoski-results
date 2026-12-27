/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Ergodic maximizing measures

Let `X` be a compact metrizable space, `f : X → X` continuous and `φ : X →ᵇ ℝ`. Among the
`f`-invariant Borel probability measures, `∫ φ` attains its maximum, and it attains it at an
ergodic measure (`exists_ergodic_isMaxOn_integral`).

## Implementation notes

Mathlib's Krein–Milman theorem needs a locally convex real vector space, and the space of
probability measures is not one. We argue directly with Zorn's lemma: among the nonempty
closed *faces* of the set of invariant probability measures (closed sets that contain both ends
of any open segment through one of their points), take a minimal one inside the set of
maximizers of `∫ φ`. If it had two points, a bounded continuous `g` separating them would cut out
a smaller face (the maximizers of `∫ g` in it). So it is a single point, which is then an
extreme point of the invariant measures, hence ergodic by `Ergodic.of_mem_extremePoints`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {f : X → X}

/-- The invariant probability measures of `f`, as a subset of `ProbabilityMeasure X`. -/
def invariantProbabilityMeasures (f : X → X) : Set (ProbabilityMeasure X) :=
  {μ | MeasurePreserving f (μ : Measure X) μ}

/-- A face of the invariant probability measures: if a point of `K` lies on an open segment
between two invariant probability measures, both ends lie in `K`. -/
def IsInvariantFace (f : X → X) (K : Set (ProbabilityMeasure X)) : Prop :=
  ∀ μ ∈ K, ∀ ν₁ ∈ invariantProbabilityMeasures f, ∀ ν₂ ∈ invariantProbabilityMeasures f,
    (μ : Measure X) ∈ openSegment ℝ≥0∞ (ν₁ : Measure X) ν₂ → ν₁ ∈ K ∧ ν₂ ∈ K

/-- Integrals of a bounded continuous function are affine along open segments. -/
theorem integral_of_mem_openSegment {μ ν₁ ν₂ : ProbabilityMeasure X}
    (h : (μ : Measure X) ∈ openSegment ℝ≥0∞ (ν₁ : Measure X) ν₂) (g : X →ᵇ ℝ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧
      ∫ x, g x ∂(μ : Measure X) =
        s * ∫ x, g x ∂(ν₁ : Measure X) + t * ∫ x, g x ∂(ν₂ : Measure X) := by
  obtain ⟨a, b, ha, hb, hab, hμ⟩ := h
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  refine ⟨a.toReal, b.toReal, ENNReal.toReal_pos ha.ne' ha', ENNReal.toReal_pos hb.ne' hb', ?_, ?_⟩
  · rw [← ENNReal.toReal_add ha' hb', hab, ENNReal.toReal_one]
  · rw [← hμ, integral_add_measure ((g.integrable _).smul_measure ha')
      ((g.integrable _).smul_measure hb'), integral_smul_measure, integral_smul_measure]
    rfl

/-- If a convex combination of `u ≤ M` and `v ≤ M` with positive weights equals `M`, then
`u = v = M`. -/
private theorem eq_of_mem_openSegment_of_le {s t u v M : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (hM : M = s * u + t * v) (hu : u ≤ M) (hv : v ≤ M) : u = M ∧ v = M := by
  have hsM : s * M + t * M = M := by rw [← add_mul, hst, one_mul]
  have h1 : t * v ≤ t * M := mul_le_mul_of_nonneg_left hv ht.le
  have h2 : s * u ≤ s * M := mul_le_mul_of_nonneg_left hu hs.le
  exact ⟨le_antisymm hu (le_of_mul_le_mul_left (by linarith) hs),
    le_antisymm hv (le_of_mul_le_mul_left (by linarith) ht)⟩

variable [TopologicalSpace.PseudoMetrizableSpace X]

theorem mem_invariantProbabilityMeasures_iff (hf : Continuous f) {μ : ProbabilityMeasure X} :
    μ ∈ invariantProbabilityMeasures f ↔
      ∀ g : X →ᵇ ℝ, ∫ x, g (f x) ∂(μ : Measure X) = ∫ x, g x ∂(μ : Measure X) := by
  constructor
  · intro h g
    rw [← integral_map hf.aemeasurable g.continuous.aestronglyMeasurable, h.map_eq]
  · intro h
    refine ⟨hf.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_⟩
    rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable, h g]

theorem isClosed_invariantProbabilityMeasures (hf : Continuous f) :
    IsClosed (invariantProbabilityMeasures f) := by
  have : invariantProbabilityMeasures f = ⋂ g : X →ᵇ ℝ,
      {μ : ProbabilityMeasure X | ∫ x, g (f x) ∂(μ : Measure X) = ∫ x, g x ∂(μ : Measure X)} := by
    ext μ; simp only [mem_iInter, mem_ofPred_eq, mem_invariantProbabilityMeasures_iff hf]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (g.compContinuous ⟨f, hf⟩))
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g)

variable [T2Space X] [CompactSpace X]

/-- The family of nonempty closed faces. -/
private def faces (f : X → X) : Set (Set (ProbabilityMeasure X)) :=
  {K | K.Nonempty ∧ IsClosed K ∧ K ⊆ invariantProbabilityMeasures f ∧ IsInvariantFace f K}

omit [TopologicalSpace.PseudoMetrizableSpace X] in
/-- The maximizers of `∫ g` in a face form a face. -/
private theorem argmax_mem_faces {K : Set (ProbabilityMeasure X)} (hK : K ∈ faces f)
    (g : X →ᵇ ℝ) :
    K ∩ (⋂ ν ∈ K, {μ : ProbabilityMeasure X |
      ∫ x, g x ∂(ν : Measure X) ≤ ∫ x, g x ∂(μ : Measure X)}) ∈ faces f := by
  obtain ⟨hne, hcl, hinv, hface⟩ := hK
  have hcont := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (X := X) g
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨μ, hμK, hμ⟩ := hcl.isCompact.exists_isMaxOn hne hcont.continuousOn
    exact ⟨μ, hμK, mem_iInter₂.2 fun ν hν => hμ hν⟩
  · exact hcl.inter (isClosed_biInter fun ν _ => isClosed_le continuous_const hcont)
  · exact inter_subset_left.trans hinv
  · rintro μ ⟨hμK, hμ⟩ ν₁ h₁ ν₂ h₂ hseg
    obtain ⟨hν₁, hν₂⟩ := hface μ hμK ν₁ h₁ ν₂ h₂ hseg
    obtain ⟨s, t, hs, ht, hst, he⟩ := integral_of_mem_openSegment hseg g
    have hμ' := mem_iInter₂.1 hμ
    obtain ⟨e₁, e₂⟩ := eq_of_mem_openSegment_of_le hs ht hst he (hμ' ν₁ hν₁) (hμ' ν₂ hν₂)
    refine ⟨⟨hν₁, mem_iInter₂.2 fun ν hν => ?_⟩, ⟨hν₂, mem_iInter₂.2 fun ν hν => ?_⟩⟩
    · simp only [mem_ofPred_eq, e₁]; exact hμ' ν hν
    · simp only [mem_ofPred_eq, e₂]; exact hμ' ν hν

omit [TopologicalSpace.PseudoMetrizableSpace X] in
private theorem sInter_mem_faces {c : Set (Set (ProbabilityMeasure X))} (hc : c ⊆ faces f)
    (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : ⋂₀ c ∈ faces f := by
  obtain ⟨K₀, hK₀⟩ := hne
  have : Nonempty c := ⟨⟨K₀, hK₀⟩⟩
  refine ⟨?_, isClosed_sInter fun K hK => (hc hK).2.1,
    (sInter_subset_of_mem hK₀).trans (hc hK₀).2.2.1, ?_⟩
  · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun a ha b hb => (hchain.total ha hb).elim (fun h => ⟨a, ha, subset_rfl, h⟩)
        fun h => ⟨b, hb, h, subset_rfl⟩) (fun K hK => (hc hK).1)
      (fun K hK => (hc hK).2.1.isCompact) fun K hK => (hc hK).2.1
  · intro μ hμ ν₁ h₁ ν₂ h₂ hseg
    exact ⟨mem_sInter.2 fun K hK => ((hc hK).2.2.2 μ (hμ K hK) ν₁ h₁ ν₂ h₂ hseg).1,
      mem_sInter.2 fun K hK => ((hc hK).2.2.2 μ (hμ K hK) ν₁ h₁ ν₂ h₂ hseg).2⟩

/-- **Ergodic maximizing measures.** For a continuous self-map `f` of a nonempty compact
metrizable space and a bounded continuous `φ`, some ergodic invariant probability measure
maximizes `∫ φ` among all invariant probability measures. -/
theorem exists_ergodic_isMaxOn_integral [Nonempty X] (hf : Continuous f)
    (φ : X →ᵇ ℝ) :
    ∃ μ ∈ invariantProbabilityMeasures f, Ergodic f (μ : Measure X) ∧
      IsMaxOn (fun ν : ProbabilityMeasure X => ∫ x, φ x ∂(ν : Measure X))
        (invariantProbabilityMeasures f) μ := by
  -- the invariant measures form a face
  have hInv : invariantProbabilityMeasures f ∈ faces f := by
    obtain ⟨μ, hμ, -, hprob⟩ := exists_measurePreserving_probabilityMeasure hf
    exact ⟨⟨⟨μ, hprob⟩, hμ⟩, isClosed_invariantProbabilityMeasures hf, subset_rfl,
      fun _ _ ν₁ h₁ ν₂ h₂ _ => ⟨h₁, h₂⟩⟩
  -- a minimal face inside the maximizers of `∫ φ`
  obtain ⟨m, hm0, hmin⟩ := zorn_superset_nonempty (faces f)
    (fun c hc hchain hne => ⟨⋂₀ c, sInter_mem_faces hc hchain hne,
      fun _ hs => sInter_subset_of_mem hs⟩) _ (argmax_mem_faces hInv φ)
  -- it is a single point
  have hsingle : ∀ μ₁ ∈ m, ∀ μ₂ ∈ m, μ₁ = μ₂ := by
    intro μ₁ h₁ μ₂ h₂
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g : X →ᵇ ℝ, ∫ x, g x ∂(μ₁ : Measure X) ≠ ∫ x, g x ∂(μ₂ : Measure X) := by
      by_contra h
      push Not at h
      exact hne (Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure
        (μ := (μ₁ : Measure X)) (ν := (μ₂ : Measure X)) h))
    have hsub := hmin.2 (argmax_mem_faces hmin.1 g) inter_subset_left
    have i₁ := mem_iInter₂.1 (hsub h₁).2 μ₂ h₂
    have i₂ := mem_iInter₂.1 (hsub h₂).2 μ₁ h₁
    exact hg (le_antisymm i₂ i₁)
  obtain ⟨μ, hμ⟩ := hmin.1.1
  have hμmax := mem_iInter₂.1 (hm0 hμ).2
  refine ⟨μ, hmin.1.2.2.1 hμ, ?_, fun ν hν => hμmax ν hν⟩
  -- the point is an extreme point of the invariant measures
  refine Ergodic.of_mem_extremePoints ⟨⟨hmin.1.2.2.1 hμ, inferInstance⟩, ?_⟩
  rintro x₁ ⟨hx₁, _⟩ x₂ ⟨hx₂, _⟩ hseg
  have key := hmin.1.2.2.2 μ hμ ⟨x₁, inferInstance⟩ hx₁ ⟨x₂, inferInstance⟩ hx₂ hseg
  exact congrArg Subtype.val (hsingle _ key.1 μ hμ)

end MeasureTheory
