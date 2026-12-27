/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Foundations.Dynamics.SymbolicDynamics.Measure

/-!
# Measures on two-sided sequence spaces over a finite alphabet

For a finite alphabet `α`, a finite measure on `ℤ → α` is determined by its values on the
cylinders `{x | x a = w 0, …, x (a + n - 1) = w (n - 1)}`. A shift-invariant probability measure
on `ℕ → α` has a unique shift-invariant extension to `ℤ → α` (the natural extension), proved
here from compactness of the space of probability measures. So consistent and stationary
cylinder weights come from a unique invariant measure on `ℤ → α`. Weak convergence of
probability measures is convergence of every cylinder weight, and weak limit points of
empirical measures along a two-sided orbit are shift-invariant.

## Main definitions

* `SymbolicDynamics.TwoSided.seg a n x`: the `n` letters of `x : ℤ → α` starting at `a`.
* `SymbolicDynamics.TwoSided.segCylinder a w`: sequences that read `w` from position `a` on.
* `SymbolicDynamics.TwoSided.shift`: the two-sided shift `x ↦ (z ↦ x (z + 1))`.
* `SymbolicDynamics.TwoSided.toOneSided`: restriction to the nonnegative coordinates.

## Main results

* `SymbolicDynamics.TwoSided.ext_of_segCylinder`: finite measures agreeing on cylinders are
  equal.
* `SymbolicDynamics.TwoSided.le_of_forall_segCylinder_le`: an inequality on cylinders is an
  inequality of measures.
* `SymbolicDynamics.TwoSided.measurePreserving_shift_iff`: shift invariance is translation
  invariance of cylinder weights.
* `SymbolicDynamics.TwoSided.existsUnique_natExt`: an invariant probability measure on `ℕ → α`
  is the restriction of a unique invariant probability measure on `ℤ → α`.
* `SymbolicDynamics.TwoSided.existsUnique_isProbabilityMeasure_segCylinder`: Kolmogorov
  extension for stationary consistent weights.
* `SymbolicDynamics.TwoSided.tendsto_iff_forall_segCylinder`: weak convergence is convergence of
  cylinder weights.
* `SymbolicDynamics.TwoSided.measurePreserving_shift_of_mapClusterPt`: weak limit points of
  empirical measures are shift-invariant.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SymbolicDynamics.TwoSided

variable {α : Type*}

/-- The `n` letters of a two-sided sequence starting at position `a`. -/
def seg (a : ℤ) (n : ℕ) (x : ℤ → α) : Fin n → α := fun i => x (a + i)

/-- The cylinder of sequences that read the word `w` from position `a` on. -/
def segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) : Set (ℤ → α) := seg a n ⁻¹' {w}

/-- The two-sided shift. -/
def shift (x : ℤ → α) : ℤ → α := fun z => x (z + 1)

/-- Restriction of a two-sided sequence to its nonnegative coordinates. -/
def toOneSided (x : ℤ → α) : ℕ → α := fun n => x n

/-- Membership in a cylinder, letter by letter. -/
lemma mem_segCylinder {a : ℤ} {n : ℕ} {w : Fin n → α} {x : ℤ → α} :
    x ∈ segCylinder a w ↔ ∀ i : Fin n, x (a + i) = w i := by
  simp [segCylinder, seg, funext_iff]

/-- The shift preimage of a cylinder at `a` is the same cylinder at `a + 1`. -/
lemma shift_preimage_segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) :
    shift ⁻¹' segCylinder a w = segCylinder (a + 1) w := by
  ext x
  simp only [mem_preimage, mem_segCylinder, shift]
  exact forall_congr' fun i => by rw [add_right_comm]

/-- The one-sided cylinder of `w`, pulled back to `ℤ → α`, is the cylinder of `w` at `0`. -/
lemma toOneSided_preimage_wordCylinder {n : ℕ} (w : Fin n → α) :
    toOneSided ⁻¹' OneSided.wordCylinder w = segCylinder 0 w := by
  ext x
  simp [OneSided.mem_wordCylinder, mem_segCylinder, toOneSided]

/-- Restriction intertwines the two shifts. -/
lemma toOneSided_shift (x : ℤ → α) :
    toOneSided (shift x) = OneSided.shift (toOneSided x) := by
  funext n; simp [toOneSided, shift, OneSided.shift]

/-- The letters `k, …, k + m - 1` of a word of length `n`. -/
def subword {m n : ℕ} (k : ℕ) (h : k + m ≤ n) (w : Fin n → α) : Fin m → α :=
  fun i => w ⟨k + i, by omega⟩

/-- A centred window lies inside every larger centred window. -/
lemma subword_seg {m N : ℕ} (h : m ≤ N) (x : ℤ → α) :
    subword (N - m) (by omega) (seg (-N) (2 * N) x) = seg (-m) (2 * m) x := by
  funext i
  simp only [subword, seg]
  congr 1
  push_cast
  omega

/-- Sets determined by a finite centred window. -/
def windowSets (α : Type*) : Set (Set (ℤ → α)) :=
  {S | ∃ (n : ℕ) (T : Set (Fin (2 * n) → α)), S = seg (-n) (2 * n) ⁻¹' T}

/-- Sets determined by a finite centred window form a π-system. -/
lemma isPiSystem_windowSets : IsPiSystem (windowSets α) := by
  rintro _ ⟨m, T, rfl⟩ _ ⟨n, U, rfl⟩ _
  refine ⟨max m n, subword (max m n - m) (by omega) ⁻¹' T ∩
    subword (max m n - n) (by omega) ⁻¹' U, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_preimage]
  rw [subword_seg (le_max_left m n), subword_seg (le_max_right m n)]

variable [MeasurableSpace α]

/-- Windows depend measurably on the sequence. -/
lemma measurable_seg (a : ℤ) (n : ℕ) : Measurable (seg a n : (ℤ → α) → Fin n → α) :=
  Measurable.of_eval fun i => measurable_pi_apply (a + i)

/-- The shift is measurable. -/
lemma measurable_shift : Measurable (shift : (ℤ → α) → ℤ → α) :=
  Measurable.of_eval fun z => measurable_pi_apply (z + 1)

/-- Restriction to the nonnegative coordinates is measurable. -/
lemma measurable_toOneSided : Measurable (toOneSided : (ℤ → α) → ℕ → α) :=
  Measurable.of_eval fun n => measurable_pi_apply (n : ℤ)

variable [Fintype α] [MeasurableSingletonClass α]

/-- Every set determined by a window is measurable. -/
lemma measurableSet_seg_preimage (a : ℤ) {n : ℕ} (T : Set (Fin n → α)) :
    MeasurableSet (seg a n ⁻¹' T) :=
  measurable_seg a n T.toFinite.measurableSet

/-- Cylinders are measurable. -/
lemma measurableSet_segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) :
    MeasurableSet (segCylinder a w) :=
  measurableSet_seg_preimage a _

/-- The product σ-algebra is generated by sets determined by finite centred windows. -/
lemma pi_eq_generateFrom_windowSets :
    (MeasurableSpace.pi : MeasurableSpace (ℤ → α)) =
      MeasurableSpace.generateFrom (windowSets α) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨z, A, -, rfl⟩
    refine ⟨z.natAbs + 1, {w | w ⟨(z + (z.natAbs + 1 : ℕ)).toNat, by omega⟩ ∈ A}, ?_⟩
    ext x
    simp only [mem_preimage, mem_ofPred_eq, seg]
    have : -((z.natAbs + 1 : ℕ) : ℤ) + (((z + (z.natAbs + 1 : ℕ)).toNat : ℕ) : ℤ) = z := by
      omega
    rw [this]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, T, rfl⟩
    exact measurableSet_seg_preimage _ T

/-- The measure of a set determined by a window is the sum of its cylinder weights. -/
lemma measure_seg_preimage (μ : Measure (ℤ → α)) (a : ℤ) {n : ℕ} (T : Set (Fin n → α)) :
    μ (seg a n ⁻¹' T) = ∑ w ∈ T.toFinite.toFinset, μ (segCylinder a w) := by
  have : seg a n ⁻¹' T = ⋃ w ∈ T.toFinite.toFinset, segCylinder a w := by
    ext x; simp [segCylinder]
  rw [this, measure_biUnion_finset]
  · intro v _ w _ hvw
    exact Disjoint.preimage _ (disjoint_singleton.mpr hvw)
  · intro w _; exact measurableSet_segCylinder a w

/-- Two finite measures on a finite-alphabet two-sided sequence space are equal as soon as they
agree on every cylinder. -/
theorem ext_of_segCylinder {μ ν : Measure (ℤ → α)} [IsFiniteMeasure μ]
    (h : ∀ (a : ℤ) (n : ℕ) (w : Fin n → α), μ (segCylinder a w) = ν (segCylinder a w)) :
    μ = ν := by
  refine ext_of_generate_finite _ pi_eq_generateFrom_windowSets isPiSystem_windowSets ?_ ?_
  · rintro _ ⟨n, T, rfl⟩
    simp only [measure_seg_preimage, h]
  · have := h 0 0 Fin.elim0
    have e : segCylinder 0 (Fin.elim0 : Fin 0 → α) = univ := by
      ext x; simp [mem_segCylinder]
    rwa [e] at this

/-- **Comparison principle.** On a finite-alphabet two-sided sequence space, an inequality
between two finite measures on every cylinder is an inequality of measures. -/
theorem le_of_forall_segCylinder_le [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]
    {μ ν : Measure (ℤ → α)} [IsFiniteMeasure ν]
    (h : ∀ (a : ℤ) (n : ℕ) (w : Fin n → α), μ (segCylinder a w) ≤ ν (segCylinder a w)) :
    μ ≤ ν := by
  have hO : ∀ O : Set (ℤ → α), IsOpen O → μ O ≤ ν O := by
    intro O hO
    -- the union of the cells of the window `[-n, n)` contained in `O`
    let C : ℕ → Set (ℤ → α) := fun n =>
      seg (-n) (2 * n) ⁻¹' {w | segCylinder (-n : ℤ) w ⊆ O}
    have hmono : Monotone C := by
      intro m n hmn x hx y hy
      refine hx ?_
      simp only [segCylinder, mem_preimage, mem_singleton_iff] at hy ⊢
      rw [← subword_seg hmn, hy, subword_seg hmn]
    have hU : O = ⋃ n, C n := by
      refine Subset.antisymm (fun x hx => ?_)
        (iUnion_subset fun n x hx => hx (by simp [segCylinder]))
      obtain ⟨I, u, hu, hIO⟩ := isOpen_pi_iff.mp hO x hx
      refine mem_iUnion.mpr ⟨I.sup Int.natAbs + 1, fun y hy => hIO fun z hz => ?_⟩
      have hz' : z.natAbs ≤ I.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hz
      rw [mem_segCylinder] at hy
      have := hy ⟨(z + (I.sup Int.natAbs + 1 : ℕ)).toNat, by omega⟩
      simp only [seg] at this
      rw [show -((I.sup Int.natAbs + 1 : ℕ) : ℤ) +
        (((z + (I.sup Int.natAbs + 1 : ℕ)).toNat : ℕ) : ℤ) = z by omega] at this
      rw [this]
      exact (hu z hz).2
    rw [hU, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_mono fun n => ?_
    simp only [C, measure_seg_preimage]
    exact Finset.sum_le_sum fun w _ => h _ _ w
  refine Measure.le_iff.mpr fun S _ => ?_
  rw [S.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun O hSO => le_iInf fun hOo => (measure_mono hSO).trans (hO O hOo)

/-- A finite measure on `ℤ → α` is shift-invariant iff its cylinder weights are translation
invariant. -/
theorem measurePreserving_shift_iff {μ : Measure (ℤ → α)} [IsFiniteMeasure μ] :
    MeasurePreserving shift μ μ ↔
      ∀ (a : ℤ) (n : ℕ) (w : Fin n → α), μ (segCylinder (a + 1) w) = μ (segCylinder a w) := by
  constructor
  · intro h a n w
    rw [← shift_preimage_segCylinder,
      h.measure_preimage (measurableSet_segCylinder a w).nullMeasurableSet]
  · intro h
    refine ⟨measurable_shift, ?_⟩
    have : IsFiniteMeasure (μ.map shift) := inferInstance
    refine ext_of_segCylinder fun a n w => ?_
    rw [Measure.map_apply measurable_shift (measurableSet_segCylinder a w),
      shift_preimage_segCylinder, h]

/-- Under a shift-invariant measure every cylinder of `w` has the weight of the cylinder of `w`
at `0`. -/
lemma measure_segCylinder_of_measurePreserving {μ : Measure (ℤ → α)} [IsFiniteMeasure μ]
    (hμ : MeasurePreserving shift μ μ) (a : ℤ) {n : ℕ} (w : Fin n → α) :
    μ (segCylinder a w) = μ (segCylinder 0 w) := by
  have h := measurePreserving_shift_iff.mp hμ
  induction a using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [h, ih]
  | pred k ih => rw [← ih, ← h, sub_add_cancel]

omit [Fintype α] [MeasurableSingletonClass α] in
/-- Restriction maps a shift-invariant measure on `ℤ → α` to one on `ℕ → α`. -/
lemma measurePreserving_shift_map_toOneSided {μ : Measure (ℤ → α)}
    (hμ : MeasurePreserving shift μ μ) :
    MeasurePreserving OneSided.shift (μ.map toOneSided) (μ.map toOneSided) := by
  refine ⟨OneSided.measurable_shift, ?_⟩
  rw [Measure.map_map OneSided.measurable_shift measurable_toOneSided]
  have : OneSided.shift ∘ toOneSided = toOneSided ∘ (shift : (ℤ → α) → ℤ → α) :=
    funext fun x => (toOneSided_shift x).symm
  rw [this, ← Measure.map_map measurable_toOneSided measurable_shift, hμ.map_eq]

/-! ### The natural extension -/

section NatExt

open scoped NNReal ENNReal

variable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [TopologicalSpace α]
  [DiscreteTopology α] [BorelSpace α] in
/-- Iterates of the one-sided shift. -/
lemma oneSided_shift_iterate_apply (k : ℕ) (x : ℕ → α) (i : ℕ) :
    OneSided.shift^[k] x i = x (i + k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', OneSided.shift, ih]
      congr 1; omega

/-- Place a one-sided sequence so that its letter `0` sits at position `-N`. -/
def lift (N : ℕ) (x : ℕ → α) : ℤ → α := fun z => x (z + N).toNat

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [TopologicalSpace α]
  [DiscreteTopology α] [BorelSpace α] in
/-- The cylinders that `lift N` sees are shifted one-sided cylinders. -/
lemma lift_preimage_segCylinder {N : ℕ} {a : ℤ} (ha : -(N : ℤ) ≤ a) {n : ℕ}
    (w : Fin n → α) :
    lift N ⁻¹' segCylinder a w =
      OneSided.shift^[(a + N).toNat] ⁻¹' OneSided.wordCylinder w := by
  ext x
  simp only [mem_preimage, mem_segCylinder, OneSided.mem_wordCylinder, lift,
    oneSided_shift_iterate_apply]
  refine forall_congr' fun i => ?_
  rw [show (a + i + N).toNat = (i : ℕ) + (a + N).toNat by omega]

omit [Fintype α] [MeasurableSingletonClass α] [TopologicalSpace α] [DiscreteTopology α]
  [BorelSpace α] in
lemma measurable_lift (N : ℕ) : Measurable (lift N : (ℕ → α) → ℤ → α) :=
  Measurable.of_eval fun z => measurable_pi_apply (z + N).toNat

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [BorelSpace α] in
/-- Cylinders are clopen. -/
lemma isClopen_segCylinder (a : ℤ) {n : ℕ} (w : Fin n → α) : IsClopen (segCylinder a w) := by
  have hc : Continuous (seg a n : (ℤ → α) → Fin n → α) :=
    continuous_pi fun i => continuous_apply (a + i)
  exact (isClopen_discrete {w}).preimage hc

/-- **Natural extension, existence.** A shift-invariant probability measure on `ℕ → α` is the
restriction of a probability measure on `ℤ → α` whose every cylinder `[w]` at any position has
the one-sided weight of `[w]`. -/
theorem exists_natExt (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving OneSided.shift μ μ) :
    ∃ ν : Measure (ℤ → α), IsProbabilityMeasure ν ∧
      ∀ (a : ℤ) (n : ℕ) (w : Fin n → α), ν (segCylinder a w) = μ (OneSided.wordCylinder w) := by
  let u : ℕ → ProbabilityMeasure (ℤ → α) := fun N =>
    ⟨μ.map (lift N),
      (Measure.isProbabilityMeasure_map_iff (measurable_lift N).aemeasurable).mpr inferInstance⟩
  obtain ⟨ν, -, hν⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u) (by simp)
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  refine ⟨ν, inferInstance, fun a n w => ?_⟩
  have h1 :=
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hUν (isClopen_segCylinder a w)
  have h2 : Tendsto (fun N => u N (segCylinder a w)) U
      (𝓝 (μ (OneSided.wordCylinder w)).toNNReal) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.mono (hU (eventually_ge_atTop a.natAbs)) fun N hN => ?_
    have ha : -(N : ℤ) ≤ a := by omega
    simp only [u, ProbabilityMeasure.coeFn_mk]
    rw [Measure.map_apply (measurable_lift N) (measurableSet_segCylinder a w),
      lift_preimage_segCylinder ha,
      (hμ.iterate _).measure_preimage
        (OneSided.measurableSet_wordCylinder w).nullMeasurableSet]
  have := tendsto_nhds_unique h1 h2
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, this,
    ENNReal.coe_toNNReal (measure_ne_top _ _)]

/-- **Natural extension.** A shift-invariant probability measure on `ℕ → α` is the restriction
of a unique shift-invariant probability measure on `ℤ → α`. -/
theorem existsUnique_natExt (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving OneSided.shift μ μ) :
    ∃! ν : Measure (ℤ → α), IsProbabilityMeasure ν ∧ MeasurePreserving shift ν ν ∧
      ν.map toOneSided = μ := by
  obtain ⟨ν, hν, hνw⟩ := exists_natExt μ hμ
  have hmap : ν.map toOneSided = μ := by
    have : IsFiniteMeasure (ν.map toOneSided) := inferInstance
    refine OneSided.ext_of_wordCylinder fun n w => ?_
    rw [Measure.map_apply measurable_toOneSided (OneSided.measurableSet_wordCylinder w),
      toOneSided_preimage_wordCylinder, hνw]
  refine ⟨ν, ⟨hν, measurePreserving_shift_iff.mpr fun a n w => by rw [hνw, hνw], hmap⟩, ?_⟩
  rintro ρ ⟨hρ, hρs, hρm⟩
  refine ext_of_segCylinder fun a n w => ?_
  rw [measure_segCylinder_of_measurePreserving hρs, hνw, ← hρm,
    Measure.map_apply measurable_toOneSided (OneSided.measurableSet_wordCylinder w),
    toOneSided_preimage_wordCylinder]

/-- **Kolmogorov extension, two-sided.** Nonnegative word weights of total mass one that are
consistent under right extension and under left extension are the cylinder weights, at every
position, of a unique probability measure on `ℤ → α`; that measure is shift-invariant. -/
theorem existsUnique_isProbabilityMeasure_segCylinder [Nonempty α] [DecidableEq α]
    (p : ∀ n, (Fin n → α) → ℝ≥0)
    (hp : ∀ n (w : Fin n → α), ∑ a, p (n + 1) (Fin.snoc w a) = p n w)
    (hl : ∀ n (w : Fin n → α), ∑ a, p (n + 1) (Fin.cons a w) = p n w)
    (h0 : p 0 Fin.elim0 = 1) :
    ∃! ν : Measure (ℤ → α), IsProbabilityMeasure ν ∧
      ∀ (a : ℤ) (n : ℕ) (w : Fin n → α), ν (segCylinder a w) = p n w := by
  obtain ⟨μ, hμ, hμp⟩ := OneSided.exists_isProbabilityMeasure_wordCylinder p hp h0
  have hs : MeasurePreserving OneSided.shift μ μ :=
    OneSided.measurePreserving_shift_iff.mpr fun n w => by
      simp only [hμp]; exact_mod_cast hl n w
  obtain ⟨ν, hν, hνw⟩ := exists_natExt μ hs
  refine ⟨ν, ⟨hν, fun a n w => by rw [hνw, hμp]⟩, ?_⟩
  rintro ρ ⟨hρ, hρw⟩
  exact ext_of_segCylinder fun a n w => by rw [hρw, hνw, hμp]

end NatExt

/-! ### Weak convergence and cylinders -/

section Weak

variable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]

/-- On a finite-alphabet two-sided sequence space, weak convergence of probability measures is
convergence of every cylinder weight. -/
theorem tendsto_iff_forall_segCylinder {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (ℤ → α)} {μ : ProbabilityMeasure (ℤ → α)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ (a : ℤ) (n : ℕ) (w : Fin n → α),
      Tendsto (fun i => μs i (segCylinder a w)) L (𝓝 (μ (segCylinder a w))) := by
  refine ⟨fun h a n w =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h (isClopen_segCylinder a w),
    fun h => tendsto_nhds_of_unique_mapClusterPt fun ν hν => ?_⟩
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_segCylinder fun a n w => ?_
  have h1 :=
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hUν (isClopen_segCylinder a w)
  have h2 := (h a n w).mono_left hU
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, tendsto_nhds_unique h1 h2]

/-- Every weak limit point of the empirical measures along a two-sided orbit is
shift-invariant. -/
theorem measurePreserving_shift_of_mapClusterPt (x : ℤ → α)
    {μ : ProbabilityMeasure (ℤ → α)}
    (hμ : MapClusterPt μ atTop fun n => (empiricalMeasure shift x n).toProbabilityMeasure) :
    MeasurePreserving shift (μ : Measure (ℤ → α)) μ :=
  measurePreserving_of_mapClusterPt_empiricalMeasure
    (continuous_pi fun z => continuous_apply (z + 1)) x hμ

end Weak

end SymbolicDynamics.TwoSided
